import LewisContact.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Lewis Conjecture — Section 6 (Part A): Polynomial Conjugation, Smooth Zeros, and Lemma 6.1

This file formalizes the algebraic core of Section 6:
* Coefficientwise complex conjugation (`conjPoly`) and real polynomial embedding (`ofRealPoly`);
* Nonvanishing on `ℝ^n` and `ℂ^n` for nonzero polynomials (`exists_eval_real_ne_zero`, `exists_eval_ne_zero`);
* Smooth-zero theorem (`exists_smooth_zero_ne`): if `f` is irreducible over `ℂ` and `¬ f ∣ B`,
  there exists `a : Fin n → ℂ` with `f(a) = 0`, `∇f(a) ≠ 0`, and `B(a) ≠ 0`;
* Homogeneous divisors of homogeneous polynomials and total-degree bounds;
* Formal power series gradient flow (`flowSeries`) and chain rule;
* **Lemma 6.1 (`lemma_factor_multiplicity`)**: multiplicity of an irreducible factor `f`
  of `u` in `G = gradSq u` is `2j - 1` (characteristic) or `2j - 2` (noncharacteristic).
-/

noncomputable section

open scoped BigOperators
open MvPolynomial

namespace LewisContact

section ConjugationAndReal

/-- Coefficientwise complex conjugation on `MvPolynomial (Fin n) ℂ`. -/
def conjPoly {n : ℕ} : MvPolynomial (Fin n) ℂ →+* MvPolynomial (Fin n) ℂ :=
  MvPolynomial.map (starRingEnd ℂ)

/-- Real-to-complex polynomial inclusion. -/
def ofRealPoly {n : ℕ} : MvPolynomial (Fin n) ℝ →+* MvPolynomial (Fin n) ℂ :=
  MvPolynomial.map Complex.ofRealHom

@[simp]
lemma conjPoly_C {n : ℕ} (c : ℂ) : conjPoly (n := n) (C c) = C (starRingEnd ℂ c) :=
  MvPolynomial.map_C (starRingEnd ℂ) c

@[simp]
lemma conjPoly_X {n : ℕ} (i : Fin n) : conjPoly (X i) = X i :=
  MvPolynomial.map_X (starRingEnd ℂ) i

@[simp]
lemma ofRealPoly_C {n : ℕ} (r : ℝ) : ofRealPoly (n := n) (C r) = C (r : ℂ) :=
  MvPolynomial.map_C Complex.ofRealHom r

@[simp]
lemma ofRealPoly_X {n : ℕ} (i : Fin n) : ofRealPoly (X i) = X i :=
  MvPolynomial.map_X Complex.ofRealHom i

@[simp]
lemma conjPoly_conjPoly {n : ℕ} (f : MvPolynomial (Fin n) ℂ) :
    conjPoly (conjPoly f) = f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

lemma conjPoly_involutive (n : ℕ) : Function.Involutive (conjPoly (n := n)) :=
  conjPoly_conjPoly

lemma conjPoly_injective {n : ℕ} : Function.Injective (conjPoly (n := n)) :=
  (conjPoly_involutive n).injective

@[simp]
lemma conjPoly_ofRealPoly {n : ℕ} (u : MvPolynomial (Fin n) ℝ) :
    conjPoly (ofRealPoly u) = ofRealPoly u := by
  induction u using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

lemma pderiv_map_ringHom {R S : Type*} [CommRing R] [CommRing S] {σ : Type*}
    (φ : R →+* S) (i : σ) (P : MvPolynomial σ R) :
    pderiv i (MvPolynomial.map φ P) = MvPolynomial.map φ (pderiv i P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
      simp only [map_mul, MvPolynomial.map_X, pderiv_mul, pderiv_X, Pi.single_apply]
      split_ifs <;> simp [hp, map_add, map_mul]

lemma pderiv_conjPoly {n : ℕ} (i : Fin n) (f : MvPolynomial (Fin n) ℂ) :
    pderiv i (conjPoly f) = conjPoly (pderiv i f) :=
  pderiv_map_ringHom (starRingEnd ℂ) i f

lemma pderiv_ofRealPoly {n : ℕ} (i : Fin n) (u : MvPolynomial (Fin n) ℝ) :
    pderiv i (ofRealPoly u) = ofRealPoly (pderiv i u) :=
  pderiv_map_ringHom Complex.ofRealHom i u

lemma gradSq_conjPoly {n : ℕ} (f : MvPolynomial (Fin n) ℂ) :
    gradSq (conjPoly f) = conjPoly (gradSq f) := by
  simp only [gradSq, map_sum, map_pow, pderiv_conjPoly]

lemma gradSq_ofRealPoly {n : ℕ} (u : MvPolynomial (Fin n) ℝ) :
    gradSq (ofRealPoly u) = ofRealPoly (gradSq u) := by
  simp only [gradSq, map_sum, map_pow, pderiv_ofRealPoly]

lemma eval_conjPoly {n : ℕ} (a : Fin n → ℂ) (f : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.eval a (conjPoly f) = starRingEnd ℂ (MvPolynomial.eval (fun i => starRingEnd ℂ (a i)) f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

lemma eval_conjPoly_real {n : ℕ} (x : Fin n → ℝ) (f : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.eval (fun i => (x i : ℂ)) (conjPoly f) =
      starRingEnd ℂ (MvPolynomial.eval (fun i => (x i : ℂ)) f) := by
  rw [eval_conjPoly]
  have h : (fun i => starRingEnd ℂ (x i : ℂ)) = fun i => (x i : ℂ) := by
    funext i
    exact Complex.conj_ofReal (x i)
  rw [h]

lemma isUnit_conjPoly_iff {n : ℕ} {f : MvPolynomial (Fin n) ℂ} :
    IsUnit (conjPoly f) ↔ IsUnit f := by
  refine ⟨fun h => ?_, fun h => h.map conjPoly⟩
  rw [← conjPoly_conjPoly f]
  exact h.map conjPoly

lemma irreducible_conjPoly_iff {n : ℕ} {f : MvPolynomial (Fin n) ℂ} :
    Irreducible (conjPoly f) ↔ Irreducible f := by
  constructor
  · intro h
    refine ⟨fun hu => h.not_isUnit (hu.map conjPoly), fun a b hab => ?_⟩
    have hmul : conjPoly f = conjPoly a * conjPoly b := by rw [hab, map_mul]
    rcases h.isUnit_or_isUnit hmul with ha | hb
    · exact Or.inl (isUnit_conjPoly_iff.mp ha)
    · exact Or.inr (isUnit_conjPoly_iff.mp hb)
  · intro h
    refine ⟨fun hu => h.not_isUnit (isUnit_conjPoly_iff.mp hu), fun a b hab => ?_⟩
    have hmul : f = conjPoly a * conjPoly b := by
      calc
        f = conjPoly (conjPoly f) := (conjPoly_conjPoly f).symm
        _ = conjPoly (a * b) := by rw [hab]
        _ = conjPoly a * conjPoly b := map_mul _ _ _
    rcases h.isUnit_or_isUnit hmul with ha | hb
    · exact Or.inl (isUnit_conjPoly_iff.mp ha)
    · exact Or.inr (isUnit_conjPoly_iff.mp hb)

lemma conjPoly_dvd_conjPoly_iff {n : ℕ} {f g : MvPolynomial (Fin n) ℂ} :
    conjPoly f ∣ conjPoly g ↔ f ∣ g := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨conjPoly q, ?_⟩
    have := congr_arg conjPoly hq
    simpa [map_mul, conjPoly_conjPoly] using this
  · rintro ⟨q, hq⟩
    exact ⟨conjPoly q, by rw [hq, map_mul]⟩

lemma coeff_conjPoly {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (d : Fin n →₀ ℕ) :
    (conjPoly f).coeff d = starRingEnd ℂ (f.coeff d) := by
  simp [conjPoly, MvPolynomial.coeff_map]

lemma support_conjPoly {n : ℕ} (f : MvPolynomial (Fin n) ℂ) :
    (conjPoly f).support = f.support := by
  ext d
  simp only [MvPolynomial.mem_support_iff, coeff_conjPoly, ne_eq, map_eq_zero]

lemma totalDegree_conjPoly {n : ℕ} (f : MvPolynomial (Fin n) ℂ) :
    (conjPoly f).totalDegree = f.totalDegree := by
  simp only [MvPolynomial.totalDegree, support_conjPoly]

lemma isHomogeneous_conjPoly {n d : ℕ} {f : MvPolynomial (Fin n) ℂ}
    (hf : f.IsHomogeneous d) : (conjPoly f).IsHomogeneous d := by
  intro m hm
  have hm' : f.coeff m ≠ 0 := by
    rwa [coeff_conjPoly, map_ne_zero] at hm
  exact hf hm'

lemma eval_finSuccEquiv {R : Type*} [CommRing R] {m : ℕ}
    (y : Fin m → R) (t : R) (P : MvPolynomial (Fin (m + 1)) R) :
    Polynomial.eval t ((MvPolynomial.finSuccEquiv R m P).map (MvPolynomial.eval y)) =
      MvPolynomial.eval (Fin.cons t y) P :=
  (MvPolynomial.eval_eq_eval_mv_eval' y t P).symm

/-- Every nonzero multivariate complex polynomial is nonzero at some real point. -/
theorem exists_eval_real_ne_zero :
    ∀ {n : ℕ} {P : MvPolynomial (Fin n) ℂ}, P ≠ 0 →
      ∃ x : Fin n → ℝ, MvPolynomial.eval (fun i => (x i : ℂ)) P ≠ 0 := by
  classical
  intro n
  induction n with
  | zero =>
      intro P hP
      have hC : P = C (P.coeff 0) := by
        ext d
        have hd : d = 0 := Subsingleton.elim d 0
        subst hd
        simp
      have hc0 : P.coeff 0 ≠ 0 := by
        intro hc
        apply hP
        rw [hC, hc, map_zero]
      refine ⟨Fin.elim0, ?_⟩
      rw [hC, MvPolynomial.eval_C]
      exact hc0
  | succ m ih =>
      intro P hP
      let p : Polynomial (MvPolynomial (Fin m) ℂ) := MvPolynomial.finSuccEquiv ℂ m P
      have hp0 : p ≠ 0 := fun h => hP ((MvPolynomial.finSuccEquiv ℂ m).injective (by simpa [p] using h))
      have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
      obtain ⟨y, hy⟩ := ih hlc
      let q : Polynomial ℂ := p.map (MvPolynomial.eval (fun i => (y i : ℂ)))
      have hq0 : q ≠ 0 := by
        intro hq
        apply hy
        have hdeg : q.coeff p.natDegree = 0 := by rw [hq, Polynomial.coeff_zero]
        dsimp [q] at hdeg
        rw [Polynomial.coeff_map, ← Polynomial.leadingCoeff] at hdeg
        exact hdeg
      obtain ⟨t, ht_img⟩ := Infinite.exists_notMem_finset (q.roots.toFinset.image Complex.re)
      have ht : (t : ℂ) ∉ q.roots.toFinset := by
        intro hmem
        apply ht_img
        exact Finset.mem_image.mpr ⟨(t : ℂ), hmem, rfl⟩
      have hqt : q.eval (t : ℂ) ≠ 0 := by
        intro hz
        apply ht
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hq0]
        exact hz
      let x : Fin (m + 1) → ℝ := Fin.cons (α := fun _ => ℝ) t y
      have hcons : (fun i : Fin (m + 1) => (x i : ℂ)) =
          (Fin.cons (t : ℂ) (fun i => (y i : ℂ)) : Fin (m + 1) → ℂ) := by
        ext i
        refine Fin.cases rfl (fun _ => rfl) i
      have heval :
          MvPolynomial.eval (Fin.cons (t : ℂ) (fun i => (y i : ℂ)) : Fin (m + 1) → ℂ) P =
            q.eval (t : ℂ) :=
        MvPolynomial.eval_eq_eval_mv_eval' (fun i => (y i : ℂ)) (t : ℂ) P
      refine ⟨x, ?_⟩
      rw [hcons, heval]
      exact hqt

theorem exists_eval_ne_zero {n : ℕ} {P : MvPolynomial (Fin n) ℂ} (hP : P ≠ 0) :
    ∃ x : Fin n → ℂ, MvPolynomial.eval x P ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_eval_real_ne_zero hP
  exact ⟨fun i => (x i : ℂ), hx⟩

theorem real_gradSq_eq_zero_imp_pderiv_zero {n : ℕ} {f : MvPolynomial (Fin n) ℂ}
    (hf_real : conjPoly f = f) (hgs : gradSq f = 0) :
    ∀ i : Fin n, pderiv i f = 0 := by
  have hreal_val : ∀ (i : Fin n) (x : Fin n → ℝ),
      (MvPolynomial.eval (fun j => (x j : ℂ)) (pderiv i f)).im = 0 := by
    intro i x
    have hpc : conjPoly (pderiv i f) = pderiv i f := by
      rw [← pderiv_conjPoly, hf_real]
    have hconj := eval_conjPoly_real x (pderiv i f)
    rw [hpc] at hconj
    exact Complex.conj_eq_iff_im.mp hconj.symm
  have hzero_on_real : ∀ (i : Fin n) (x : Fin n → ℝ),
      MvPolynomial.eval (fun j => (x j : ℂ)) (pderiv i f) = 0 := by
    intro i x
    have hsum0 : ∑ k : Fin n,
        (MvPolynomial.eval (fun j => (x j : ℂ)) (pderiv k f)).re ^ 2 = 0 := by
      have hev := congr_arg (MvPolynomial.eval (fun j => (x j : ℂ))) hgs
      simp only [gradSq, map_sum, map_pow, map_zero] at hev
      have hre : ∀ k : Fin n,
          (MvPolynomial.eval (fun j => (x j : ℂ)) (pderiv k f) ^ 2).re =
          (MvPolynomial.eval (fun j => (x j : ℂ)) (pderiv k f)).re ^ 2 := by
        intro k
        rw [pow_two, Complex.mul_re, hreal_val k x]
        ring
      have h0re := congr_arg Complex.re hev
      rw [Complex.re_sum, Complex.zero_re] at h0re
      simpa [hre] using h0re
    have hre0 : (MvPolynomial.eval (fun j => (x j : ℂ)) (pderiv i f)).re ^ 2 = 0 := by
      have := Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _) |>.mp hsum0 i (Finset.mem_univ i)
      exact this
    exact Complex.ext (sq_eq_zero_iff.mp hre0) (hreal_val i x)
  intro i
  by_contra hne
  obtain ⟨x, hx⟩ := exists_eval_real_ne_zero hne
  exact hx (hzero_on_real i x)

theorem grad_dot_conj_eq_zero_imp_pderiv_zero {n : ℕ} {f : MvPolynomial (Fin n) ℂ}
    (hsum : ∑ i : Fin n, pderiv i f * pderiv i (conjPoly f) = 0) :
    ∀ i : Fin n, pderiv i f = 0 := by
  have hzero_on_real : ∀ (i : Fin n) (x : Fin n → ℝ),
      MvPolynomial.eval (fun j => (x j : ℂ)) (pderiv i f) = 0 := by
    intro i x
    have hev := congr_arg (MvPolynomial.eval (fun j => (x j : ℂ))) hsum
    simp only [map_sum, map_mul, map_zero, pderiv_conjPoly, eval_conjPoly_real] at hev
    have hnormSq : ∑ k : Fin n,
        Complex.normSq (MvPolynomial.eval (fun j => (x j : ℂ)) (pderiv k f)) = 0 := by
      have h0re := congr_arg Complex.re hev
      rw [Complex.re_sum, Complex.zero_re] at h0re
      have hterm : ∀ k : Fin n,
          (MvPolynomial.eval (fun j => (x j : ℂ)) (pderiv k f) *
            starRingEnd ℂ (MvPolynomial.eval (fun j => (x j : ℂ)) (pderiv k f))).re =
          Complex.normSq (MvPolynomial.eval (fun j => (x j : ℂ)) (pderiv k f)) := by
        intro k
        rw [Complex.mul_conj]
        simp
      simpa [hterm] using h0re
    have hi0 : Complex.normSq (MvPolynomial.eval (fun j => (x j : ℂ)) (pderiv i f)) = 0 :=
      Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg _) |>.mp
        hnormSq i (Finset.mem_univ i)
    exact Complex.normSq_eq_zero.mp hi0
  intro i
  by_contra hne
  obtain ⟨x, hx⟩ := exists_eval_real_ne_zero hne
  exact hx (hzero_on_real i x)

theorem exists_pderiv_ne_zero_of_irreducible {n : ℕ} {f : MvPolynomial (Fin n) ℂ}
    (hf : Irreducible f) : ∃ i : Fin n, pderiv i f ≠ 0 := by
  by_contra hall
  push Not at hall
  have hfC : f = C (f.coeff 0) := by
    ext d
    by_cases hd0 : d = 0
    · subst hd0; simp
    · have hne : ∃ i : Fin n, d i ≠ 0 := by
        by_contra h0
        push Not at h0
        exact hd0 (Finsupp.ext h0)
      obtain ⟨i, hi⟩ := hne
      have hcd : (pderiv i f).coeff (d - Finsupp.single i (1 : ℕ)) = 0 := by
        rw [hall i]
        simp
      rw [coeff_pderiv] at hcd
      have hle_single : Finsupp.single i (1 : ℕ) ≤ d :=
        Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hi)
      have hadd : d - Finsupp.single i (1 : ℕ) + Finsupp.single i (1 : ℕ) = d :=
        tsub_add_cancel_of_le hle_single
      have hc0 : (d - Finsupp.single i (1 : ℕ)) i + 1 = d i := by
        have h1 := Finsupp.ext_iff.mp hadd i
        rw [Finsupp.add_apply, Finsupp.single_eq_same] at h1
        exact h1
      have hcast_eq : ((↑((d - Finsupp.single i (1 : ℕ)) i) : ℂ) + 1) = (d i : ℂ) := by
        exact_mod_cast hc0
      rw [hadd, hcast_eq] at hcd
      have hcast : ((d i : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hi
      have hfd : f.coeff d = 0 := (mul_eq_zero.mp hcd).resolve_right hcast
      simp [coeff_C, Ne.symm hd0, hfd]
  have hf0 : f ≠ 0 := hf.ne_zero
  have hc0 : f.coeff 0 ≠ 0 := by
    intro hc
    apply hf0
    rw [hfC, hc, map_zero]
  have hunit : IsUnit f := by
    rw [hfC]
    exact (IsUnit.mk0 _ hc0).map C
  exact hf.not_isUnit hunit

theorem totalDegree_pos_of_irreducible {n : ℕ} {f : MvPolynomial (Fin n) ℂ}
    (hf : Irreducible f) : 1 ≤ f.totalDegree := by
  obtain ⟨i, hi⟩ := exists_pderiv_ne_zero_of_irreducible hf
  by_contra hlt
  have hd0 : f.totalDegree = 0 := by omega
  have hC : f = C (f.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hd0
  apply hi
  rw [hC, pderiv_C]

end ConjugationAndReal

section SmoothZero

lemma pderiv_rename_equiv {R : Type*} [CommRing R] {σ : Type*}
    (e : Equiv.Perm σ) (i : σ) (P : MvPolynomial σ R) :
    pderiv (e i) (MvPolynomial.rename e P) = MvPolynomial.rename e (pderiv i P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
      simp only [map_mul, rename_X, pderiv_mul, pderiv_X, Pi.single_apply]
      have h_iff : e j = e i ↔ j = i := e.injective.eq_iff
      split_ifs with h1 h2 h2
      · simp [hp, map_add, map_mul]
      · exact False.elim (h2 (h_iff.mp h1))
      · exact False.elim (h1 (h_iff.mpr h2))
      · simp [hp, map_mul]

lemma derivative_finSuccEquiv {R : Type*} [CommRing R] (m : ℕ)
    (P : MvPolynomial (Fin (m + 1)) R) :
    Polynomial.derivative (MvPolynomial.finSuccEquiv R m P) =
      MvPolynomial.finSuccEquiv R m (pderiv 0 P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C r => simp [finSuccEquiv_apply]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
      simp only [map_mul, Polynomial.derivative_mul, hp, pderiv_mul, pderiv_X, Pi.single_apply,
        map_add]
      refine Fin.cases ?_ ?_ i
      · rw [finSuccEquiv_X_zero]; simp
      · intro k; rw [finSuccEquiv_X_succ]; simp

lemma irreducible_of_algEquiv {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) {a : A} (ha : Irreducible a) :
    Irreducible (e a) := by
  refine ⟨fun hu => ha.not_isUnit (by simpa using hu.map e.symm), fun x y hxy => ?_⟩
  have ha_eq : a = e.symm x * e.symm y := by
    have := congr_arg e.symm hxy
    simpa [map_mul] using this
  rcases ha.isUnit_or_isUnit ha_eq with hx | hy
  · exact Or.inl (by simpa using hx.map e)
  · exact Or.inr (by simpa using hy.map e)

lemma exists_common_denom {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset K) :
    ∃ d : R, d ≠ 0 ∧ ∀ x ∈ S, ∃ r : R, algebraMap R K d * x = algebraMap R K r := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      exact ⟨1, one_ne_zero, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  | @insert x S hx ih =>
      obtain ⟨d₁, hd₁0, hd₁⟩ := ih
      obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors R) x
      have hs0 : (s : R) ≠ 0 := nonZeroDivisors.ne_zero s.prop
      refine ⟨d₁ * (s : R), mul_ne_zero hd₁0 hs0, fun y hy => ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hyS
      · refine ⟨d₁ * a, ?_⟩
        rw [map_mul, map_mul, mul_assoc, mul_comm (algebraMap R K (s : R)) y, hs]
      · obtain ⟨r, hr⟩ := hd₁ y hyS
        refine ⟨(s : R) * r, ?_⟩
        calc
          algebraMap R K (d₁ * (s : R)) * y = algebraMap R K (s : R) * (algebraMap R K d₁ * y) := by
            rw [map_mul]; ring
          _ = algebraMap R K (s : R) * algebraMap R K r := by rw [hr]
          _ = algebraMap R K ((s : R) * r) := (map_mul _ _ _).symm

/-- Smooth-zero lemma: if `f` is irreducible in `ℂ[x₁,…,xₙ]` and `¬ (f ∣ B)`, then
there exists `a : Fin n → ℂ` with `f(a) = 0`, `∇f(a) ≠ 0`, and `B(a) ≠ 0`. -/
theorem exists_smooth_zero_ne {n : ℕ} {f B : MvPolynomial (Fin n) ℂ}
    (hf : Irreducible f) (hndvd : ¬ (f ∣ B)) :
    ∃ a : Fin n → ℂ, MvPolynomial.eval a f = 0 ∧
      (∃ i : Fin n, MvPolynomial.eval a (pderiv i f) ≠ 0) ∧
      MvPolynomial.eval a B ≠ 0 := by
  obtain ⟨i₀, hi₀⟩ := exists_pderiv_ne_zero_of_irreducible hf
  cases n with
  | zero => exact Fin.elim0 i₀
  | succ m =>
      let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i₀
      let f' : MvPolynomial (Fin (m + 1)) ℂ := MvPolynomial.rename σ f
      let B' : MvPolynomial (Fin (m + 1)) ℂ := MvPolynomial.rename σ B
      have hre : (MvPolynomial.renameEquiv ℂ σ :
          MvPolynomial (Fin (m + 1)) ℂ ≃ₐ[ℂ] MvPolynomial (Fin (m + 1)) ℂ) f = f' := rfl
      have hreB : (MvPolynomial.renameEquiv ℂ σ :
          MvPolynomial (Fin (m + 1)) ℂ ≃ₐ[ℂ] MvPolynomial (Fin (m + 1)) ℂ) B = B' := rfl
      have hf' : Irreducible f' := irreducible_of_algEquiv (MvPolynomial.renameEquiv ℂ σ) hf
      have hndvd' : ¬ (f' ∣ B') := by
        intro hd
        apply hndvd
        obtain ⟨q, hq⟩ := hd
        refine ⟨(MvPolynomial.renameEquiv ℂ σ).symm q, ?_⟩
        have := congr_arg (MvPolynomial.renameEquiv ℂ σ).symm hq
        simpa [f', B'] using this
      have hp0' : pderiv 0 f' ≠ 0 := by
        have hperm : pderiv 0 f' = MvPolynomial.rename σ (pderiv i₀ f) := by
          have hσ : σ i₀ = 0 := Equiv.swap_apply_right 0 i₀
          rw [← hσ]
          exact pderiv_rename_equiv σ i₀ f
        rw [hperm]
        intro h0
        apply hi₀
        exact (MvPolynomial.renameEquiv ℂ σ).injective (by simpa [map_zero] using h0)
      let e := MvPolynomial.finSuccEquiv ℂ m
      let p : Polynomial (MvPolynomial (Fin m) ℂ) := e f'
      let q : Polynomial (MvPolynomial (Fin m) ℂ) := e B'
      have hp_deriv : p.derivative = e (pderiv 0 f') := derivative_finSuccEquiv m f'
      have hp_deriv_ne : p.derivative ≠ 0 := by
        rw [hp_deriv]
        intro h0
        exact hp0' (e.injective (by simpa using h0))
      have hp_deg_pos : 1 ≤ p.natDegree := by
        by_contra hdeg
        have h0 : p.natDegree = 0 := by omega
        apply hp_deriv_ne
        exact Polynomial.derivative_eq_zero.mpr h0
      have hp_irr : Irreducible p := irreducible_of_algEquiv e hf'
      have hp_prim : p.IsPrimitive := by
        rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
        intro r hr
        rcases hr with ⟨s, hs⟩
        rcases hp_irr.isUnit_or_isUnit hs with hu | hu
        · exact Polynomial.isUnit_C.mp hu
        · exfalso
          have hdeg_s : s.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
          have hdeg_r : (Polynomial.C r).natDegree = 0 := Polynomial.natDegree_C r
          have hdeg_p : p.natDegree ≤ 0 := by
            calc
              p.natDegree = (Polynomial.C r * s).natDegree := by rw [hs]
              _ ≤ (Polynomial.C r).natDegree + s.natDegree := Polynomial.natDegree_mul_le
              _ = 0 := by rw [hdeg_r, hdeg_s]
          omega
      let R := MvPolynomial (Fin m) ℂ
      let K := FractionRing R
      let ι : R →+* K := algebraMap R K
      let pK : Polynomial K := p.map ι
      let qK : Polynomial K := q.map ι
      have hpK_irr : Irreducible pK :=
        hp_prim.irreducible_iff_irreducible_map_fraction_map.mp hp_irr
      have hndvd_K : ¬ (pK ∣ qK) := by
        intro hd
        have hdR : p ∣ q :=
          (hp_prim.dvd_iff_fraction_map_dvd_fraction_map K).mpr hd
        apply hndvd'
        obtain ⟨s, hs⟩ := hdR
        refine ⟨e.symm s, ?_⟩
        have := congr_arg e.symm hs
        simpa [p, q] using this
      have hpK_deriv_ne : pK.derivative ≠ 0 := by
        have hmap : pK.derivative = p.derivative.map ι := by
          simp [pK, Polynomial.derivative_map]
        rw [hmap]
        intro h0
        apply hp_deriv_ne
        exact Polynomial.map_injective ι (IsFractionRing.injective R K) (by simpa using h0)
      have hpK_deg : pK.natDegree = p.natDegree :=
        Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R K) p
      have hndvd_deriv : ¬ (pK ∣ pK.derivative) := by
        intro hd
        have hle : pK.natDegree ≤ pK.derivative.natDegree :=
          Polynomial.natDegree_le_of_dvd hd hpK_deriv_ne
        have hlt : pK.derivative.natDegree < pK.natDegree :=
          Polynomial.natDegree_derivative_lt (by omega)
        omega
      have hpK_prime : Prime pK := UniqueFactorizationMonoid.irreducible_iff_prime.mp hpK_irr
      have hndvd_prod : ¬ (pK ∣ qK * pK.derivative) := by
        intro hd
        rcases hpK_prime.dvd_or_dvd hd with h1 | h2
        · exact hndvd_K h1
        · exact hndvd_deriv h2
      have hcop : IsCoprime pK (qK * pK.derivative) := by
        let g : Polynomial K := EuclideanDomain.gcd pK (qK * pK.derivative)
        have hg_dvd_p : g ∣ pK := EuclideanDomain.gcd_dvd_left pK (qK * pK.derivative)
        have hg_dvd_q : g ∣ qK * pK.derivative := EuclideanDomain.gcd_dvd_right pK (qK * pK.derivative)
        have hg_unit : IsUnit g := by
          rcases hpK_irr.dvd_iff.mp hg_dvd_p with hu | hass
          · exact hu
          · exfalso
            exact hndvd_prod (dvd_trans hass.dvd hg_dvd_q)
        obtain ⟨u, hu⟩ := hg_unit
        have hab : g = pK * EuclideanDomain.gcdA pK (qK * pK.derivative) +
            (qK * pK.derivative) * EuclideanDomain.gcdB pK (qK * pK.derivative) :=
          EuclideanDomain.gcd_eq_gcd_ab pK (qK * pK.derivative)
        refine ⟨(u⁻¹ : (Polynomial K)ˣ) * EuclideanDomain.gcdA pK (qK * pK.derivative),
          (u⁻¹ : (Polynomial K)ˣ) * EuclideanDomain.gcdB pK (qK * pK.derivative), ?_⟩
        calc
          ((u⁻¹ : (Polynomial K)ˣ) : Polynomial K) * EuclideanDomain.gcdA pK (qK * pK.derivative) * pK +
              ((u⁻¹ : (Polynomial K)ˣ) : Polynomial K) * EuclideanDomain.gcdB pK (qK * pK.derivative) *
                (qK * pK.derivative)
              = ((u⁻¹ : (Polynomial K)ˣ) : Polynomial K) *
                  (pK * EuclideanDomain.gcdA pK (qK * pK.derivative) +
                    (qK * pK.derivative) * EuclideanDomain.gcdB pK (qK * pK.derivative)) := by ring
          _ = ((u⁻¹ : (Polynomial K)ˣ) : Polynomial K) * (u : Polynomial K) := by rw [← hab, ← hu]
          _ = 1 := Units.inv_mul u
      obtain ⟨uK, vK, huv⟩ := hcop
      let coeffs : Finset K :=
        uK.support.image uK.coeff ∪ vK.support.image vK.coeff
      obtain ⟨d, hd0, hd_spec⟩ := exists_common_denom (R := R) coeffs
      have hU_exists : ∃ U : Polynomial R, U.map ι = Polynomial.C (ι d) * uK := by
        classical
        choose rU hrU using fun k (hk : k ∈ uK.support) =>
          hd_spec (uK.coeff k) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hk))
        refine ⟨∑ k ∈ uK.support.attach, Polynomial.monomial k.1 (rU k.1 k.2), ?_⟩
        rw [Polynomial.map_sum]
        ext k
        rw [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
        by_cases hk : k ∈ uK.support
        · rw [Finset.sum_eq_single ⟨k, hk⟩]
          · simp only [Polynomial.map_monomial, Polynomial.coeff_monomial_same]
            exact (hrU k hk).symm
          · intro b _ hne
            have hkb : b.1 ≠ k := fun h => hne (Subtype.ext h)
            simp [Polynomial.map_monomial, Polynomial.coeff_monomial, hkb]
          · intro hmem
            exact False.elim (hmem (Finset.mem_attach _ _))
        · have hck : uK.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
          rw [hck, mul_zero, Finset.sum_eq_zero]
          intro b _
          have hbk : b.1 ≠ k := fun h => hk (h ▸ b.2)
          simp [Polynomial.map_monomial, Polynomial.coeff_monomial, hbk]
      have hV_exists : ∃ V : Polynomial R, V.map ι = Polynomial.C (ι d) * vK := by
        classical
        choose rV hrV using fun k (hk : k ∈ vK.support) =>
          hd_spec (vK.coeff k) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk))
        refine ⟨∑ k ∈ vK.support.attach, Polynomial.monomial k.1 (rV k.1 k.2), ?_⟩
        rw [Polynomial.map_sum]
        ext k
        rw [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
        by_cases hk : k ∈ vK.support
        · rw [Finset.sum_eq_single ⟨k, hk⟩]
          · simp only [Polynomial.map_monomial, Polynomial.coeff_monomial_same]
            exact (hrV k hk).symm
          · intro b _ hne
            have hkb : b.1 ≠ k := fun h => hne (Subtype.ext h)
            simp [Polynomial.map_monomial, Polynomial.coeff_monomial, hkb]
          · intro hmem
            exact False.elim (hmem (Finset.mem_attach _ _))
        · have hck : vK.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
          rw [hck, mul_zero, Finset.sum_eq_zero]
          intro b _
          have hbk : b.1 ≠ k := fun h => hk (h ▸ b.2)
          simp [Polynomial.map_monomial, Polynomial.coeff_monomial, hbk]
      obtain ⟨U, hU⟩ := hU_exists
      obtain ⟨V, hV⟩ := hV_exists
      have hbez : U * p + V * (q * p.derivative) = Polynomial.C d := by
        apply Polynomial.map_injective ι (IsFractionRing.injective R K)
        have hderiv_map : p.derivative.map ι = pK.derivative := by
          simp [pK, Polynomial.derivative_map]
        rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
          hU, hV, hderiv_map, Polynomial.map_C]
        calc
          Polynomial.C (ι d) * uK * pK + Polynomial.C (ι d) * vK * (qK * pK.derivative)
              = Polynomial.C (ι d) * (uK * pK + vK * (qK * pK.derivative)) := by ring
          _ = Polynomial.C (ι d) * 1 := by rw [huv]
          _ = Polynomial.C (ι d) := mul_one _
      have hp0 : p ≠ 0 := hp_irr.ne_zero
      have hprod_ne : d * p.leadingCoeff ≠ 0 :=
        mul_ne_zero hd0 (Polynomial.leadingCoeff_ne_zero.mpr hp0)
      obtain ⟨y, hy⟩ := exists_eval_ne_zero hprod_ne
      rw [MvPolynomial.eval_mul, mul_ne_zero_iff] at hy
      obtain ⟨hyd, hylc⟩ := hy
      let p_y : Polynomial ℂ := p.map (MvPolynomial.eval y)
      have hpy_deg : p_y.natDegree = p.natDegree := by
        apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero Polynomial.natDegree_map_le
        dsimp [p_y]
        rw [Polynomial.coeff_map, ← Polynomial.leadingCoeff]
        exact hylc
      have hpy_pos : 0 < p_y.degree := by
        rw [Polynomial.degree_eq_natDegree (fun h => by
          have : p_y.coeff p.natDegree = 0 := by rw [h, Polynomial.coeff_zero]
          dsimp [p_y] at this
          rw [Polynomial.coeff_map, ← Polynomial.leadingCoeff] at this
          exact hylc this)]
        exact Nat.cast_pos.mpr (by omega)
      obtain ⟨t, ht⟩ := Complex.exists_root hpy_pos
      let a' : Fin (m + 1) → ℂ := Fin.cons t y
      let a : Fin (m + 1) → ℂ := a' ∘ σ
      have hfa' : MvPolynomial.eval a' f' = 0 := by
        rw [← eval_finSuccEquiv y t f']
        exact ht
      have hbez_eval := congr_arg (fun P : Polynomial R =>
        Polynomial.eval t (P.map (MvPolynomial.eval y))) hbez
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at hbez_eval
      change Polynomial.eval t (U.map (MvPolynomial.eval y)) *
          Polynomial.eval t (p.map (MvPolynomial.eval y)) +
          Polynomial.eval t (V.map (MvPolynomial.eval y)) *
            (Polynomial.eval t (q.map (MvPolynomial.eval y)) *
              Polynomial.eval t (p.derivative.map (MvPolynomial.eval y))) =
          MvPolynomial.eval y d at hbez_eval
      rw [eval_finSuccEquiv, eval_finSuccEquiv] at hbez_eval
      rw [hfa', mul_zero, zero_add, hp_deriv, eval_finSuccEquiv] at hbez_eval
      have hB'_ne : MvPolynomial.eval a' B' ≠ 0 := by
        intro h0
        apply hyd
        rw [← hbez_eval, h0, zero_mul, mul_zero]
      have hp0'_ne : MvPolynomial.eval a' (pderiv 0 f') ≠ 0 := by
        intro h0
        apply hyd
        rw [← hbez_eval, h0, mul_zero, mul_zero]
      have hperm : pderiv 0 f' = MvPolynomial.rename σ (pderiv i₀ f) := by
        have hσ : σ i₀ = 0 := Equiv.swap_apply_right 0 i₀
        rw [← hσ]
        exact pderiv_rename_equiv σ i₀ f
      refine ⟨a, ?_, ⟨i₀, ?_⟩, ?_⟩
      · simpa [a, f', MvPolynomial.eval_rename] using hfa'
      · simpa [a, hperm, MvPolynomial.eval_rename] using hp0'_ne
      · simpa [a, B', MvPolynomial.eval_rename] using hB'_ne

end SmoothZero

section HomogeneousAndDegree

theorem isHomogeneous_of_dvd {n d : ℕ} {u f : MvPolynomial (Fin n) ℂ}
    (hu0 : u ≠ 0) (hu : u.IsHomogeneous d) (hdvd : f ∣ u) :
    f.IsHomogeneous f.totalDegree := by
  classical
  obtain ⟨g, hfg⟩ := hdvd
  have hf0 : f ≠ 0 := left_ne_zero_of_mul (hfg ▸ hu0)
  have hg0 : g ≠ 0 := right_ne_zero_of_mul (hfg ▸ hu0)
  let Sf : Finset ℕ := f.support.image Finsupp.degree
  let Sg : Finset ℕ := g.support.image Finsupp.degree
  have hSf : Sf.Nonempty := (MvPolynomial.support_nonempty.mpr hf0).image _
  have hSg : Sg.Nonempty := (MvPolynomial.support_nonempty.mpr hg0).image _
  let d_min := Sf.min' hSf
  let d_max := Sf.max' hSf
  let e_min := Sg.min' hSg
  let e_max := Sg.max' hSg
  have hc_ne : ∀ (p : MvPolynomial (Fin n) ℂ) (k : ℕ),
      k ∈ p.support.image Finsupp.degree → homogeneousComponent k p ≠ 0 := by
    intro p k hk
    rw [← MvPolynomial.support_nonempty, support_homogeneousComponent]
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
    exact ⟨m, Finset.mem_filter.mpr ⟨hm, rfl⟩⟩
  have hf_min_ne : homogeneousComponent d_min f ≠ 0 := hc_ne f d_min (Finset.min'_mem Sf hSf)
  have hf_max_ne : homogeneousComponent d_max f ≠ 0 := hc_ne f d_max (Finset.max'_mem Sf hSf)
  have hg_min_ne : homogeneousComponent e_min g ≠ 0 := hc_ne g e_min (Finset.min'_mem Sg hSg)
  have hg_max_ne : homogeneousComponent e_max g ≠ 0 := hc_ne g e_max (Finset.max'_mem Sg hSg)
  have h_comp_sum : ∀ (p : MvPolynomial (Fin n) ℂ) (k : ℕ),
      (∑ i ∈ Finset.range (p.totalDegree + 1), homogeneousComponent i p) = p :=
    fun p _ => sum_homogeneousComponent p
  have hmul_comp : ∀ m : ℕ,
      homogeneousComponent m u =
        ∑ i ∈ Finset.range (f.totalDegree + 1),
          ∑ j ∈ Finset.range (g.totalDegree + 1),
            if m = i + j then homogeneousComponent i f * homogeneousComponent j g else 0 := by
    intro m
    conv_lhs => rw [hfg, ← sum_homogeneousComponent f, ← sum_homogeneousComponent g]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : (homogeneousComponent i f * homogeneousComponent j g).IsHomogeneous (i + j) :=
      (homogeneousComponent_isHomogeneous i f).mul (homogeneousComponent_isHomogeneous j g)
    exact homogeneousComponent_of_mem (hij)
  have hmem_deg : ∀ (p : MvPolynomial (Fin n) ℂ) {i : ℕ},
      homogeneousComponent i p ≠ 0 → i ∈ p.support.image Finsupp.degree := by
    intro p i hi
    rw [← MvPolynomial.support_nonempty, support_homogeneousComponent] at hi
    obtain ⟨m, hm⟩ := hi
    rw [Finset.mem_filter] at hm
    exact Finset.mem_image.mpr ⟨m, hm.1, hm.2⟩
  have h_min_eq : homogeneousComponent (d_min + e_min) u =
      homogeneousComponent d_min f * homogeneousComponent e_min g := by
    rw [hmul_comp (d_min + e_min)]
    have hdm_range : d_min ∈ Finset.range (f.totalDegree + 1) := by
      rw [Finset.mem_range]
      obtain ⟨m, hm, heq⟩ := Finset.mem_image.mp (Finset.min'_mem Sf hSf)
      have hle : m.degree ≤ f.totalDegree := by
        rw [totalDegree, Finsupp.degree]
        exact Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ e => e) hm
      omega
    have hem_range : e_min ∈ Finset.range (g.totalDegree + 1) := by
      rw [Finset.mem_range]
      obtain ⟨m, hm, heq⟩ := Finset.mem_image.mp (Finset.min'_mem Sg hSg)
      have hle : m.degree ≤ g.totalDegree := by
        rw [totalDegree, Finsupp.degree]
        exact Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ e => e) hm
      omega
    rw [Finset.sum_eq_single d_min]
    · rw [Finset.sum_eq_single e_min]
      · simp
      · intro j _ hjne
        split_ifs with heq
        · exfalso; exact hjne (by omega)
        · rfl
      · intro hmem; exact False.elim (hmem hem_range)
    · intro i _ hine
      rw [Finset.sum_eq_zero]
      intro j _
      split_ifs with heq
      · by_cases hi0 : homogeneousComponent i f = 0
        · simp [hi0]
        · by_cases hj0 : homogeneousComponent j g = 0
          · simp [hj0]
          · exfalso
            have hi_le := Finset.min'_le Sf i (hmem_deg f hi0)
            have hj_le := Finset.min'_le Sg j (hmem_deg g hj0)
            exact hine (by omega)
      · rfl
    · intro hmem; exact False.elim (hmem hdm_range)
  have h_max_eq : homogeneousComponent (d_max + e_max) u =
      homogeneousComponent d_max f * homogeneousComponent e_max g := by
    rw [hmul_comp (d_max + e_max)]
    have hdm_range : d_max ∈ Finset.range (f.totalDegree + 1) := by
      rw [Finset.mem_range]
      obtain ⟨m, hm, heq⟩ := Finset.mem_image.mp (Finset.max'_mem Sf hSf)
      have hle : m.degree ≤ f.totalDegree := by
        rw [totalDegree, Finsupp.degree]
        exact Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ e => e) hm
      omega
    have hem_range : e_max ∈ Finset.range (g.totalDegree + 1) := by
      rw [Finset.mem_range]
      obtain ⟨m, hm, heq⟩ := Finset.mem_image.mp (Finset.max'_mem Sg hSg)
      have hle : m.degree ≤ g.totalDegree := by
        rw [totalDegree, Finsupp.degree]
        exact Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ e => e) hm
      omega
    rw [Finset.sum_eq_single d_max]
    · rw [Finset.sum_eq_single e_max]
      · simp
      · intro j _ hjne
        split_ifs with heq
        · exfalso; exact hjne (by omega)
        · rfl
      · intro hmem; exact False.elim (hmem hem_range)
    · intro i _ hine
      rw [Finset.sum_eq_zero]
      intro j _
      split_ifs with heq
      · by_cases hi0 : homogeneousComponent i f = 0
        · simp [hi0]
        · by_cases hj0 : homogeneousComponent j g = 0
          · simp [hj0]
          · exfalso
            have hi_le := Finset.le_max' Sf i (hmem_deg f hi0)
            have hj_le := Finset.le_max' Sg j (hmem_deg g hj0)
            exact hine (by omega)
      · rfl
    · intro hmem; exact False.elim (hmem hdm_range)
  have hu_min_ne : homogeneousComponent (d_min + e_min) u ≠ 0 := by
    rw [h_min_eq]
    exact mul_ne_zero hf_min_ne hg_min_ne
  have hu_max_ne : homogeneousComponent (d_max + e_max) u ≠ 0 := by
    rw [h_max_eq]
    exact mul_ne_zero hf_max_ne hg_max_ne
  have h1 : d_min + e_min = d := by
    have hcomp := homogeneousComponent_of_mem (m := d_min + e_min) hu
    by_contra hne
    simp [hne] at hcomp
    exact hu_min_ne hcomp
  have h2 : d_max + e_max = d := by
    have hcomp := homogeneousComponent_of_mem (m := d_max + e_max) hu
    by_contra hne
    simp [hne] at hcomp
    exact hu_max_ne hcomp
  have hd_le : d_min ≤ d_max := Finset.min'_le Sf d_max (Finset.max'_mem Sf hSf)
  have he_le : e_min ≤ e_max := Finset.min'_le Sg e_max (Finset.max'_mem Sg hSg)
  have hdeq : d_min = d_max := by omega
  have hall_deg : ∀ m ∈ f.support, m.degree = d_max := by
    intro m hm
    have hmS : m.degree ∈ Sf := Finset.mem_image_of_mem _ hm
    have h1' : d_min ≤ m.degree := Finset.min'_le Sf _ hmS
    have h2' : m.degree ≤ d_max := Finset.le_max' Sf _ hmS
    omega
  have hftot : f.totalDegree = d_max := by
    rw [totalDegree]
    apply le_antisymm
    · exact Finset.sup_le fun m hm => le_of_eq (hall_deg m hm)
    · obtain ⟨m, hm, heq⟩ := Finset.mem_image.mp (Finset.max'_mem Sf hSf)
      dsimp only [d_max]
      rw [← heq]
      exact Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ e => e) hm
  rw [hftot]
  intro m hm
  have hm' : m ∈ f.support := MvPolynomial.mem_support_iff.mpr hm
  have := hall_deg m hm'
  simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using this

theorem totalDegree_mul_eq_add_of_ne_zero {n : ℕ} {P Q : MvPolynomial (Fin n) ℂ}
    (hP : P ≠ 0) (hQ : Q ≠ 0) :
    (P * Q).totalDegree = P.totalDegree + Q.totalDegree := by
  apply le_antisymm (totalDegree_mul P Q)
  have hc_top : ∀ (p : MvPolynomial (Fin n) ℂ), p ≠ 0 →
      homogeneousComponent p.totalDegree p ≠ 0 := by
    intro p hp
    rw [← MvPolynomial.support_nonempty, support_homogeneousComponent]
    have hsup : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
    obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup p.support hsup (fun s : Fin n →₀ ℕ => s.sum fun _ e => e)
    refine ⟨m, Finset.mem_filter.mpr ⟨hm, ?_⟩⟩
    change m.sum (fun _ e => e) = p.totalDegree
    rw [totalDegree, ← hmax]
  let dP := P.totalDegree
  let dQ := Q.totalDegree
  have h_top_prod : homogeneousComponent (dP + dQ) (P * Q) =
      homogeneousComponent dP P * homogeneousComponent dQ Q := by
    conv_lhs =>
      arg 2
      rw [← sum_homogeneousComponent P, ← sum_homogeneousComponent Q]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum, map_sum]
    have hPR : dP ∈ Finset.range (dP + 1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
    have hQR : dQ ∈ Finset.range (dQ + 1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
    rw [Finset.sum_eq_single dP]
    · rw [Finset.sum_eq_single dQ]
      · have hij := (homogeneousComponent_isHomogeneous dP P).mul
          (homogeneousComponent_isHomogeneous dQ Q)
        exact homogeneousComponent_eq_self hij
      · intro j hj hjne
        have hij := (homogeneousComponent_isHomogeneous dP P).mul
          (homogeneousComponent_isHomogeneous j Q)
        rw [homogeneousComponent_of_mem hij]
        exact ite_eq_right_iff.mpr fun h => False.elim (hjne (by omega))
      · intro hmem; exact False.elim (hmem hQR)
    · intro i hi hine
      rw [Finset.sum_eq_zero]
      intro j hj
      have hij := (homogeneousComponent_isHomogeneous i P).mul
        (homogeneousComponent_isHomogeneous j Q)
      rw [homogeneousComponent_of_mem hij]
      exact ite_eq_right_iff.mpr fun h => False.elim (hine (by
        rw [Finset.mem_range] at hi hj
        omega))
    · intro hmem; exact False.elim (hmem hPR)
  have hne : homogeneousComponent (dP + dQ) (P * Q) ≠ 0 := by
    rw [h_top_prod]
    exact mul_ne_zero (hc_top P hP) (hc_top Q hQ)
  rw [← MvPolynomial.support_nonempty, support_homogeneousComponent] at hne
  obtain ⟨m, hm⟩ := hne
  rw [Finset.mem_filter] at hm
  change m ∈ (P * Q).support ∧ m.sum (fun _ e => e) = dP + dQ at hm
  rw [← hm.2, totalDegree]
  exact Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ e => e) hm.1

theorem totalDegree_pderiv_le {n : ℕ} (i : Fin n) (f : MvPolynomial (Fin n) ℂ) :
    (pderiv i f).totalDegree ≤ f.totalDegree - 1 := by
  rw [totalDegree]
  refine Finset.sup_le fun d hd => ?_
  rw [mem_support_iff, coeff_pderiv] at hd
  have hmem : d + Finsupp.single i 1 ∈ f.support := by
    rw [mem_support_iff]
    intro h0
    apply hd
    rw [h0, zero_mul]
  have hle : (d + Finsupp.single i 1).sum (fun _ e => e) ≤ f.totalDegree :=
    Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ e => e) hmem
  have hsum : (d + Finsupp.single i 1).sum (fun _ e => e) = d.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    simp
  omega

theorem totalDegree_gradSq_le {n : ℕ} (f : MvPolynomial (Fin n) ℂ) :
    (gradSq f).totalDegree ≤ 2 * f.totalDegree - 2 := by
  rw [gradSq]
  refine le_trans (totalDegree_finsetSum _ _) ?_
  refine Finset.sup_le fun i _ => ?_
  rw [pow_two]
  refine le_trans (totalDegree_mul _ _) ?_
  have hi := totalDegree_pderiv_le i f
  omega

theorem totalDegree_grad_dot_conj_le {n : ℕ} (f : MvPolynomial (Fin n) ℂ) :
    (∑ i : Fin n, pderiv i f * pderiv i (conjPoly f)).totalDegree ≤ 2 * f.totalDegree - 2 := by
  refine le_trans (totalDegree_finsetSum _ _) ?_
  refine Finset.sup_le fun i _ => ?_
  refine le_trans (totalDegree_mul _ _) ?_
  have h1 := totalDegree_pderiv_le i f
  have h2 := totalDegree_pderiv_le i (conjPoly f)
  rw [totalDegree_conjPoly] at h2
  omega

end HomogeneousAndDegree

section FlowPowerSeries

lemma powerSeries_derivative_aeval_mvPolynomial {n : ℕ}
    (γ : Fin n → PowerSeries ℂ) (P : MvPolynomial (Fin n) ℂ) :
    PowerSeries.derivative (MvPolynomial.aeval γ P) =
      ∑ i : Fin n, MvPolynomial.aeval γ (pderiv i P) * PowerSeries.derivative (γ i) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c =>
      simp only [aeval_C, PowerSeries.algebraMap_eq]
      simp [PowerSeries.derivative_C]
  | add p q hp hq =>
      simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
      simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, pderiv_X,
        Pi.single_apply, map_add]
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single j]
        · simp [mul_comm]
        · intro i _ hine
          simp [Ne.symm hine]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ j))
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring

lemma poly_aeval_injective_of_coeff_zero_one {T : PowerSeries ℂ}
    (h0 : PowerSeries.coeff 0 T = 0) (h1 : PowerSeries.coeff 1 T = 1) :
    Function.Injective (Polynomial.aeval T : Polynomial ℂ →ₐ[ℂ] PowerSeries ℂ) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  by_contra hne
  induction hn : P.natDegree using Nat.strong_induction_on generalizing P with
  | _ k ih =>
      have hk0 : P.coeff 0 = 0 := by
        have hconst := congr_arg (PowerSeries.coeff 0) hP
        have hT0 : ∀ m : ℕ, 1 ≤ m → PowerSeries.coeff 0 (T ^ m) = 0 := by
          intro m hm
          rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
            ← PowerSeries.coeff_zero_eq_constantCoeff, h0, zero_pow (by omega)]
        have heval : PowerSeries.coeff 0 (Polynomial.aeval T P) = P.coeff 0 := by
          conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
          simp only [map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow]
          rw [Finset.sum_eq_single 0]
          · simp
          · intro m hm hm0
            have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
            simp [PowerSeries.algebraMap_eq, hT0 m hm1]
          · intro h0mem
            exact False.elim (h0mem (Finset.mem_range.mpr (Nat.succ_pos _)))
        rw [hconst, map_zero] at heval
        exact heval.symm
      obtain ⟨Q, hPQ⟩ := Polynomial.X_dvd_iff.mpr hk0
      have hQ0 : Q ≠ 0 := by
        intro hq
        apply hne
        rw [hPQ, hq, mul_zero]
      have hQP_deg : Q.natDegree < P.natDegree := by
        rw [hPQ, mul_comm, Polynomial.natDegree_mul_X hQ0]
        exact Nat.lt_succ_self _
      have hP' : PowerSeries.derivative (Polynomial.aeval T P) = 0 := by rw [hP, map_zero]
      have hTQ : Polynomial.aeval T P = Polynomial.aeval T Q * T := by
        rw [hPQ, map_mul, Polynomial.aeval_X, mul_comm]
      have hcoeff_prod : Polynomial.aeval T Q = 0 := by
        -- Use derivative or direct lowest nonzero power of T!
        -- Actually even easier: T has coeff 0 = 0 and coeff 1 = 1, so T is nonzero-divisor!
        -- Wait: coeff m (S * T) = coeff (m - 1) S + lower terms, so S * T = 0 implies S = 0!
        have hST : Polynomial.aeval T Q * T = 0 := by rw [← hTQ, hP]
        ext m
        induction m using Nat.strong_induction_on with
        | _ m ihm =>
            have hmul : PowerSeries.coeff (m + 1) (Polynomial.aeval T Q * T) = 0 := by
              rw [hST, map_zero]
            rw [PowerSeries.coeff_mul] at hmul
            have hsum_single :
                (∑ a ∈ Finset.antidiagonal (m + 1),
                  PowerSeries.coeff a.1 (Polynomial.aeval T Q) * PowerSeries.coeff a.2 T) =
                PowerSeries.coeff m (Polynomial.aeval T Q) * PowerSeries.coeff 1 T := by
              rw [Finset.sum_eq_single (m, 1)]
              · intro ab hab hne_ab
                rw [Finset.mem_antidiagonal] at hab
                by_cases ha2 : ab.2 = 0
                · simp [ha2, h0]
                · have hlt : ab.1 < m := by
                    by_contra hge
                    have ha2_eq : ab.2 = 1 := by omega
                    exact hne_ab (Prod.ext (by omega) ha2_eq)
                  rw [ihm ab.1 hlt, map_zero, zero_mul]
              · intro hm1
                exact False.elim (hm1 (Finset.mem_antidiagonal.mpr rfl))
            rw [hsum_single, h1, mul_one] at hmul
            exact hmul
      rw [hn] at hQP_deg
      exact ih Q.natDegree hQP_deg Q hcoeff_prod hQ0 rfl

lemma ode_zero_of_linear_deriv {H F : PowerSeries ℂ} {c : ℂ} (hc : c ≠ 0)
    (h0 : PowerSeries.coeff 0 F = 0)
    (hode : c • PowerSeries.derivative F = H * F) :
    F = 0 := by
  ext k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
      cases k with
      | zero => simpa using h0
      | succ m =>
          have hcoeff := congr_arg (PowerSeries.coeff m) hode
          rw [PowerSeries.coeff_smul, PowerSeries.coeff_derivative, smul_eq_mul,
            PowerSeries.coeff_mul] at hcoeff
          have hrhs : (∑ a ∈ Finset.antidiagonal m,
              PowerSeries.coeff a.1 H * PowerSeries.coeff a.2 F) = 0 := by
            refine Finset.sum_eq_zero fun ab hab => ?_
            rw [Finset.mem_antidiagonal] at hab
            have hlt : ab.2 < m + 1 := by omega
            rw [ih ab.2 hlt, map_zero, mul_zero]
          rw [hrhs] at hcoeff
          have hcm : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
          have hmul : (c * ((m : ℂ) + 1)) * PowerSeries.coeff (m + 1) F = 0 := by
            linear_combination hcoeff
          simpa using (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hc hcm)

/-- Truncated polynomial flow approximations for `γ' = ∇f(γ)`, `γ(0) = a`. -/
def flowPoly {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (a : Fin n → ℂ) :
    ℕ → Fin n → Polynomial ℂ
  | 0 => fun i => Polynomial.C (a i)
  | k + 1 => fun i =>
      flowPoly f a k i +
        Polynomial.C ((MvPolynomial.aeval (flowPoly f a k) (pderiv i f)).coeff k / ((k + 1 : ℕ) : ℂ)) *
          Polynomial.X ^ (k + 1)

lemma flowPoly_natDegree_le {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (a : Fin n → ℂ) :
    ∀ k i, (flowPoly f a k i).natDegree ≤ k
  | 0, i => by simp [flowPoly]
  | k + 1, i => by
      dsimp only [flowPoly]
      refine le_trans (Polynomial.natDegree_add_le _ _) ?_
      refine max_le ((flowPoly_natDegree_le f a k i).trans (Nat.le_succ k)) ?_
      exact Polynomial.natDegree_C_mul_X_pow_le _ _

lemma flowPoly_coeff_le {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (a : Fin n → ℂ)
    (i : Fin n) : ∀ {m k : ℕ}, m ≤ k →
      (flowPoly f a k i).coeff m = (flowPoly f a m i).coeff m := by
  intro m k hmk
  induction k with
  | zero =>
      have hm0 : m = 0 := by omega
      subst hm0; rfl
  | succ k ih =>
      rcases Nat.eq_or_lt_of_le hmk with rfl | hlt
      · rfl
      · have hmk' : m ≤ k := by omega
        dsimp only [flowPoly]
        rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
        rw [ite_eq_right_iff.mpr (fun _ => by omega), add_zero]
        exact ih hmk'

lemma coeff_mvPolynomial_aeval_agree {n : ℕ} {P : MvPolynomial (Fin n) ℂ}
    {γ δ : Fin n → PowerSeries ℂ} {k : ℕ}
    (hagree : ∀ i m, m ≤ k → PowerSeries.coeff m (γ i) = PowerSeries.coeff m (δ i)) :
    ∀ m ≤ k, PowerSeries.coeff m (MvPolynomial.aeval γ P) =
      PowerSeries.coeff m (MvPolynomial.aeval δ P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
      intro m _
      simp [PowerSeries.algebraMap_eq]
  | add p q hp hq =>
      intro m hm
      simp only [map_add, hp m hm, hq m hm]
  | mul_X p i hp =>
      intro m hm
      simp only [map_mul, aeval_X, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun ab hab => ?_
      rw [Finset.mem_antidiagonal] at hab
      rw [hp ab.1 (by omega), hagree i ab.2 (by omega)]

/-- Formal power series gradient flow `flowSeries f a : Fin n → PowerSeries ℂ` solving
`γ(0) = a` and `d⁄dX γ = ∇f(γ)`. -/
def flowSeries {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (a : Fin n → ℂ) (i : Fin n) :
    PowerSeries ℂ :=
  PowerSeries.mk fun k => (flowPoly f a k i).coeff k

lemma flowSeries_coeff_zero {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (a : Fin n → ℂ) (i : Fin n) :
    PowerSeries.coeff 0 (flowSeries f a i) = a i := by
  simp [flowSeries, flowPoly]

lemma flowSeries_coeff_le {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (a : Fin n → ℂ)
    (i : Fin n) {m k : ℕ} (hmk : m ≤ k) :
    PowerSeries.coeff m (flowSeries f a i) = (flowPoly f a k i).coeff m := by
  rw [flowSeries, PowerSeries.coeff_mk, flowPoly_coeff_le f a i hmk]

lemma aeval_poly_coe_eq_coe_aeval {n : ℕ} (p : Fin n → Polynomial ℂ) (P : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.aeval (fun i => (p i : PowerSeries ℂ)) P =
      ((MvPolynomial.aeval p P : Polynomial ℂ) : PowerSeries ℂ) := by
  let φ : Polynomial ℂ →ₐ[ℂ] PowerSeries ℂ := Polynomial.coeToPowerSeries.algHom ℂ
  change MvPolynomial.aeval (fun i => φ (p i)) P = φ (MvPolynomial.aeval p P)
  induction P using MvPolynomial.induction_on with
  | C c => simp [φ, PowerSeries.algebraMap_eq]
  | add a b ha hb => simp [map_add, ha, hb]
  | mul_X a i ha => simp [map_mul, ha]

lemma flowSeries_deriv {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (a : Fin n → ℂ) (i : Fin n) :
    PowerSeries.derivative (flowSeries f a i) =
      MvPolynomial.aeval (flowSeries f a) (pderiv i f) := by
  ext k
  rw [PowerSeries.coeff_derivative]
  have h0 : PowerSeries.coeff (k + 1) (flowSeries f a i) =
      (MvPolynomial.aeval (flowPoly f a k) (pderiv i f)).coeff k / ((k + 1 : ℕ) : ℂ) := by
    rw [flowSeries, PowerSeries.coeff_mk]
    simp only [flowPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
    have hlt : (flowPoly f a k i).natDegree < k + 1 :=
      Nat.lt_succ_of_le (flowPoly_natDegree_le f a k i)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_add]
  have hne : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [h0, Nat.cast_add, Nat.cast_one, div_mul_cancel₀ _ hne]
  have hagree : ∀ j m, m ≤ k →
      PowerSeries.coeff m (flowSeries f a j) =
        PowerSeries.coeff m ((flowPoly f a k j : Polynomial ℂ) : PowerSeries ℂ) := by
    intro j m hmk
    rw [flowSeries_coeff_le f a j hmk, Polynomial.coeff_coe]
  have heq := coeff_mvPolynomial_aeval_agree (P := pderiv i f) hagree k le_rfl
  rw [heq, aeval_poly_coe_eq_coe_aeval, Polynomial.coeff_coe]

end FlowPowerSeries

section LemmaFactor

theorem totalDegree_eq_zero_of_isUnit {n : ℕ} {u : MvPolynomial (Fin n) ℂ}
    (hu : IsUnit u) : u.totalDegree = 0 := by
  obtain ⟨v, huv⟩ := hu.exists_right_inv
  have hu0 : u ≠ 0 := hu.ne_zero
  have hv0 : v ≠ 0 := fun h => by simp [h] at huv
  have hsum := totalDegree_mul_eq_add_of_ne_zero hu0 hv0
  rw [huv, totalDegree_one] at hsum
  omega

lemma rescaled_real_of_associated_conj {n : ℕ} {f : MvPolynomial (Fin n) ℂ}
    (hf0 : f ≠ 0) (hass : Associated f (conjPoly f)) :
    ∃ μ : ℂ, μ ≠ 0 ∧ conjPoly (C μ * f) = C μ * f := by
  obtain ⟨u, hu⟩ := hass
  have huc : ∃ c : ℂ, (u : MvPolynomial (Fin n) ℂ) = C c ∧ c ≠ 0 := by
    have hdeg := totalDegree_eq_zero_of_isUnit (Units.isUnit u)
    have hC := totalDegree_eq_zero_iff_eq_C.mp hdeg
    refine ⟨(u : MvPolynomial (Fin n) ℂ).coeff 0, hC, ?_⟩
    intro hc0
    apply u.ne_zero
    rw [hC, hc0, map_zero]
  obtain ⟨c, hc, hc0⟩ := huc
  have hcf : f * C c = conjPoly f := by rw [← hc, hu]
  have hmul : starRingEnd ℂ c * c = 1 := by
    have h2 : conjPoly (conjPoly f) = conjPoly (f * C c) := congr_arg conjPoly hcf.symm
    rw [conjPoly_conjPoly, map_mul, conjPoly_C, ← hcf] at h2
    have h3 : f * C 1 = f * C (c * starRingEnd ℂ c) := by
      calc
        f * C 1 = f := by simp
        _ = (f * C c) * C (starRingEnd ℂ c) := h2
        _ = f * C (c * starRingEnd ℂ c) := by rw [mul_assoc, ← map_mul]
    have hce : C 1 = C (c * starRingEnd ℂ c) := mul_left_cancel₀ hf0 h3
    have := congr_arg (fun p => p.coeff 0) hce
    simpa [mul_comm] using this.symm
  by_cases hneg : c = -1
  · refine ⟨Complex.I, Complex.I_ne_zero, ?_⟩
    rw [map_mul, conjPoly_C, ← hcf, hneg]
    have : starRingEnd ℂ Complex.I = -Complex.I := Complex.conj_I
    rw [this]
    have hC : (C (-1 : ℂ) : MvPolynomial (Fin n) ℂ) = -1 := by simp
    rw [hC, map_neg]
    ring
  · refine ⟨1 + c, ?_, ?_⟩
    · intro h0
      apply hneg
      exact eq_neg_of_add_eq_zero_right h0
    · rw [map_mul, conjPoly_C, ← hcf]
      have hC : starRingEnd ℂ (1 + c) * c = 1 + c := by
        rw [map_add, map_one, add_mul, one_mul, hmul, add_comm]
      calc
        C (starRingEnd ℂ (1 + c)) * (f * C c)
            = f * (C (starRingEnd ℂ (1 + c)) * C c) := by ring
        _ = f * C (starRingEnd ℂ (1 + c) * c) := by rw [← map_mul]
        _ = f * C (1 + c) := by rw [hC]
        _ = C (1 + c) * f := mul_comm _ _

private lemma factor_line_flow {n : ℕ} {f V h : MvPolynomial (Fin n) ℂ} {j : ℕ}
    (hj : 1 ≤ j) (hh : gradSq f = f * h)
    (hdvd_f2 : f ∣ (j : MvPolynomial (Fin n) ℂ) * V * h +
      2 * (∑ i : Fin n, pderiv i f * pderiv i V))
    (a : Fin n → ℂ) (ha_f : MvPolynomial.eval a f = 0)
    (ha_grad : ∃ i : Fin n, MvPolynomial.eval a (pderiv i f) ≠ 0)
    (ha_V : MvPolynomial.eval a V ≠ 0) :
    MvPolynomial.eval a h = 0 ∧
      ∀ P : MvPolynomial (Fin n) ℂ, P ∣ V →
        ∑ i : Fin n, MvPolynomial.eval a (pderiv i f) * MvPolynomial.eval a (pderiv i P) = 0 := by
  obtain ⟨i₀, hi₀⟩ := ha_grad
  let v : Fin n → ℂ := fun i => MvPolynomial.eval a (pderiv i f)
  let γ : Fin n → PowerSeries ℂ := flowSeries f a
  have hγ0 : ∀ i, PowerSeries.coeff 0 (γ i) = a i := flowSeries_coeff_zero f a
  have hγd : ∀ i, PowerSeries.derivative (γ i) = MvPolynomial.aeval γ (pderiv i f) :=
    flowSeries_deriv f a
  have hconst_zero : ∀ (P : MvPolynomial (Fin n) ℂ),
      PowerSeries.coeff 0 (MvPolynomial.aeval γ P) = MvPolynomial.eval a P := by
    intro P
    have : PowerSeries.constantCoeff (MvPolynomial.aeval γ P) = MvPolynomial.eval a P := by
      induction P using MvPolynomial.induction_on with
      | C c => simp [PowerSeries.algebraMap_eq]
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p i hp =>
          simp only [map_mul, aeval_X, hp, MvPolynomial.eval_X]
          rw [← PowerSeries.coeff_zero_eq_constantCoeff, hγ0 i]
    simpa [PowerSeries.constantCoeff] using this
  have hf_ode : (1 : ℂ) • PowerSeries.derivative (MvPolynomial.aeval γ f) =
      MvPolynomial.aeval γ h * MvPolynomial.aeval γ f := by
    rw [one_smul, powerSeries_derivative_aeval_mvPolynomial]
    calc
      ∑ i : Fin n, MvPolynomial.aeval γ (pderiv i f) * PowerSeries.derivative (γ i)
          = ∑ i : Fin n, MvPolynomial.aeval γ (pderiv i f) * MvPolynomial.aeval γ (pderiv i f) := by
            refine Finset.sum_congr rfl fun i _ => by rw [hγd i]
      _ = ∑ i : Fin n, MvPolynomial.aeval γ (pderiv i f * pderiv i f) := by
            refine Finset.sum_congr rfl fun i _ => (map_mul _ _ _).symm
      _ = MvPolynomial.aeval γ (gradSq f) := by
            simp only [gradSq, map_sum, pow_two]
      _ = MvPolynomial.aeval γ (f * h) := by rw [hh]
      _ = MvPolynomial.aeval γ h * MvPolynomial.aeval γ f := by rw [map_mul, mul_comm]
  have hf_const : PowerSeries.coeff 0 (MvPolynomial.aeval γ f) = 0 := by
    rw [hconst_zero, ha_f]
  have hf_zero : MvPolynomial.aeval γ f = 0 :=
    ode_zero_of_linear_deriv one_ne_zero hf_const hf_ode
  have hp_ode : ∀ i : Fin n,
      (2 : ℂ) • PowerSeries.derivative (MvPolynomial.aeval γ (pderiv i f)) =
        MvPolynomial.aeval γ h * MvPolynomial.aeval γ (pderiv i f) := by
    intro i
    have hpid := congr_arg (pderiv i) hh
    have hgrad_p : pderiv i (gradSq f) =
        2 * ∑ k : Fin n, pderiv i (pderiv k f) * pderiv k f := by
      simp only [gradSq, map_sum, pow_two, pderiv_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hgrad_p, pderiv_mul] at hpid
    have haev := congr_arg (MvPolynomial.aeval γ) hpid
    simp only [map_mul, map_add, map_ofNat, map_sum, hf_zero, zero_mul, add_zero] at haev
    have hderiv_lhs : PowerSeries.derivative (MvPolynomial.aeval γ (pderiv i f)) =
        ∑ k : Fin n, MvPolynomial.aeval γ (pderiv i (pderiv k f)) * MvPolynomial.aeval γ (pderiv k f) := by
      rw [powerSeries_derivative_aeval_mvPolynomial]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hγd k, pderiv_comm]
    rw [PowerSeries.smul_eq_C_mul, hderiv_lhs]
    have haev' : PowerSeries.C (2 : ℂ) * ∑ x : Fin n,
        MvPolynomial.aeval γ (pderiv i (pderiv x f)) * MvPolynomial.aeval γ (pderiv x f) =
        MvPolynomial.aeval γ (pderiv i f) * MvPolynomial.aeval γ h := by
      simpa only [map_ofNat] using haev
    rw [haev', mul_comm]
  have hprop : ∀ i : Fin n,
      v i₀ • MvPolynomial.aeval γ (pderiv i f) =
        v i • MvPolynomial.aeval γ (pderiv i₀ f) := by
    intro i
    rw [← sub_eq_zero]
    apply ode_zero_of_linear_deriv (H := MvPolynomial.aeval γ h) (c := 2) (by norm_num)
    · rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hconst_zero, hconst_zero]
      dsimp [v]
      ring
    · rw [map_sub, Derivation.map_smul, Derivation.map_smul, smul_sub]
      have hp1 : PowerSeries.C (2 : ℂ) * PowerSeries.derivative (MvPolynomial.aeval γ (pderiv i f)) =
          MvPolynomial.aeval γ h * MvPolynomial.aeval γ (pderiv i f) := by
        simpa [PowerSeries.smul_eq_C_mul] using hp_ode i
      have hp2 : PowerSeries.C (2 : ℂ) * PowerSeries.derivative (MvPolynomial.aeval γ (pderiv i₀ f)) =
          MvPolynomial.aeval γ h * MvPolynomial.aeval γ (pderiv i₀ f) := by
        simpa [PowerSeries.smul_eq_C_mul] using hp_ode i₀
      simp only [PowerSeries.smul_eq_C_mul]
      linear_combination PowerSeries.C (v i₀) * hp1 - PowerSeries.C (v i) * hp2
  let b : PowerSeries ℂ := (v i₀)⁻¹ • MvPolynomial.aeval γ (pderiv i₀ f)
  have hderiv_b : ∀ i : Fin n, PowerSeries.derivative (γ i) = v i • b := by
    intro i
    rw [hγd i]
    dsimp [b]
    have h1 : MvPolynomial.aeval γ (pderiv i f) =
        (v i₀)⁻¹ • (v i₀ • MvPolynomial.aeval γ (pderiv i f)) := by
      rw [← mul_smul, inv_mul_cancel₀ hi₀, one_smul]
    rw [h1, hprop i, smul_comm]
  have haev_f_b : ∀ i : Fin n, MvPolynomial.aeval γ (pderiv i f) = v i • b := by
    intro i
    rw [← hγd i, hderiv_b i]
  have hb0 : PowerSeries.coeff 0 b = 1 := by
    change (v i₀)⁻¹ * PowerSeries.coeff 0 (MvPolynomial.aeval γ (pderiv i₀ f)) = 1
    rw [hconst_zero]
    exact inv_mul_cancel₀ hi₀
  have h2b_deriv : (2 : ℂ) • PowerSeries.derivative b = MvPolynomial.aeval γ h * b := by
    dsimp [b]
    rw [Derivation.map_smul, smul_comm (2 : ℂ) (v i₀)⁻¹, hp_ode i₀]
    simp only [PowerSeries.smul_eq_C_mul]
    ring
  let T : PowerSeries ℂ := (v i₀)⁻¹ • (γ i₀ - PowerSeries.C (a i₀))
  have hT0 : PowerSeries.coeff 0 T = 0 := by
    change (v i₀)⁻¹ * PowerSeries.coeff 0 (γ i₀ - PowerSeries.C (a i₀)) = 0
    rw [map_sub, hγ0 i₀, PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.constantCoeff_C, sub_self, mul_zero]
  have hdT : PowerSeries.derivative T = b := by
    dsimp [T]
    rw [Derivation.map_smul, map_sub, PowerSeries.derivative_C, sub_zero, hderiv_b i₀]
    simp only [PowerSeries.smul_eq_C_mul, ← mul_assoc, ← map_mul]
    rw [inv_mul_cancel₀ hi₀, map_one, one_mul]
  have hT1 : PowerSeries.coeff 1 T = 1 := by
    have h0d := congr_arg (PowerSeries.coeff 0) hdT
    simp only [PowerSeries.coeff_derivative, Nat.cast_zero, zero_add, mul_one, hb0] at h0d
    exact h0d
  have hγ_line : ∀ i : Fin n, γ i = PowerSeries.C (a i) + v i • T := by
    intro i
    apply PowerSeries.derivative.ext
    · rw [map_add, PowerSeries.derivative_C, zero_add, hderiv_b i, Derivation.map_smul, hdT]
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff, map_add, hγ0 i]
      have hvT0 : PowerSeries.coeff 0 (v i • T) = 0 := by
        change v i * PowerSeries.coeff 0 T = 0
        rw [hT0, mul_zero]
      rw [hvT0, add_zero, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_C]
  let linePoly : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Polynomial ℂ :=
    MvPolynomial.aeval fun i => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X
  have h_eval_line : ∀ (P : MvPolynomial (Fin n) ℂ),
      MvPolynomial.aeval γ P = Polynomial.aeval T (linePoly P) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => simp [linePoly]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp =>
        simp only [map_mul, aeval_X, linePoly, Polynomial.aeval_add, Polynomial.aeval_C,
          Polynomial.aeval_X, hp, hγ_line i, PowerSeries.algebraMap_eq, PowerSeries.smul_eq_C_mul]
  have hcancel_γ :
      (j : ℂ) • (MvPolynomial.aeval γ V * MvPolynomial.aeval γ h) +
        (2 : ℂ) • ∑ i : Fin n, MvPolynomial.aeval γ (pderiv i f) * MvPolynomial.aeval γ (pderiv i V) = 0 := by
    obtain ⟨W, hW⟩ := hdvd_f2
    have haevW := congr_arg (MvPolynomial.aeval γ) hW
    simp only [map_add, map_mul, map_natCast, map_ofNat, map_sum, hf_zero, zero_mul] at haevW
    simp only [PowerSeries.smul_eq_C_mul, map_natCast, map_ofNat]
    linear_combination haevW
  have h2_deriv_bV : (2 : ℂ) • PowerSeries.derivative (b ^ j * MvPolynomial.aeval γ V) = 0 := by
    rw [Derivation.leibniz, PowerSeries.derivative_pow, powerSeries_derivative_aeval_mvPolynomial]
    have hsumV : ∑ i : Fin n, MvPolynomial.aeval γ (pderiv i V) * PowerSeries.derivative (γ i) =
        b * ∑ i : Fin n, v i • MvPolynomial.aeval γ (pderiv i V) := by
      calc
        ∑ i : Fin n, MvPolynomial.aeval γ (pderiv i V) * PowerSeries.derivative (γ i)
            = ∑ i : Fin n, MvPolynomial.aeval γ (pderiv i V) * (v i • b) := by
              refine Finset.sum_congr rfl fun i _ => by rw [hderiv_b i]
        _ = ∑ i : Fin n, b * (v i • MvPolynomial.aeval γ (pderiv i V)) := by
              refine Finset.sum_congr rfl fun i _ => by simp only [PowerSeries.smul_eq_C_mul]; ring
        _ = b * ∑ i : Fin n, v i • MvPolynomial.aeval γ (pderiv i V) := by rw [← Finset.mul_sum]
    have hsumV' : b * ∑ i : Fin n, v i • MvPolynomial.aeval γ (pderiv i V) =
        ∑ i : Fin n, MvPolynomial.aeval γ (pderiv i f) * MvPolynomial.aeval γ (pderiv i V) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [haev_f_b i]
      simp only [PowerSeries.smul_eq_C_mul]
      ring
    have hbj : b ^ j = b ^ (j - 1) * b := by
      have : j = (j - 1) + 1 := (Nat.sub_add_cancel hj).symm
      conv_lhs => rw [this, pow_succ]
    rw [hsumV, hsumV']
    have h2b_deriv' : PowerSeries.C (2 : ℂ) * PowerSeries.derivative b = MvPolynomial.aeval γ h * b := by
      simpa [PowerSeries.smul_eq_C_mul] using h2b_deriv
    have hcancel_γ' : PowerSeries.C (j : ℂ) * (MvPolynomial.aeval γ V * MvPolynomial.aeval γ h) +
        PowerSeries.C (2 : ℂ) * ∑ i : Fin n, MvPolynomial.aeval γ (pderiv i f) * MvPolynomial.aeval γ (pderiv i V) = 0 := by
      simpa [PowerSeries.smul_eq_C_mul] using hcancel_γ
    simp only [smul_eq_mul, PowerSeries.smul_eq_C_mul]
    rw [← map_natCast (PowerSeries.C : ℂ →+* PowerSeries ℂ) j]
    calc
      PowerSeries.C 2 * (b ^ j * ∑ i : Fin n, MvPolynomial.aeval γ (pderiv i f) * MvPolynomial.aeval γ (pderiv i V) +
          MvPolynomial.aeval γ V * (PowerSeries.C (j : ℂ) * b ^ (j - 1) * PowerSeries.derivative b))
          = b ^ j * (PowerSeries.C 2 * ∑ i : Fin n, MvPolynomial.aeval γ (pderiv i f) * MvPolynomial.aeval γ (pderiv i V)) +
            PowerSeries.C (j : ℂ) * b ^ (j - 1) * (PowerSeries.C 2 * PowerSeries.derivative b) * MvPolynomial.aeval γ V := by
              ring
      _ = b ^ j * (PowerSeries.C 2 * ∑ i : Fin n, MvPolynomial.aeval γ (pderiv i f) * MvPolynomial.aeval γ (pderiv i V)) +
            PowerSeries.C (j : ℂ) * b ^ (j - 1) * (MvPolynomial.aeval γ h * b) * MvPolynomial.aeval γ V := by
              rw [h2b_deriv']
      _ = (b ^ (j - 1) * b) *
            (PowerSeries.C (j : ℂ) * (MvPolynomial.aeval γ V * MvPolynomial.aeval γ h) +
              PowerSeries.C 2 * ∑ i : Fin n, MvPolynomial.aeval γ (pderiv i f) * MvPolynomial.aeval γ (pderiv i V)) := by
              conv_lhs => rw [hbj]
              ring
      _ = b ^ j * 0 := by rw [← hbj, hcancel_γ']
      _ = 0 := mul_zero _
  have h_deriv_bV : PowerSeries.derivative (b ^ j * MvPolynomial.aeval γ V) = 0 := by
    have h2ne : (2 : ℂ) ≠ 0 := by norm_num
    calc
      PowerSeries.derivative (b ^ j * MvPolynomial.aeval γ V)
          = (2 : ℂ)⁻¹ • ((2 : ℂ) • PowerSeries.derivative (b ^ j * MvPolynomial.aeval γ V)) := by
            rw [← mul_smul, inv_mul_cancel₀ h2ne, one_smul]
      _ = 0 := by rw [h2_deriv_bV, smul_zero]
  have h_bV_const : b ^ j * MvPolynomial.aeval γ V = PowerSeries.C (MvPolynomial.eval a V) := by
    apply PowerSeries.derivative.ext
    · rw [h_deriv_bV, PowerSeries.derivative_C]
    · have hbV0 : PowerSeries.coeff 0 (b ^ j * MvPolynomial.aeval γ V) = MvPolynomial.eval a V := by
        rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
        have hbj0 : PowerSeries.coeff 0 (b ^ j) = 1 := by
          rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
            ← PowerSeries.coeff_zero_eq_constantCoeff, hb0, one_pow]
        rw [hbj0, one_mul, hconst_zero]
      rw [← PowerSeries.coeff_zero_eq_constantCoeff,
        hbV0, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_C]
  let b_poly : Polynomial ℂ := (v i₀)⁻¹ • linePoly (pderiv i₀ f)
  have hb_poly_eq : b = Polynomial.aeval T b_poly := by
    dsimp [b, b_poly]
    rw [h_eval_line (pderiv i₀ f), map_smul]
  have hinj := poly_aeval_injective_of_coeff_zero_one hT0 hT1
  have hpoly_eq : b_poly ^ j * linePoly V = Polynomial.C (MvPolynomial.eval a V) := by
    apply hinj
    rw [map_mul, map_pow, ← hb_poly_eq, ← h_eval_line V, h_bV_const]
    simp [PowerSeries.algebraMap_eq]
  have hdeg0 : (b_poly ^ j * linePoly V).natDegree = 0 := by
    rw [hpoly_eq, Polynomial.natDegree_C]
  have hb_ne0 : b_poly ≠ 0 := by
    intro h0
    apply ha_V
    have hC0 : Polynomial.C (MvPolynomial.eval a V) = 0 := by
      rw [← hpoly_eq, h0, zero_pow (by omega), zero_mul]
    exact (congr_arg (fun p : Polynomial ℂ => p.coeff 0) hC0).symm.trans (by simp) |>.symm
  have hV_ne0 : linePoly V ≠ 0 := by
    intro h0
    apply ha_V
    have hC0 : Polynomial.C (MvPolynomial.eval a V) = 0 := by
      rw [← hpoly_eq, h0, mul_zero]
    exact (congr_arg (fun p : Polynomial ℂ => p.coeff 0) hC0).symm.trans (by simp) |>.symm
  have hdeg_add : j * b_poly.natDegree + (linePoly V).natDegree = 0 := by
    have hpow_ne : b_poly ^ j ≠ 0 := pow_ne_zero j hb_ne0
    rw [Polynomial.natDegree_mul hpow_ne hV_ne0, Polynomial.natDegree_pow] at hdeg0
    exact hdeg0
  have hb_deg0 : b_poly.natDegree = 0 := by
    have : j * b_poly.natDegree = 0 := by omega
    exact (mul_eq_zero.mp this).resolve_left (by omega)
  have hb_const : b = 1 := by
    have hbC : b_poly = Polynomial.C (b_poly.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hb_deg0
    have hb0' : b_poly.coeff 0 = 1 := by
      have := congr_arg (PowerSeries.coeff 0) hb_poly_eq
      rw [hb0, hbC, Polynomial.aeval_C, PowerSeries.algebraMap_eq] at this
      simpa using this.symm
    rw [hb_poly_eq, hbC, hb0', map_one, map_one]
  have ha_h0 : MvPolynomial.eval a h = 0 := by
    have h0' : MvPolynomial.aeval γ h = 0 := by
      have h2b0 := h2b_deriv
      rw [hb_const, PowerSeries.derivative_one, smul_zero, mul_one] at h2b0
      exact h2b0.symm
    rw [← hconst_zero h, h0', map_zero]
  refine ⟨ha_h0, fun P hPV => ?_⟩
  obtain ⟨Q, hVQ⟩ := hPV
  have hlineV_C : linePoly V = Polynomial.C (MvPolynomial.eval a V) := by
    have hb_one : b_poly = 1 := by
      have hbC : b_poly = Polynomial.C (b_poly.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hb_deg0
      have hb0' : b_poly.coeff 0 = 1 := by
        have := congr_arg (PowerSeries.coeff 0) hb_poly_eq
        rw [hb0, hbC, Polynomial.aeval_C, PowerSeries.algebraMap_eq] at this
        simpa using this.symm
      rw [hbC, hb0', map_one]
    simpa [hb_one] using hpoly_eq
  have hPQ_C : linePoly P * linePoly Q = Polynomial.C (MvPolynomial.eval a V) := by
    rw [← map_mul, ← hVQ, hlineV_C]
  have hP_ne0 : linePoly P ≠ 0 := by
    intro h0
    apply ha_V
    rw [h0, zero_mul] at hPQ_C
    have h0' := congr_arg (fun p : Polynomial ℂ => p.coeff 0) hPQ_C
    simpa using h0'.symm
  have hQ_ne0 : linePoly Q ≠ 0 := by
    intro h0
    apply ha_V
    rw [h0, mul_zero] at hPQ_C
    have h0' := congr_arg (fun p : Polynomial ℂ => p.coeff 0) hPQ_C
    simpa using h0'.symm
  have hP_deg0 : (linePoly P).natDegree = 0 := by
    have hdegPQ : (linePoly P * linePoly Q).natDegree = 0 := by
      rw [hPQ_C, Polynomial.natDegree_C]
    rw [Polynomial.natDegree_mul hP_ne0 hQ_ne0] at hdegPQ
    omega
  have hP_const : MvPolynomial.aeval γ P = PowerSeries.C ((linePoly P).coeff 0) := by
    have hPC : linePoly P = Polynomial.C ((linePoly P).coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero hP_deg0
    rw [h_eval_line P]
    conv_lhs => rw [hPC]
    rw [Polynomial.aeval_C, PowerSeries.algebraMap_eq]
  have hdP : PowerSeries.derivative (MvPolynomial.aeval γ P) = 0 := by
    rw [hP_const, PowerSeries.derivative_C]
  rw [powerSeries_derivative_aeval_mvPolynomial] at hdP
  have h0d := congr_arg (PowerSeries.coeff 0) hdP
  rw [map_zero, map_sum] at h0d
  have hterm0 : ∀ i : Fin n,
      PowerSeries.coeff 0 (MvPolynomial.aeval γ (pderiv i P) * PowerSeries.derivative (γ i)) =
        MvPolynomial.eval a (pderiv i f) * MvPolynomial.eval a (pderiv i P) := by
    intro i
    rw [hγd i, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      hconst_zero, hconst_zero, mul_comm]
  simp_rw [hterm0] at h0d
  exact h0d

/-- **Lemma 6.1 (`lem:factor`)**: multiplicity of an irreducible factor `f` of `u` in `G = gradSq u`. -/
theorem lemma_factor_multiplicity {n : ℕ} {u f V : MvPolynomial (Fin n) ℂ} {j : ℕ}
    (hu_real : conjPoly u = u) (hf : Irreducible f) (hj : 1 ≤ j)
    (hu_eq : u = f ^ j * V) (hndvd : ¬ (f ∣ V)) :
    (f ∣ gradSq f → f ^ (2 * j - 1) ∣ gradSq u ∧ ¬ (f ^ (2 * j) ∣ gradSq u)) ∧
    (¬ (f ∣ gradSq f) → f ^ (2 * j - 2) ∣ gradSq u ∧ ¬ (f ^ (2 * j - 1) ∣ gradSq u)) := by
  have hf_prime : Prime f := UniqueFactorizationMonoid.irreducible_iff_prime.mp hf
  have hpderiv_u : ∀ i : Fin n,
      pderiv i u = f ^ (j - 1) * ((j : MvPolynomial (Fin n) ℂ) * V * pderiv i f + f * pderiv i V) := by
    intro i
    have hfj : f ^ j = f ^ (j - 1) * f := by
      have : j = (j - 1) + 1 := (Nat.sub_add_cancel hj).symm
      conv_lhs => rw [this, pow_succ]
    rw [hu_eq, pderiv_mul, pderiv_pow, hfj]
    simp only [map_natCast]
    ring
  have hgradSq_u :
      gradSq u =
        f ^ (2 * j - 2) *
          (((j : MvPolynomial (Fin n) ℂ) ^ 2) * V ^ 2 * gradSq f +
            2 * (j : MvPolynomial (Fin n) ℂ) * f * V * (∑ i : Fin n, pderiv i f * pderiv i V) +
            f ^ 2 * gradSq V) := by
    have hpow_sq : f ^ (j - 1) * f ^ (j - 1) = f ^ (2 * j - 2) := by
      rw [← pow_add]
      congr 1
      omega
    calc
      gradSq u = ∑ i : Fin n, pderiv i u * pderiv i u := by simp only [gradSq, pow_two]
      _ = ∑ i : Fin n, (f ^ (j - 1) * f ^ (j - 1)) *
            (((j : MvPolynomial (Fin n) ℂ) ^ 2) * V ^ 2 * (pderiv i f * pderiv i f) +
              2 * (j : MvPolynomial (Fin n) ℂ) * f * V * (pderiv i f * pderiv i V) +
              f ^ 2 * (pderiv i V * pderiv i V)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hpderiv_u i]
          ring
      _ = f ^ (2 * j - 2) *
            (((j : MvPolynomial (Fin n) ℂ) ^ 2) * V ^ 2 * (∑ i : Fin n, pderiv i f * pderiv i f) +
              2 * (j : MvPolynomial (Fin n) ℂ) * f * V * (∑ i : Fin n, pderiv i f * pderiv i V) +
              f ^ 2 * (∑ i : Fin n, pderiv i V * pderiv i V)) := by
          rw [hpow_sq, ← Finset.mul_sum]
          congr 1
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = f ^ (2 * j - 2) *
            (((j : MvPolynomial (Fin n) ℂ) ^ 2) * V ^ 2 * gradSq f +
              2 * (j : MvPolynomial (Fin n) ℂ) * f * V * (∑ i : Fin n, pderiv i f * pderiv i V) +
              f ^ 2 * gradSq V) := by
          simp only [gradSq, pow_two]
  have hdvd_pow_sub : ∀ (a b : ℕ) (p : MvPolynomial (Fin n) ℂ),
      a ≤ b → (f ^ b ∣ f ^ a * p ↔ f ^ (b - a) ∣ p) := by
    intro a b p hab
    have hfa : f ^ a ≠ 0 := pow_ne_zero a hf.ne_zero
    have hfb : f ^ b = f ^ a * f ^ (b - a) := by
      rw [← pow_add, Nat.add_sub_of_le hab]
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨q, ?_⟩
      apply mul_left_cancel₀ hfa
      calc
        f ^ a * p = f ^ b * q := hq
        _ = f ^ a * (f ^ (b - a) * q) := by rw [hfb, mul_assoc]
    · rintro ⟨q, hq⟩
      refine ⟨q, ?_⟩
      calc
        f ^ a * p = f ^ a * (f ^ (b - a) * q) := by rw [hq]
        _ = f ^ b * q := by rw [← mul_assoc, ← hfb]
  -- Now prove both branches:
  constructor
  · intro hchar
    obtain ⟨h, hh⟩ := hchar
    have hdiv_1 : f ^ (2 * j - 1) ∣ gradSq u := by
      rw [hgradSq_u]
      refine ⟨(j : MvPolynomial (Fin n) ℂ) ^ 2 * V ^ 2 * h +
        2 * (j : MvPolynomial (Fin n) ℂ) * V * (∑ i : Fin n, pderiv i f * pderiv i V) +
        f * gradSq V, ?_⟩
      have hpow1 : f ^ (2 * j - 1) = f ^ (2 * j - 2) * f := by
        have : 2 * j - 1 = (2 * j - 2) + 1 := by omega
        rw [this, pow_succ]
      rw [hh]
      calc
        f ^ (2 * j - 2) *
            ((j : MvPolynomial (Fin n) ℂ) ^ 2 * V ^ 2 * (f * h) +
              2 * (j : MvPolynomial (Fin n) ℂ) * f * V * (∑ i : Fin n, pderiv i f * pderiv i V) +
              f ^ 2 * gradSq V)
            = (f ^ (2 * j - 2) * f) *
                ((j : MvPolynomial (Fin n) ℂ) ^ 2 * V ^ 2 * h +
                  2 * (j : MvPolynomial (Fin n) ℂ) * V * (∑ i : Fin n, pderiv i f * pderiv i V) +
                  f * gradSq V) := by ring
        _ = _ := by rw [← hpow1]
    refine ⟨hdiv_1, ?_⟩
    intro hdiv_2
    rw [hgradSq_u] at hdiv_2
    have hdvd_2j : f ^ 2 ∣ ((j : MvPolynomial (Fin n) ℂ) ^ 2 * V ^ 2 * (f * h) +
        2 * (j : MvPolynomial (Fin n) ℂ) * f * V * (∑ i : Fin n, pderiv i f * pderiv i V) +
        f ^ 2 * gradSq V) := by
      have h2sub : 2 * j - (2 * j - 2) = 2 := by omega
      have hdvd' := (hdvd_pow_sub (2 * j - 2) (2 * j) _ (by omega)).mp hdiv_2
      rw [h2sub] at hdvd'
      rw [← hh]
      exact hdvd'
    have hdvd_f2 : f ∣ (j : MvPolynomial (Fin n) ℂ) * V * h +
        2 * (∑ i : Fin n, pderiv i f * pderiv i V) := by
      -- Since f^2 divides f * (j V h + 2 grad f · grad V) * ... wait: f^2 ∣ f * V * (j V h + 2 grad f · grad V)
      have hinner : f * ((j : MvPolynomial (Fin n) ℂ) * V *
          ((j : MvPolynomial (Fin n) ℂ) * V * h + 2 * (∑ i : Fin n, pderiv i f * pderiv i V))) =
          ((j : MvPolynomial (Fin n) ℂ) ^ 2 * V ^ 2 * (f * h) +
            2 * (j : MvPolynomial (Fin n) ℂ) * f * V * (∑ i : Fin n, pderiv i f * pderiv i V) +
            f ^ 2 * gradSq V) - f ^ 2 * gradSq V := by ring
      have hdvd_diff : f ^ 2 ∣ ((j : MvPolynomial (Fin n) ℂ) ^ 2 * V ^ 2 * (f * h) +
          2 * (j : MvPolynomial (Fin n) ℂ) * f * V * (∑ i : Fin n, pderiv i f * pderiv i V) +
          f ^ 2 * gradSq V) - f ^ 2 * gradSq V :=
        dvd_sub hdvd_2j (dvd_mul_right (f ^ 2) _)
      rw [← hinner, pow_two] at hdvd_diff
      obtain ⟨q, hq⟩ := hdvd_diff
      have hcancel : (j : MvPolynomial (Fin n) ℂ) * V *
          ((j : MvPolynomial (Fin n) ℂ) * V * h + 2 * (∑ i : Fin n, pderiv i f * pderiv i V)) =
          f * q := by
        apply mul_left_cancel₀ hf.ne_zero
        calc
          f * ((j : MvPolynomial (Fin n) ℂ) * V *
              ((j : MvPolynomial (Fin n) ℂ) * V * h + 2 * (∑ i : Fin n, pderiv i f * pderiv i V)))
              = f * f * q := hq
          _ = f * (f * q) := by ring
      have hdvd_prod : f ∣ (j : MvPolynomial (Fin n) ℂ) * V *
          ((j : MvPolynomial (Fin n) ℂ) * V * h + 2 * (∑ i : Fin n, pderiv i f * pderiv i V)) :=
        ⟨q, hcancel⟩
      have hjC : (j : MvPolynomial (Fin n) ℂ) = C (j : ℂ) := by simp
      have hj0 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hj_unit : IsUnit (j : MvPolynomial (Fin n) ℂ) := by
        rw [hjC]
        exact (IsUnit.mk0 _ hj0).map C
      rcases hf_prime.dvd_or_dvd hdvd_prod with hjV | hgood
      · exfalso
        have hfV : f ∣ V := by
          rcases hf_prime.dvd_or_dvd hjV with hfj | hfV
          · exact False.elim (hf.not_isUnit (isUnit_of_dvd_unit hfj hj_unit))
          · exact hfV
        exact hndvd hfV
      · exact hgood
    -- Helper: if `gradSq f = f * h`, `f ∣ j * V * h + 2 * (∇f · ∇V)`, `f(a) = 0`, `∇f(a) ≠ 0`, `V(a) ≠ 0`,
    -- then `h(a) = 0` and for every `P ∣ V`, `(∇f · ∇P)(a) = 0`.
    have hline_flow : ∀ (a : Fin n → ℂ),
        MvPolynomial.eval a f = 0 →
        (∃ i : Fin n, MvPolynomial.eval a (pderiv i f) ≠ 0) →
        MvPolynomial.eval a V ≠ 0 →
        MvPolynomial.eval a h = 0 ∧
          ∀ P : MvPolynomial (Fin n) ℂ, P ∣ V →
            ∑ i : Fin n, MvPolynomial.eval a (pderiv i f) * MvPolynomial.eval a (pderiv i P) = 0 :=
      factor_line_flow hj hh hdvd_f2
    -- Now conclude `h = 0`, then derive contradiction from `conjPoly`:
    have h_eq_zero : h = 0 := by
      have hf_dvd_h : f ∣ h := by
        by_contra hf_ndvd_h
        have hndvd_Vh : ¬ (f ∣ V * h) := by
          intro hVh
          rcases hf_prime.dvd_or_dvd hVh with h1 | h2
          · exact hndvd h1
          · exact hf_ndvd_h h2
        obtain ⟨a, ha_f, ha_grad, ha_Vh⟩ := exists_smooth_zero_ne hf hndvd_Vh
        have ha_V : MvPolynomial.eval a V ≠ 0 := fun h0 => ha_Vh (by simp [h0])
        have ha_h : MvPolynomial.eval a h ≠ 0 := fun h0 => ha_Vh (by simp [h0])
        exact ha_h (hline_flow a ha_f ha_grad ha_V).1
      obtain ⟨k, hk⟩ := hf_dvd_h
      by_contra hne0
      have hk0 : k ≠ 0 := fun h0 => hne0 (by rw [hk, h0, mul_zero])
      have hgs_eq : gradSq f = f * (f * k) := by rw [hh, hk]
      have hdeg_lhs : (gradSq f).totalDegree ≤ 2 * f.totalDegree - 2 := totalDegree_gradSq_le f
      have hdeg_f : 1 ≤ f.totalDegree := totalDegree_pos_of_irreducible hf
      have hfk0 : f * k ≠ 0 := mul_ne_zero hf.ne_zero hk0
      have hdeg_rhs : (f * (f * k)).totalDegree = 2 * f.totalDegree + k.totalDegree := by
        rw [totalDegree_mul_eq_add_of_ne_zero hf.ne_zero hfk0,
          totalDegree_mul_eq_add_of_ne_zero hf.ne_zero hk0]
        ring
      rw [hgs_eq, hdeg_rhs] at hdeg_lhs
      omega
    have hgs_zero : gradSq f = 0 := by rw [hh, h_eq_zero, mul_zero]
    by_cases hass : Associated f (conjPoly f)
    · obtain ⟨μ, hμ0, hμ_real⟩ := rescaled_real_of_associated_conj hf.ne_zero hass
      have hgs_μ : gradSq (C μ * f) = 0 := by
        have hpd : ∀ i : Fin n, pderiv i (C μ * f) = C μ * pderiv i f := fun i => pderiv_C_mul μ f i
        calc
          gradSq (C μ * f) = ∑ i : Fin n, (C μ * pderiv i f) * (C μ * pderiv i f) := by
              simp only [gradSq, hpd, pow_two]
          _ = C (μ * μ) * gradSq f := by
              simp only [gradSq, pow_two, Finset.mul_sum, map_mul]
              refine Finset.sum_congr rfl fun i _ => by ring
          _ = 0 := by rw [hgs_zero, mul_zero]
      have hzero_pd := real_gradSq_eq_zero_imp_pderiv_zero hμ_real hgs_μ
      obtain ⟨i, hi⟩ := exists_pderiv_ne_zero_of_irreducible hf
      apply hi
      have hpi := hzero_pd i
      rw [pderiv_C_mul] at hpi
      have hCμ : (C μ : MvPolynomial (Fin n) ℂ) ≠ 0 := by
        intro h0
        apply hμ0
        simpa using congr_arg (fun p : MvPolynomial (Fin n) ℂ => p.coeff 0) h0
      exact (mul_eq_zero.mp hpi).resolve_left hCμ
    · -- Non-self-conjugate case: `conjPoly f ∣ V`, hence `f * conjPoly f ∣ ∑ pderiv i f * pderiv i (conjPoly f)`
      have hconj_u : conjPoly f ∣ f ^ j * V := by
        have hconj_eq : conjPoly f ^ j * conjPoly V = f ^ j * V := by
          calc
            conjPoly f ^ j * conjPoly V = conjPoly (f ^ j * V) := by rw [map_mul, map_pow]
            _ = conjPoly u := by rw [← hu_eq]
            _ = u := hu_real
            _ = f ^ j * V := hu_eq
        exact ⟨conjPoly f ^ (j - 1) * conjPoly V, by
          have hfj : conjPoly f ^ j = conjPoly f * conjPoly f ^ (j - 1) := by
            have : j = (j - 1) + 1 := (Nat.sub_add_cancel hj).symm
            conv_lhs => rw [this, pow_succ']
          rw [← hconj_eq, hfj, mul_assoc]⟩
      have hfbar_irr : Irreducible (conjPoly f) := irreducible_conjPoly_iff.mpr hf
      have hfbar_prime : Prime (conjPoly f) := UniqueFactorizationMonoid.irreducible_iff_prime.mp hfbar_irr
      have hfbar_ndvd_f : ¬ (conjPoly f ∣ f) := by
        intro hd
        apply hass
        exact ((hfbar_irr.dvd_irreducible_iff_associated hf).mp hd).symm
      have hf_ndvd_fbar : ¬ (f ∣ conjPoly f) := by
        intro hd
        apply hass
        exact (hf.dvd_irreducible_iff_associated hfbar_irr).mp hd
      have hfbar_dvd_V : conjPoly f ∣ V := by
        rcases hfbar_prime.dvd_or_dvd hconj_u with h1 | h2
        · exact False.elim (hfbar_ndvd_f (hfbar_prime.dvd_of_dvd_pow h1))
        · exact h2
      let dot_ffbar : MvPolynomial (Fin n) ℂ := ∑ i : Fin n, pderiv i f * pderiv i (conjPoly f)
      have hf_dvd_dot : f ∣ dot_ffbar := by
        by_contra hf_ndvd_dot
        have hndvd_Vd : ¬ (f ∣ V * dot_ffbar) := by
          intro hVd
          rcases hf_prime.dvd_or_dvd hVd with h1 | h2
          · exact hndvd h1
          · exact hf_ndvd_dot h2
        obtain ⟨a, ha_f, ha_grad, ha_Vd⟩ := exists_smooth_zero_ne hf hndvd_Vd
        have ha_V : MvPolynomial.eval a V ≠ 0 := fun h0 => ha_Vd (by simp [h0])
        have ha_dot : MvPolynomial.eval a dot_ffbar ≠ 0 := fun h0 => ha_Vd (by simp [h0])
        have hdot0 : ∑ i : Fin n, MvPolynomial.eval a (pderiv i f) *
            MvPolynomial.eval a (pderiv i (conjPoly f)) = 0 :=
          (hline_flow a ha_f ha_grad ha_V).2 (conjPoly f) hfbar_dvd_V
        apply ha_dot
        simpa [dot_ffbar, map_sum, map_mul] using hdot0
      have hfbar_dvd_dot : conjPoly f ∣ dot_ffbar := by
        have hconj_dot : conjPoly dot_ffbar = dot_ffbar := by
          simp only [dot_ffbar, map_sum, map_mul, pderiv_conjPoly, conjPoly_conjPoly]
          refine Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [← hconj_dot]
        exact conjPoly_dvd_conjPoly_iff.mpr hf_dvd_dot
      have hffbar_dvd_dot : f * conjPoly f ∣ dot_ffbar := by
        obtain ⟨q, hq⟩ := hf_dvd_dot
        rw [hq] at hfbar_dvd_dot
        rcases hfbar_prime.dvd_or_dvd hfbar_dvd_dot with hfbar_f | hfbar_q
        · exact False.elim (hfbar_ndvd_f hfbar_f)
        · obtain ⟨r, hr⟩ := hfbar_q
          exact ⟨r, by rw [hq, hr]; ring⟩
      have hdot_zero : dot_ffbar = 0 := by
        by_contra hne0
        obtain ⟨r, hr⟩ := hffbar_dvd_dot
        have hr0 : r ≠ 0 := fun h0 => hne0 (by rw [hr, h0, mul_zero])
        have hff0 : f * conjPoly f ≠ 0 := mul_ne_zero hf.ne_zero hfbar_irr.ne_zero
        have hdeg_lhs : dot_ffbar.totalDegree ≤ 2 * f.totalDegree - 2 :=
          totalDegree_grad_dot_conj_le f
        have hdeg_f : 1 ≤ f.totalDegree := totalDegree_pos_of_irreducible hf
        have hdeg_rhs : (f * conjPoly f * r).totalDegree =
            2 * f.totalDegree + r.totalDegree := by
          rw [totalDegree_mul_eq_add_of_ne_zero hff0 hr0,
            totalDegree_mul_eq_add_of_ne_zero hf.ne_zero hfbar_irr.ne_zero, totalDegree_conjPoly]
          ring
        rw [hr, hdeg_rhs] at hdeg_lhs
        omega
      have hzero_pd := grad_dot_conj_eq_zero_imp_pderiv_zero hdot_zero
      obtain ⟨i, hi⟩ := exists_pderiv_ne_zero_of_irreducible hf
      exact hi (hzero_pd i)
  · intro hnchar
    -- Noncharacteristic case
    have hdiv_0 : f ^ (2 * j - 2) ∣ gradSq u := by
      rw [hgradSq_u]
      exact dvd_mul_right _ _
    refine ⟨hdiv_0, ?_⟩
    intro hdiv_1
    rw [hgradSq_u] at hdiv_1
    have h1sub : (2 * j - 1) - (2 * j - 2) = 1 := by omega
    have hfdvd : f ∣ ((j : MvPolynomial (Fin n) ℂ) ^ 2 * V ^ 2 * gradSq f +
        2 * (j : MvPolynomial (Fin n) ℂ) * f * V * (∑ i : Fin n, pderiv i f * pderiv i V) +
        f ^ 2 * gradSq V) := by
      have hdvd' := (hdvd_pow_sub (2 * j - 2) (2 * j - 1) _ (by omega)).mp hdiv_1
      rwa [h1sub, pow_one] at hdvd'
    have hdvd_jVf : f ∣ (j : MvPolynomial (Fin n) ℂ) ^ 2 * V ^ 2 * gradSq f := by
      have hsum_eq : (j : MvPolynomial (Fin n) ℂ) ^ 2 * V ^ 2 * gradSq f =
          ((j : MvPolynomial (Fin n) ℂ) ^ 2 * V ^ 2 * gradSq f +
            2 * (j : MvPolynomial (Fin n) ℂ) * f * V * (∑ i : Fin n, pderiv i f * pderiv i V) +
            f ^ 2 * gradSq V) -
          f * (2 * (j : MvPolynomial (Fin n) ℂ) * V * (∑ i : Fin n, pderiv i f * pderiv i V) +
            f * gradSq V) := by ring
      rw [hsum_eq]
      exact dvd_sub hfdvd (dvd_mul_right f _)
    have hjC : (j : MvPolynomial (Fin n) ℂ) = C (j : ℂ) := by simp
    have hj0 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hj_unit : IsUnit ((j : MvPolynomial (Fin n) ℂ) ^ 2) := by
      rw [hjC, ← map_pow]
      exact (IsUnit.mk0 _ (pow_ne_zero 2 hj0)).map C
    rcases hf_prime.dvd_or_dvd hdvd_jVf with hjV2 | hfgs
    · rcases hf_prime.dvd_or_dvd hjV2 with hj2 | hV2
      · exact hf.not_isUnit (isUnit_of_dvd_unit hj2 hj_unit)
      · exact hndvd (hf_prime.dvd_of_dvd_pow hV2)
    · exact hnchar hfgs

end LemmaFactor

end LewisContact
