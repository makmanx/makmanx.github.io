import LewisContact
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Theorem B (`avybc:thmb`) and Lemma 5.1 at Infinity (`avybc:cone`)

This module formalizes the radial-symmetry classification at infinity from `AVY_Dec20.tex`:
* **Reduction modulo `S = ∑ i, zᵢ²` (`\eqref{avybc:reduction}` for `X = z`)**: unique finite
  expansion `reduceS n hn v : Polynomial (MvPolynomial (Fin n) R)` with
  `degreeOf (n - 1) (A.coeff j) ≤ 1`, preserving weighted degree `2j + b`, and recovering `v`
  upon substituting `s = S`.
* **Cone nonvanishing (`exists_null_eval_ne_zero`)**: every nonzero complex polynomial of degree
  at most `1` in `z_{n-1}` (`n ≥ 2`) is nonzero at some nonzero null vector `ξ ∈ ℂⁿ`.
* **Lemma 5.1 (`avybc:cone`) at infinity (`lemma_cone_infinity`)**: scaling-limit divisibility on
  the null cone for any real `0 < β < 2`, proved purely algebraically via real-exponent Laurent
  polynomials `AddMonoidAlgebra (Polynomial ℂ) ℝ`.
* **Theorem B (`theoremB_iff`, `theoremB_eval_iff`)**: for `n ≥ 2`, `m ≥ 1`, and a real
  polynomial `u` of degree `2m` whose top homogeneous part is `c |x|^{2m}` (`c ≠ 0`),
  `G(u) ∣ q(u)` if and only if `u(x) = P(|x - a|²)` for some `a ∈ ℝⁿ` and `P ∈ ℝ[s]`.
-/

noncomputable section

open scoped BigOperators
open MvPolynomial LewisContact

namespace PHarmonicPoly.TheoremB

/-! ### Auxiliary helpers -/

section Helpers

private lemma weight_one_eq_sum {σ : Type*} (d : σ →₀ ℕ) :
    Finsupp.weight (1 : σ → ℕ) d = d.sum (fun _ e => e) := by
  simp [Finsupp.weight_apply]

private lemma isHomogeneous_sum_eq {σ R : Type*} [CommRing R] {f : MvPolynomial σ R} {k : ℕ}
    (hf : f.IsHomogeneous k) {d : σ →₀ ℕ} (hd : d ∈ f.support) :
    d.sum (fun _ e => e) = k := by
  rw [← weight_one_eq_sum]
  exact hf (MvPolynomial.mem_support_iff.mp hd)

private lemma eq_sum_homogeneousComponent_of_totalDegree_le {n : ℕ} {R : Type*} [CommRing R]
    (p : MvPolynomial (Fin n) R) {d : ℕ} (hd : p.totalDegree ≤ d) :
    p = ∑ k ∈ Finset.range (d + 1), MvPolynomial.homogeneousComponent k p := by
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent p]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hd)) fun k _ hk => ?_
  rw [Finset.mem_range] at hk
  exact MvPolynomial.homogeneousComponent_eq_zero k p (by omega)

private lemma degreeOf_monomial_le_self {σ R : Type*} [CommRing R] (i : σ) (d : σ →₀ ℕ) (a : R) :
    MvPolynomial.degreeOf i (monomial d a) ≤ d i := by
  classical
  rw [MvPolynomial.degreeOf_eq_sup]
  refine Finset.sup_le fun m hm => ?_
  have hmd : m = d := by
    by_contra hne
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hm
    exact hm (by simp [Ne.symm hne])
  subst hmd
  exact le_refl _

private lemma poly_ext {R : Type*} [Semiring R] {p q : Polynomial R}
    (h : ∀ j : ℕ, p.coeff j = q.coeff j) : p = q :=
  AddMonoidAlgebra.ext (Finsupp.ext h)

private lemma finsupp_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih => simp [Finset.sum_insert hx]

private lemma totalDegree_X_pow_le {n : ℕ} {R : Type*} [CommRing R] (i : Fin n) (k : ℕ) :
    (X i ^ k : MvPolynomial (Fin n) R).totalDegree ≤ k := by
  rw [X_pow_eq_monomial]
  exact le_trans (MvPolynomial.totalDegree_monomial_le (Finsupp.single i k) (1 : R)) (by simp)

/-- Helper: `coeff` of a finite sum of polynomials. -/
lemma poly_sum_coeff {ι R : Type*} [Semiring R] (s : Finset ι) (f : ι → Polynomial R) (j : ℕ) :
    (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j :=
  map_sum (Polynomial.lcoeff R j) f s

private lemma natDegree_sum_lt_of_forall_lt {ι A : Type*} [Semiring A] (s : Finset ι)
    (f : ι → Polynomial A) {N : ℕ} (hN : 0 < N) (hf : ∀ i ∈ s, (f i).natDegree < N) :
    (∑ i ∈ s, f i).natDegree < N := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hN
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
        (max_lt (hf a (Finset.mem_insert_self a s))
          (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

end Helpers

/-! ### Section 1: Reduction modulo `S = ∑ zᵢ²` (`\eqref{avybc:reduction}` for `X = z`) -/

section ReductionModS

/-- The last coordinate index `n - 1 : Fin n` for `n ≥ 2`. -/
def lastIdx (n : ℕ) (hn : 2 ≤ n) : Fin n :=
  ⟨n - 1, by omega⟩

/-- The full quadratic form `S = ∑ i : Fin n, X i ^ 2`. -/
def sumSq (n : ℕ) (R : Type*) [CommRing R] : MvPolynomial (Fin n) R :=
  ∑ i : Fin n, X i ^ 2

lemma radialQuad_self_eq_sumSq (n : ℕ) (R : Type*) [CommRing R] :
    (radialQuad n n : MvPolynomial (Fin n) R) = sumSq n R := by
  simp only [radialQuad, sumSq]
  congr 1
  ext i
  simp

/-- The partial quadratic form `∑_{i ≠ n - 1} X i ^ 2`. -/
def otherSq (n : ℕ) (hn : 2 ≤ n) (R : Type*) [CommRing R] : MvPolynomial (Fin n) R :=
  ∑ i ∈ Finset.univ.erase (lastIdx n hn), X i ^ 2

lemma sumSq_eq_X_last_sq_add_otherSq (n : ℕ) (hn : 2 ≤ n) (R : Type*) [CommRing R] :
    sumSq n R = X (lastIdx n hn) ^ 2 + otherSq n hn R := by
  rw [sumSq, otherSq, ← Finset.add_sum_erase _ _ (Finset.mem_univ (lastIdx n hn))]

/-- Equivalence `Option {i : Fin n // i ≠ lastIdx n hn} ≃ Fin n`. -/
def optionSubtypeNeEquiv (n : ℕ) (hn : 2 ≤ n) :
    Option {i : Fin n // i ≠ lastIdx n hn} ≃ Fin n where
  toFun
    | none => lastIdx n hn
    | some i => i.1
  invFun i := if h : i = lastIdx n hn then none else some ⟨i, h⟩
  left_inv
    | none => by simp
    | some ⟨i, hi⟩ => by simp [hi]
  right_inv i := by
    by_cases h : i = lastIdx n hn <;> simp [h]

/-- Algebra equivalence viewing `R[z₀, …, z_{n-1}]` as univariate polynomials in `z_{n-1}` over
`R[z_i : i ≠ n - 1]`. -/
def splitLastEquiv (n : ℕ) (hn : 2 ≤ n) (R : Type*) [CommRing R] :
    MvPolynomial (Fin n) R ≃ₐ[R] Polynomial (MvPolynomial {i : Fin n // i ≠ lastIdx n hn} R) :=
  (MvPolynomial.renameEquiv R (optionSubtypeNeEquiv n hn).symm).trans
    (MvPolynomial.optionEquivLeft R {i : Fin n // i ≠ lastIdx n hn})

lemma splitLastEquiv_C (n : ℕ) (hn : 2 ≤ n) (R : Type*) [CommRing R] (a : R) :
    splitLastEquiv n hn R (C a) = Polynomial.C (C a) := by
  change splitLastEquiv n hn R (algebraMap R _ a) = algebraMap R _ a
  exact AlgEquiv.commutes (splitLastEquiv n hn R) a

lemma splitLastEquiv_X_last (n : ℕ) (hn : 2 ≤ n) (R : Type*) [CommRing R] :
    splitLastEquiv n hn R (X (lastIdx n hn)) = Polynomial.X := by
  simp [splitLastEquiv, optionSubtypeNeEquiv, MvPolynomial.optionEquivLeft_X_none]

lemma splitLastEquiv_X_ne (n : ℕ) (hn : 2 ≤ n) (R : Type*) [CommRing R]
    {i : Fin n} (hi : i ≠ lastIdx n hn) :
    splitLastEquiv n hn R (X i) = Polynomial.C (X ⟨i, hi⟩) := by
  simp [splitLastEquiv, optionSubtypeNeEquiv, hi, MvPolynomial.optionEquivLeft_X_some]

lemma splitLastEquiv_otherSq (n : ℕ) (hn : 2 ≤ n) (R : Type*) [CommRing R] :
    splitLastEquiv n hn R (otherSq n hn R) =
      Polynomial.C (∑ j : {i : Fin n // i ≠ lastIdx n hn}, X j ^ 2) := by
  rw [otherSq, map_sum, map_sum]
  symm
  refine Finset.sum_bij (fun (j : {i : Fin n // i ≠ lastIdx n hn}) _ => j.1) ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩
  · intro j₁ _ j₂ _ h
    exact Subtype.ext h
  · intro i hi
    exact ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩
  · intro j _
    rw [map_pow, map_pow, splitLastEquiv_X_ne n hn R j.2]

lemma splitLastEquiv_sumSq (n : ℕ) (hn : 2 ≤ n) (R : Type*) [CommRing R] :
    splitLastEquiv n hn R (sumSq n R) =
      Polynomial.X ^ 2 + Polynomial.C (∑ j : {i : Fin n // i ≠ lastIdx n hn}, X j ^ 2) := by
  rw [sumSq_eq_X_last_sq_add_otherSq n hn R, map_add, map_pow, splitLastEquiv_X_last,
    splitLastEquiv_otherSq]

lemma splitLastEquiv_sumSq_monic (n : ℕ) (hn : 2 ≤ n) (R : Type*) [CommRing R] :
    (splitLastEquiv n hn R (sumSq n R)).Monic := by
  nontriviality R
  rw [splitLastEquiv_sumSq]
  have hX2 : (Polynomial.X ^ 2 :
      Polynomial (MvPolynomial {i : Fin n // i ≠ lastIdx n hn} R)).Monic :=
    Polynomial.monic_X_pow 2
  refine hX2.add_of_left ?_
  rw [Polynomial.degree_X_pow]
  exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)

lemma splitLastEquiv_sumSq_natDegree (n : ℕ) (hn : 2 ≤ n) (R : Type*) [CommRing R] [Nontrivial R] :
    (splitLastEquiv n hn R (sumSq n R)).natDegree = 2 := by
  rw [splitLastEquiv_sumSq]
  have hlt : (Polynomial.C (∑ j : {i : Fin n // i ≠ lastIdx n hn},
      (X j ^ 2 : MvPolynomial {i : Fin n // i ≠ lastIdx n hn} R))).natDegree <
      (Polynomial.X ^ 2 : Polynomial (MvPolynomial {i : Fin n // i ≠ lastIdx n hn} R)).natDegree := by
    rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
    omega
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

/-- Restrict an exponent vector `d : Fin n →₀ ℕ` to `{i // i ≠ lastIdx n hn}`. -/
def restrictExp (n : ℕ) (hn : 2 ≤ n) (d : Fin n →₀ ℕ) :
    {i : Fin n // i ≠ lastIdx n hn} →₀ ℕ :=
  Finsupp.comapDomain Subtype.val d (Subtype.val_injective.injOn)

lemma mapDomain_restrictExp_add_single (n : ℕ) (hn : 2 ≤ n) (d : Fin n →₀ ℕ) :
    Finsupp.mapDomain Subtype.val (restrictExp n hn d) +
      Finsupp.single (lastIdx n hn) (d (lastIdx n hn)) = d := by
  ext i
  by_cases hi : i = lastIdx n hn
  · subst hi
    have hnot : lastIdx n hn ∉ Set.range (Subtype.val : {j : Fin n // j ≠ lastIdx n hn} → Fin n) := by
      rintro ⟨⟨j, hj⟩, h⟩
      exact hj h
    rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ hnot, Finsupp.single_eq_same,
      zero_add]
  · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hi, add_zero]
    have hval : (⟨i, hi⟩ : {j : Fin n // j ≠ lastIdx n hn}).1 = i := rfl
    conv_lhs => rw [← hval]
    rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective, restrictExp,
      Finsupp.comapDomain_apply]

lemma splitLastEquiv_monomial (n : ℕ) (hn : 2 ≤ n) (R : Type*) [CommRing R]
    (d : Fin n →₀ ℕ) (a : R) :
    splitLastEquiv n hn R (monomial d a) =
      Polynomial.monomial (d (lastIdx n hn)) (monomial (restrictExp n hn d) a) := by
  rw [monomial_eq, map_mul, splitLastEquiv_C]
  have hprod : (Finsupp.prod d fun i k => (X i : MvPolynomial (Fin n) R) ^ k) =
      X (lastIdx n hn) ^ d (lastIdx n hn) *
        (Finsupp.prod (restrictExp n hn d) fun j k => (X j.1 : MvPolynomial (Fin n) R) ^ k) := by
    rw [Finsupp.prod, Finsupp.prod]
    by_cases hmem : lastIdx n hn ∈ d.support
    · rw [← Finset.mul_prod_erase d.support _ hmem]
      congr 1
      refine Finset.prod_bij (fun (i : Fin n) hi =>
        (⟨i, (Finset.mem_erase.mp hi).1⟩ : {i : Fin n // i ≠ lastIdx n hn})) ?_ ?_ ?_ ?_
      · intro i hi
        simp [restrictExp, Finsupp.mem_support_iff,
          (Finsupp.mem_support_iff.mp (Finset.mem_erase.mp hi).2)]
      · intro i₁ _ i₂ _ h
        exact congrArg Subtype.val h
      · intro j hj
        refine ⟨j.1, Finset.mem_erase.mpr ⟨j.2, ?_⟩, rfl⟩
        simpa [restrictExp, Finsupp.mem_support_iff] using hj
      · intro i _
        simp [restrictExp]
    · have hd0 : d (lastIdx n hn) = 0 := Finsupp.notMem_support_iff.mp hmem
      rw [hd0, pow_zero, one_mul]
      refine Finset.prod_bij (fun (i : Fin n) hi =>
        (⟨i, fun h => hmem (h ▸ hi)⟩ : {i : Fin n // i ≠ lastIdx n hn})) ?_ ?_ ?_ ?_
      · intro i hi
        simp [restrictExp, Finsupp.mem_support_iff, Finsupp.mem_support_iff.mp hi]
      · intro i₁ _ i₂ _ h
        exact congrArg Subtype.val h
      · intro j hj
        refine ⟨j.1, ?_, rfl⟩
        simpa [restrictExp, Finsupp.mem_support_iff] using hj
      · intro i _
        simp [restrictExp]
  rw [hprod, map_mul, map_pow, splitLastEquiv_X_last, Finsupp.prod, map_prod]
  have hprod2 : (∏ j ∈ (restrictExp n hn d).support,
      splitLastEquiv n hn R ((X j.1 : MvPolynomial (Fin n) R) ^ restrictExp n hn d j)) =
      Polynomial.C (Finsupp.prod (restrictExp n hn d) fun j k =>
        (X j : MvPolynomial {i : Fin n // i ≠ lastIdx n hn} R) ^ k) := by
    rw [Finsupp.prod, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_pow, splitLastEquiv_X_ne n hn R j.2, map_pow]
  rw [hprod2, monomial_eq, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul]
  ring

lemma degreeOf_lastIdx_le_iff (n : ℕ) (hn : 2 ≤ n) {R : Type*} [CommRing R]
    (p : MvPolynomial (Fin n) R) (k : ℕ) :
    MvPolynomial.degreeOf (lastIdx n hn) p ≤ k ↔
      (splitLastEquiv n hn R p).natDegree ≤ k := by
  classical
  rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff, Polynomial.natDegree_le_iff_coeff_eq_zero]
  have hnot : lastIdx n hn ∉ Set.range (Subtype.val : {j : Fin n // j ≠ lastIdx n hn} → Fin n) := by
    rintro ⟨⟨j, hj⟩, h⟩
    exact hj h
  have hcoeff : ∀ (m : ℕ) (d' : {i : Fin n // i ≠ lastIdx n hn} →₀ ℕ),
      ((splitLastEquiv n hn R p).coeff m).coeff d' =
        p.coeff (d'.mapDomain Subtype.val + Finsupp.single (lastIdx n hn) m) := by
    intro m d'
    induction p using MvPolynomial.induction_on' with
    | monomial d a =>
        rw [splitLastEquiv_monomial, Polynomial.coeff_monomial, Finsupp.single_apply]
        by_cases hm : d (lastIdx n hn) = m
        · subst hm
          simp only [↓reduceIte, MvPolynomial.coeff_monomial]
          have heq : restrictExp n hn d = d' ↔
              d = d'.mapDomain Subtype.val + Finsupp.single (lastIdx n hn) (d (lastIdx n hn)) := by
            constructor
            · rintro rfl
              exact (mapDomain_restrictExp_add_single n hn d).symm
            · intro hd
              ext j
              rw [restrictExp, Finsupp.comapDomain_apply, hd, Finsupp.add_apply,
                Finsupp.single_eq_of_ne j.2, add_zero,
                Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
          split_ifs with h1 h2 h2
          · rfl
          · exact absurd (heq.mp h1) h2
          · exact absurd (heq.mpr h2) h1
          · rfl
        · have hne : d ≠ d'.mapDomain Subtype.val + Finsupp.single (lastIdx n hn) m := by
            intro hd
            apply hm
            have hval := congrArg (fun f => f (lastIdx n hn)) hd
            rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ hnot,
              Finsupp.single_eq_same, zero_add] at hval
            exact hval
          rw [MvPolynomial.coeff_monomial]
          simp only [hm, hne, ↓reduceIte]
          rfl
    | add p q hp hq =>
        simp [hp, hq]
  constructor
  · intro h m hm
    ext d'
    rw [hcoeff m d']
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    by_contra hne
    have hmem : d'.mapDomain Subtype.val + Finsupp.single (lastIdx n hn) m ∈ p.support :=
      MvPolynomial.mem_support_iff.mpr hne
    have hle := h _ hmem
    have hval : (d'.mapDomain Subtype.val + Finsupp.single (lastIdx n hn) m) (lastIdx n hn) = m := by
      rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ hnot,
        Finsupp.single_eq_same, zero_add]
    omega
  · intro h d hd
    by_contra hgt
    push Not at hgt
    have hm0 := h (d (lastIdx n hn)) hgt
    have hc := congrArg (fun q => q.coeff (restrictExp n hn d)) hm0
    rw [hcoeff, mapDomain_restrictExp_add_single] at hc
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hc
    exact MvPolynomial.mem_support_iff.mp hd hc

/-- The replacement polynomial `s - ∑_{i ≠ n - 1} z_i²` used in reducing `z_{n-1}²`. -/
def subQuad (n : ℕ) (hn : 2 ≤ n) (R : Type*) [CommRing R] :
    Polynomial (MvPolynomial (Fin n) R) :=
  Polynomial.X - Polynomial.C (otherSq n hn R)

lemma aeval_sumSq_subQuad (n : ℕ) (hn : 2 ≤ n) (R : Type*) [CommRing R] :
    Polynomial.aeval (sumSq n R) (subQuad n hn R) = X (lastIdx n hn) ^ 2 := by
  rw [subQuad, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  change sumSq n R - otherSq n hn R = X (lastIdx n hn) ^ 2
  rw [sumSq_eq_X_last_sq_add_otherSq n hn R]
  ring

/-- Monomial reduction replacing `z_{n-1}^{2q + r}` (`r ∈ {0, 1}`) by `z_{n-1}^r (s - otherSq)^q`. -/
def reduceMonomial (n : ℕ) (hn : 2 ≤ n) {R : Type*} [CommRing R]
    (d : Fin n →₀ ℕ) (a : R) : Polynomial (MvPolynomial (Fin n) R) :=
  Polynomial.C
    (monomial (d.erase (lastIdx n hn) + Finsupp.single (lastIdx n hn) (d (lastIdx n hn) % 2)) a) *
    (subQuad n hn R) ^ (d (lastIdx n hn) / 2)

/-- Reduction of `v ∈ R[z₀, …, z_{n-1}]` modulo `S = ∑ z_i²` (`\eqref{avybc:reduction}` for `X = z`). -/
def reduceS (n : ℕ) (hn : 2 ≤ n) {R : Type*} [CommRing R]
    (v : MvPolynomial (Fin n) R) : Polynomial (MvPolynomial (Fin n) R) :=
  ∑ d ∈ v.support, reduceMonomial n hn d (v.coeff d)

lemma aeval_sumSq_reduceMonomial (n : ℕ) (hn : 2 ≤ n) {R : Type*} [CommRing R]
    (d : Fin n →₀ ℕ) (a : R) :
    Polynomial.aeval (sumSq n R) (reduceMonomial n hn d a) = monomial d a := by
  rw [reduceMonomial, map_mul, Polynomial.aeval_C, map_pow, aeval_sumSq_subQuad n hn R,
    ← pow_mul, X_pow_eq_monomial]
  change monomial (d.erase (lastIdx n hn) + Finsupp.single (lastIdx n hn) (d (lastIdx n hn) % 2)) a *
      monomial (Finsupp.single (lastIdx n hn) (2 * (d (lastIdx n hn) / 2))) 1 = monomial d a
  rw [MvPolynomial.monomial_mul_monomial, mul_one]
  refine congrArg (fun e => monomial e a) ?_
  ext i
  by_cases hi : i = lastIdx n hn
  · subst hi
    simp only [Finsupp.add_apply, Finsupp.erase_same, Finsupp.single_eq_same, zero_add]
    exact Nat.mod_add_div (d (lastIdx n hn)) 2
  · simp [Finsupp.erase_ne hi, Finsupp.single_eq_of_ne hi]

lemma aeval_sumSq_reduceS (n : ℕ) (hn : 2 ≤ n) {R : Type*} [CommRing R]
    (v : MvPolynomial (Fin n) R) :
    Polynomial.aeval (sumSq n R) (reduceS n hn v) = v := by
  rw [reduceS, map_sum]
  calc
    ∑ d ∈ v.support, Polynomial.aeval (sumSq n R) (reduceMonomial n hn d (v.coeff d))
        = ∑ d ∈ v.support, monomial d (v.coeff d) :=
          Finset.sum_congr rfl fun d _ => aeval_sumSq_reduceMonomial n hn d (v.coeff d)
    _ = v := v.as_sum.symm

lemma degreeOf_lastIdx_otherSq (n : ℕ) (hn : 2 ≤ n) (R : Type*) [CommRing R] :
    MvPolynomial.degreeOf (lastIdx n hn) (otherSq n hn R) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [degreeOf_lastIdx_le_iff, splitLastEquiv_otherSq, Polynomial.natDegree_C]

private lemma subQuad_pow_succ (n : ℕ) (hn : 2 ≤ n) (R : Type*) [CommRing R] (q : ℕ) :
    (subQuad n hn R) ^ (q + 1) =
      (subQuad n hn R) ^ q * Polynomial.X - (subQuad n hn R) ^ q * Polynomial.C (otherSq n hn R) := by
  rw [pow_succ]
  conv_lhs => arg 2; rw [subQuad]
  rw [mul_sub]

lemma degreeOf_lastIdx_subQuad_pow_coeff (n : ℕ) (hn : 2 ≤ n) (R : Type*) [CommRing R] :
    ∀ q j : ℕ, MvPolynomial.degreeOf (lastIdx n hn) (((subQuad n hn R) ^ q).coeff j) = 0
  | 0, j => by
      rw [pow_zero, Polynomial.coeff_one]
      split_ifs <;> simp
  | q + 1, j => by
      apply Nat.eq_zero_of_le_zero
      rw [subQuad_pow_succ, Polynomial.coeff_sub, Polynomial.coeff_mul_C]
      refine le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le ?_ ?_)
      · cases j with
        | zero => simp
        | succ j' =>
            rw [Polynomial.coeff_mul_X, degreeOf_lastIdx_subQuad_pow_coeff n hn R q j']
      · refine le_trans (MvPolynomial.degreeOf_mul_le _ _ _) ?_
        rw [degreeOf_lastIdx_subQuad_pow_coeff n hn R q j, degreeOf_lastIdx_otherSq n hn R]

lemma degreeOf_lastIdx_reduceS_coeff (n : ℕ) (hn : 2 ≤ n) {R : Type*} [CommRing R]
    (v : MvPolynomial (Fin n) R) (j : ℕ) :
    MvPolynomial.degreeOf (lastIdx n hn) ((reduceS n hn v).coeff j) ≤ 1 := by
  classical
  rw [reduceS, poly_sum_coeff]
  induction v.support using Finset.induction with
  | empty => simp
  | @insert d s hd ih =>
      rw [Finset.sum_insert hd]
      refine le_trans (MvPolynomial.degreeOf_add_le _ _ _) (max_le ?_ ih)
      rw [reduceMonomial, Polynomial.coeff_C_mul]
      refine le_trans (MvPolynomial.degreeOf_mul_le _ _ _) ?_
      rw [degreeOf_lastIdx_subQuad_pow_coeff n hn R (d (lastIdx n hn) / 2) j, add_zero]
      refine le_trans (degreeOf_monomial_le_self _ _ _) ?_
      simp only [Finsupp.add_apply, Finsupp.erase_same, Finsupp.single_eq_same, zero_add]
      omega

lemma isHomogeneous_otherSq (n : ℕ) (hn : 2 ≤ n) (R : Type*) [CommRing R] :
    (otherSq n hn R).IsHomogeneous 2 := by
  rw [otherSq]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
  simpa using (MvPolynomial.isHomogeneous_X R i).pow 2

lemma isHomogeneous_subQuad_pow_coeff (n : ℕ) (hn : 2 ≤ n) (R : Type*) [CommRing R] :
    ∀ q j : ℕ,
      (j ≤ q → (((subQuad n hn R) ^ q).coeff j).IsHomogeneous (2 * (q - j))) ∧
      (q < j → ((subQuad n hn R) ^ q).coeff j = 0)
  | 0, j => by
      constructor
      · intro hj
        have hj0 : j = 0 := by omega
        subst hj0
        simpa using MvPolynomial.isHomogeneous_one (Fin n) R
      · intro hj
        have hne : j ≠ 0 := by omega
        simp [Polynomial.coeff_one, hne]
  | q + 1, j => by
      rw [subQuad_pow_succ, Polynomial.coeff_sub, Polynomial.coeff_mul_C]
      cases j with
      | zero =>
          rw [Polynomial.coeff_mul_X_zero, zero_sub]
          constructor
          · intro _
            have h1 := (isHomogeneous_subQuad_pow_coeff n hn R q 0).1 (Nat.zero_le q)
            have hmul := h1.mul (isHomogeneous_otherSq n hn R)
            have hdeg : 2 * (q - 0) + 2 = 2 * (q + 1 - 0) := by omega
            rw [hdeg] at hmul
            exact hmul.neg
          · intro hj; omega
      | succ j' =>
          rw [Polynomial.coeff_mul_X]
          constructor
          · intro hj
            by_cases hle : j' + 1 ≤ q
            · have h1 := (isHomogeneous_subQuad_pow_coeff n hn R q j').1 (by omega)
              have h2 := (isHomogeneous_subQuad_pow_coeff n hn R q (j' + 1)).1 hle
              have hmul := h2.mul (isHomogeneous_otherSq n hn R)
              have hd1 : 2 * (q - j') = 2 * (q + 1 - (j' + 1)) := by omega
              have hd2 : 2 * (q - (j' + 1)) + 2 = 2 * (q + 1 - (j' + 1)) := by omega
              rw [hd1] at h1
              rw [hd2] at hmul
              exact h1.sub hmul
            · have h2 := (isHomogeneous_subQuad_pow_coeff n hn R q (j' + 1)).2 (by omega)
              rw [h2, zero_mul, sub_zero]
              have h1 := (isHomogeneous_subQuad_pow_coeff n hn R q j').1 (by omega)
              have hd1 : 2 * (q - j') = 2 * (q + 1 - (j' + 1)) := by omega
              rwa [hd1] at h1
          · intro hj
            rw [(isHomogeneous_subQuad_pow_coeff n hn R q j').2 (by omega),
              (isHomogeneous_subQuad_pow_coeff n hn R q (j' + 1)).2 (by omega), zero_mul, sub_zero]

lemma reduceMonomial_isHomogeneous_coeff (n : ℕ) (hn : 2 ≤ n) {R : Type*} [CommRing R]
    (d : Fin n →₀ ℕ) (a : R) (k : ℕ) (hk : d.sum (fun _ e => e) = k) (j : ℕ) :
    (2 * j ≤ k → ((reduceMonomial n hn d a).coeff j).IsHomogeneous (k - 2 * j)) ∧
    (k < 2 * j → (reduceMonomial n hn d a).coeff j = 0) := by
  let d' : Fin n →₀ ℕ := d.erase (lastIdx n hn) + Finsupp.single (lastIdx n hn) (d (lastIdx n hn) % 2)
  have hsplit : d' + Finsupp.single (lastIdx n hn) (2 * (d (lastIdx n hn) / 2)) = d := by
    ext i
    by_cases hi : i = lastIdx n hn
    · subst hi
      simp only [d', Finsupp.add_apply, Finsupp.erase_same, Finsupp.single_eq_same, zero_add]
      exact Nat.mod_add_div (d (lastIdx n hn)) 2
    · simp only [d', Finsupp.add_apply, Finsupp.erase_ne hi, Finsupp.single_eq_of_ne hi, add_zero]
  have hsum_d' : d'.sum (fun _ e => e) + 2 * (d (lastIdx n hn) / 2) = k := by
    calc
      d'.sum (fun _ e => e) + 2 * (d (lastIdx n hn) / 2)
          = d'.sum (fun _ e => e) +
              (Finsupp.single (lastIdx n hn) (2 * (d (lastIdx n hn) / 2))).sum (fun _ e => e) := by
            rw [Finsupp.sum_single_index rfl]
      _ = (d' + Finsupp.single (lastIdx n hn) (2 * (d (lastIdx n hn) / 2))).sum (fun _ e => e) :=
            (Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)).symm
      _ = d.sum (fun _ e => e) := by rw [hsplit]
      _ = k := hk
  rw [reduceMonomial, Polynomial.coeff_C_mul]
  change (2 * j ≤ k → (monomial d' a * ((subQuad n hn R) ^ (d (lastIdx n hn) / 2)).coeff j).IsHomogeneous (k - 2 * j)) ∧
    (k < 2 * j → monomial d' a * ((subQuad n hn R) ^ (d (lastIdx n hn) / 2)).coeff j = 0)
  constructor
  · intro hj
    by_cases hjq : j ≤ d (lastIdx n hn) / 2
    · have hm : (monomial d' a).IsHomogeneous (d'.sum fun _ e => e) := by
        intro m hm'
        have hmd : m = d' := by
          by_contra hne
          rw [MvPolynomial.coeff_monomial] at hm'
          exact hm' (by simp [Ne.symm hne])
        subst hmd
        exact weight_one_eq_sum d'
      have hq := (isHomogeneous_subQuad_pow_coeff n hn R (d (lastIdx n hn) / 2) j).1 hjq
      have hmul := hm.mul hq
      have hdeg : d'.sum (fun _ e => e) + 2 * (d (lastIdx n hn) / 2 - j) = k - 2 * j := by omega
      rwa [hdeg] at hmul
    · rw [(isHomogeneous_subQuad_pow_coeff n hn R (d (lastIdx n hn) / 2) j).2 (by omega), mul_zero]
      exact MvPolynomial.isHomogeneous_zero (Fin n) R (k - 2 * j)
  · intro hj
    have hq : d (lastIdx n hn) / 2 < j := by omega
    rw [(isHomogeneous_subQuad_pow_coeff n hn R (d (lastIdx n hn) / 2) j).2 hq, mul_zero]

lemma reduceS_isHomogeneous_coeff (n : ℕ) (hn : 2 ≤ n) {R : Type*} [CommRing R]
    {v : MvPolynomial (Fin n) R} {k : ℕ} (hv : v.IsHomogeneous k) (j : ℕ) :
    (2 * j ≤ k → ((reduceS n hn v).coeff j).IsHomogeneous (k - 2 * j)) ∧
    (k < 2 * j → (reduceS n hn v).coeff j = 0) := by
  rw [reduceS, poly_sum_coeff]
  constructor
  · intro hj
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd => ?_
    exact (reduceMonomial_isHomogeneous_coeff n hn d (v.coeff d) k
      (isHomogeneous_sum_eq hv hd) j).1 hj
  · intro hj
    refine Finset.sum_eq_zero fun d hd => ?_
    exact (reduceMonomial_isHomogeneous_coeff n hn d (v.coeff d) k
      (isHomogeneous_sum_eq hv hd) j).2 hj

private lemma poly_eval_monic_quad_ne_zero {A : Type*} [CommRing A]
    {S : Polynomial A} (hSmon : S.Monic) (hSdeg : S.natDegree = 2)
    {B : Polynomial (Polynomial A)} (hBne : B ≠ 0) (hBdeg : ∀ j, (B.coeff j).natDegree ≤ 1) :
    Polynomial.aeval S B ≠ 0 := by
  set d := B.natDegree
  have hBd : B.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hBne
  have hsum : Polynomial.aeval S B =
      (∑ j ∈ Finset.range d, B.coeff j * S ^ j) + B.coeff d * S ^ d := by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ]
    rfl
  rw [hsum]
  have hSdmon : (S ^ d).Monic := hSmon.pow d
  have hSddeg : (S ^ d).natDegree = 2 * d := by
    rw [hSmon.natDegree_pow, hSdeg, mul_comm]
  have htop_ne : B.coeff d * S ^ d ≠ 0 := by
    rw [mul_comm]
    exact hSdmon.mul_right_ne_zero hBd
  by_cases hd0 : d = 0
  · rw [hd0] at hBd ⊢
    simpa using hBd
  · have htop_deg : (B.coeff d * S ^ d).natDegree = (B.coeff d).natDegree + 2 * d := by
      rw [mul_comm, hSdmon.natDegree_mul' hBd, hSddeg, add_comm]
    have hpos : 0 < (B.coeff d * S ^ d).natDegree := by omega
    have hlow_deg : (∑ j ∈ Finset.range d, B.coeff j * S ^ j).natDegree <
        (B.coeff d * S ^ d).natDegree := by
      refine natDegree_sum_lt_of_forall_lt _ _ hpos fun j hj => ?_
      have hjd : j < d := Finset.mem_range.mp hj
      have hSj : (S ^ j).natDegree = 2 * j := by rw [hSmon.natDegree_pow, hSdeg, mul_comm]
      calc
        (B.coeff j * S ^ j).natDegree ≤ (B.coeff j).natDegree + (S ^ j).natDegree :=
          Polynomial.natDegree_mul_le
        _ ≤ 1 + 2 * j := by have := hBdeg j; omega
        _ < (B.coeff d).natDegree + 2 * d := by omega
        _ = (B.coeff d * S ^ d).natDegree := htop_deg.symm
    intro hadd
    have hdeg_add := Polynomial.natDegree_add_eq_right_of_natDegree_lt hlow_deg
    rw [hadd, Polynomial.natDegree_zero] at hdeg_add
    omega

/-- Uniqueness of the expansion `v = A(z, S)` with `degreeOf (n - 1) (A.coeff j) ≤ 1`. -/
theorem reduceS_unique (n : ℕ) (hn : 2 ≤ n) {R : Type*} [CommRing R] [Nontrivial R]
    {v : MvPolynomial (Fin n) R} {A : Polynomial (MvPolynomial (Fin n) R)}
    (hdeg : ∀ j, MvPolynomial.degreeOf (lastIdx n hn) (A.coeff j) ≤ 1)
    (heval : Polynomial.aeval (sumSq n R) A = v) :
    A = reduceS n hn v := by
  suffices hzero : ∀ B : Polynomial (MvPolynomial (Fin n) R),
      (∀ j, MvPolynomial.degreeOf (lastIdx n hn) (B.coeff j) ≤ 1) →
      Polynomial.aeval (sumSq n R) B = 0 → B = 0 by
    have hsub := hzero (A - reduceS n hn v)
      (fun j => by
        rw [Polynomial.coeff_sub]
        exact le_trans (MvPolynomial.degreeOf_sub_le _ _ _)
          (max_le (hdeg j) (degreeOf_lastIdx_reduceS_coeff n hn v j)))
      (by rw [map_sub, heval, aeval_sumSq_reduceS n hn v, sub_self])
    exact sub_eq_zero.mp hsub
  intro B hBdeg hB0
  by_contra hBne
  let e := (splitLastEquiv n hn R).toRingHom
  have hBmap_ne : B.map e ≠ 0 := by
    intro h0
    apply hBne
    refine poly_ext fun j => ?_
    have hj := congrArg (fun P => P.coeff j) h0
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hj
    rw [Polynomial.coeff_zero]
    exact (splitLastEquiv n hn R).injective (hj.trans (map_zero (splitLastEquiv n hn R)).symm)
  have hBmap_deg : ∀ j, ((B.map e).coeff j).natDegree ≤ 1 := by
    intro j
    rw [Polynomial.coeff_map]
    exact (degreeOf_lastIdx_le_iff n hn (B.coeff j) 1).mp (hBdeg j)
  have heval_map : Polynomial.aeval (e (sumSq n R)) (B.map e) = e (Polynomial.aeval (sumSq n R) B) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.aeval_def, Polynomial.hom_eval₂]
    rfl
  have hne : Polynomial.aeval (e (sumSq n R)) (B.map e) ≠ 0 :=
    poly_eval_monic_quad_ne_zero
      (splitLastEquiv_sumSq_monic n hn R) (splitLastEquiv_sumSq_natDegree n hn R) hBmap_ne hBmap_deg
  rw [heval_map, hB0, map_zero] at hne
  exact hne rfl

lemma reduceS_add (n : ℕ) (hn : 2 ≤ n) {R : Type*} [CommRing R] [Nontrivial R]
    (u v : MvPolynomial (Fin n) R) :
    reduceS n hn (u + v) = reduceS n hn u + reduceS n hn v := by
  symm
  refine reduceS_unique n hn (fun j => ?_) ?_
  · rw [Polynomial.coeff_add]
    exact le_trans (MvPolynomial.degreeOf_add_le _ _ _)
      (max_le (degreeOf_lastIdx_reduceS_coeff n hn u j) (degreeOf_lastIdx_reduceS_coeff n hn v j))
  · rw [map_add, aeval_sumSq_reduceS, aeval_sumSq_reduceS]

lemma reduceS_zero (n : ℕ) (hn : 2 ≤ n) {R : Type*} [CommRing R] [Nontrivial R] :
    reduceS n hn (0 : MvPolynomial (Fin n) R) = 0 := by
  symm
  exact reduceS_unique n hn (fun j => by simp) (by simp)

lemma reduceS_sum (n : ℕ) (hn : 2 ≤ n) {R : Type*} [CommRing R] [Nontrivial R]
    {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n) R) :
    reduceS n hn (∑ i ∈ s, f i) = ∑ i ∈ s, reduceS n hn (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [reduceS_zero]
  | @insert a s ha ih => simp [Finset.sum_insert ha, reduceS_add, ih]

lemma reduceS_sumSq_pow_mul (n : ℕ) (hn : 2 ≤ n) {R : Type*} [CommRing R] [Nontrivial R]
    (k : ℕ) {f : MvPolynomial (Fin n) R} (hf : MvPolynomial.degreeOf (lastIdx n hn) f ≤ 1) :
    reduceS n hn (sumSq n R ^ k * f) = Polynomial.monomial k f := by
  symm
  refine reduceS_unique n hn (fun j => ?_) ?_
  · rw [Polynomial.coeff_monomial, Finsupp.single_apply]
    split_ifs <;> simp [hf]
  · rw [Polynomial.aeval_monomial]
    change f * sumSq n R ^ k = sumSq n R ^ k * f
    rw [mul_comm]

lemma reduceS_C_mul_sumSq_pow (n : ℕ) (hn : 2 ≤ n) {R : Type*} [CommRing R] [Nontrivial R]
    (c : R) (k : ℕ) :
    reduceS n hn (C c * sumSq n R ^ k) = Polynomial.monomial k (C c) := by
  rw [mul_comm]
  exact reduceS_sumSq_pow_mul n hn k (by simp)

lemma homogeneousComponent_reduceS_coeff (n : ℕ) (hn : 2 ≤ n) {R : Type*} [CommRing R] [Nontrivial R]
    (v : MvPolynomial (Fin n) R) (j b : ℕ) :
    MvPolynomial.homogeneousComponent b ((reduceS n hn v).coeff j) =
      (reduceS n hn (MvPolynomial.homogeneousComponent (2 * j + b) v)).coeff j := by
  have hv := eq_sum_homogeneousComponent_of_totalDegree_le v (le_max_left v.totalDegree (2 * j + b))
  conv_lhs => rw [hv]
  rw [reduceS_sum, poly_sum_coeff, map_sum]
  rw [Finset.sum_eq_single (2 * j + b)]
  · have hhom := (reduceS_isHomogeneous_coeff n hn
      (MvPolynomial.homogeneousComponent_isHomogeneous (2 * j + b) v) j).1 (by omega)
    have hsub : 2 * j + b - 2 * j = b := by omega
    rw [hsub] at hhom
    exact MvPolynomial.homogeneousComponent_eq_self hhom
  · intro k _ hk
    by_cases h2j : 2 * j ≤ k
    · have hhom := (reduceS_isHomogeneous_coeff n hn
        (MvPolynomial.homogeneousComponent_isHomogeneous k v) j).1 h2j
      rw [MvPolynomial.homogeneousComponent_of_mem hhom]
      have hne : b ≠ k - 2 * j := by omega
      simp [hne]
    · rw [(reduceS_isHomogeneous_coeff n hn
        (MvPolynomial.homogeneousComponent_isHomogeneous k v) j).2 (by omega), map_zero]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right _ _))) hnot

lemma degreeOf_homogeneousComponent_le {σ R : Type*} [CommRing R] (i : σ) (b : ℕ)
    (p : MvPolynomial σ R) :
    MvPolynomial.degreeOf i (MvPolynomial.homogeneousComponent b p) ≤ MvPolynomial.degreeOf i p := by
  classical
  rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
  refine Finset.sup_le fun d hd => ?_
  have hd' : d ∈ p.support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hd
    split_ifs at hd with h
    · exact MvPolynomial.mem_support_iff.mpr hd
    · exact absurd rfl hd
  exact Finset.le_sup (f := fun s : σ →₀ ℕ => s i) hd'

lemma eq_aeval_sumSq_of_all_pos_deg_zero (n : ℕ) (hn : 2 ≤ n) {R : Type*} [CommRing R]
    {v : MvPolynomial (Fin n) R}
    (hpos : ∀ j b, 0 < b → MvPolynomial.homogeneousComponent b ((reduceS n hn v).coeff j) = 0) :
    ∃ P : Polynomial R, v = Polynomial.aeval (sumSq n R) P := by
  let A := reduceS n hn v
  let P : Polynomial R := ∑ j ∈ A.support, Polynomial.monomial j (MvPolynomial.constantCoeff (A.coeff j))
  refine ⟨P, ?_⟩
  have hA_eq : A = P.map C := by
    refine poly_ext fun j => ?_
    rw [Polynomial.coeff_map]
    have hPcoeff : P.coeff j = MvPolynomial.constantCoeff (A.coeff j) := by
      rw [poly_sum_coeff]
      by_cases hj : j ∈ A.support
      · rw [Finset.sum_eq_single j]
        · rw [Polynomial.coeff_monomial, Finsupp.single_eq_same]
        · intro k _ hkj
          rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (Ne.symm hkj)]
        · intro h; exact absurd hj h
      · rw [Finset.sum_eq_zero]
        · rw [Polynomial.notMem_support_iff.mp hj, map_zero]
        · intro k hk
          have hkj : k ≠ j := fun h => hj (h ▸ hk)
          rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (Ne.symm hkj)]
    rw [hPcoeff]
    have h0 : A.coeff j = MvPolynomial.homogeneousComponent 0 (A.coeff j) := by
      conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent (A.coeff j)]
      rw [Finset.sum_eq_single 0]
      · intro b _ hb
        exact hpos j b (Nat.pos_of_ne_zero hb)
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) hnot
    rw [h0, MvPolynomial.homogeneousComponent_zero]
    simp [MvPolynomial.constantCoeff_C]
  rw [← aeval_sumSq_reduceS n hn v]
  change Polynomial.aeval (sumSq n R) A = Polynomial.aeval (sumSq n R) P
  rw [hA_eq, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.aeval_def]
  rfl

lemma ofRealPoly_sumSq (n : ℕ) : ofRealPoly (sumSq n ℝ) = sumSq n ℂ := by
  simp [sumSq, map_sum, map_pow]

lemma reduceS_ofRealPoly (n : ℕ) (hn : 2 ≤ n) (v : MvPolynomial (Fin n) ℝ) :
    reduceS n hn (ofRealPoly v) = (reduceS n hn v).map ofRealPoly := by
  symm
  refine reduceS_unique n hn (fun j => ?_) ?_
  · rw [Polynomial.coeff_map]
    have hle : MvPolynomial.degreeOf (lastIdx n hn) (ofRealPoly ((reduceS n hn v).coeff j)) ≤
        MvPolynomial.degreeOf (lastIdx n hn) ((reduceS n hn v).coeff j) := by
      classical
      rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
      refine Finset.sup_le fun d hd => ?_
      have hd' : d ∈ ((reduceS n hn v).coeff j).support := by
        rw [MvPolynomial.mem_support_iff, ofRealPoly, MvPolynomial.coeff_map] at hd
        exact MvPolynomial.mem_support_iff.mpr fun h0 => hd (by simp [h0])
      exact Finset.le_sup (f := fun s : Fin n →₀ ℕ => s (lastIdx n hn)) hd'
    exact le_trans hle (degreeOf_lastIdx_reduceS_coeff n hn v j)
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← ofRealPoly_sumSq n]
    have hcomp : (algebraMap (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ)).comp ofRealPoly =
        ofRealPoly.comp (algebraMap (MvPolynomial (Fin n) ℝ) (MvPolynomial (Fin n) ℝ)) := rfl
    rw [hcomp, ← Polynomial.hom_eval₂]
    exact congrArg ofRealPoly (aeval_sumSq_reduceS n hn v)

end ReductionModS

/-! ### Section 2: Cone nonvanishing -/

section ConeNonvanishing

/-- Reindexing `{i : Fin n // i ≠ lastIdx n hn} ≃ Fin (n - 1)`. -/
def subtypeNeLastEquiv (n : ℕ) (hn : 2 ≤ n) :
    {i : Fin n // i ≠ lastIdx n hn} ≃ Fin (n - 1) where
  toFun j := ⟨j.1.val, by
    have hlt := j.1.isLt
    have hne : j.1.val ≠ n - 1 := fun h => j.2 (Fin.ext h)
    omega⟩
  invFun k := ⟨⟨k.val, by omega⟩, fun h => by
    have := congrArg Fin.val h
    dsimp [lastIdx] at this
    omega⟩
  left_inv j := by ext; rfl
  right_inv k := by ext; rfl

/-- **Cone nonvanishing**: If `P ∈ ℂ[z₀, …, z_{n-1}]` (`n ≥ 2`) is nonzero and has degree at most `1`
in `z_{n-1}`, there exists a nonzero null vector `ξ ∈ ℂⁿ` (`ξ · ξ = 0`) with `P(ξ) ≠ 0`. -/
theorem exists_null_eval_ne_zero {n : ℕ} (hn : 2 ≤ n)
    {P : MvPolynomial (Fin n) ℂ} (hP : P ≠ 0)
    (hdeg : MvPolynomial.degreeOf (lastIdx n hn) P ≤ 1) :
    ∃ ξ : Fin n → ℂ, ξ ≠ 0 ∧ cdotC ξ ξ = 0 ∧ MvPolynomial.eval ξ P ≠ 0 := by
  let q := splitLastEquiv n hn ℂ P
  have hqdeg : q.natDegree ≤ 1 := (degreeOf_lastIdx_le_iff n hn P 1).mp hdeg
  have hqne : q ≠ 0 := fun h => hP ((splitLastEquiv n hn ℂ).injective (by simpa [q] using h))
  let B := q.coeff 0
  let C₀ := q.coeff 1
  have hq_eq : q = Polynomial.C B + Polynomial.C C₀ * Polynomial.X := by
    refine poly_ext fun k => ?_
    rcases k with _ | _ | k
    · simp [B]
    · simp [C₀]
    · rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  have hBC : B ≠ 0 ∨ C₀ ≠ 0 := by
    by_contra h
    push Not at h
    apply hqne
    rw [hq_eq, h.1, h.2]
    simp
  let eFin := subtypeNeLastEquiv n hn
  let j₀ : {i : Fin n // i ≠ lastIdx n hn} := ⟨⟨0, by omega⟩, fun h => by
    have := congrArg Fin.val h
    dsimp [lastIdx] at this
    omega⟩
  have hex_x' : ∃ x' : {i : Fin n // i ≠ lastIdx n hn} → ℝ,
      x' ≠ 0 ∧ (MvPolynomial.eval (fun j => (x' j : ℂ)) B ≠ 0 ∨
        MvPolynomial.eval (fun j => (x' j : ℂ)) C₀ ≠ 0) := by
    have hstep : ∀ Q : MvPolynomial {i : Fin n // i ≠ lastIdx n hn} ℂ, Q ≠ 0 →
        ∃ x' : {i : Fin n // i ≠ lastIdx n hn} → ℝ,
          x' ≠ 0 ∧ MvPolynomial.eval (fun j => (x' j : ℂ)) Q ≠ 0 := by
      intro Q hQ
      have hXQ : (X j₀ : MvPolynomial {i : Fin n // i ≠ lastIdx n hn} ℂ) * Q ≠ 0 :=
        mul_ne_zero (MvPolynomial.X_ne_zero j₀) hQ
      let Q' : MvPolynomial (Fin (n - 1)) ℂ := MvPolynomial.rename eFin (X j₀ * Q)
      have hQ' : Q' ≠ 0 := fun h => hXQ ((MvPolynomial.renameEquiv ℂ eFin).injective (by
        simpa [Q'] using h))
      obtain ⟨y, hy⟩ := LewisContact.exists_eval_real_ne_zero hQ'
      have heval_Q' : MvPolynomial.eval (fun k => (y k : ℂ)) Q' =
          (y (eFin j₀) : ℂ) * MvPolynomial.eval (fun j => (y (eFin j) : ℂ)) Q := by
        simp [Q', MvPolynomial.eval_rename, Function.comp_def]
      refine ⟨fun j => y (eFin j), ?_, ?_⟩
      · intro hx0
        apply hy
        rw [heval_Q']
        have := congrFun hx0 j₀
        simp [this]
      · intro hQ0
        apply hy
        rw [heval_Q', hQ0, mul_zero]
    rcases hBC with hB | hC
    · obtain ⟨x', hx', hBx⟩ := hstep B hB
      exact ⟨x', hx', Or.inl hBx⟩
    · obtain ⟨x', hx', hCx⟩ := hstep C₀ hC
      exact ⟨x', hx', Or.inr hCx⟩
  obtain ⟨x', hx', hval⟩ := hex_x'
  let ssq : ℝ := ∑ j : {i : Fin n // i ≠ lastIdx n hn}, (x' j) ^ 2
  have hssq_pos : 0 < ssq := by
    have hne : ∃ j, x' j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx' (funext hall)
    rcases hne with ⟨j₁, hj₁⟩
    exact Finset.sum_pos' (fun j _ => sq_nonneg (x' j))
      ⟨j₁, Finset.mem_univ j₁, sq_pos_of_ne_zero hj₁⟩
  let r : ℝ := Real.sqrt ssq
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hssq_pos
  have hr_sq : r ^ 2 = ssq := Real.sq_sqrt (le_of_lt hssq_pos)
  let mkXi : ℂ → (Fin n → ℂ) := fun w i =>
    if h : i = lastIdx n hn then w else (x' ⟨i, h⟩ : ℂ)
  have heval_mkXi : ∀ w : ℂ, MvPolynomial.eval (mkXi w) P =
      MvPolynomial.eval (fun j => (x' j : ℂ)) B +
        MvPolynomial.eval (fun j => (x' j : ℂ)) C₀ * w := by
    intro w
    have hsplit : ∀ R_p : MvPolynomial (Fin n) ℂ,
        MvPolynomial.eval (mkXi w) R_p =
          Polynomial.eval w ((splitLastEquiv n hn ℂ R_p).map
            (MvPolynomial.eval (fun j => (x' j : ℂ)))) := by
      intro R_p
      induction R_p using MvPolynomial.induction_on with
      | C c =>
          rw [splitLastEquiv_C, Polynomial.map_C, Polynomial.eval_C,
            MvPolynomial.eval_C, MvPolynomial.eval_C]
      | add p₁ p₂ hp₁ hp₂ =>
          simp [map_add, Polynomial.eval_add, hp₁, hp₂]
      | mul_X p₁ i hp₁ =>
          rw [map_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp₁]
          congr 1
          by_cases hi : i = lastIdx n hn
          · subst hi
            rw [splitLastEquiv_X_last]
            simp [mkXi]
          · rw [splitLastEquiv_X_ne n hn ℂ hi]
            simp [mkXi, hi]
    rw [hsplit P]
    change Polynomial.eval w (q.map (MvPolynomial.eval (fun j => (x' j : ℂ)))) = _
    rw [hq_eq]
    simp
  have hcdot_mkXi : ∀ w : ℂ, cdotC (mkXi w) (mkXi w) = w ^ 2 + (ssq : ℂ) := by
    intro w
    rw [cdotC, ← Finset.add_sum_erase _ _ (Finset.mem_univ (lastIdx n hn))]
    congr 1
    · simp [mkXi, sq]
    · rw [show (ssq : ℂ) = ∑ j : {i : Fin n // i ≠ lastIdx n hn}, ((x' j : ℂ) ^ 2) by
        simp [ssq]]
      symm
      refine Finset.sum_bij (fun (j : {i : Fin n // i ≠ lastIdx n hn}) _ => j.1) ?_ ?_ ?_ ?_
      · intro j _
        exact Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩
      · intro j₁ _ j₂ _ h
        exact Subtype.ext h
      · intro i hi
        exact ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩
      · intro j _
        simp [mkXi, j.2, sq]
  let wPos : ℂ := (r : ℂ) * Complex.I
  let wNeg : ℂ := -((r : ℂ) * Complex.I)
  have hwPos_ne : wPos ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)) Complex.I_ne_zero
  have hwPos_sq : wPos ^ 2 + (ssq : ℂ) = 0 := by
    dsimp [wPos]
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, hr_sq]
    ring
  have hwNeg_sq : wNeg ^ 2 + (ssq : ℂ) = 0 := by
    dsimp [wNeg]
    rw [neg_sq]
    exact hwPos_sq
  have hne_or : MvPolynomial.eval (mkXi wPos) P ≠ 0 ∨ MvPolynomial.eval (mkXi wNeg) P ≠ 0 := by
    by_contra hboth
    push Not at hboth
    rw [heval_mkXi wPos, heval_mkXi wNeg] at hboth
    set b := MvPolynomial.eval (fun j => (x' j : ℂ)) B
    set c := MvPolynomial.eval (fun j => (x' j : ℂ)) C₀
    have h1 : b + c * wPos = 0 := hboth.1
    have h2 : b - c * wPos = 0 := by simpa [wNeg, mul_neg, sub_eq_add_neg] using hboth.2
    have hb0 : b = 0 := by
      have : (2 : ℂ) * b = 0 := by linear_combination h1 + h2
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    have hc0 : c = 0 := by
      have : (2 : ℂ) * c * wPos = 0 := by linear_combination h1 - h2
      have h2c : (2 : ℂ) * c = 0 := (mul_eq_zero.mp this).resolve_right hwPos_ne
      exact (mul_eq_zero.mp h2c).resolve_left two_ne_zero
    rcases hval with hBne | hCne
    · exact hBne hb0
    · exact hCne hc0
  rcases hne_or with hPos | hNeg
  · refine ⟨mkXi wPos, ?_, ?_, hPos⟩
    · intro h0
      have := congrFun h0 (lastIdx n hn)
      simp [mkXi, wPos] at this
      exact ne_of_gt hr_pos this
    · rw [hcdot_mkXi, hwPos_sq]
  · refine ⟨mkXi wNeg, ?_, ?_, hNeg⟩
    · intro h0
      have := congrFun h0 (lastIdx n hn)
      simp [mkXi, wNeg] at this
      exact ne_of_gt hr_pos this
    · rw [hcdot_mkXi, hwNeg_sq]

end ConeNonvanishing

/-! ### Section 3: Differential bracket `\mathcal{B}`, weighted homogeneity, and Laurent top terms -/

section WeightedBracketAndLaurent

/-- Coefficientwise partial derivative in `z_i` (holding `s` fixed) on `ℂ[z][s]`. -/
def pderivZ {n : ℕ} (i : Fin n) (P : Polynomial (MvPolynomial (Fin n) ℂ)) :
    Polynomial (MvPolynomial (Fin n) ℂ) :=
  ∑ j ∈ P.support, Polynomial.monomial j (pderiv i (P.coeff j))

lemma coeff_pderivZ {n : ℕ} (i : Fin n) (P : Polynomial (MvPolynomial (Fin n) ℂ)) (j : ℕ) :
    (pderivZ i P).coeff j = pderiv i (P.coeff j) := by
  rw [pderivZ, poly_sum_coeff]
  by_cases hj : j ∈ P.support
  · rw [Finset.sum_eq_single j]
    · rw [Polynomial.coeff_monomial, Finsupp.single_eq_same]
    · intro k _ hkj
      rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (Ne.symm hkj)]
    · intro h; exact absurd hj h
  · rw [Finset.sum_eq_zero]
    · rw [Polynomial.notMem_support_iff.mp hj, map_zero]
    · intro k hk
      have hkj : k ≠ j := fun h => hj (h ▸ hk)
      rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (Ne.symm hkj)]

lemma pderivZ_add {n : ℕ} (i : Fin n) (P Q : Polynomial (MvPolynomial (Fin n) ℂ)) :
    pderivZ i (P + Q) = pderivZ i P + pderivZ i Q := by
  refine poly_ext fun j => ?_
  simp [coeff_pderivZ, map_add]

lemma pderivZ_sub {n : ℕ} (i : Fin n) (P Q : Polynomial (MvPolynomial (Fin n) ℂ)) :
    pderivZ i (P - Q) = pderivZ i P - pderivZ i Q := by
  refine poly_ext fun j => ?_
  simp [coeff_pderivZ, map_sub]

lemma pderivZ_monomial {n : ℕ} (i : Fin n) (j : ℕ) (f : MvPolynomial (Fin n) ℂ) :
    pderivZ i (Polynomial.monomial j f) = Polynomial.monomial j (pderiv i f) := by
  refine poly_ext fun k => ?_
  rw [coeff_pderivZ, Polynomial.coeff_monomial, Polynomial.coeff_monomial,
    Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> simp

/-- Euler operator `E = ∑ i, z_i ∂_{z_i}` acting coefficientwise on `ℂ[z][s]`. -/
def eulerZ {n : ℕ} (P : Polynomial (MvPolynomial (Fin n) ℂ)) :
    Polynomial (MvPolynomial (Fin n) ℂ) :=
  ∑ i : Fin n, Polynomial.C (X i) * pderivZ i P

lemma coeff_eulerZ {n : ℕ} (P : Polynomial (MvPolynomial (Fin n) ℂ)) (j : ℕ) :
    (eulerZ P).coeff j = ∑ i : Fin n, X i * pderiv i (P.coeff j) := by
  rw [eulerZ, poly_sum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_C_mul, coeff_pderivZ]

lemma eulerZ_add {n : ℕ} (P Q : Polynomial (MvPolynomial (Fin n) ℂ)) :
    eulerZ (P + Q) = eulerZ P + eulerZ Q := by
  refine poly_ext fun j => ?_
  simp [coeff_eulerZ, mul_add, Finset.sum_add_distrib]

lemma eulerZ_sub {n : ℕ} (P Q : Polynomial (MvPolynomial (Fin n) ℂ)) :
    eulerZ (P - Q) = eulerZ P - eulerZ Q := by
  refine poly_ext fun j => ?_
  simp [coeff_eulerZ, mul_sub, Finset.sum_sub_distrib]

/-- The lifted gradient inner product `\mathcal{B}(P, Q)` from `AVY_Dec20.tex` at infinity (`X = z`). -/
def betaBracket {n : ℕ} (P Q : Polynomial (MvPolynomial (Fin n) ℂ)) :
    Polynomial (MvPolynomial (Fin n) ℂ) :=
  (∑ i : Fin n, pderivZ i P * pderivZ i Q) +
    2 * eulerZ P * Q.derivative +
    2 * eulerZ Q * P.derivative +
    4 * Polynomial.X * P.derivative * Q.derivative

/-- Top `β`-weight pairing formula `\eqref{avybc:pair}` for `betaBracket P Q`. -/
def betaBracketTop {n : ℕ} (β α γ : ℝ) (P₀ Q₀ : Polynomial (MvPolynomial (Fin n) ℂ)) :
    Polynomial (MvPolynomial (Fin n) ℂ) :=
  Polynomial.C (C (2 * (α : ℂ))) * P₀ * Q₀.derivative +
    Polynomial.C (C (2 * (γ : ℂ))) * Q₀ * P₀.derivative +
    Polynomial.C (C (4 * (1 - (β : ℂ)))) * Polynomial.X * P₀.derivative * Q₀.derivative

lemma pderiv_sumSq {n : ℕ} (R : Type*) [CommRing R] (i : Fin n) :
    pderiv i (sumSq n R) = C 2 * X i := by
  rw [← radialQuad_self_eq_sumSq, pderiv_radialQuad]
  simp [i.isLt]

lemma pderiv_aeval_sumSq {n : ℕ} (i : Fin n) (P : Polynomial (MvPolynomial (Fin n) ℂ)) :
    pderiv i (Polynomial.aeval (sumSq n ℂ) P) =
      Polynomial.aeval (sumSq n ℂ) (pderivZ i P) +
        C 2 * X i * Polynomial.aeval (sumSq n ℂ) P.derivative := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add, map_add, pderivZ_add, Polynomial.derivative_add, map_add, map_add, hp, hq]
      ring
  | monomial k f =>
      rw [pderivZ_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial,
        Polynomial.aeval_monomial, Polynomial.aeval_monomial]
      change pderiv i (f * sumSq n ℂ ^ k) =
        pderiv i f * sumSq n ℂ ^ k +
          C 2 * X i * ((f * (k : MvPolynomial (Fin n) ℂ)) * sumSq n ℂ ^ (k - 1))
      rw [pderiv_mul, LewisContact.pderiv_pow, pderiv_sumSq]
      have hk : (k : MvPolynomial (Fin n) ℂ) = C (k : ℂ) := by simp
      rw [hk]
      ring

lemma aeval_sumSq_betaBracket {n : ℕ} (P Q : Polynomial (MvPolynomial (Fin n) ℂ)) :
    Polynomial.aeval (sumSq n ℂ) (betaBracket P Q) =
      gradDir (Polynomial.aeval (sumSq n ℂ) P) (Polynomial.aeval (sumSq n ℂ) Q) := by
  rw [gradDir, betaBracket]
  simp only [map_add, map_mul, map_sum, map_ofNat, Polynomial.aeval_X]
  have h1 : ∀ i : Fin n,
      pderiv i (Polynomial.aeval (sumSq n ℂ) P) * pderiv i (Polynomial.aeval (sumSq n ℂ) Q) =
        Polynomial.aeval (sumSq n ℂ) (pderivZ i P) * Polynomial.aeval (sumSq n ℂ) (pderivZ i Q) +
        2 * (X i * Polynomial.aeval (sumSq n ℂ) (pderivZ i P)) *
          Polynomial.aeval (sumSq n ℂ) Q.derivative +
        2 * (X i * Polynomial.aeval (sumSq n ℂ) (pderivZ i Q)) *
          Polynomial.aeval (sumSq n ℂ) P.derivative +
        4 * X i ^ 2 * Polynomial.aeval (sumSq n ℂ) P.derivative *
          Polynomial.aeval (sumSq n ℂ) Q.derivative := by
    intro i
    rw [pderiv_aeval_sumSq i P, pderiv_aeval_sumSq i Q]
    have h2 : (C 2 : MvPolynomial (Fin n) ℂ) = 2 := map_ofNat C 2
    rw [h2]
    ring
  simp_rw [h1, Finset.sum_add_distrib]
  have hE : ∀ R_p : Polynomial (MvPolynomial (Fin n) ℂ),
      Polynomial.aeval (sumSq n ℂ) (eulerZ R_p) =
        ∑ i : Fin n, X i * Polynomial.aeval (sumSq n ℂ) (pderivZ i R_p) := by
    intro R_p
    rw [eulerZ, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, Polynomial.aeval_C]
    rfl
  rw [hE P, hE Q]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, sumSq]

lemma gradSq_aeval_sumSq {n : ℕ} (A : Polynomial (MvPolynomial (Fin n) ℂ)) :
    gradSq (Polynomial.aeval (sumSq n ℂ) A) = Polynomial.aeval (sumSq n ℂ) (betaBracket A A) := by
  rw [← gradDir_self, aeval_sumSq_betaBracket]

lemma two_mul_infLap_aeval_sumSq {n : ℕ} (A : Polynomial (MvPolynomial (Fin n) ℂ)) :
    2 * infLap (Polynomial.aeval (sumSq n ℂ) A) =
      Polynomial.aeval (sumSq n ℂ) (betaBracket A (betaBracket A A)) := by
  rw [← gradDir_gradSq, gradSq_aeval_sumSq, ← aeval_sumSq_betaBracket]

/-- `β`-weighted homogeneity of weight `α` for `P(z, s) ∈ ℂ[z][s]`. -/
def IsWeightHom {n : ℕ} (β α : ℝ) (P : Polynomial (MvPolynomial (Fin n) ℂ)) : Prop :=
  ∀ j b, MvPolynomial.homogeneousComponent b (P.coeff j) ≠ 0 → (b : ℝ) + (j : ℝ) * β = α

/-- Every nonzero `(j, b)` component of `P` has `β`-weight `≤ α`. -/
def HasWeightLe {n : ℕ} (β α : ℝ) (P : Polynomial (MvPolynomial (Fin n) ℂ)) : Prop :=
  ∀ j b, MvPolynomial.homogeneousComponent b (P.coeff j) ≠ 0 → (b : ℝ) + (j : ℝ) * β ≤ α

/-- Every nonzero `(j, b)` component of `P` has `β`-weight `< α`. -/
def HasWeightLt {n : ℕ} (β α : ℝ) (P : Polynomial (MvPolynomial (Fin n) ℂ)) : Prop :=
  ∀ j b, MvPolynomial.homogeneousComponent b (P.coeff j) ≠ 0 → (b : ℝ) + (j : ℝ) * β < α

/-- `P₀` is the top `β`-weight `α` part of `P` (exact algebraic form of `t^{-α} P(tz, t^β s) → P₀`). -/
def HasWeightTop {n : ℕ} (β α : ℝ) (P₀ P : Polynomial (MvPolynomial (Fin n) ℂ)) : Prop :=
  IsWeightHom β α P₀ ∧ HasWeightLt β α (P - P₀)

lemma HasWeightLe.to_lt_of_lt {n : ℕ} {β α₁ α₂ : ℝ} {P : Polynomial (MvPolynomial (Fin n) ℂ)}
    (h : HasWeightLe β α₁ P) (hlt : α₁ < α₂) : HasWeightLt β α₂ P :=
  fun j b hne => lt_of_le_of_lt (h j b hne) hlt

lemma HasWeightTop.hasWeightLe {n : ℕ} {β α : ℝ} {P₀ P : Polynomial (MvPolynomial (Fin n) ℂ)}
    (h : HasWeightTop β α P₀ P) : HasWeightLe β α P := by
  intro j b hne
  have heq : P.coeff j = P₀.coeff j + (P - P₀).coeff j := by
    rw [Polynomial.coeff_sub]; ring
  rw [heq, map_add] at hne
  by_cases h1 : MvPolynomial.homogeneousComponent b (P₀.coeff j) = 0
  · rw [h1, zero_add] at hne
    exact le_of_lt (h.2 j b hne)
  · exact le_of_eq (h.1 j b h1)

lemma IsWeightHom.add {n : ℕ} {β α : ℝ} {P Q : Polynomial (MvPolynomial (Fin n) ℂ)}
    (hP : IsWeightHom β α P) (hQ : IsWeightHom β α Q) : IsWeightHom β α (P + Q) := by
  intro j b hne
  rw [Polynomial.coeff_add, map_add] at hne
  by_cases h1 : MvPolynomial.homogeneousComponent b (P.coeff j) = 0
  · rw [h1, zero_add] at hne; exact hQ j b hne
  · exact hP j b h1

lemma HasWeightLt.add {n : ℕ} {β α : ℝ} {P Q : Polynomial (MvPolynomial (Fin n) ℂ)}
    (hP : HasWeightLt β α P) (hQ : HasWeightLt β α Q) : HasWeightLt β α (P + Q) := by
  intro j b hne
  rw [Polynomial.coeff_add, map_add] at hne
  by_cases h1 : MvPolynomial.homogeneousComponent b (P.coeff j) = 0
  · rw [h1, zero_add] at hne; exact hQ j b hne
  · exact hP j b h1

lemma HasWeightLe.add {n : ℕ} {β α : ℝ} {P Q : Polynomial (MvPolynomial (Fin n) ℂ)}
    (hP : HasWeightLe β α P) (hQ : HasWeightLe β α Q) : HasWeightLe β α (P + Q) := by
  intro j b hne
  rw [Polynomial.coeff_add, map_add] at hne
  by_cases h1 : MvPolynomial.homogeneousComponent b (P.coeff j) = 0
  · rw [h1, zero_add] at hne; exact hQ j b hne
  · exact hP j b h1

lemma HasWeightLe.sum {ι : Type*} {n : ℕ} {β α : ℝ} (s : Finset ι)
    (f : ι → Polynomial (MvPolynomial (Fin n) ℂ)) (hf : ∀ i ∈ s, HasWeightLe β α (f i)) :
    HasWeightLe β α (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
      intro j b hne
      simp at hne
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma HasWeightTop.add {n : ℕ} {β α : ℝ} {P₀ P Q₀ Q : Polynomial (MvPolynomial (Fin n) ℂ)}
    (hP : HasWeightTop β α P₀ P) (hQ : HasWeightTop β α Q₀ Q) :
    HasWeightTop β α (P₀ + Q₀) (P + Q) := by
  refine ⟨hP.1.add hQ.1, ?_⟩
  rw [show P + Q - (P₀ + Q₀) = (P - P₀) + (Q - Q₀) by abel]
  exact hP.2.add hQ.2

lemma HasWeightTop.add_lt_left {n : ℕ} {β α : ℝ} {E P₀ P : Polynomial (MvPolynomial (Fin n) ℂ)}
    (hE : HasWeightLt β α E) (hP : HasWeightTop β α P₀ P) :
    HasWeightTop β α P₀ (E + P) := by
  refine ⟨hP.1, ?_⟩
  rw [show E + P - P₀ = E + (P - P₀) by abel]
  exact hE.add hP.2

lemma HasWeightTop.C_C_mul {n : ℕ} {β α : ℝ} {P₀ P : Polynomial (MvPolynomial (Fin n) ℂ)}
    (c : ℂ) (hP : HasWeightTop β α P₀ P) :
    HasWeightTop β α (Polynomial.C (C c) * P₀) (Polynomial.C (C c) * P) := by
  have hcomp : ∀ (Q : Polynomial (MvPolynomial (Fin n) ℂ)) (j b : ℕ),
      MvPolynomial.homogeneousComponent b ((Polynomial.C (C c) * Q).coeff j) =
        C c * MvPolynomial.homogeneousComponent b (Q.coeff j) := by
    intro Q j b
    rw [Polynomial.coeff_C_mul, ← smul_eq_C_mul, map_smul, smul_eq_C_mul]
  refine ⟨fun j b hne => ?_, fun j b hne => ?_⟩
  · rw [hcomp] at hne
    exact hP.1 j b (right_ne_zero_of_mul hne)
  · rw [← mul_sub, hcomp] at hne
    exact hP.2 j b (right_ne_zero_of_mul hne)

lemma exists_homogeneousComponent_mul_ne_zero {n : ℕ} {f g : MvPolynomial (Fin n) ℂ} {b : ℕ}
    (hne : MvPolynomial.homogeneousComponent b (f * g) ≠ 0) :
    ∃ b₁ b₂, b₁ + b₂ = b ∧
      MvPolynomial.homogeneousComponent b₁ f ≠ 0 ∧
      MvPolynomial.homogeneousComponent b₂ g ≠ 0 := by
  have hfg : f * g = ∑ b₁ ∈ Finset.range (f.totalDegree + 1),
      ∑ b₂ ∈ Finset.range (g.totalDegree + 1),
        MvPolynomial.homogeneousComponent b₁ f * MvPolynomial.homogeneousComponent b₂ g := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent f, ← MvPolynomial.sum_homogeneousComponent g]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b₁ _ => Finset.mul_sum _ _ _
  rw [hfg, map_sum] at hne
  obtain ⟨b₁, _, hb₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [map_sum] at hb₁
  obtain ⟨b₂, _, hb₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb₁
  have hhom : (MvPolynomial.homogeneousComponent b₁ f *
      MvPolynomial.homogeneousComponent b₂ g).IsHomogeneous (b₁ + b₂) :=
    (MvPolynomial.homogeneousComponent_isHomogeneous b₁ f).mul
      (MvPolynomial.homogeneousComponent_isHomogeneous b₂ g)
  rw [MvPolynomial.homogeneousComponent_of_mem hhom] at hb₂
  split_ifs at hb₂ with heq
  · exact ⟨b₁, b₂, heq.symm, left_ne_zero_of_mul hb₂, right_ne_zero_of_mul hb₂⟩
  · exact absurd rfl hb₂

lemma exists_mul_coeff_homogeneousComponent_ne_zero {n : ℕ}
    {P Q : Polynomial (MvPolynomial (Fin n) ℂ)} {j b : ℕ}
    (hne : MvPolynomial.homogeneousComponent b ((P * Q).coeff j) ≠ 0) :
    ∃ j₁ j₂ b₁ b₂, j₁ + j₂ = j ∧ b₁ + b₂ = b ∧
      MvPolynomial.homogeneousComponent b₁ (P.coeff j₁) ≠ 0 ∧
      MvPolynomial.homogeneousComponent b₂ (Q.coeff j₂) ≠ 0 := by
  rw [Polynomial.coeff_mul, map_sum] at hne
  obtain ⟨x, hx, hne_x⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨b₁, b₂, hb, h1, h2⟩ := exists_homogeneousComponent_mul_ne_zero hne_x
  exact ⟨x.1, x.2, b₁, b₂, Finset.mem_antidiagonal.mp hx, hb, h1, h2⟩

lemma HasWeightLe.mul {n : ℕ} {β α γ : ℝ} {P Q : Polynomial (MvPolynomial (Fin n) ℂ)}
    (hP : HasWeightLe β α P) (hQ : HasWeightLe β γ Q) : HasWeightLe β (α + γ) (P * Q) := by
  intro j b hne
  obtain ⟨j₁, j₂, b₁, b₂, hj, hb, h1, h2⟩ := exists_mul_coeff_homogeneousComponent_ne_zero hne
  have w1 := hP j₁ b₁ h1
  have w2 := hQ j₂ b₂ h2
  have hbj : (b : ℝ) + (j : ℝ) * β = ((b₁ : ℝ) + (j₁ : ℝ) * β) + ((b₂ : ℝ) + (j₂ : ℝ) * β) := by
    rw [← hj, ← hb]; push_cast; ring
  linarith

lemma HasWeightTop.mul {n : ℕ} {β α γ : ℝ} {P₀ P Q₀ Q : Polynomial (MvPolynomial (Fin n) ℂ)}
    (hP : HasWeightTop β α P₀ P) (hQ : HasWeightTop β γ Q₀ Q) :
    HasWeightTop β (α + γ) (P₀ * Q₀) (P * Q) := by
  constructor
  · intro j b hne
    obtain ⟨j₁, j₂, b₁, b₂, hj, hb, h1, h2⟩ := exists_mul_coeff_homogeneousComponent_ne_zero hne
    have w1 := hP.1 j₁ b₁ h1
    have w2 := hQ.1 j₂ b₂ h2
    have hbj : (b : ℝ) + (j : ℝ) * β = ((b₁ : ℝ) + (j₁ : ℝ) * β) + ((b₂ : ℝ) + (j₂ : ℝ) * β) := by
      rw [← hj, ← hb]; push_cast; ring
    linarith
  · rw [show P * Q - P₀ * Q₀ = (P - P₀) * Q + P₀ * (Q - Q₀) by ring]
    refine HasWeightLt.add ?_ ?_
    · intro j b hne
      obtain ⟨j₁, j₂, b₁, b₂, hj, hb, h1, h2⟩ := exists_mul_coeff_homogeneousComponent_ne_zero hne
      have w1 := hP.2 j₁ b₁ h1
      have w2 := hQ.hasWeightLe j₂ b₂ h2
      have hbj : (b : ℝ) + (j : ℝ) * β = ((b₁ : ℝ) + (j₁ : ℝ) * β) + ((b₂ : ℝ) + (j₂ : ℝ) * β) := by
        rw [← hj, ← hb]; push_cast; ring
      linarith
    · intro j b hne
      obtain ⟨j₁, j₂, b₁, b₂, hj, hb, h1, h2⟩ := exists_mul_coeff_homogeneousComponent_ne_zero hne
      have w1 := hP.1 j₁ b₁ h1
      have w2 := hQ.2 j₂ b₂ h2
      have hbj : (b : ℝ) + (j : ℝ) * β = ((b₁ : ℝ) + (j₁ : ℝ) * β) + ((b₂ : ℝ) + (j₂ : ℝ) * β) := by
        rw [← hj, ← hb]; push_cast; ring
      linarith

lemma HasWeightTop.derivative {n : ℕ} {β α : ℝ} {P₀ P : Polynomial (MvPolynomial (Fin n) ℂ)}
    (hP : HasWeightTop β α P₀ P) :
    HasWeightTop β (α - β) P₀.derivative P.derivative := by
  have hder : ∀ (Q : Polynomial (MvPolynomial (Fin n) ℂ)) (j b : ℕ),
      MvPolynomial.homogeneousComponent b (Q.derivative.coeff j) =
        C ((j + 1 : ℕ) : ℂ) * MvPolynomial.homogeneousComponent b (Q.coeff (j + 1)) := by
    intro Q j b
    rw [Polynomial.coeff_derivative]
    have hnat : ((j : MvPolynomial (Fin n) ℂ) + 1) = C ((j + 1 : ℕ) : ℂ) := by simp
    rw [mul_comm, hnat, ← smul_eq_C_mul, map_smul, smul_eq_C_mul]
  constructor
  · intro j b hne
    rw [hder] at hne
    have w := hP.1 (j + 1) b (right_ne_zero_of_mul hne)
    push_cast at w
    linarith
  · rw [← Polynomial.derivative_sub]
    intro j b hne
    rw [hder] at hne
    have w := hP.2 (j + 1) b (right_ne_zero_of_mul hne)
    push_cast at w
    linarith

lemma HasWeightTop.X_mul {n : ℕ} {β α : ℝ} {P₀ P : Polynomial (MvPolynomial (Fin n) ℂ)}
    (hP : HasWeightTop β α P₀ P) :
    HasWeightTop β (α + β) (Polynomial.X * P₀) (Polynomial.X * P) := by
  have hX : HasWeightTop β β (Polynomial.X : Polynomial (MvPolynomial (Fin n) ℂ)) Polynomial.X := by
    refine ⟨fun j b hne => ?_, fun j b hne => by simp at hne⟩
    rw [Polynomial.coeff_X] at hne
    split_ifs at hne with hj
    · subst hj
      have hb : b = 0 := by
        by_contra hb0
        have h1 : (1 : MvPolynomial (Fin n) ℂ).IsHomogeneous 0 := MvPolynomial.isHomogeneous_one _ _
        rw [MvPolynomial.homogeneousComponent_of_mem h1] at hne
        exact hne (by simp [hb0])
      subst hb
      simp
    · simp at hne
  have hm := hX.mul hP
  rwa [add_comm β α] at hm

lemma isHomogeneous_pderiv {n : ℕ} (i : Fin n) {f : MvPolynomial (Fin n) ℂ} {k : ℕ}
    (hf : f.IsHomogeneous k) :
    (pderiv i f).IsHomogeneous (k - 1) := by
  intro d hd
  rw [MvPolynomial.as_sum f, map_sum, AddMonoidAlgebra.coeff_sum, finsupp_sum_apply] at hd
  obtain ⟨m, hm, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  rw [MvPolynomial.pderiv_monomial, MvPolynomial.coeff_monomial] at hne
  split_ifs at hne with hdm
  · have hmi : m i ≠ 0 := by
      intro h0
      rw [h0, Nat.cast_zero, mul_zero] at hne
      exact hne rfl
    have hmk : m.sum (fun _ e => e) = k := isHomogeneous_sum_eq hf hm
    have hsplit : m = (m - Finsupp.single i 1) + Finsupp.single i 1 := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      · simp [Finsupp.single_eq_of_ne hj]
    have hsum : (m - Finsupp.single i 1).sum (fun _ e => e) + 1 = k := by
      rw [← hmk]
      conv_rhs => rw [hsplit]
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
    rw [← hdm, weight_one_eq_sum]
    omega
  · exact absurd rfl hne

lemma homogeneousComponent_pderiv {n : ℕ} (i : Fin n) (f : MvPolynomial (Fin n) ℂ) (b : ℕ) :
    MvPolynomial.homogeneousComponent b (pderiv i f) =
      pderiv i (MvPolynomial.homogeneousComponent (b + 1) f) := by
  have hf := eq_sum_homogeneousComponent_of_totalDegree_le f (le_max_left f.totalDegree (b + 1))
  conv_lhs => rw [hf]
  rw [map_sum, map_sum]
  rw [Finset.sum_eq_single (b + 1)]
  · have hhom := isHomogeneous_pderiv i (MvPolynomial.homogeneousComponent_isHomogeneous (b + 1) f)
    simpa using MvPolynomial.homogeneousComponent_eq_self hhom
  · intro k _ hk
    cases k with
    | zero =>
        rw [MvPolynomial.homogeneousComponent_zero, pderiv_C, map_zero]
    | succ k' =>
        have hhom := isHomogeneous_pderiv i (MvPolynomial.homogeneousComponent_isHomogeneous (k' + 1) f)
        rw [Nat.add_sub_cancel] at hhom
        rw [MvPolynomial.homogeneousComponent_of_mem hhom]
        have hne : b ≠ k' := by omega
        simp [hne]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right _ _))) hnot

lemma HasWeightLe.pderivZ {n : ℕ} {β α : ℝ} {P : Polynomial (MvPolynomial (Fin n) ℂ)}
    (hP : HasWeightLe β α P) (i : Fin n) :
    HasWeightLe β (α - 1) (pderivZ i P) := by
  intro j b hne
  rw [coeff_pderivZ, homogeneousComponent_pderiv] at hne
  have hne' : MvPolynomial.homogeneousComponent (b + 1) (P.coeff j) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hne
    exact hne rfl
  have w := hP j (b + 1) hne'
  push_cast at w
  linarith

lemma homogeneousComponent_euler_apply {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (b : ℕ) :
    MvPolynomial.homogeneousComponent b (∑ i : Fin n, X i * pderiv i f) =
      C (b : ℂ) * MvPolynomial.homogeneousComponent b f := by
  have hf := eq_sum_homogeneousComponent_of_totalDegree_le f (le_max_left f.totalDegree b)
  conv_lhs => rw [hf]
  have hswap : (∑ i : Fin n, X i * pderiv i
      (∑ k ∈ Finset.range (max f.totalDegree b + 1), MvPolynomial.homogeneousComponent k f)) =
      ∑ k ∈ Finset.range (max f.totalDegree b + 1),
        C (k : ℂ) * MvPolynomial.homogeneousComponent k f := by
    simp_rw [map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ =>
      euler_homogeneous _ (MvPolynomial.homogeneousComponent_isHomogeneous k f)
  rw [hswap, map_sum, Finset.sum_eq_single b]
  · have hhom : (C (b : ℂ) * MvPolynomial.homogeneousComponent b f).IsHomogeneous b := by
      simpa using (MvPolynomial.isHomogeneous_C (Fin n) (b : ℂ)).mul
        (MvPolynomial.homogeneousComponent_isHomogeneous b f)
    exact MvPolynomial.homogeneousComponent_eq_self hhom
  · intro k _ hkb
    have hhom : (C (k : ℂ) * MvPolynomial.homogeneousComponent k f).IsHomogeneous k := by
      simpa using (MvPolynomial.isHomogeneous_C (Fin n) (k : ℂ)).mul
        (MvPolynomial.homogeneousComponent_isHomogeneous k f)
    rw [MvPolynomial.homogeneousComponent_of_mem hhom]
    simp [Ne.symm hkb]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right _ _))) hnot

lemma HasWeightTop.apply_eulerZ {n : ℕ} {β α : ℝ} {P₀ P : Polynomial (MvPolynomial (Fin n) ℂ)}
    (hP : HasWeightTop β α P₀ P) :
    HasWeightTop β α (eulerZ P₀) (eulerZ P) := by
  constructor
  · intro j b hne
    rw [coeff_eulerZ, homogeneousComponent_euler_apply] at hne
    exact hP.1 j b (right_ne_zero_of_mul hne)
  · rw [← eulerZ_sub]
    intro j b hne
    rw [coeff_eulerZ, homogeneousComponent_euler_apply] at hne
    exact hP.2 j b (right_ne_zero_of_mul hne)

lemma eulerZ_eq_of_isWeightHom {n : ℕ} {β α : ℝ} {P₀ : Polynomial (MvPolynomial (Fin n) ℂ)}
    (hP₀ : IsWeightHom β α P₀) :
    eulerZ P₀ =
      Polynomial.C (C (α : ℂ)) * P₀ - Polynomial.C (C (β : ℂ)) * (Polynomial.X * P₀.derivative) := by
  refine poly_ext fun j => ?_
  rw [coeff_eulerZ, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  have hXder : (Polynomial.X * P₀.derivative).coeff j = C (j : ℂ) * P₀.coeff j := by
    cases j with
    | zero =>
        rw [mul_comm, Polynomial.coeff_mul_X_zero]
        simp
    | succ j' =>
        rw [mul_comm, Polynomial.coeff_mul_X, Polynomial.coeff_derivative]
        have hnat : ((j' : MvPolynomial (Fin n) ℂ) + 1) = C ((j' + 1 : ℕ) : ℂ) := by simp
        rw [mul_comm, hnat]
  rw [hXder]
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent (P₀.coeff j)]
  conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent (P₀.coeff j)]
  simp_rw [map_sum, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [euler_homogeneous _ (MvPolynomial.homogeneousComponent_isHomogeneous b (P₀.coeff j))]
  by_cases h0 : MvPolynomial.homogeneousComponent b (P₀.coeff j) = 0
  · simp [h0]
  · have hw := hP₀ j b h0
    have hwC : (b : ℂ) = (α : ℂ) - (β : ℂ) * (j : ℂ) := by
      have : ((b : ℝ) : ℂ) + ((j : ℝ) : ℂ) * (β : ℂ) = (α : ℂ) := by
        exact_mod_cast hw
      linear_combination this
    rw [hwC]
    simp only [map_sub, map_mul]
    ring

/-- Scaling-limit pairing formula `\eqref{avybc:pair}` for `betaBracket P Q` when `β < 2`. -/
lemma HasWeightTop.apply_betaBracket {n : ℕ} {β α γ : ℝ} (hβ2 : β < 2)
    {P₀ P Q₀ Q : Polynomial (MvPolynomial (Fin n) ℂ)}
    (hP : HasWeightTop β α P₀ P) (hQ : HasWeightTop β γ Q₀ Q) :
    HasWeightTop β (α + γ - β) (betaBracketTop β α γ P₀ Q₀) (betaBracket P Q) := by
  have hgrad_le : HasWeightLe β (α + γ - 2) (∑ i : Fin n, pderivZ i P * pderivZ i Q) := by
    refine HasWeightLe.sum Finset.univ _ fun i _ => ?_
    have hmul := (hP.hasWeightLe.pderivZ i).mul (hQ.hasWeightLe.pderivZ i)
    rwa [show α - 1 + (γ - 1) = α + γ - 2 by ring] at hmul
  have hgrad_lt : HasWeightLt β (α + γ - β) (∑ i : Fin n, pderivZ i P * pderivZ i Q) :=
    hgrad_le.to_lt_of_lt (by linarith)
  have h1 : HasWeightTop β (α + γ - β)
      (2 * eulerZ P₀ * Q₀.derivative) (2 * eulerZ P * Q.derivative) := by
    have hm := (hP.apply_eulerZ.C_C_mul (2 : ℂ)).mul hQ.derivative
    rw [show α + (γ - β) = α + γ - β by ring] at hm
    have h2 : (Polynomial.C (C (2 : ℂ)) : Polynomial (MvPolynomial (Fin n) ℂ)) = 2 := by
      rw [map_ofNat, map_ofNat]
    simpa [h2] using hm
  have h2 : HasWeightTop β (α + γ - β)
      (2 * eulerZ Q₀ * P₀.derivative) (2 * eulerZ Q * P.derivative) := by
    have hm := (hQ.apply_eulerZ.C_C_mul (2 : ℂ)).mul hP.derivative
    rw [show γ + (α - β) = α + γ - β by ring] at hm
    have h2' : (Polynomial.C (C (2 : ℂ)) : Polynomial (MvPolynomial (Fin n) ℂ)) = 2 := by
      rw [map_ofNat, map_ofNat]
    simpa [h2'] using hm
  have h3 : HasWeightTop β (α + γ - β)
      (4 * Polynomial.X * P₀.derivative * Q₀.derivative)
      (4 * Polynomial.X * P.derivative * Q.derivative) := by
    have hm := ((hP.derivative.X_mul).C_C_mul (4 : ℂ)).mul hQ.derivative
    rw [show α - β + β + (γ - β) = α + γ - β by ring] at hm
    have h4 : (Polynomial.C (C (4 : ℂ)) : Polynomial (MvPolynomial (Fin n) ℂ)) = 4 := by
      rw [map_ofNat, map_ofNat]
    simpa [h4, mul_assoc] using hm
  have hsum := HasWeightTop.add_lt_left hgrad_lt ((h1.add h2).add h3)
  have htop_eq : 2 * eulerZ P₀ * Q₀.derivative + 2 * eulerZ Q₀ * P₀.derivative +
      4 * Polynomial.X * P₀.derivative * Q₀.derivative = betaBracketTop β α γ P₀ Q₀ := by
    rw [betaBracketTop, eulerZ_eq_of_isWeightHom hP.1, eulerZ_eq_of_isWeightHom hQ.1]
    simp only [map_mul, map_sub, map_one, map_ofNat]
    ring
  rw [htop_eq] at hsum
  simpa [betaBracket, add_assoc] using hsum

/-! #### Real-exponent Laurent polynomials `AddMonoidAlgebra (Polynomial ℂ) ℝ` -/

/-- Real-exponent Laurent polynomials over `ℂ[s]`, used for exact algebraic scaling limits
at any real exponent `β ∈ (0, 2)`. -/
abbrev LaurentPoly := AddMonoidAlgebra (Polynomial ℂ) ℝ

/-- `g` has all `T`-exponents `≤ α`, and its `T^α`-coefficient is `L`. -/
def HasTopBound (α : ℝ) (L : Polynomial ℂ) (g : LaurentPoly) : Prop :=
  (∀ γ : ℝ, α < γ → g.coeff γ = 0) ∧ g.coeff α = L

lemma HasTopBound.zero (α : ℝ) : HasTopBound α 0 0 :=
  ⟨fun _ _ => rfl, rfl⟩

lemma HasTopBound.single (α : ℝ) (L : Polynomial ℂ) :
    HasTopBound α L (AddMonoidAlgebra.single α L) := by
  refine ⟨fun γ hγ => ?_, by simp⟩
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (ne_of_gt hγ)]

lemma HasTopBound.of_lt {α₁ α₂ : ℝ} {L : Polynomial ℂ} {g : LaurentPoly}
    (h : HasTopBound α₁ L g) (hlt : α₁ < α₂) : HasTopBound α₂ 0 g :=
  ⟨fun γ hγ => h.1 γ (lt_trans hlt hγ), h.1 α₂ hlt⟩

lemma HasTopBound.add {α : ℝ} {L₁ L₂ : Polynomial ℂ} {g₁ g₂ : LaurentPoly}
    (h₁ : HasTopBound α L₁ g₁) (h₂ : HasTopBound α L₂ g₂) :
    HasTopBound α (L₁ + L₂) (g₁ + g₂) := by
  refine ⟨fun γ hγ => ?_, ?_⟩
  · simp [h₁.1 γ hγ, h₂.1 γ hγ]
  · simp [h₁.2, h₂.2]

lemma HasTopBound.sum {ι : Type*} (s : Finset ι) (α : ℝ)
    (L : ι → Polynomial ℂ) (g : ι → LaurentPoly)
    (h : ∀ i ∈ s, HasTopBound α (L i) (g i)) :
    HasTopBound α (∑ i ∈ s, L i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using HasTopBound.zero α
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma HasTopBound.mul {α₁ α₂ : ℝ} {L₁ L₂ : Polynomial ℂ} {g₁ g₂ : LaurentPoly}
    (h₁ : HasTopBound α₁ L₁ g₁) (h₂ : HasTopBound α₂ L₂ g₂) :
    HasTopBound (α₁ + α₂) (L₁ * L₂) (g₁ * g₂) := by
  classical
  have hle₁ : ∀ a ∈ g₁.coeff.support, a ≤ α₁ := fun a ha => by
    by_contra hlt
    push Not at hlt
    exact (Finsupp.mem_support_iff.mp ha) (h₁.1 a hlt)
  have hle₂ : ∀ b ∈ g₂.coeff.support, b ≤ α₂ := fun b hb => by
    by_contra hlt
    push Not at hlt
    exact (Finsupp.mem_support_iff.mp hb) (h₂.1 b hlt)
  constructor
  · intro γ hγ
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun b hb => ?_
    split_ifs with hab
    · have := hle₁ a ha; have := hle₂ b hb; linarith
    · rfl
  · rw [AddMonoidAlgebra.coeff_mul]
    by_cases ha₁ : α₁ ∈ g₁.coeff.support
    · by_cases hb₂ : α₂ ∈ g₂.coeff.support
      · rw [Finsupp.sum, Finset.sum_eq_single α₁]
        · rw [Finsupp.sum, Finset.sum_eq_single α₂]
          · simp [h₁.2, h₂.2]
          · intro b _ hbne
            have hne : α₁ + b ≠ α₁ + α₂ := fun h => hbne (add_left_cancel h)
            simp [hne]
          · intro h; exact absurd hb₂ h
        · intro a ha hane
          have halt : a < α₁ := lt_of_le_of_ne (hle₁ a ha) hane
          rw [Finsupp.sum]
          refine Finset.sum_eq_zero fun b hb => ?_
          have hne : a + b ≠ α₁ + α₂ := by have := hle₂ b hb; linarith
          simp [hne]
        · intro h; exact absurd ha₁ h
      · have hL₂ : L₂ = 0 := by rw [← h₂.2]; exact Finsupp.notMem_support_iff.mp hb₂
        rw [hL₂, mul_zero, Finsupp.sum]
        refine Finset.sum_eq_zero fun a ha => ?_
        rw [Finsupp.sum]
        refine Finset.sum_eq_zero fun b hb => ?_
        have hblt : b < α₂ := lt_of_le_of_ne (hle₂ b hb) (fun h => hb₂ (h ▸ hb))
        have hne : a + b ≠ α₁ + α₂ := by have := hle₁ a ha; linarith
        simp [hne]
    · have hL₁ : L₁ = 0 := by rw [← h₁.2]; exact Finsupp.notMem_support_iff.mp ha₁
      rw [hL₁, zero_mul, Finsupp.sum]
      refine Finset.sum_eq_zero fun a ha => ?_
      rw [Finsupp.sum]
      refine Finset.sum_eq_zero fun b hb => ?_
      have halt : a < α₁ := lt_of_le_of_ne (hle₁ a ha) (fun h => ha₁ (h ▸ ha))
      have hne : a + b ≠ α₁ + α₂ := by have := hle₂ b hb; linarith
      simp [hne]

lemma HasTopBound.pow {α : ℝ} {L : Polynomial ℂ} {g : LaurentPoly}
    (h : HasTopBound α L g) : ∀ k : ℕ, HasTopBound ((k : ℝ) * α) (L ^ k) (g ^ k)
  | 0 => by
      rw [Nat.cast_zero, zero_mul, pow_zero, pow_zero, AddMonoidAlgebra.one_def]
      exact HasTopBound.single (0 : ℝ) (1 : Polynomial ℂ)
  | k + 1 => by
      rw [pow_succ, pow_succ]
      have hm := (h.pow k).mul h
      have hexp : (k : ℝ) * α + α = ((k + 1 : ℕ) : ℝ) * α := by push_cast; ring
      rwa [hexp] at hm

lemma HasTopBound.eq_of_ne_zero {α₁ α₂ : ℝ} {L₁ L₂ : Polynomial ℂ} {g : LaurentPoly}
    (h₁ : HasTopBound α₁ L₁ g) (hL₁ : L₁ ≠ 0)
    (h₂ : HasTopBound α₂ L₂ g) (hL₂ : L₂ ≠ 0) :
    α₁ = α₂ ∧ L₁ = L₂ := by
  have hα : α₁ = α₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hL₂ (by rw [← h₂.2, h₁.1 α₂ hlt])
    · exact hL₁ (by rw [← h₁.2, h₂.1 α₁ hgt])
  subst hα
  exact ⟨rfl, h₁.2.symm.trans h₂.2⟩

/-- Exact algebraic divisibility extraction from top `T`-coefficients in `LaurentPoly`. -/
lemma dvd_of_mul_eq_hasTopBound {αG αJ : ℝ} {L J₀ : Polynomial ℂ} {gG gJ gK : LaurentPoly}
    (heq : gJ = gK * gG)
    (hG : HasTopBound αG L gG) (hL : L ≠ 0)
    (hJ : HasTopBound αJ J₀ gJ) :
    L ∣ J₀ := by
  by_cases hJ₀ : J₀ = 0
  · rw [hJ₀]; exact dvd_zero L
  · have hgJ_ne : gJ ≠ 0 := by
      intro h0
      apply hJ₀
      rw [← hJ.2, h0]
      rfl
    have hgK_ne : gK ≠ 0 := by
      intro h0
      apply hgJ_ne
      rw [heq, h0, zero_mul]
    have hsupp : gK.coeff.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      apply hgK_ne
      refine AddMonoidAlgebra.ext (Finsupp.ext fun γ => ?_)
      change gK.coeff γ = 0
      by_contra hne
      have hmem : γ ∈ gK.coeff.support := Finsupp.mem_support_iff.mpr hne
      rw [hempty] at hmem
      exact Finset.notMem_empty γ hmem
    let αK : ℝ := gK.coeff.support.max' hsupp
    let K₀ : Polynomial ℂ := gK.coeff αK
    have hK₀_ne : K₀ ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ hsupp)
    have hK : HasTopBound αK K₀ gK := by
      refine ⟨fun γ hγ => ?_, rfl⟩
      by_contra hne
      have hle : γ ≤ αK := Finset.le_max' _ γ (Finsupp.mem_support_iff.mpr hne)
      linarith
    have hprod : HasTopBound (αK + αG) (K₀ * L) gJ := by
      rw [heq]
      exact hK.mul hG
    have hKL_ne : K₀ * L ≠ 0 := mul_ne_zero hK₀_ne hL
    have htop := hprod.eq_of_ne_zero hKL_ne hJ hJ₀
    exact ⟨K₀, by rw [mul_comm, htop.2]⟩

/-- The dual null vector `η = ξ̄ / (2 (ξ · ξ̄))` for a nonzero null vector `ξ ∈ ℂⁿ`. -/
def dualNull {n : ℕ} (ξ : Fin n → ℂ) : Fin n → ℂ :=
  fun i => star (ξ i) / (2 * (normSqC ξ : ℂ))

lemma two_mul_cdotC_dualNull {n : ℕ} {ξ : Fin n → ℂ} (hξ : ξ ≠ 0) :
    2 * cdotC ξ (dualNull ξ) = 1 := by
  have hnorm_pos : (0 : ℝ) < normSqC ξ := normSqC_pos_of_ne_zero hξ
  have hnorm_ne : (normSqC ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hnorm_pos)
  have hdot : cdotC ξ (dualNull ξ) = (normSqC ξ : ℂ) / (2 * (normSqC ξ : ℂ)) := by
    have hsmul : dualNull ξ = (1 / (2 * (normSqC ξ : ℂ))) • (fun i => star (ξ i)) := by
      ext i; simp [dualNull, div_eq_mul_inv, mul_comm]
    rw [hsmul, cdotC_smul_right, cdotC_conj_self]
    ring
  rw [hdot]
  field_simp [hnorm_ne]

lemma cdotC_dualNull_self {n : ℕ} {ξ : Fin n → ℂ} (hnull : cdotC ξ ξ = 0) :
    cdotC (dualNull ξ) (dualNull ξ) = 0 := by
  have hsmul : dualNull ξ = (1 / (2 * (normSqC ξ : ℂ))) • (fun i => star (ξ i)) := by
    ext i; simp [dualNull, div_eq_mul_inv, mul_comm]
  rw [hsmul, cdotC_smul_left, cdotC_smul_right]
  have hconj : cdotC (fun i => star (ξ i)) (fun i => star (ξ i)) = star (cdotC ξ ξ) := by
    simp only [cdotC, star_sum, star_mul']
  rw [hconj, hnull, star_zero, mul_zero, mul_zero]

/-- Ring homomorphism `ℂ[z] →+* LaurentPoly` evaluating at the curve
`z_t = t ξ + t^{β - 1} s η`. -/
def evalCurve {n : ℕ} (β : ℝ) (ξ η : Fin n → ℂ) :
    MvPolynomial (Fin n) ℂ →+* LaurentPoly :=
  MvPolynomial.eval₂Hom
    ((AddMonoidAlgebra.singleZeroRingHom (R := Polynomial ℂ) (M := ℝ)).comp Polynomial.C)
    (fun i => AddMonoidAlgebra.single (1 : ℝ) (Polynomial.C (ξ i)) +
      AddMonoidAlgebra.single (β - 1) (Polynomial.C (η i) * Polynomial.X))

/-- Evaluating `P(z, s) ∈ ℂ[z][s]` at `(z_t, t^β s)` in `LaurentPoly`. -/
def evalCurvePoly {n : ℕ} (β : ℝ) (ξ η : Fin n → ℂ)
    (P : Polynomial (MvPolynomial (Fin n) ℂ)) : LaurentPoly :=
  Polynomial.eval₂ (evalCurve β ξ η) (AddMonoidAlgebra.single β Polynomial.X) P

lemma evalCurve_sumSq {n : ℕ} (β : ℝ) {ξ : Fin n → ℂ} (hξ : ξ ≠ 0) (hnull : cdotC ξ ξ = 0) :
    evalCurve β ξ (dualNull ξ) (sumSq n ℂ) = AddMonoidAlgebra.single β Polynomial.X := by
  set η := dualNull ξ
  rw [sumSq, map_sum]
  have hterm : ∀ i : Fin n,
      evalCurve β ξ η (X i ^ 2) =
        AddMonoidAlgebra.single (2 : ℝ) (Polynomial.C (ξ i * ξ i)) +
        AddMonoidAlgebra.single β (Polynomial.C (2 * (ξ i * η i)) * Polynomial.X) +
        AddMonoidAlgebra.single (2 * β - 2) (Polynomial.C (η i * η i) * Polynomial.X ^ 2) := by
    intro i
    rw [map_pow, evalCurve, MvPolynomial.eval₂Hom_X', sq]
    simp only [add_mul, mul_add, AddMonoidAlgebra.single_mul_single]
    have e1 : (1 : ℝ) + 1 = 2 := by norm_num
    have e2 : (1 : ℝ) + (β - 1) = β := by ring
    have e3 : (β - 1) + 1 = β := by ring
    have e4 : (β - 1) + (β - 1) = 2 * β - 2 := by ring
    rw [e1, e2, e3, e4]
    have hrearr : AddMonoidAlgebra.single (2 : ℝ) (Polynomial.C (ξ i) * Polynomial.C (ξ i)) +
        AddMonoidAlgebra.single β (Polynomial.C (η i) * Polynomial.X * Polynomial.C (ξ i)) +
        (AddMonoidAlgebra.single β (Polynomial.C (ξ i) * (Polynomial.C (η i) * Polynomial.X)) +
          AddMonoidAlgebra.single (2 * β - 2)
            (Polynomial.C (η i) * Polynomial.X * (Polynomial.C (η i) * Polynomial.X))) =
        AddMonoidAlgebra.single (2 : ℝ) (Polynomial.C (ξ i) * Polynomial.C (ξ i)) +
        (AddMonoidAlgebra.single β (Polynomial.C (η i) * Polynomial.X * Polynomial.C (ξ i)) +
          AddMonoidAlgebra.single β (Polynomial.C (ξ i) * (Polynomial.C (η i) * Polynomial.X))) +
        AddMonoidAlgebra.single (2 * β - 2)
          (Polynomial.C (η i) * Polynomial.X * (Polynomial.C (η i) * Polynomial.X)) := by abel
    rw [hrearr, ← AddMonoidAlgebra.single_add]
    have hp1 : Polynomial.C (ξ i) * Polynomial.C (ξ i) = Polynomial.C (ξ i * ξ i) := by
      rw [← map_mul]
    have hp2 : Polynomial.C (η i) * Polynomial.X * Polynomial.C (ξ i) +
        Polynomial.C (ξ i) * (Polynomial.C (η i) * Polynomial.X) =
        Polynomial.C (2 * (ξ i * η i)) * Polynomial.X := by
      simp only [map_mul, map_ofNat]
      ring
    have hp3 : Polynomial.C (η i) * Polynomial.X * (Polynomial.C (η i) * Polynomial.X) =
        Polynomial.C (η i * η i) * Polynomial.X ^ 2 := by
      simp only [map_mul]
      ring
    rw [hp1, hp2, hp3]
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hsum_single : ∀ (γ : ℝ) (f : Fin n → Polynomial ℂ),
      (∑ i : Fin n, AddMonoidAlgebra.single γ (f i)) = AddMonoidAlgebra.single γ (∑ i : Fin n, f i) := by
    intro γ f
    exact (map_sum (AddMonoidAlgebra.singleAddHom γ) f Finset.univ).symm
  rw [hsum_single, hsum_single, hsum_single]
  have h1 : (∑ i : Fin n, Polynomial.C (ξ i * ξ i)) = 0 := by
    rw [← map_sum, ← cdotC, hnull, map_zero]
  have h2 : (∑ i : Fin n, Polynomial.C (2 * (ξ i * η i)) * Polynomial.X) = Polynomial.X := by
    rw [← Finset.sum_mul, ← map_sum, ← Finset.mul_sum, ← cdotC, two_mul_cdotC_dualNull hξ,
      map_one, one_mul]
  have h3 : (∑ i : Fin n, Polynomial.C (η i * η i) * Polynomial.X ^ 2) = 0 := by
    rw [← Finset.sum_mul, ← map_sum, ← cdotC, cdotC_dualNull_self hnull, map_zero, zero_mul]
  rw [h1, h2, h3, AddMonoidAlgebra.single_zero, AddMonoidAlgebra.single_zero, zero_add, add_zero]

lemma evalCurve_aeval_sumSq {n : ℕ} (β : ℝ) {ξ : Fin n → ℂ} (hξ : ξ ≠ 0) (hnull : cdotC ξ ξ = 0)
    (P : Polynomial (MvPolynomial (Fin n) ℂ)) :
    evalCurve β ξ (dualNull ξ) (Polynomial.aeval (sumSq n ℂ) P) =
      evalCurvePoly β ξ (dualNull ξ) P := by
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, evalCurve_sumSq β hξ hnull, evalCurvePoly]
  rfl

lemma hasTopBound_evalCurve_hom {n : ℕ} {β : ℝ} (hβ2 : β < 2) (ξ η : Fin n → ℂ)
    {f : MvPolynomial (Fin n) ℂ} {b : ℕ} (hf : f.IsHomogeneous b) :
    HasTopBound (b : ℝ) (Polynomial.C (MvPolynomial.eval ξ f)) (evalCurve β ξ η f) := by
  rw [MvPolynomial.as_sum f, map_sum, map_sum, map_sum]
  refine HasTopBound.sum f.support (b : ℝ) _ _ fun d hd => ?_
  have hdb : d.sum (fun _ e => e) = b := isHomogeneous_sum_eq hf hd
  rw [monomial_eq, map_mul, map_mul, map_mul]
  have hC : HasTopBound (0 : ℝ) (Polynomial.C (f.coeff d)) (evalCurve β ξ η (C (f.coeff d))) := by
    rw [evalCurve, MvPolynomial.eval₂Hom_C]
    exact HasTopBound.single 0 (Polynomial.C (f.coeff d))
  have hprod : HasTopBound (b : ℝ)
      (Polynomial.C (Finsupp.prod d fun i k => ξ i ^ k))
      (evalCurve β ξ η (Finsupp.prod d fun i k => X i ^ k)) := by
    have haux : ∀ (s : Finset (Fin n)),
        HasTopBound ((∑ i ∈ s, d i : ℕ) : ℝ)
          (Polynomial.C (∏ i ∈ s, ξ i ^ d i))
          (evalCurve β ξ η (∏ i ∈ s, X i ^ d i)) := by
      classical
      intro s
      induction s using Finset.induction with
      | empty =>
          simp only [Finset.sum_empty, Nat.cast_zero, Finset.prod_empty, map_one]
          rw [AddMonoidAlgebra.one_def]
          exact HasTopBound.single (0 : ℝ) (1 : Polynomial ℂ)
      | @insert i s hi ih =>
          rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi,
            map_mul, map_mul, Nat.cast_add]
          have hXi : HasTopBound (1 : ℝ) (Polynomial.C (ξ i)) (evalCurve β ξ η (X i)) := by
            rw [evalCurve, MvPolynomial.eval₂Hom_X']
            have h1 := HasTopBound.single (1 : ℝ) (Polynomial.C (ξ i))
            have h2 := (HasTopBound.single (β - 1) (Polynomial.C (η i) * Polynomial.X)).of_lt
              (α₂ := (1 : ℝ)) (by linarith)
            simpa using h1.add h2
          have hXpow : HasTopBound ((d i : ℕ) : ℝ) (Polynomial.C (ξ i ^ d i))
              (evalCurve β ξ η (X i ^ d i)) := by
            rw [map_pow]
            simpa [map_pow] using hXi.pow (d i)
          exact hXpow.mul ih
    rw [Finsupp.prod, Finsupp.prod, ← hdb]
    exact haux d.support
  have hm := hC.mul hprod
  rw [zero_add] at hm
  have hev : MvPolynomial.eval ξ (Finsupp.prod d fun i k => (X i : MvPolynomial (Fin n) ℂ) ^ k) =
      Finsupp.prod d fun i k => ξ i ^ k := by
    rw [Finsupp.prod, Finsupp.prod, map_prod]
    refine Finset.prod_congr rfl fun i _ => by simp
  rwa [MvPolynomial.eval_C, hev]

lemma hasTopBound_evalCurvePoly {n : ℕ} {β α : ℝ} (hβ2 : β < 2) (ξ η : Fin n → ℂ)
    {P₀ P : Polynomial (MvPolynomial (Fin n) ℂ)} (hP : HasWeightTop β α P₀ P) :
    HasTopBound α (P₀.map (MvPolynomial.eval ξ)) (evalCurvePoly β ξ η P) := by
  have hmon : ∀ (Q : Polynomial (MvPolynomial (Fin n) ℂ)),
      evalCurvePoly β ξ η Q =
        ∑ j ∈ Q.support, ∑ b ∈ Finset.range ((Q.coeff j).totalDegree + 1),
          evalCurve β ξ η (MvPolynomial.homogeneousComponent b (Q.coeff j)) *
            AddMonoidAlgebra.single ((j : ℝ) * β) (Polynomial.X ^ j) := by
    intro Q
    let φ := Polynomial.eval₂RingHom (evalCurve β ξ η) (AddMonoidAlgebra.single β Polynomial.X)
    change φ Q = _
    conv_lhs => rw [Q.as_sum_support]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change Polynomial.eval₂ (evalCurve β ξ η) (AddMonoidAlgebra.single β Polynomial.X)
      (Polynomial.monomial j (Q.coeff j)) = _
    rw [Polynomial.eval₂_monomial]
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent (Q.coeff j)]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [AddMonoidAlgebra.single_pow, nsmul_eq_mul]
  have hQ0 : HasTopBound α (P₀.map (MvPolynomial.eval ξ)) (evalCurvePoly β ξ η P₀) := by
    rw [hmon P₀]
    have hmap : P₀.map (MvPolynomial.eval ξ) =
        ∑ j ∈ P₀.support, ∑ b ∈ Finset.range ((P₀.coeff j).totalDegree + 1),
          Polynomial.C (MvPolynomial.eval ξ (MvPolynomial.homogeneousComponent b (P₀.coeff j))) *
            Polynomial.X ^ j := by
      conv_lhs => rw [P₀.as_sum_support]
      rw [Polynomial.map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
      conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent (P₀.coeff j)]
      rw [map_sum, map_sum, Finset.sum_mul]
    rw [hmap]
    refine HasTopBound.sum P₀.support α _ _ fun j _ =>
      HasTopBound.sum _ α _ _ fun b _ => ?_
    by_cases h0 : MvPolynomial.homogeneousComponent b (P₀.coeff j) = 0
    · rw [h0, map_zero, map_zero, map_zero, zero_mul, zero_mul]
      exact HasTopBound.zero α
    · have hw := hP.1 j b h0
      have hb := hasTopBound_evalCurve_hom hβ2 ξ η
        (MvPolynomial.homogeneousComponent_isHomogeneous b (P₀.coeff j))
      have hs := HasTopBound.single ((j : ℝ) * β) (Polynomial.X ^ j : Polynomial ℂ)
      have hm := hb.mul hs
      rwa [hw] at hm
  have hrem : HasTopBound α 0 (evalCurvePoly β ξ η (P - P₀)) := by
    rw [hmon (P - P₀)]
    have h0sum : (0 : Polynomial ℂ) = ∑ _j ∈ (P - P₀).support,
        ∑ _b ∈ Finset.range (((P - P₀).coeff _j).totalDegree + 1), (0 : Polynomial ℂ) := by simp
    rw [h0sum]
    refine HasTopBound.sum (P - P₀).support α _ _ fun j _ =>
      HasTopBound.sum _ α _ _ fun b _ => ?_
    by_cases h0 : MvPolynomial.homogeneousComponent b ((P - P₀).coeff j) = 0
    · rw [h0, map_zero, zero_mul]
      exact HasTopBound.zero α
    · have hw := hP.2 j b h0
      have hb := hasTopBound_evalCurve_hom hβ2 ξ η
        (MvPolynomial.homogeneousComponent_isHomogeneous b ((P - P₀).coeff j))
      have hs := HasTopBound.single ((j : ℝ) * β) (Polynomial.X ^ j : Polynomial ℂ)
      exact (hb.mul hs).of_lt hw
  have hsplit : evalCurvePoly β ξ η P =
      evalCurvePoly β ξ η P₀ + evalCurvePoly β ξ η (P - P₀) := by
    conv_lhs => rw [← add_sub_cancel P₀ P]
    rw [evalCurvePoly, Polynomial.eval₂_add]
    rfl
  rw [hsplit]
  simpa using hQ0.add hrem

end WeightedBracketAndLaurent

/-! ### Section 4: Lemma 5.1 (`avybc:cone`) at infinity -/

section ConeLemmaInfinity

private lemma isRoot_of_dvd_mul_derivative {L B : Polynomial ℂ} (hL : L ≠ 0)
    (hdvd : L ∣ B * L.derivative) {z : ℂ} (hz : L.eval z = 0) :
    B.eval z = 0 := by
  set k := L.rootMultiplicity z
  have hk_pos : 0 < k := (Polynomial.rootMultiplicity_pos hL).mpr hz
  obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hk_pos)
  obtain ⟨Q, hQ⟩ := Polynomial.pow_rootMultiplicity_dvd L z
  change L = (Polynomial.X - Polynomial.C z) ^ k * Q at hQ
  have hQz : Q.eval z ≠ 0 := by
    intro h0
    obtain ⟨R₀, hR₀⟩ := Polynomial.dvd_iff_isRoot.mpr h0
    have hdvd1 : (Polynomial.X - Polynomial.C z) ^ (k + 1) ∣ L := by
      refine ⟨R₀, ?_⟩
      rw [hQ, hR₀, pow_succ]
      ring
    have hle : k + 1 ≤ k := (Polynomial.le_rootMultiplicity_iff hL).mpr hdvd1
    omega
  have hLder : L.derivative = (Polynomial.X - Polynomial.C z) ^ k' *
      (Polynomial.C ((k' + 1 : ℕ) : ℂ) * Q + (Polynomial.X - Polynomial.C z) * Q.derivative) := by
    rw [hQ, hk', Polynomial.derivative_mul, Polynomial.derivative_pow,
      Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
      mul_one, pow_succ]
    simp only [Nat.add_sub_cancel, Polynomial.C_eq_natCast]
    ring
  obtain ⟨H, hH⟩ := hdvd
  rw [hLder] at hH
  conv_rhs at hH => rw [hQ, hk']
  have hpow_ne : (Polynomial.X - Polynomial.C z) ^ k' ≠ 0 :=
    pow_ne_zero k' (Polynomial.X_sub_C_ne_zero z)
  have hcancel : (Polynomial.X - Polynomial.C z) ^ k' *
      (B * (Polynomial.C ((k' + 1 : ℕ) : ℂ) * Q + (Polynomial.X - Polynomial.C z) * Q.derivative)) =
      (Polynomial.X - Polynomial.C z) ^ k' * ((Polynomial.X - Polynomial.C z) * Q * H) := by
    rw [pow_succ] at hH
    linear_combination hH
  have heq := mul_left_cancel₀ hpow_ne hcancel
  have hev := congrArg (Polynomial.eval z) heq
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_self, zero_mul, add_zero] at hev
  have hkC : ((k' + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (mul_eq_zero.mp hev).resolve_right (mul_ne_zero hkC hQz)

private lemma eq_C_mul_X_sub_C_pow_of_roots_subset {V : Polynomial ℂ} {D : ℕ} (hD : 1 ≤ D)
    (hdeg : V.natDegree = D)
    (hroots : ∀ z : ℂ, V.derivative.eval z = 0 → V.eval z = 0) :
    ∃ a bstar : ℂ, a ≠ 0 ∧ V = Polynomial.C a * (Polynomial.X - Polynomial.C bstar) ^ D := by
  have hVne : V ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  have hD1C : ((D - 1 : ℕ) : ℂ) + 1 = (D : ℂ) := by
    rw [Nat.cast_sub hD, Nat.cast_one]; ring
  have hV'coeff : V.derivative.coeff (D - 1) = (D : ℂ) * V.coeff D := by
    rw [Polynomial.coeff_derivative, show D - 1 + 1 = D by omega, hD1C, mul_comm]
  have hV'coeff_ne : V.derivative.coeff (D - 1) ≠ 0 := by
    rw [hV'coeff]
    have hlc : V.coeff D ≠ 0 := by
      rw [← hdeg]; exact Polynomial.leadingCoeff_ne_zero.mpr hVne
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hlc
  have hV'deg : V.derivative.natDegree = D - 1 := by
    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero hV'coeff_ne)
    exact le_trans (Polynomial.natDegree_derivative_le V) (by omega)
  have hV'ne : V.derivative ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hV'coeff_ne
    exact hV'coeff_ne rfl
  have hle_roots : V.derivative.roots ≤ V.roots := by
    rw [Multiset.le_iff_count]
    intro z
    rw [Polynomial.count_roots, Polynomial.count_roots]
    by_cases hrz : V.derivative.eval z = 0
    · have hVz : V.eval z = 0 := hroots z hrz
      set m := V.rootMultiplicity z
      have hm_pos : 0 < m := (Polynomial.rootMultiplicity_pos hVne).mpr hVz
      obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hm_pos)
      obtain ⟨Q, hQ⟩ := Polynomial.pow_rootMultiplicity_dvd V z
      change V = (Polynomial.X - Polynomial.C z) ^ m * Q at hQ
      have hQz : Q.eval z ≠ 0 := by
        intro h0
        obtain ⟨R₀, hR₀⟩ := Polynomial.dvd_iff_isRoot.mpr h0
        have hdvd1 : (Polynomial.X - Polynomial.C z) ^ (m + 1) ∣ V := by
          refine ⟨R₀, ?_⟩
          rw [hQ, hR₀, pow_succ]
          ring
        have hle : m + 1 ≤ m := (Polynomial.le_rootMultiplicity_iff hVne).mpr hdvd1
        omega
      have hVder : V.derivative = (Polynomial.X - Polynomial.C z) ^ m' *
          (Polynomial.C ((m' + 1 : ℕ) : ℂ) * Q + (Polynomial.X - Polynomial.C z) * Q.derivative) := by
        rw [hQ, hm', Polynomial.derivative_mul, Polynomial.derivative_pow,
          Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
          mul_one, pow_succ]
        simp only [Nat.add_sub_cancel, Polynomial.C_eq_natCast]
        ring
      have hnotdvd : ¬ (Polynomial.X - Polynomial.C z) ^ (m' + 1) ∣ V.derivative := by
        rintro ⟨H, hH⟩
        rw [hVder, pow_succ] at hH
        have hpow_ne : (Polynomial.X - Polynomial.C z) ^ m' ≠ 0 :=
          pow_ne_zero m' (Polynomial.X_sub_C_ne_zero z)
        have hcancel : (Polynomial.X - Polynomial.C z) ^ m' *
            (Polynomial.C ((m' + 1 : ℕ) : ℂ) * Q + (Polynomial.X - Polynomial.C z) * Q.derivative) =
            (Polynomial.X - Polynomial.C z) ^ m' * ((Polynomial.X - Polynomial.C z) * H) := by
          linear_combination hH
        have heq := mul_left_cancel₀ hpow_ne hcancel
        have hev := congrArg (Polynomial.eval z) heq
        simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, sub_self, zero_mul, add_zero] at hev
        exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hQz hev
      have hlt : V.derivative.rootMultiplicity z < m' + 1 := by
        by_contra hge
        push Not at hge
        exact hnotdvd ((Polynomial.le_rootMultiplicity_iff hV'ne).mp hge)
      omega
    · have h0 : V.derivative.rootMultiplicity z = 0 :=
        Polynomial.rootMultiplicity_eq_zero hrz
      omega
  have hdvd : V.derivative ∣ V :=
    (Polynomial.Splits.dvd_iff_roots_le_roots (IsAlgClosed.splits V.derivative) hV'ne hVne).mpr hle_roots
  obtain ⟨Q, hQ⟩ := hdvd
  have hQne : Q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hQ
    exact hVne hQ
  have hQdeg : Q.natDegree = 1 := by
    have hmul := Polynomial.natDegree_mul hV'ne hQne
    rw [← hQ, hdeg, hV'deg] at hmul
    omega
  have hQlc : Q.leadingCoeff = 1 / (D : ℂ) := by
    have hlc := congrArg Polynomial.leadingCoeff hQ
    rw [Polynomial.leadingCoeff_mul] at hlc
    have hV'lc : V.derivative.leadingCoeff = (D : ℂ) * V.leadingCoeff := by
      rw [Polynomial.leadingCoeff, hV'deg, hV'coeff, Polynomial.leadingCoeff, hdeg]
    rw [hV'lc] at hlc
    have hVlc_ne : V.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hVne
    have hDne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : V.leadingCoeff * ((D : ℂ) * Q.leadingCoeff - 1) = 0 := by linear_combination -hlc
    have h2 : (D : ℂ) * Q.leadingCoeff - 1 = 0 := (mul_eq_zero.mp h1).resolve_left hVlc_ne
    field_simp [hDne]
    linear_combination h2
  let bstar : ℂ := - (D : ℂ) * Q.coeff 0
  have hQ_eq : Polynomial.C (D : ℂ) * Q = Polynomial.X - Polynomial.C bstar := by
    refine poly_ext fun k => ?_
    rcases k with _ | _ | k
    · simp [bstar]
    · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X,
        Polynomial.coeff_C, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_zero]
      have h1 : Q.coeff 1 = Q.leadingCoeff := by rw [Polynomial.leadingCoeff, hQdeg]
      rw [h1, hQlc]
      have hDne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hDne]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero,
        Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
      simp
  have hODE : Polynomial.C (D : ℂ) * V = (Polynomial.X - Polynomial.C bstar) * V.derivative := by
    calc
      Polynomial.C (D : ℂ) * V = Polynomial.C (D : ℂ) * (V.derivative * Q) := by
        conv_lhs => rw [hQ]
      _ = (Polynomial.C (D : ℂ) * Q) * V.derivative := by ring
      _ = (Polynomial.X - Polynomial.C bstar) * V.derivative := by rw [hQ_eq]
  let W : Polynomial ℂ := V.comp (Polynomial.X + Polynomial.C bstar)
  have hWder : W.derivative = V.derivative.comp (Polynomial.X + Polynomial.C bstar) := by
    dsimp [W]
    rw [Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_X,
      Polynomial.derivative_C, add_zero, one_mul]
  have hWODE : Polynomial.C (D : ℂ) * W = Polynomial.X * W.derivative := by
    have hc := congrArg (fun p => p.comp (Polynomial.X + Polynomial.C bstar)) hODE
    simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.C_comp, Polynomial.X_comp,
      add_sub_cancel_right] at hc
    rw [hWder]
    exact hc
  have hWcoeff : ∀ k : ℕ, k ≠ D → W.coeff k = 0 := by
    intro k hk
    have hc := congrArg (fun p => p.coeff k) hWODE
    rw [Polynomial.coeff_C_mul] at hc
    have hXder : (Polynomial.X * W.derivative).coeff k = (k : ℂ) * W.coeff k := by
      cases k with
      | zero => rw [mul_comm, Polynomial.coeff_mul_X_zero]; simp
      | succ k' =>
          rw [mul_comm, Polynomial.coeff_mul_X, Polynomial.coeff_derivative]
          push_cast
          ring
    rw [hXder] at hc
    have hdiff : ((D : ℂ) - (k : ℂ)) * W.coeff k = 0 := by linear_combination hc
    have hne : (D : ℂ) - (k : ℂ) ≠ 0 := by
      intro h0
      apply hk
      exact Nat.cast_injective (sub_eq_zero.mp h0).symm
    exact (mul_eq_zero.mp hdiff).resolve_left hne
  set a : ℂ := W.coeff D
  have hW_eq : W = Polynomial.C a * Polynomial.X ^ D := by
    refine poly_ext fun k => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hk : k = D
    · subst hk; simp [a]
    · simp [hk, hWcoeff k hk]
  have hV_eq : V = Polynomial.C a * (Polynomial.X - Polynomial.C bstar) ^ D := by
    have hcomp : W.comp (Polynomial.X - Polynomial.C bstar) = V := by
      dsimp [W]
      rw [Polynomial.comp_assoc]
      simp [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
    rw [← hcomp, hW_eq, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
      Polynomial.X_comp]
  have ha_ne : a ≠ 0 := by
    intro h0
    apply hVne
    rw [hV_eq, h0, map_zero, zero_mul]
  exact ⟨a, bstar, ha_ne, hV_eq⟩

private lemma map_betaBracketTop {n : ℕ} (β α γ : ℝ) (ξ : Fin n → ℂ)
    (P₀ Q₀ : Polynomial (MvPolynomial (Fin n) ℂ)) :
    (betaBracketTop β α γ P₀ Q₀).map (MvPolynomial.eval ξ) =
      Polynomial.C (2 * (α : ℂ)) * P₀.map (MvPolynomial.eval ξ) *
          (Q₀.map (MvPolynomial.eval ξ)).derivative +
        Polynomial.C (2 * (γ : ℂ)) * Q₀.map (MvPolynomial.eval ξ) *
          (P₀.map (MvPolynomial.eval ξ)).derivative +
        Polynomial.C (4 * (1 - (β : ℂ))) * Polynomial.X *
          (P₀.map (MvPolynomial.eval ξ)).derivative *
          (Q₀.map (MvPolynomial.eval ξ)).derivative := by
  rw [betaBracketTop]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    MvPolynomial.eval_C, Polynomial.derivative_map]

/-- **Lemma 5.1 (`avybc:cone`) at infinity (`X = z`, `0 < β < 2`)**:
Let `v ∈ ℂ[z₀, …, z_{n-1}]` satisfy `G(v) ∣ q(v)`, let `A(z, s)` recover `v` at `s = z · z`,
let `D ≥ 1`, and let `0 < β < 2`. Suppose `t^{-β D} A(t z, t^β s) → A₀(z, s)` term by term
as `t → ∞` (expressed algebraically as `HasWeightTop β (β * D) A₀ A`). If `ξ ∈ ℂⁿ` is a nonzero
null vector (`ξ · ξ = 0`) such that `V(s) = A₀(ξ, s)` has degree `D`, then
`V(s) = a (s - b_*)^D` with `a ≠ 0`, and `b_* = 0` unless `β = 1`. -/
theorem lemma_cone_infinity {n D : ℕ} (hD : 1 ≤ D)
    {v : MvPolynomial (Fin n) ℂ} (hdvd : gradSq v ∣ infLap v)
    {A A₀ : Polynomial (MvPolynomial (Fin n) ℂ)}
    (hA : Polynomial.aeval (sumSq n ℂ) A = v)
    {β : ℝ} (hβ0 : 0 < β) (hβ2 : β < 2)
    (htop : HasWeightTop β (β * (D : ℝ)) A₀ A)
    {ξ : Fin n → ℂ} (hξ : ξ ≠ 0) (hnull : cdotC ξ ξ = 0)
    (hVdeg : (A₀.map (MvPolynomial.eval ξ)).natDegree = D) :
    ∃ (a bstar : ℂ), a ≠ 0 ∧
      A₀.map (MvPolynomial.eval ξ) = Polynomial.C a * (Polynomial.X - Polynomial.C bstar) ^ D ∧
      (β ≠ 1 → bstar = 0) := by
  set V : Polynomial ℂ := A₀.map (MvPolynomial.eval ξ)
  have hVne : V ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hVdeg
    omega
  set Cpoly := betaBracket A A
  set Jpoly := betaBracket A Cpoly
  set C₀ := betaBracketTop β (β * (D : ℝ)) (β * (D : ℝ)) A₀ A₀
  have hCtop : HasWeightTop β (β * (2 * (D : ℝ) - 1)) C₀ Cpoly := by
    have h := htop.apply_betaBracket hβ2 htop
    rwa [show β * (D : ℝ) + β * (D : ℝ) - β = β * (2 * (D : ℝ) - 1) by ring] at h
  set J₀poly := betaBracketTop β (β * (D : ℝ)) (β * (2 * (D : ℝ) - 1)) A₀ C₀
  have hJtop : HasWeightTop β (β * (3 * (D : ℝ) - 2)) J₀poly Jpoly := by
    have h := htop.apply_betaBracket hβ2 hCtop
    rwa [show β * (D : ℝ) + β * (2 * (D : ℝ) - 1) - β = β * (3 * (D : ℝ) - 2) by ring] at h
  set L : Polynomial ℂ := 4 * V.derivative *
    (Polynomial.C ((β : ℂ) * (D : ℂ)) * V + Polynomial.C (1 - (β : ℂ)) * Polynomial.X * V.derivative)
  set B : Polynomial ℂ :=
    Polynomial.C ((β : ℂ) * (D : ℂ)) * V +
      2 * Polynomial.C (1 - (β : ℂ)) * Polynomial.X * V.derivative
  set J₀ : Polynomial ℂ :=
    2 * B * L.derivative + 2 * Polynomial.C ((β : ℂ) * (2 * (D : ℂ) - 1)) * V.derivative * L
  have hC₀_map : C₀.map (MvPolynomial.eval ξ) = L := by
    rw [map_betaBracketTop]
    dsimp only [L]
    simp only [Complex.ofReal_mul, Complex.ofReal_natCast, map_mul, map_sub, map_one, map_ofNat]
    ring
  have hJ₀_map : J₀poly.map (MvPolynomial.eval ξ) = J₀ := by
    rw [map_betaBracketTop, hC₀_map]
    dsimp only [J₀, B]
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_natCast,
      Complex.ofReal_ofNat, Complex.ofReal_one, map_mul, map_sub, map_one, map_ofNat]
    ring
  -- Check that `L ≠ 0`
  have hL_ne : L ≠ 0 := by
    have hD1C : ((D - 1 : ℕ) : ℂ) + 1 = (D : ℂ) := by
      rw [Nat.cast_sub hD, Nat.cast_one]; ring
    have hV'lc : V.derivative.coeff (D - 1) = (D : ℂ) * V.coeff D := by
      rw [Polynomial.coeff_derivative, show D - 1 + 1 = D by omega, hD1C, mul_comm]
    let M : Polynomial ℂ := Polynomial.C ((β : ℂ) * (D : ℂ)) * V +
      Polynomial.C (1 - (β : ℂ)) * Polynomial.X * V.derivative
    have hMcoeff : M.coeff D = (D : ℂ) * V.coeff D := by
      dsimp only [M]
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul,
        mul_assoc (Polynomial.C (1 - (β : ℂ))), Polynomial.coeff_C_mul]
      have hXV' : (Polynomial.X * V.derivative).coeff D = (D : ℂ) * V.coeff D := by
        obtain ⟨D', hD'⟩ : ∃ D', D = D' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
        rw [hD', mul_comm, Polynomial.coeff_mul_X, Polynomial.coeff_derivative]
        push_cast
        ring
      rw [hXV']
      ring
    have hlc : V.coeff D ≠ 0 := by
      rw [← hVdeg]; exact Polynomial.leadingCoeff_ne_zero.mpr hVne
    have hMne : M ≠ 0 := by
      intro h0
      have hc := congrArg (fun p => p.coeff D) h0
      rw [hMcoeff, Polynomial.coeff_zero] at hc
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hlc hc
    have hV'ne : V.derivative ≠ 0 := by
      intro h0
      have hc := congrArg (fun p => p.coeff (D - 1)) h0
      rw [hV'lc, Polynomial.coeff_zero] at hc
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hlc hc
    exact mul_ne_zero (mul_ne_zero (by norm_num) hV'ne) hMne
  -- Extract `L ∣ J₀` from `G(v) ∣ q(v)` via `evalCurve` in `LaurentPoly`
  obtain ⟨K, hK⟩ := hdvd
  have h2q : 2 * infLap v = (2 * K) * gradSq v := by
    rw [hK]; ring
  have hcurve : evalCurve β ξ (dualNull ξ) (2 * infLap v) =
      evalCurve β ξ (dualNull ξ) (2 * K) * evalCurve β ξ (dualNull ξ) (gradSq v) := by
    rw [h2q, map_mul]
  have hG_bound : HasTopBound (β * (2 * (D : ℝ) - 1)) L
      (evalCurve β ξ (dualNull ξ) (gradSq v)) := by
    rw [← hA, gradSq_aeval_sumSq, evalCurve_aeval_sumSq β hξ hnull, ← hC₀_map]
    exact hasTopBound_evalCurvePoly hβ2 ξ (dualNull ξ) hCtop
  have hJ_bound : HasTopBound (β * (3 * (D : ℝ) - 2)) J₀
      (evalCurve β ξ (dualNull ξ) (2 * infLap v)) := by
    rw [← hA, two_mul_infLap_aeval_sumSq, evalCurve_aeval_sumSq β hξ hnull, ← hJ₀_map]
    exact hasTopBound_evalCurvePoly hβ2 ξ (dualNull ξ) hJtop
  have hL_dvd_J₀ : L ∣ J₀ := dvd_of_mul_eq_hasTopBound hcurve hG_bound hL_ne hJ_bound
  -- Deduce `L ∣ B * L'`
  have hL_dvd_BL' : L ∣ B * L.derivative := by
    have h1 : L ∣ 2 * B * L.derivative := by
      have hsub : 2 * B * L.derivative =
          J₀ - 2 * Polynomial.C ((β : ℂ) * (2 * (D : ℂ) - 1)) * V.derivative * L := by
        dsimp only [J₀]; ring
      rw [hsub]
      exact dvd_sub hL_dvd_J₀ (dvd_mul_left L _)
    obtain ⟨Q, hQ⟩ := h1
    refine ⟨Polynomial.C (1 / 2 : ℂ) * Q, ?_⟩
    have h2 : (Polynomial.C (1 / 2 : ℂ) : Polynomial ℂ) * (2 : Polynomial ℂ) = 1 := by
      rw [show (2 : Polynomial ℂ) = Polynomial.C 2 from (map_ofNat Polynomial.C 2).symm,
        ← map_mul]
      norm_num
    calc
      B * L.derivative = 1 * (B * L.derivative) := (one_mul _).symm
      _ = Polynomial.C (1 / 2 : ℂ) * (2 * B * L.derivative) := by
          rw [← h2]; ring
      _ = Polynomial.C (1 / 2 : ℂ) * (L * Q) := by rw [hQ]
      _ = L * (Polynomial.C (1 / 2 : ℂ) * Q) := by ring
  -- Every root of `L` is a root of `B`
  have hroot_B : ∀ z : ℂ, L.eval z = 0 → B.eval z = 0 :=
    fun z hz => isRoot_of_dvd_mul_derivative hL_ne hL_dvd_BL' hz
  -- Hence every root of `V'` is a root of `V`
  have hroot_V : ∀ z : ℂ, V.derivative.eval z = 0 → V.eval z = 0 := by
    intro z hz
    have hLz : L.eval z = 0 := by
      dsimp only [L]
      simp [hz]
    have hBz : B.eval z = 0 := hroot_B z hLz
    dsimp only [B] at hBz
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_ofNat, hz, mul_zero, add_zero] at hBz
    have hβD : (β : ℂ) * (D : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hβ0)) (Nat.cast_ne_zero.mpr (by omega))
    exact (mul_eq_zero.mp hBz).resolve_left hβD
  -- Conclude `V = C a * (X - C bstar)^D`
  obtain ⟨a, bstar, ha, hVeq⟩ := eq_C_mul_X_sub_C_pow_of_roots_subset hD hVdeg hroot_V
  refine ⟨a, bstar, ha, hVeq, ?_⟩
  -- Prove `bstar = 0` unless `β = 1`
  intro hβ1
  by_contra hbstar
  have hV'eq : V.derivative =
      Polynomial.C (a * (D : ℂ)) * (Polynomial.X - Polynomial.C bstar) ^ (D - 1) := by
    rw [hVeq, Polynomial.derivative_C_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one, map_mul,
      Polynomial.C_eq_natCast]
    ring
  have hL_eval : L.eval ((β : ℂ) * bstar) = 0 := by
    have hfactor : Polynomial.C ((β : ℂ) * (D : ℂ)) * V +
        Polynomial.C (1 - (β : ℂ)) * Polynomial.X * V.derivative =
        Polynomial.C (a * (D : ℂ)) * (Polynomial.X - Polynomial.C bstar) ^ (D - 1) *
          (Polynomial.X - Polynomial.C ((β : ℂ) * bstar)) := by
      rw [hV'eq, hVeq]
      have hpow : (Polynomial.X - Polynomial.C bstar) ^ D =
          (Polynomial.X - Polynomial.C bstar) ^ (D - 1) * (Polynomial.X - Polynomial.C bstar) := by
        rw [← pow_succ, show D - 1 + 1 = D by omega]
      rw [hpow]
      simp only [map_mul, map_sub, map_one]
      ring
    dsimp only [L]
    rw [hfactor]
    simp
  have hB_eval := hroot_B ((β : ℂ) * bstar) hL_eval
  have hB_factor : B = Polynomial.C (a * (D : ℂ)) * (Polynomial.X - Polynomial.C bstar) ^ (D - 1) *
      (Polynomial.C (β : ℂ) * (Polynomial.X - Polynomial.C bstar) +
        2 * Polynomial.C (1 - (β : ℂ)) * Polynomial.X) := by
    dsimp only [B]
    rw [hV'eq, hVeq]
    have hpow : (Polynomial.X - Polynomial.C bstar) ^ D =
        (Polynomial.X - Polynomial.C bstar) ^ (D - 1) * (Polynomial.X - Polynomial.C bstar) := by
      rw [← pow_succ, show D - 1 + 1 = D by omega]
    rw [hpow]
    simp only [map_mul, map_sub, map_one]
    ring
  rw [hB_factor] at hB_eval
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat] at hB_eval
  have hsimp1 : (β : ℂ) * bstar - bstar = ((β : ℂ) - 1) * bstar := by ring
  have hsimp2 : (β : ℂ) * ((β : ℂ) * bstar - bstar) + 2 * (1 - (β : ℂ)) * ((β : ℂ) * bstar) =
      (β : ℂ) * (1 - (β : ℂ)) * bstar := by ring
  rw [hsimp2, hsimp1] at hB_eval
  have hβC0 : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hβ0)
  have hβC1 : (β : ℂ) - 1 ≠ 0 := by
    intro h0
    apply hβ1
    exact Complex.ofReal_injective (sub_eq_zero.mp h0)
  have h1βC : 1 - (β : ℂ) ≠ 0 := by
    intro h0
    apply hβC1
    linear_combination -h0
  have hne : a * (D : ℂ) * (((β : ℂ) - 1) * bstar) ^ (D - 1) *
      ((β : ℂ) * (1 - (β : ℂ)) * bstar) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ha (Nat.cast_ne_zero.mpr (by omega)))
      (pow_ne_zero _ (mul_ne_zero hβC1 hbstar)))
      (mul_ne_zero (mul_ne_zero hβC0 h1βC) hbstar)
  exact hne hB_eval

end ConeLemmaInfinity

/-! ### Section 5: Translation invariance, radial converse, and Theorem B (`avybc:thmb`) -/

section TheoremB

/-- Translation algebra endomorphism `z ↦ z + a` on `R[z₀, …, z_{n-1}]`. -/
def transHom {n : ℕ} {R : Type*} [CommRing R] (a : Fin n → R) :
    MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R :=
  MvPolynomial.aeval (fun i => X i + C (a i))

lemma transHom_X {n : ℕ} {R : Type*} [CommRing R] (a : Fin n → R) (i : Fin n) :
    transHom a (X i) = X i + C (a i) := by
  simp [transHom]

lemma transHom_C {n : ℕ} {R : Type*} [CommRing R] (a : Fin n → R) (r : R) :
    transHom a (C r) = C r := by
  simp [transHom]

lemma transHom_neg_transHom {n : ℕ} {R : Type*} [CommRing R] (a : Fin n → R)
    (u : MvPolynomial (Fin n) R) :
    transHom (-a) (transHom a u) = u := by
  induction u using MvPolynomial.induction_on with
  | C r => simp [transHom]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp, transHom_X, Pi.neg_apply]

lemma transHom_transHom_neg {n : ℕ} {R : Type*} [CommRing R] (a : Fin n → R)
    (u : MvPolynomial (Fin n) R) :
    transHom a (transHom (-a) u) = u := by
  simpa using transHom_neg_transHom (-a) u

lemma pderiv_transHom {n : ℕ} {R : Type*} [CommRing R] (a : Fin n → R) (i : Fin n)
    (u : MvPolynomial (Fin n) R) :
    pderiv i (transHom a u) = transHom a (pderiv i u) := by
  classical
  induction u using MvPolynomial.induction_on with
  | C r => simp [transHom]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
      simp only [map_mul, transHom_X, pderiv_mul, map_add, pderiv_X, pderiv_C, add_zero, hp]
      by_cases hij : i = j
      · subst hij
        simp [Pi.single_eq_same]
      · simp [Pi.single_eq_of_ne (Ne.symm hij)]

lemma gradSq_transHom {n : ℕ} {R : Type*} [CommRing R] (a : Fin n → R)
    (u : MvPolynomial (Fin n) R) :
    gradSq (transHom a u) = transHom a (gradSq u) := by
  simp only [gradSq, map_sum, map_pow, pderiv_transHom]

lemma infLap_transHom {n : ℕ} {R : Type*} [CommRing R] (a : Fin n → R)
    (u : MvPolynomial (Fin n) R) :
    infLap (transHom a u) = transHom a (infLap u) := by
  simp only [infLap, map_sum, map_mul, pderiv_transHom]

lemma gradSq_dvd_infLap_transHom_iff {n : ℕ} {R : Type*} [CommRing R] (a : Fin n → R)
    (u : MvPolynomial (Fin n) R) :
    gradSq (transHom a u) ∣ infLap (transHom a u) ↔ gradSq u ∣ infLap u := by
  constructor
  · rintro ⟨K, hK⟩
    rw [gradSq_transHom, infLap_transHom] at hK
    have hback := congrArg (transHom (-a)) hK
    rw [map_mul, transHom_neg_transHom, transHom_neg_transHom] at hback
    exact ⟨transHom (-a) K, hback⟩
  · rintro ⟨K, hK⟩
    refine ⟨transHom a K, ?_⟩
    rw [gradSq_transHom, infLap_transHom, hK, map_mul]

lemma pderiv_aeval_poly {n : ℕ} {R : Type*} [CommRing R] (f : MvPolynomial (Fin n) R)
    (P : Polynomial R) (i : Fin n) :
    pderiv i (Polynomial.aeval f P) = Polynomial.aeval f P.derivative * pderiv i f := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add, map_add, Polynomial.derivative_add, map_add, hp, hq]
      ring
  | monomial k r =>
      rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial]
      change pderiv i (C r * f ^ k) = (C (r * (k : R)) * f ^ (k - 1)) * pderiv i f
      rw [LewisContact.pderiv_C_mul, LewisContact.pderiv_pow, map_mul]
      ring

lemma gradSq_dvd_infLap_of_aeval_sumSq {n : ℕ} (P : Polynomial ℝ) :
    gradSq (Polynomial.aeval (sumSq n ℝ) P) ∣ infLap (Polynomial.aeval (sumSq n ℝ) P) := by
  let S : MvPolynomial (Fin n) ℝ := sumSq n ℝ
  let v := Polynomial.aeval S P
  let Q : Polynomial ℝ := 4 * Polynomial.X * P.derivative ^ 2
  have hG : gradSq v = Polynomial.aeval S Q := by
    rw [gradSq]
    have hterm : ∀ i : Fin n, pderiv i v ^ 2 =
        C 4 * (Polynomial.aeval S P.derivative) ^ 2 * X i ^ 2 := by
      intro i
      rw [pderiv_aeval_poly, pderiv_sumSq]
      simp only [map_ofNat]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    change C 4 * Polynomial.aeval S P.derivative ^ 2 * S = Polynomial.aeval S Q
    dsimp only [Q]
    simp only [map_mul, map_pow, map_ofNat, Polynomial.aeval_X]
    ring
  have hQder : Q.derivative =
      4 * P.derivative * (P.derivative + 2 * Polynomial.X * P.derivative.derivative) := by
    dsimp only [Q]
    rw [Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_ofNat,
      zero_mul, zero_add, Polynomial.derivative_X, mul_one, Polynomial.derivative_pow]
    simp only [Nat.cast_ofNat, map_ofNat]
    ring
  have h2q : 2 * infLap v =
      2 * (gradSq v * Polynomial.aeval S (2 * (P.derivative + 2 * Polynomial.X * P.derivative.derivative))) := by
    rw [← gradDir_gradSq, gradDir, hG]
    have hterm : ∀ i : Fin n,
        pderiv i v * pderiv i (Polynomial.aeval S Q) =
          C 4 * Polynomial.aeval S P.derivative * Polynomial.aeval S Q.derivative * X i ^ 2 := by
      intro i
      rw [pderiv_aeval_poly, pderiv_aeval_poly, pderiv_sumSq]
      simp only [map_ofNat]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    change C 4 * Polynomial.aeval S P.derivative * Polynomial.aeval S Q.derivative * S =
      2 * (Polynomial.aeval S Q *
        Polynomial.aeval S (2 * (P.derivative + 2 * Polynomial.X * P.derivative.derivative)))
    rw [hQder]
    dsimp only [Q]
    simp only [map_mul, map_add, map_pow, map_ofNat, Polynomial.aeval_X]
    ring
  refine ⟨Polynomial.aeval S (2 * (P.derivative + 2 * Polynomial.X * P.derivative.derivative)), ?_⟩
  exact mul_left_cancel₀ (two_ne_zero : (2 : MvPolynomial (Fin n) ℝ) ≠ 0) h2q

lemma gradSq_dvd_infLap_of_aeval_shifted_sumSq {n : ℕ} (a : Fin n → ℝ) (P : Polynomial ℝ) :
    gradSq (Polynomial.aeval (∑ i : Fin n, (X i - C (a i)) ^ 2) P) ∣
      infLap (Polynomial.aeval (∑ i : Fin n, (X i - C (a i)) ^ 2) P) := by
  rw [← gradSq_dvd_infLap_transHom_iff a]
  have htrans : transHom a (Polynomial.aeval (∑ i : Fin n, (X i - C (a i)) ^ 2) P) =
      Polynomial.aeval (sumSq n ℝ) P := by
    rw [← Polynomial.aeval_algHom_apply]
    refine congrArg (fun x => Polynomial.aeval x P) ?_
    rw [map_sum, sumSq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_pow, map_sub, transHom_X, transHom_C, add_sub_cancel_right]
  rw [htrans]
  exact gradSq_dvd_infLap_of_aeval_sumSq P

lemma totalDegree_transHom_le {n : ℕ} {R : Type*} [CommRing R] (a : Fin n → R)
    (p : MvPolynomial (Fin n) R) :
    (transHom a p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum p, map_sum]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun d hd => ?_)
  rw [monomial_eq, map_mul, transHom_C]
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add, Finsupp.prod, map_prod]
  refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
  have hsum : (∑ i ∈ d.support, (transHom a ((X i : MvPolynomial (Fin n) R) ^ d i)).totalDegree) ≤
      d.sum (fun _ e => e) := by
    rw [Finsupp.sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [map_pow, transHom_X]
    refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
    have h1 : (X i + C (a i) : MvPolynomial (Fin n) R).totalDegree ≤ 1 := by
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · simpa using totalDegree_X_pow_le (R := R) i 1
      · simp
    nlinarith
  exact le_trans hsum (Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ e => e) hd)

lemma homogeneousComponent_mul_of_totalDegree_le {n : ℕ} {R : Type*} [CommRing R]
    {p q : MvPolynomial (Fin n) R} {d₁ d₂ : ℕ}
    (hp : p.totalDegree ≤ d₁) (hq : q.totalDegree ≤ d₂) :
    MvPolynomial.homogeneousComponent (d₁ + d₂) (p * q) =
      MvPolynomial.homogeneousComponent d₁ p * MvPolynomial.homogeneousComponent d₂ q := by
  have hp' := eq_sum_homogeneousComponent_of_totalDegree_le p hp
  have hq' := eq_sum_homogeneousComponent_of_totalDegree_le q hq
  conv_lhs => rw [hp', hq', Finset.sum_mul]
  rw [map_sum, Finset.sum_eq_single d₁]
  · rw [Finset.mul_sum, map_sum, Finset.sum_eq_single d₂]
    · exact MvPolynomial.homogeneousComponent_eq_self
        ((MvPolynomial.homogeneousComponent_isHomogeneous d₁ p).mul
          (MvPolynomial.homogeneousComponent_isHomogeneous d₂ q))
    · intro k₂ _ hne
      have hhom := (MvPolynomial.homogeneousComponent_isHomogeneous d₁ p).mul
        (MvPolynomial.homogeneousComponent_isHomogeneous k₂ q)
      rw [MvPolynomial.homogeneousComponent_of_mem hhom]
      have hne' : d₂ ≠ k₂ := Ne.symm hne
      simp [hne']
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d₂)) hnot
  · intro k₁ hk₁ hne
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun k₂ hk₂ => ?_
    have hk₁' := Finset.mem_range.mp hk₁
    have hk₂' := Finset.mem_range.mp hk₂
    have hhom := (MvPolynomial.homogeneousComponent_isHomogeneous k₁ p).mul
      (MvPolynomial.homogeneousComponent_isHomogeneous k₂ q)
    rw [MvPolynomial.homogeneousComponent_of_mem hhom]
    have : d₁ + d₂ ≠ k₁ + k₂ := by omega
    simp [this]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d₁)) hnot

lemma homogeneousComponent_mul_sub_one_of_totalDegree_le {n : ℕ} {R : Type*} [CommRing R]
    {p q : MvPolynomial (Fin n) R} {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hp : p.totalDegree ≤ d₁) (hq : q.totalDegree ≤ d₂) :
    MvPolynomial.homogeneousComponent (d₁ + d₂ - 1) (p * q) =
      MvPolynomial.homogeneousComponent d₁ p * MvPolynomial.homogeneousComponent (d₂ - 1) q +
        MvPolynomial.homogeneousComponent (d₁ - 1) p * MvPolynomial.homogeneousComponent d₂ q := by
  have hp' := eq_sum_homogeneousComponent_of_totalDegree_le p hp
  have hq' := eq_sum_homogeneousComponent_of_totalDegree_le q hq
  conv_lhs => rw [hp', hq', Finset.sum_mul]
  rw [map_sum]
  have hsplit : ∀ k₁ ∈ Finset.range (d₁ + 1),
      MvPolynomial.homogeneousComponent (d₁ + d₂ - 1)
        (MvPolynomial.homogeneousComponent k₁ p *
          ∑ k₂ ∈ Finset.range (d₂ + 1), MvPolynomial.homogeneousComponent k₂ q) =
      if k₁ = d₁ then
        MvPolynomial.homogeneousComponent d₁ p * MvPolynomial.homogeneousComponent (d₂ - 1) q
      else if k₁ = d₁ - 1 then
        MvPolynomial.homogeneousComponent (d₁ - 1) p * MvPolynomial.homogeneousComponent d₂ q
      else 0 := by
    intro k₁ hk₁
    have hk₁' := Finset.mem_range.mp hk₁
    rw [Finset.mul_sum, map_sum]
    by_cases h1 : k₁ = d₁
    · subst h1
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single (d₂ - 1)]
      · have hhom := (MvPolynomial.homogeneousComponent_isHomogeneous k₁ p).mul
          (MvPolynomial.homogeneousComponent_isHomogeneous (d₂ - 1) q)
        rw [show k₁ + (d₂ - 1) = k₁ + d₂ - 1 by omega] at hhom
        exact MvPolynomial.homogeneousComponent_eq_self hhom
      · intro k₂ _ hk₂
        have hhom := (MvPolynomial.homogeneousComponent_isHomogeneous k₁ p).mul
          (MvPolynomial.homogeneousComponent_isHomogeneous k₂ q)
        rw [MvPolynomial.homogeneousComponent_of_mem hhom]
        have : k₁ + d₂ - 1 ≠ k₁ + k₂ := by omega
        simp [this]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · by_cases h2 : k₁ = d₁ - 1
      · subst h2
        simp only [h1, ↓reduceIte]
        rw [Finset.sum_eq_single d₂]
        · have hhom := (MvPolynomial.homogeneousComponent_isHomogeneous (d₁ - 1) p).mul
            (MvPolynomial.homogeneousComponent_isHomogeneous d₂ q)
          rw [show d₁ - 1 + d₂ = d₁ + d₂ - 1 by omega] at hhom
          exact MvPolynomial.homogeneousComponent_eq_self hhom
        · intro k₂ _ hk₂
          have hhom := (MvPolynomial.homogeneousComponent_isHomogeneous (d₁ - 1) p).mul
            (MvPolynomial.homogeneousComponent_isHomogeneous k₂ q)
          rw [MvPolynomial.homogeneousComponent_of_mem hhom]
          have : d₁ + d₂ - 1 ≠ d₁ - 1 + k₂ := by omega
          simp [this]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d₂)) hnot
      · simp only [h1, h2, ↓reduceIte]
        refine Finset.sum_eq_zero fun k₂ hk₂ => ?_
        have hk₂' := Finset.mem_range.mp hk₂
        have hhom := (MvPolynomial.homogeneousComponent_isHomogeneous k₁ p).mul
          (MvPolynomial.homogeneousComponent_isHomogeneous k₂ q)
        rw [MvPolynomial.homogeneousComponent_of_mem hhom]
        have : d₁ + d₂ - 1 ≠ k₁ + k₂ := by omega
        simp [this]
  rw [Finset.sum_congr rfl hsplit]
  have hmem1 : d₁ ∈ Finset.range (d₁ + 1) := Finset.mem_range.mpr (Nat.lt_succ_self d₁)
  rw [← Finset.add_sum_erase _ _ hmem1]
  simp only [↓reduceIte]
  congr 1
  rw [Finset.sum_eq_single (d₁ - 1)]
  · have hne : d₁ - 1 ≠ d₁ := by omega
    simp [hne]
  · intro k₁ hk₁ hk₁ne
    have hne1 : k₁ ≠ d₁ := (Finset.mem_erase.mp hk₁).1
    simp [hne1, hk₁ne]
  · intro hnot
    exact absurd (Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩) hnot

lemma homogeneousComponent_transHom_self {n : ℕ} {R : Type*} [CommRing R] (a : Fin n → R)
    {p : MvPolynomial (Fin n) R} {d : ℕ} (hp : p.IsHomogeneous d) :
    MvPolynomial.homogeneousComponent d (transHom a p) = p := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum p, map_sum, map_sum]
  conv_rhs => rw [MvPolynomial.as_sum p]
  refine Finset.sum_congr rfl fun e he => ?_
  have hed : e.sum (fun _ k => k) = d := isHomogeneous_sum_eq hp he
  rw [monomial_eq, map_mul, transHom_C]
  have hC : MvPolynomial.homogeneousComponent d
      (C (p.coeff e) * transHom a (Finsupp.prod e fun i k => X i ^ k)) =
      C (p.coeff e) * MvPolynomial.homogeneousComponent d
        (transHom a (Finsupp.prod e fun i k => X i ^ k)) := by
    rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]
  rw [hC]
  congr 1
  have hprod : ∀ (s : Finset (Fin n)),
      MvPolynomial.homogeneousComponent (∑ i ∈ s, e i)
        (transHom a (∏ i ∈ s, (X i : MvPolynomial (Fin n) R) ^ e i)) =
      ∏ i ∈ s, X i ^ e i := by
    intro s
    induction s using Finset.induction with
    | empty =>
        simp [MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_one (Fin n) R)]
    | @insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.prod_insert hi, map_mul]
        have hdeg1 : (transHom a ((X i : MvPolynomial (Fin n) R) ^ e i)).totalDegree ≤ e i :=
          le_trans (totalDegree_transHom_le a _) (totalDegree_X_pow_le i (e i))
        have hdeg2 : (transHom a (∏ j ∈ s, (X j : MvPolynomial (Fin n) R) ^ e j)).totalDegree ≤
            ∑ j ∈ s, e j := by
          refine le_trans (totalDegree_transHom_le a _) ?_
          refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
          exact Finset.sum_le_sum fun j _ => totalDegree_X_pow_le j (e j)
        rw [homogeneousComponent_mul_of_totalDegree_le hdeg1 hdeg2, ih]
        congr 1
        clear ih hdeg1 hdeg2 hi s hed he
        induction e i with
        | zero =>
            simp [MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_one (Fin n) R)]
        | succ k ihk =>
            rw [pow_succ, map_mul]
            have h1 : (transHom a ((X i : MvPolynomial (Fin n) R) ^ k)).totalDegree ≤ k :=
              le_trans (totalDegree_transHom_le a _) (totalDegree_X_pow_le i k)
            have h2 : (transHom a (X i : MvPolynomial (Fin n) R)).totalDegree ≤ 1 := by
              rw [transHom_X]
              refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ (by simp))
              simpa using totalDegree_X_pow_le (R := R) i 1
            rw [homogeneousComponent_mul_of_totalDegree_le h1 h2, ihk, transHom_X, map_add]
            have hX : MvPolynomial.homogeneousComponent 1 (X i : MvPolynomial (Fin n) R) = X i :=
              MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_X R i)
            have hCa : MvPolynomial.homogeneousComponent 1 (C (a i) : MvPolynomial (Fin n) R) = 0 := by
              rw [MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_C (Fin n) (a i))]
              simp
            rw [hX, hCa, add_zero]
  rw [Finsupp.prod, ← hed]
  exact hprod e.support

lemma homogeneousComponent_transHom_sumSq_pow (n : ℕ) (a : Fin n → ℝ) :
    ∀ m : ℕ,
      (transHom a (sumSq n ℝ ^ m)).totalDegree ≤ 2 * m ∧
      MvPolynomial.homogeneousComponent (2 * m) (transHom a (sumSq n ℝ ^ m)) = sumSq n ℝ ^ m ∧
      (1 ≤ m → MvPolynomial.homogeneousComponent (2 * m - 1) (transHom a (sumSq n ℝ ^ m)) =
        C (2 * (m : ℝ)) * sumSq n ℝ ^ (m - 1) * (∑ i : Fin n, C (a i) * X i))
  | 0 => by
      refine ⟨by simp, ?_, fun h => by omega⟩
      simp
  | m + 1 => by
      have ih := homogeneousComponent_transHom_sumSq_pow n a m
      have hS_eq : transHom a (sumSq n ℝ) =
          sumSq n ℝ + (∑ i : Fin n, C (2 * a i) * X i) + C (∑ i : Fin n, a i ^ 2) := by
        rw [sumSq, map_sum]
        have hterm : ∀ i : Fin n,
            transHom a (X i ^ 2) = X i ^ 2 + C (2 * a i) * X i + C (a i ^ 2) := by
          intro i
          rw [map_pow, transHom_X]
          simp only [map_mul, map_pow, map_ofNat]
          ring
        simp_rw [hterm, Finset.sum_add_distrib, map_sum]
      have hS_deg : (transHom a (sumSq n ℝ)).totalDegree ≤ 2 := by
        refine le_trans (totalDegree_transHom_le a _) ?_
        rw [sumSq]
        refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun i _ => ?_)
        exact totalDegree_X_pow_le i 2
      have hS_hom2 : (sumSq n ℝ).IsHomogeneous 2 := by
        rw [sumSq]
        exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => by
          simpa using (MvPolynomial.isHomogeneous_X ℝ i).pow 2
      have hL_hom1 : (∑ i : Fin n, C (2 * a i) * X i : MvPolynomial (Fin n) ℝ).IsHomogeneous 1 :=
        MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => by
          simpa using (MvPolynomial.isHomogeneous_C (Fin n) (2 * a i)).mul
            (MvPolynomial.isHomogeneous_X ℝ i)
      have hS_comp2 : MvPolynomial.homogeneousComponent 2 (transHom a (sumSq n ℝ)) = sumSq n ℝ := by
        rw [hS_eq, map_add, map_add,
          MvPolynomial.homogeneousComponent_eq_self hS_hom2,
          MvPolynomial.homogeneousComponent_of_mem hL_hom1,
          MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_C (Fin n) _)]
        simp
      have hS_comp1 : MvPolynomial.homogeneousComponent 1 (transHom a (sumSq n ℝ)) =
          ∑ i : Fin n, C (2 * a i) * X i := by
        rw [hS_eq, map_add, map_add,
          MvPolynomial.homogeneousComponent_of_mem hS_hom2,
          MvPolynomial.homogeneousComponent_eq_self hL_hom1,
          MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_C (Fin n) _)]
        simp
      refine ⟨?_, ?_, ?_⟩
      · rw [pow_succ, map_mul]
        refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        omega
      · rw [pow_succ, map_mul, show 2 * (m + 1) = 2 * m + 2 by omega]
        rw [homogeneousComponent_mul_of_totalDegree_le ih.1 hS_deg, ih.2.1, hS_comp2]
      · intro _
        cases m with
        | zero =>
            simp only [zero_add, mul_one, Nat.reduceSub, pow_zero, pow_one, Nat.cast_one,
              Finset.mul_sum]
            rw [hS_comp1]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [map_mul, map_ofNat]; ring
        | succ m' =>
            rw [pow_succ, map_mul, show 2 * (m' + 1 + 1) - 1 = 2 * (m' + 1) + 2 - 1 by omega]
            rw [homogeneousComponent_mul_sub_one_of_totalDegree_le (by omega) (by omega) ih.1 hS_deg,
              ih.2.1, ih.2.2 (by omega), hS_comp2, hS_comp1]
            have hL : (∑ i : Fin n, C (2 * a i) * X i : MvPolynomial (Fin n) ℝ) =
                C 2 * ∑ i : Fin n, C (a i) * X i := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [map_mul, map_ofNat]; ring
            rw [hL, show m' + 1 + 1 - 1 = m' + 1 by omega, show m' + 1 - 1 = m' by omega]
            have hpow : sumSq n ℝ ^ m' * (∑ i : Fin n, C (a i) * X i) * sumSq n ℝ =
                sumSq n ℝ ^ (m' + 1) * (∑ i : Fin n, C (a i) * X i) := by
              rw [pow_succ]; ring
            calc
              sumSq n ℝ ^ (m' + 1) * (C 2 * ∑ i : Fin n, C (a i) * X i) +
                  C (2 * ((m' + 1 : ℕ) : ℝ)) * sumSq n ℝ ^ m' * (∑ i : Fin n, C (a i) * X i) * sumSq n ℝ
                  = C 2 * sumSq n ℝ ^ (m' + 1) * (∑ i : Fin n, C (a i) * X i) +
                    C (2 * ((m' + 1 : ℕ) : ℝ)) *
                      (sumSq n ℝ ^ m' * (∑ i : Fin n, C (a i) * X i) * sumSq n ℝ) := by ring
              _ = C (2 * ((m' + 1 + 1 : ℕ) : ℝ)) * sumSq n ℝ ^ (m' + 1) *
                    (∑ i : Fin n, C (a i) * X i) := by
                  rw [hpow]
                  simp only [Nat.cast_add, Nat.cast_one, map_mul, map_add, map_one, map_ofNat]
                  ring

lemma homogeneousComponent_one_eq_sum {n : ℕ} {R : Type*} [CommRing R]
    {f : MvPolynomial (Fin n) R} (hf : f.IsHomogeneous 1) :
    f = ∑ i : Fin n, C (f.coeff (Finsupp.single i 1)) * X i := by
  ext d
  rw [AddMonoidAlgebra.coeff_sum, finsupp_sum_apply]
  by_cases hd : d.sum (fun _ e => e) = 1
  · have hex : ∃ i : Fin n, d = Finsupp.single i 1 := by
      have hne : d.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h0
        rw [Finsupp.sum, h0, Finset.sum_empty] at hd
        omega
      obtain ⟨i, hi⟩ := hne
      have hdi : 1 ≤ d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      have hle : d i ≤ d.sum (fun _ e => e) :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) hi
      have hdi1 : d i = 1 := by omega
      refine ⟨i, ?_⟩
      ext j
      by_cases hji : j = i
      · subst hji; simp [hdi1]
      · rw [Finsupp.single_eq_of_ne hji]
        by_contra hdj
        have hjmem : j ∈ d.support := Finsupp.mem_support_iff.mpr hdj
        have hsum2 : d i + d j ≤ d.sum (fun _ e => e) := by
          rw [Finsupp.sum, ← Finset.add_sum_erase _ _ hi]
          exact Nat.add_le_add_left
            (Finset.single_le_sum (fun k _ => Nat.zero_le (d k))
              (Finset.mem_erase.mpr ⟨hji, hjmem⟩)) _
        omega
    obtain ⟨i₀, rfl⟩ := hex
    rw [Finset.sum_eq_single i₀]
    · simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    · intro i _ hi
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      have hne : Finsupp.single i 1 ≠ Finsupp.single i₀ 1 := fun h => by
        have hval := congrArg (fun g => g i) h
        simp [Finsupp.single_eq_of_ne hi] at hval
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  · have hf0 : f.coeff d = 0 := by
      by_contra hne
      exact hd (isHomogeneous_sum_eq hf (MvPolynomial.mem_support_iff.mpr hne))
    rw [hf0]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    have hne : Finsupp.single i 1 ≠ d := by
      intro h
      apply hd
      rw [← h, Finsupp.sum_single_index rfl]
    simp [hne]

/-- **Theorem B (`avybc:thmb`, forward direction)**: If `u ∈ ℝ[x₀, …, x_{n-1}]` (`n ≥ 2`) has
degree `2m` (`m ≥ 1`), highest homogeneous term `c |x|^{2m}` (`c ≠ 0`), and `G(u) ∣ q(u)`, then
`u = P(|x - a|²)` for some `a ∈ ℝⁿ` and `P ∈ ℝ[s]`. -/
theorem exists_radial_of_gradSq_dvd_infLap {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    {u : MvPolynomial (Fin n) ℝ}
    (hdeg : u.totalDegree = 2 * m)
    {c : ℝ} (hc : c ≠ 0)
    (htop : MvPolynomial.homogeneousComponent (2 * m) u = radialModel n c m)
    (hdvd : gradSq u ∣ infLap u) :
    ∃ (a : Fin n → ℝ) (P : Polynomial ℝ),
      u = Polynomial.aeval (∑ i : Fin n, (X i - C (a i)) ^ 2) P := by
  have htop_sumSq : MvPolynomial.homogeneousComponent (2 * m) u = C c * sumSq n ℝ ^ m := by
    rw [htop, radialModel, radialQuad_self_eq_sumSq]
  -- Choose translation `a` killing `A_{m-1, 1}`
  let wPoly : MvPolynomial (Fin n) ℝ :=
    (reduceS n hn (MvPolynomial.homogeneousComponent (2 * m - 1) u)).coeff (m - 1)
  have hwPoly_hom : wPoly.IsHomogeneous 1 := by
    have h := (reduceS_isHomogeneous_coeff n hn
      (MvPolynomial.homogeneousComponent_isHomogeneous (2 * m - 1) u) (m - 1)).1 (by omega)
    rwa [show 2 * m - 1 - 2 * (m - 1) = 1 by omega] at h
  let a : Fin n → ℝ := fun i => - wPoly.coeff (Finsupp.single i 1) / (2 * (m : ℝ) * c)
  let v : MvPolynomial (Fin n) ℝ := transHom a u
  have hv_dvd : gradSq v ∣ infLap v := (gradSq_dvd_infLap_transHom_iff a u).mpr hdvd
  have hv_deg : v.totalDegree ≤ 2 * m := by
    rw [← hdeg]
    exact totalDegree_transHom_le a u
  -- Decompose `u` into top two homogeneous pieces plus lower-degree terms
  have hu_split : u = MvPolynomial.homogeneousComponent (2 * m) u +
      MvPolynomial.homogeneousComponent (2 * m - 1) u +
      ∑ k ∈ Finset.range (2 * m - 1), MvPolynomial.homogeneousComponent k u := by
    have hsum := (MvPolynomial.sum_homogeneousComponent u).symm
    rw [hdeg, Finset.sum_range_succ] at hsum
    have h2m : 2 * m = (2 * m - 1) + 1 := by omega
    conv_rhs at hsum => arg 1; rw [h2m, Finset.sum_range_succ]
    conv_lhs => rw [hsum]
    abel
  have hlow_deg : (transHom a (∑ k ∈ Finset.range (2 * m - 1),
      MvPolynomial.homogeneousComponent k u)).totalDegree ≤ 2 * m - 2 := by
    refine le_trans (totalDegree_transHom_le a _) ?_
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun k hk => ?_)
    have hk' := Finset.mem_range.mp hk
    have hle : (MvPolynomial.homogeneousComponent k u).totalDegree ≤ k :=
      (MvPolynomial.homogeneousComponent_isHomogeneous k u).totalDegree_le
    omega
  have hmid_deg : (transHom a (MvPolynomial.homogeneousComponent (2 * m - 1) u)).totalDegree ≤
      2 * m - 1 := by
    refine le_trans (totalDegree_transHom_le a _) ?_
    exact (MvPolynomial.homogeneousComponent_isHomogeneous (2 * m - 1) u).totalDegree_le
  have hlow_top : MvPolynomial.homogeneousComponent (2 * m)
      (transHom a (∑ k ∈ Finset.range (2 * m - 1), MvPolynomial.homogeneousComponent k u)) = 0 :=
    MvPolynomial.homogeneousComponent_eq_zero (2 * m) _ (by omega)
  have hmid_top : MvPolynomial.homogeneousComponent (2 * m)
      (transHom a (MvPolynomial.homogeneousComponent (2 * m - 1) u)) = 0 :=
    MvPolynomial.homogeneousComponent_eq_zero (2 * m) _ (by omega)
  have hlow_sub1 : MvPolynomial.homogeneousComponent (2 * m - 1)
      (transHom a (∑ k ∈ Finset.range (2 * m - 1), MvPolynomial.homogeneousComponent k u)) = 0 :=
    MvPolynomial.homogeneousComponent_eq_zero (2 * m - 1) _ (by omega)
  have hv_top : MvPolynomial.homogeneousComponent (2 * m) v = C c * sumSq n ℝ ^ m := by
    dsimp only [v]
    conv_lhs => rw [hu_split]
    rw [map_add, map_add, map_add, map_add, htop_sumSq, map_mul, transHom_C]
    rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul,
      (homogeneousComponent_transHom_sumSq_pow n a m).2.1, hmid_top, hlow_top, add_zero, add_zero]
  have hv_sub1 : MvPolynomial.homogeneousComponent (2 * m - 1) v =
      MvPolynomial.homogeneousComponent (2 * m - 1) u +
        C (2 * (m : ℝ) * c) * sumSq n ℝ ^ (m - 1) * (∑ i : Fin n, C (a i) * X i) := by
    dsimp only [v]
    conv_lhs => rw [hu_split]
    rw [map_add, map_add, map_add, map_add, htop_sumSq, map_mul, transHom_C]
    rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul,
      (homogeneousComponent_transHom_sumSq_pow n a m).2.2 hm]
    rw [homogeneousComponent_transHom_self a
      (MvPolynomial.homogeneousComponent_isHomogeneous (2 * m - 1) u), hlow_sub1, add_zero]
    simp only [map_mul, map_ofNat]
    ring
  -- Properties of `A = reduceS n hn v`
  let A := reduceS n hn v
  have hA_top : MvPolynomial.homogeneousComponent 0 (A.coeff m) = C c := by
    rw [homogeneousComponent_reduceS_coeff, add_zero, hv_top, reduceS_C_mul_sumSq_pow,
      Polynomial.coeff_monomial, Finsupp.single_eq_same]
  have hA_ge : ∀ j b, 2 * m ≤ 2 * j + b → (j ≠ m ∨ b ≠ 0) →
      MvPolynomial.homogeneousComponent b (A.coeff j) = 0 := by
    intro j b hge hne
    rw [homogeneousComponent_reduceS_coeff]
    by_cases heq : 2 * j + b = 2 * m
    · rw [heq, hv_top, reduceS_C_mul_sumSq_pow, Polynomial.coeff_monomial]
      have hjne : j ≠ m := by
        intro hjm
        subst hjm
        rcases hne with h | h
        · exact h rfl
        · omega
      exact Finsupp.single_eq_of_ne hjne
    · rw [MvPolynomial.homogeneousComponent_eq_zero (2 * j + b) v (by omega), reduceS_zero,
        Polynomial.coeff_zero]
  have hA_m1 : MvPolynomial.homogeneousComponent 1 (A.coeff (m - 1)) = 0 := by
    rw [homogeneousComponent_reduceS_coeff, show 2 * (m - 1) + 1 = 2 * m - 1 by omega, hv_sub1,
      reduceS_add, Polynomial.coeff_add]
    have hlin_deg : MvPolynomial.degreeOf (lastIdx n hn)
        (C (2 * (m : ℝ) * c) * ∑ i : Fin n, C (a i) * X i) ≤ 1 := by
      refine le_trans (MvPolynomial.degreeOf_mul_le _ _ _) ?_
      rw [MvPolynomial.degreeOf_C, zero_add]
      classical
      rw [MvPolynomial.degreeOf_eq_sup]
      refine Finset.sup_le fun d hd => ?_
      have hhom : (∑ i : Fin n, C (a i) * X i : MvPolynomial (Fin n) ℝ).IsHomogeneous 1 :=
        MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => by
          simpa using (MvPolynomial.isHomogeneous_C (Fin n) (a i)).mul
            (MvPolynomial.isHomogeneous_X ℝ i)
      have hsum1 : d.sum (fun _ e => e) = 1 := isHomogeneous_sum_eq hhom hd
      have hle : d (lastIdx n hn) ≤ d.sum (fun _ e => e) := by
        by_cases hmem : lastIdx n hn ∈ d.support
        · exact Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) hmem
        · rw [Finsupp.notMem_support_iff.mp hmem]; exact Nat.zero_le _
      omega
    have hred2 : reduceS n hn (C (2 * (m : ℝ) * c) * sumSq n ℝ ^ (m - 1) *
        (∑ i : Fin n, C (a i) * X i)) =
        Polynomial.monomial (m - 1) (C (2 * (m : ℝ) * c) * ∑ i : Fin n, C (a i) * X i) := by
      rw [show C (2 * (m : ℝ) * c) * sumSq n ℝ ^ (m - 1) * (∑ i : Fin n, C (a i) * X i) =
        sumSq n ℝ ^ (m - 1) * (C (2 * (m : ℝ) * c) * ∑ i : Fin n, C (a i) * X i) by ring]
      exact reduceS_sumSq_pow_mul n hn (m - 1) hlin_deg
    rw [hred2, Polynomial.coeff_monomial, Finsupp.single_eq_same]
    change wPoly + C (2 * (m : ℝ) * c) * ∑ i : Fin n, C (a i) * X i = 0
    rw [homogeneousComponent_one_eq_sum hwPoly_hom, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hmc : 2 * (m : ℝ) * c ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega))) hc
    have hcoef : wPoly.coeff (Finsupp.single i 1) + 2 * (m : ℝ) * c * a i = 0 := by
      dsimp only [a]
      field_simp [hmc]
      ring
    calc
      C (wPoly.coeff (Finsupp.single i 1)) * X i + C (2 * (m : ℝ) * c) * (C (a i) * X i)
          = C (wPoly.coeff (Finsupp.single i 1) + 2 * (m : ℝ) * c * a i) * X i := by
              simp only [map_add, map_mul]; ring
      _ = 0 := by rw [hcoef, map_zero, zero_mul]
  -- Prove that every `b > 0` component of `A` vanishes
  have hall_pos : ∀ j b, 0 < b → MvPolynomial.homogeneousComponent b (A.coeff j) = 0 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨j_ex, b_ex, hb_ex, hne_ex⟩ := hnot
    have hjb_lt : ∀ j b, 0 < b → MvPolynomial.homogeneousComponent b (A.coeff j) ≠ 0 →
        2 * j + b < 2 * m := by
      intro j b hb hne
      by_contra hge
      push Not at hge
      exact hne (hA_ge j b hge (Or.inr (ne_of_gt hb)))
    let S_pairs : Finset (ℕ × ℕ) :=
      ((Finset.range m) ×ˢ (Finset.Icc 1 (2 * m))).filter
        (fun p => MvPolynomial.homogeneousComponent p.2 (A.coeff p.1) ≠ 0)
    have hS_ne : S_pairs.Nonempty := by
      have hlt := hjb_lt j_ex b_ex hb_ex hne_ex
      refine ⟨(j_ex, b_ex), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hne_ex⟩⟩
      · exact Finset.mem_range.mpr (by omega)
      · exact Finset.mem_Icc.mpr ⟨hb_ex, by omega⟩
    let ratio : ℕ × ℕ → ℝ := fun p => (p.2 : ℝ) / ((m - p.1 : ℕ) : ℝ)
    obtain ⟨⟨j₀, b₀⟩, hp₀, hmax⟩ := Finset.exists_max_image S_pairs ratio hS_ne
    have hp₀_mem := Finset.mem_filter.mp hp₀
    have hj₀_lt : j₀ < m := Finset.mem_range.mp (Finset.mem_product.mp hp₀_mem.1).1
    have hb₀_pos : 1 ≤ b₀ := (Finset.mem_Icc.mp (Finset.mem_product.mp hp₀_mem.1).2).1
    have hA₀_ne : MvPolynomial.homogeneousComponent b₀ (A.coeff j₀) ≠ 0 := hp₀_mem.2
    have h2j₀b₀ : 2 * j₀ + b₀ < 2 * m := hjb_lt j₀ b₀ hb₀_pos hA₀_ne
    let β : ℝ := ratio (j₀, b₀)
    have hmj₀_pos : (0 : ℝ) < ((m - j₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - j₀)
    have hβ0 : 0 < β := div_pos (by exact_mod_cast hb₀_pos) hmj₀_pos
    have hβ2 : β < 2 := by
      dsimp only [β, ratio]
      rw [div_lt_iff₀ hmj₀_pos]
      have hnat : b₀ < 2 * (m - j₀) := by omega
      exact_mod_cast hnat
    have hβ_eq₀ : (b₀ : ℝ) + (j₀ : ℝ) * β = β * (m : ℝ) := by
      have hsub : ((m - j₀ : ℕ) : ℝ) = (m : ℝ) - (j₀ : ℝ) := by
        rw [Nat.cast_sub (le_of_lt hj₀_lt)]
      have hmul : β * ((m - j₀ : ℕ) : ℝ) = (b₀ : ℝ) := div_mul_cancel₀ _ (ne_of_gt hmj₀_pos)
      rw [hsub] at hmul
      linarith
    -- Lift to `ℂ`
    let vC : MvPolynomial (Fin n) ℂ := ofRealPoly v
    let AC : Polynomial (MvPolynomial (Fin n) ℂ) := A.map ofRealPoly
    have hAC_eval : Polynomial.aeval (sumSq n ℂ) AC = vC := by
      dsimp only [AC, A, vC]
      rw [← reduceS_ofRealPoly n hn v]
      exact aeval_sumSq_reduceS n hn (ofRealPoly v)
    have hAC_dvd : gradSq vC ∣ infLap vC := by
      obtain ⟨K, hK⟩ := hv_dvd
      refine ⟨ofRealPoly K, ?_⟩
      have hinf : infLap vC = ofRealPoly (infLap v) := by
        simp only [infLap, map_sum, map_mul, pderiv_ofRealPoly, vC]
      rw [hinf, gradSq_ofRealPoly, hK, map_mul]
    have hhom_ofReal : ∀ (b : ℕ) (p : MvPolynomial (Fin n) ℝ),
        MvPolynomial.homogeneousComponent b (ofRealPoly p) =
          ofRealPoly (MvPolynomial.homogeneousComponent b p) := by
      intro b p
      ext d
      simp only [MvPolynomial.coeff_homogeneousComponent, ofRealPoly, MvPolynomial.coeff_map]
      split_ifs <;> simp
    -- Build the top-weight polynomial `A₀` in `ℂ[z][s]`
    let A₀ : Polynomial (MvPolynomial (Fin n) ℂ) :=
      ∑ j ∈ Finset.range (m + 1),
        ∑ b ∈ Finset.range (2 * m + 1),
          if (b : ℝ) + (j : ℝ) * β = β * (m : ℝ) then
            Polynomial.monomial j (ofRealPoly (MvPolynomial.homogeneousComponent b (A.coeff j)))
          else 0
    have hA₀_coeff : ∀ j : ℕ, A₀.coeff j =
        if j ≤ m then
          ∑ b ∈ Finset.range (2 * m + 1),
            if (b : ℝ) + (j : ℝ) * β = β * (m : ℝ) then
              ofRealPoly (MvPolynomial.homogeneousComponent b (A.coeff j))
            else 0
        else 0 := by
      intro j
      dsimp only [A₀]
      rw [poly_sum_coeff]
      by_cases hjm : j ≤ m
      · simp only [hjm, ↓reduceIte]
        rw [Finset.sum_eq_single j]
        · rw [poly_sum_coeff]
          refine Finset.sum_congr rfl fun b _ => ?_
          split_ifs <;> simp [Polynomial.coeff_monomial]
        · intro k _ hkj
          rw [poly_sum_coeff]
          refine Finset.sum_eq_zero fun b _ => ?_
          split_ifs
          · rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (Ne.symm hkj)]
          · simp
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · simp only [hjm, ↓reduceIte]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkj : k ≠ j := by have := Finset.mem_range.mp hk; omega
        rw [poly_sum_coeff]
        refine Finset.sum_eq_zero fun b _ => ?_
        split_ifs
        · rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (Ne.symm hkj)]
        · simp
    have hA₀_comp : ∀ j b : ℕ,
        MvPolynomial.homogeneousComponent b (A₀.coeff j) =
          if (b : ℝ) + (j : ℝ) * β = β * (m : ℝ) then
            ofRealPoly (MvPolynomial.homogeneousComponent b (A.coeff j))
          else 0 := by
      intro j b
      rw [hA₀_coeff j]
      by_cases hjm : j ≤ m
      · simp only [hjm, ↓reduceIte, map_sum]
        by_cases hbm : b ≤ 2 * m
        · rw [Finset.sum_eq_single b]
          · split_ifs
            · rw [← hhom_ofReal]
              exact MvPolynomial.homogeneousComponent_eq_self
                (MvPolynomial.homogeneousComponent_isHomogeneous b _)
            · simp
          · intro b' _ hb'
            split_ifs
            · rw [← hhom_ofReal,
                MvPolynomial.homogeneousComponent_of_mem
                  (MvPolynomial.homogeneousComponent_isHomogeneous b' _)]
              simp [Ne.symm hb']
            · simp
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · rw [Finset.sum_eq_zero]
          · split_ifs
            · symm
              rw [hA_ge j b (by omega) (Or.inr (by omega)), map_zero]
            · rfl
          · intro b' hb'
            have hb'ne : b ≠ b' := by have := Finset.mem_range.mp hb'; omega
            split_ifs
            · rw [← hhom_ofReal,
                MvPolynomial.homogeneousComponent_of_mem
                  (MvPolynomial.homogeneousComponent_isHomogeneous b' _)]
              simp [hb'ne]
            · simp
      · simp only [hjm, ↓reduceIte, map_zero]
        split_ifs
        · symm
          rw [hA_ge j b (by omega) (Or.inl (by omega)), map_zero]
        · rfl
    -- Verify `HasWeightTop β (β * m) A₀ AC`
    have hWeightTop : HasWeightTop β (β * (m : ℝ)) A₀ AC := by
      constructor
      · intro j b hne
        rw [hA₀_comp] at hne
        split_ifs at hne with hw
        · exact hw
        · exact absurd rfl hne
      · intro j b hne
        rw [Polynomial.coeff_sub, map_sub, Polynomial.coeff_map, hhom_ofReal, hA₀_comp] at hne
        split_ifs at hne with hw
        · rw [sub_self] at hne; exact absurd rfl hne
        · rw [sub_zero] at hne
          have hAne : MvPolynomial.homogeneousComponent b (A.coeff j) ≠ 0 := by
            intro h0; rw [h0, map_zero] at hne; exact hne rfl
          by_cases hb0 : b = 0
          · subst hb0
            have hjm : j < m := by
              by_contra hge
              push Not at hge
              by_cases hjeq : j = m
              · subst hjeq; apply hw; simp [mul_comm]
              · exact hAne (hA_ge j 0 (by omega) (Or.inl hjeq))
            have hjmR : (j : ℝ) < (m : ℝ) := by exact_mod_cast hjm
            simp only [Nat.cast_zero, zero_add]
            nlinarith
          · have hb_pos : 1 ≤ b := by omega
            have h2jb : 2 * j + b < 2 * m := hjb_lt j b hb_pos hAne
            have hmem : (j, b) ∈ S_pairs :=
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                ⟨Finset.mem_range.mpr (by omega), Finset.mem_Icc.mpr ⟨hb_pos, by omega⟩⟩, hAne⟩
            have hle := hmax (j, b) hmem
            have hmj_pos : (0 : ℝ) < ((m - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - j)
            have hsub : ((m - j : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) :=
              Nat.cast_sub (by omega)
            have hle' : (b : ℝ) ≤ β * ((m - j : ℕ) : ℝ) := (div_le_iff₀ hmj_pos).mp hle
            rw [hsub] at hle'
            exact lt_of_le_of_ne (by linarith) hw
    -- Pick nonzero null `ξ ∈ ℂⁿ` where `A_{j₀, b₀}(ξ) ≠ 0`
    have hA₀_C_ne : ofRealPoly (MvPolynomial.homogeneousComponent b₀ (A.coeff j₀)) ≠ 0 := by
      intro h0
      apply hA₀_ne
      ext d
      have := congrArg (fun p => p.coeff d) h0
      rw [ofRealPoly, MvPolynomial.coeff_map] at this
      change (((MvPolynomial.homogeneousComponent b₀ (A.coeff j₀)).coeff d : ℝ) : ℂ) = 0 at this
      exact Complex.ofReal_eq_zero.mp this
    have hA₀_deg1 : MvPolynomial.degreeOf (lastIdx n hn)
        (ofRealPoly (MvPolynomial.homogeneousComponent b₀ (A.coeff j₀))) ≤ 1 := by
      have h1 := degreeOf_homogeneousComponent_le (lastIdx n hn) b₀ (A.coeff j₀)
      have h2 := degreeOf_lastIdx_reduceS_coeff n hn v j₀
      have hle : MvPolynomial.degreeOf (lastIdx n hn)
          (ofRealPoly (MvPolynomial.homogeneousComponent b₀ (A.coeff j₀))) ≤
          MvPolynomial.degreeOf (lastIdx n hn) (MvPolynomial.homogeneousComponent b₀ (A.coeff j₀)) := by
        classical
        rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
        refine Finset.sup_le fun d hd => ?_
        have hd' : d ∈ (MvPolynomial.homogeneousComponent b₀ (A.coeff j₀)).support := by
          rw [MvPolynomial.mem_support_iff, ofRealPoly, MvPolynomial.coeff_map] at hd
          exact MvPolynomial.mem_support_iff.mpr fun h0 => hd (by simp [h0])
        exact Finset.le_sup (f := fun s : Fin n →₀ ℕ => s (lastIdx n hn)) hd'
      exact le_trans hle (le_trans h1 h2)
    obtain ⟨ξ, hξ, hnull, hξ_ne⟩ := exists_null_eval_ne_zero hn hA₀_C_ne hA₀_deg1
    -- Compute `A₀.coeff m`, `A₀.coeff j₀`, and `V = A₀.map (eval ξ)`
    set V := A₀.map (MvPolynomial.eval ξ)
    have hA₀_coeff_m : A₀.coeff m = C (c : ℂ) := by
      rw [hA₀_coeff m]
      simp only [le_refl, ↓reduceIte]
      rw [Finset.sum_eq_single 0]
      · simp [hA_top, mul_comm]
      · intro b _ hb0
        have hne : (b : ℝ) + (m : ℝ) * β ≠ β * (m : ℝ) := by
          intro h
          have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
          apply hbR
          rw [mul_comm (m : ℝ) β] at h
          linarith
        simp [hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    have hV_deg : V.natDegree = m := by
      refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero ?_)
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro j hj
        dsimp only [V]
        rw [Polynomial.coeff_map, hA₀_coeff j]
        have hnot : ¬ j ≤ m := by omega
        simp [hnot]
      · dsimp only [V]
        rw [Polynomial.coeff_map, hA₀_coeff_m, MvPolynomial.eval_C]
        exact Complex.ofReal_ne_zero.mpr hc
    have hA₀_coeff_j₀ : A₀.coeff j₀ = ofRealPoly (MvPolynomial.homogeneousComponent b₀ (A.coeff j₀)) := by
      rw [hA₀_coeff j₀]
      simp only [le_of_lt hj₀_lt, ↓reduceIte]
      rw [Finset.sum_eq_single b₀]
      · simp [hβ_eq₀]
      · intro b _ hbb₀
        have hne : (b : ℝ) + (j₀ : ℝ) * β ≠ β * (m : ℝ) := by
          intro h
          apply hbb₀
          exact Nat.cast_injective (by linarith : (b : ℝ) = (b₀ : ℝ))
        simp [hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    -- Apply Lemma 5.1 at infinity
    obtain ⟨a_lead, bstar, ha_lead, hVeq, hbstar_imp⟩ :=
      lemma_cone_infinity hm hAC_dvd hAC_eval hβ0 hβ2 hWeightTop hξ hnull hV_deg
    -- Since `V.coeff j₀ ≠ 0` and `j₀ < m`, we must have `bstar ≠ 0`, hence `β = 1`
    have hbstar_ne : bstar ≠ 0 := by
      intro hb0
      rw [hb0, map_zero, sub_zero] at hVeq
      have hc0 := congrArg (fun p => p.coeff j₀) hVeq
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc0
      have hne : j₀ ≠ m := ne_of_lt hj₀_lt
      simp only [hne, ↓reduceIte, mul_zero] at hc0
      rw [Polynomial.coeff_map, hA₀_coeff_j₀] at hc0
      exact hξ_ne hc0
    have hβ1 : β = 1 := by
      by_contra hne
      exact hbstar_ne (hbstar_imp hne)
    -- Coefficient of `s^{m-1}` in `a_lead (s - bstar)^m` is `-m * a_lead * bstar ≠ 0`
    have hV_m1_ne : V.coeff (m - 1) ≠ 0 := by
      dsimp only [V]
      rw [hVeq, Polynomial.coeff_C_mul]
      have hpow_coeff : ∀ k : ℕ, 1 ≤ k →
          ((Polynomial.X - Polynomial.C bstar) ^ k).coeff (k - 1) = -(k : ℂ) * bstar := by
        intro k hk
        induction k with
        | zero => omega
        | succ k' ih =>
            cases k' with
            | zero => simp
            | succ k'' =>
                rw [pow_succ, mul_sub, Polynomial.coeff_sub,
                  show k'' + 1 + 1 - 1 = k'' + 1 by omega, Polynomial.coeff_mul_X,
                  Polynomial.coeff_mul_C]
                have hlc : ((Polynomial.X - Polynomial.C bstar) ^ (k'' + 1)).coeff (k'' + 1) = 1 := by
                  have hmon : ((Polynomial.X - Polynomial.C bstar) ^ (k'' + 1)).Monic :=
                    (Polynomial.monic_X_sub_C bstar).pow (k'' + 1)
                  have hdeg' : ((Polynomial.X - Polynomial.C bstar) ^ (k'' + 1)).natDegree = k'' + 1 := by
                    rw [(Polynomial.monic_X_sub_C bstar).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
                  have hlead := hmon.leadingCoeff
                  rw [Polynomial.leadingCoeff, hdeg'] at hlead
                  exact hlead
                have ih' := ih (by omega)
                simp only [Nat.add_sub_cancel] at ih'
                rw [hlc, ih']
                push_cast
                ring
      rw [hpow_coeff m hm]
      exact mul_ne_zero ha_lead (mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))) hbstar_ne)
    -- Yet for `β = 1`, `A₀.coeff (m - 1) = ofRealPoly A_{m-1, 1} = 0`, contradiction!
    have hV_m1_zero : V.coeff (m - 1) = 0 := by
      dsimp only [V]
      rw [Polynomial.coeff_map, hA₀_coeff (m - 1)]
      simp only [Nat.sub_le m 1, ↓reduceIte]
      rw [Finset.sum_eq_single 1]
      · have h1eq : (1 : ℝ) + ((m - 1 : ℕ) : ℝ) * β = β * (m : ℝ) := by
          rw [hβ1, Nat.cast_sub hm]; push_cast; ring
        simp only [Nat.cast_one, h1eq, ↓reduceIte, hA_m1, map_zero]
      · intro b _ hb1
        have hne : (b : ℝ) + ((m - 1 : ℕ) : ℝ) * β ≠ β * (m : ℝ) := by
          rw [hβ1, Nat.cast_sub hm]
          intro h
          apply hb1
          exact Nat.cast_injective (by push_cast at h ⊢; linarith : (b : ℝ) = (1 : ℝ))
        simp [hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    exact hV_m1_ne hV_m1_zero
  -- Hence `v = P(S)`, so `u = transHom (-a) v = P(|x - a|²)`
  obtain ⟨P, hP⟩ := eq_aeval_sumSq_of_all_pos_deg_zero n hn hall_pos
  refine ⟨a, P, ?_⟩
  have hback : u = transHom (-a) v := (transHom_neg_transHom a u).symm
  rw [hback, hP, ← Polynomial.aeval_algHom_apply]
  refine congrArg (fun x => Polynomial.aeval x P) ?_
  rw [sumSq, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow, transHom_X, Pi.neg_apply, map_neg, sub_eq_add_neg]

/-- **Theorem B (`avybc:thmb`)**: Let `u ∈ ℝ[x₀, …, x_{n-1}]` (`n ≥ 2`) be a real polynomial of
degree `2m` (`m ≥ 1`) whose highest homogeneous term is `c |x|^{2m}` with `c ≠ 0`. Then
`G(u) ∣ q(u)` if and only if `u(x) = P(|x - a|²)` for some `a ∈ ℝⁿ` and `P ∈ ℝ[s]`. -/
theorem theoremB_iff {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    {u : MvPolynomial (Fin n) ℝ}
    (hdeg : u.totalDegree = 2 * m)
    {c : ℝ} (hc : c ≠ 0)
    (htop : MvPolynomial.homogeneousComponent (2 * m) u = LewisContact.radialModel n c m) :
    LewisContact.gradSq u ∣ LewisContact.infLap u ↔
      ∃ (a : Fin n → ℝ) (P : Polynomial ℝ),
        u = Polynomial.aeval (∑ i : Fin n, (MvPolynomial.X i - MvPolynomial.C (a i)) ^ 2) P := by
  constructor
  · exact exists_radial_of_gradSq_dvd_infLap hn hm hdeg hc htop
  · rintro ⟨a, P, rfl⟩
    exact gradSq_dvd_infLap_of_aeval_shifted_sumSq a P

private lemma eval_aeval_shifted_sumSq {n : ℕ} (a x : Fin n → ℝ) (P : Polynomial ℝ) :
    MvPolynomial.eval x (Polynomial.aeval (∑ i : Fin n, (X i - C (a i)) ^ 2) P) =
      P.eval (∑ i : Fin n, (x i - a i) ^ 2) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, Polynomial.eval_add, hp, hq]
  | monomial k r =>
      rw [Polynomial.aeval_monomial, Polynomial.eval_monomial]
      change MvPolynomial.eval x (C r * (∑ i : Fin n, (X i - C (a i)) ^ 2) ^ k) = _
      simp [map_mul, map_pow, map_sum, map_sub]

/-- Pointwise evaluation corollary of **Theorem B (`avybc:thmb`)**. -/
theorem theoremB_eval_iff {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    {u : MvPolynomial (Fin n) ℝ}
    (hdeg : u.totalDegree = 2 * m)
    {c : ℝ} (hc : c ≠ 0)
    (htop : MvPolynomial.homogeneousComponent (2 * m) u = LewisContact.radialModel n c m) :
    LewisContact.gradSq u ∣ LewisContact.infLap u ↔
      ∃ (a : Fin n → ℝ) (P : Polynomial ℝ),
        ∀ x : Fin n → ℝ, MvPolynomial.eval x u = P.eval (∑ i : Fin n, (x i - a i) ^ 2) := by
  rw [theoremB_iff hn hm hdeg hc htop]
  constructor
  · rintro ⟨a, P, rfl⟩
    exact ⟨a, P, fun x => eval_aeval_shifted_sumSq a x P⟩
  · rintro ⟨a, P, hP⟩
    refine ⟨a, P, MvPolynomial.funext fun x => ?_⟩
    rw [hP x, eval_aeval_shifted_sumSq]

end TheoremB

end PHarmonicPoly.TheoremB
