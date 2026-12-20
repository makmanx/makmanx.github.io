import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lewis Conjecture — Section 1: Basic Operators, Flow Identities, and Radial/Plane Converse

This file formalizes:
* Complex bilinear inner product `cdotC`, squared Hermitian norm `normSqC`, and `IsRealRay`;
* Polynomial differential operators `grad`, `hess`, `gradSq` (`G`), `infLap` (`q`),
  `laplacian` (`Δu`), `pLapPoly` (`F_p(u)`), and `gradDir` (`Dg`);
* Flow identities (`gradDir_self`, `gradDir_gradSq`, `gradDir_pderiv_gradSq`) and Euler's theorem;
* Explicit differentiation (`eq:direct`, `eq:radial`) and `p`-harmonic nonvanishing for
  the plane-power `A x₁^m` and radial-power `A (x₁² + ⋯ + x_r²)^k` models (`p > 1`).
-/

noncomputable section

open scoped BigOperators
open MvPolynomial

namespace LewisContact

section ComplexInner

/-- Complex bilinear dot product on `ℂⁿ` (note: no conjugation). -/
def cdotC {n : ℕ} (x y : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, x i * y i

/-- Squared Euclidean (Hermitian) norm on `ℂⁿ`. -/
def normSqC {n : ℕ} (x : Fin n → ℂ) : ℝ :=
  ∑ i : Fin n, Complex.normSq (x i)

/-- The closed cone `R = {λ b : λ ∈ ℂ, b ∈ ℝⁿ}` of complex scalar multiples of real vectors. -/
def IsRealRay {n : ℕ} (w : Fin n → ℂ) : Prop :=
  ∃ (c : ℂ) (b : Fin n → ℝ), ∀ i : Fin n, w i = c * (b i : ℂ)

@[simp]
lemma cdotC_comm {n : ℕ} (x y : Fin n → ℂ) : cdotC x y = cdotC y x := by
  simp only [cdotC, mul_comm]

@[simp]
lemma cdotC_add_left {n : ℕ} (x y z : Fin n → ℂ) :
    cdotC (x + y) z = cdotC x z + cdotC y z := by
  simp only [cdotC, Pi.add_apply, add_mul, Finset.sum_add_distrib]

@[simp]
lemma cdotC_add_right {n : ℕ} (x y z : Fin n → ℂ) :
    cdotC x (y + z) = cdotC x y + cdotC x z := by
  simp only [cdotC, Pi.add_apply, mul_add, Finset.sum_add_distrib]

@[simp]
lemma cdotC_smul_left {n : ℕ} (c : ℂ) (x y : Fin n → ℂ) :
    cdotC (c • x) y = c * cdotC x y := by
  simp only [cdotC, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

@[simp]
lemma cdotC_smul_right {n : ℕ} (c : ℂ) (x y : Fin n → ℂ) :
    cdotC x (c • y) = c * cdotC x y := by
  rw [cdotC_comm, cdotC_smul_left, cdotC_comm]

@[simp]
lemma cdotC_conj_self {n : ℕ} (x : Fin n → ℂ) :
    cdotC x (fun i => star (x i)) = (normSqC x : ℂ) := by
  simp only [cdotC, normSqC, Complex.star_def, Complex.mul_conj]
  have hsum : ∀ s : Finset (Fin n),
      ∑ i ∈ s, (Complex.normSq (x i) : ℂ) = ((∑ i ∈ s, Complex.normSq (x i)) : ℝ) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
  exact hsum Finset.univ

lemma normSqC_nonneg {n : ℕ} (x : Fin n → ℂ) : 0 ≤ normSqC x :=
  Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (x i)

lemma normSqC_eq_zero_iff {n : ℕ} (x : Fin n → ℂ) : normSqC x = 0 ↔ x = 0 := by
  rw [normSqC, Finset.sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg (x i)]
  simp [funext_iff]

lemma normSqC_pos_of_ne_zero {n : ℕ} {x : Fin n → ℂ} (hx : x ≠ 0) : 0 < normSqC x :=
  lt_of_le_of_ne (normSqC_nonneg x) (Ne.symm (mt (normSqC_eq_zero_iff x).mp hx))

end ComplexInner

section PolyOps

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Gradient of a multivariate polynomial. -/
def grad (u : MvPolynomial (Fin n) R) (i : Fin n) : MvPolynomial (Fin n) R :=
  pderiv i u

/-- Hessian entry `(i, j)` of a multivariate polynomial. -/
def hess (u : MvPolynomial (Fin n) R) (i j : Fin n) : MvPolynomial (Fin n) R :=
  pderiv i (pderiv j u)

/-- Squared gradient polynomial `G = ∇u · ∇u`. -/
def gradSq (u : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  ∑ i : Fin n, pderiv i u ^ 2

/-- Numerator of the infinity-Laplacian: `q = ∇uᵀ (D²u) ∇u`. -/
def infLap (u : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  ∑ i : Fin n, ∑ j : Fin n, pderiv i u * pderiv j u * pderiv i (pderiv j u)

/-- Laplacian polynomial `Δu`. -/
def laplacian (u : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  ∑ i : Fin n, pderiv i (pderiv i u)

/-- Cleared `p`-Laplace polynomial operator `F_p(u) = G Δu + (p - 2) q`. -/
def pLapPoly (p : R) (u : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  gradSq u * laplacian u + C (p - 2) * infLap u

/-- Gradient-flow directional derivative `Dg f = ∇u · ∇f`. -/
def gradDir (u f : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  ∑ i : Fin n, pderiv i u * pderiv i f

lemma gradDir_self (u : MvPolynomial (Fin n) R) : gradDir u u = gradSq u := by
  simp only [gradDir, gradSq, sq]

lemma gradDir_gradSq (u : MvPolynomial (Fin n) R) :
    gradDir u (gradSq u) = 2 * infLap u := by
  simp only [gradDir, gradSq, infLap]
  have h1 : ∀ i : Fin n,
      pderiv i u * pderiv i (∑ j : Fin n, pderiv j u ^ 2) =
      ∑ j : Fin n, 2 * (pderiv i u * pderiv j u * pderiv i (pderiv j u)) := by
    intro i
    rw [map_sum (pderiv i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [pow_two, Derivation.leibniz, smul_eq_mul]
    ring
  calc
    (∑ i : Fin n, pderiv i u * pderiv i (∑ j : Fin n, pderiv j u ^ 2))
        = ∑ i : Fin n, ∑ j : Fin n, 2 * (pderiv i u * pderiv j u * pderiv i (pderiv j u)) :=
          Finset.sum_congr rfl fun i _ => h1 i
    _ = 2 * ∑ i : Fin n, ∑ j : Fin n, pderiv i u * pderiv j u * pderiv i (pderiv j u) := by
        simp only [← Finset.mul_sum]

lemma gradDir_pderiv_gradSq (u K : MvPolynomial (Fin n) R) (hq : infLap u = K * gradSq u)
    (k : Fin n) :
    gradDir u (pderiv k (gradSq u)) =
      2 * gradSq u * pderiv k K + 2 * K * pderiv k (gradSq u) -
        ∑ i : Fin n, pderiv k (pderiv i u) * pderiv i (gradSq u) := by
  have hflow : gradDir u (gradSq u) = 2 * K * gradSq u := by
    rw [gradDir_gradSq, hq, mul_assoc]
  have hdiff := congr_arg (pderiv k) hflow
  have hlhs : pderiv k (gradDir u (gradSq u)) =
      (∑ i : Fin n, pderiv k (pderiv i u) * pderiv i (gradSq u)) +
        gradDir u (pderiv k (gradSq u)) := by
    simp only [gradDir, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [pderiv_comm k i (gradSq u)]
  have hrhs : pderiv k (2 * K * gradSq u) =
      2 * gradSq u * pderiv k K + 2 * K * pderiv k (gradSq u) := by
    have h2 : (2 : MvPolynomial (Fin n) R) = C 2 := by rw [map_ofNat]
    rw [mul_assoc, h2, Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  rw [hlhs, hrhs] at hdiff
  exact eq_sub_of_add_eq' hdiff

lemma euler_homogeneous {m : ℕ} (u : MvPolynomial (Fin n) R) (hu : u.IsHomogeneous m) :
    ∑ i : Fin n, X i * pderiv i u = C (m : R) * u := by
  rw [hu.sum_X_mul_pderiv, nsmul_eq_mul, map_natCast]

lemma pderiv_C_mul (a : R) (f : MvPolynomial (Fin n) R) (i : Fin n) :
    pderiv i (C a * f) = C a * pderiv i f := by
  rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul]

lemma pderiv_X_pow (i j : Fin n) :
    ∀ k : ℕ, pderiv i (X j ^ k : MvPolynomial (Fin n) R) =
      if i = j then C (k : R) * X j ^ (k - 1) else 0
  | 0 => by simp
  | k + 1 => by
      have ih := pderiv_X_pow i j k
      rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, pderiv_X, Pi.single_eq_same, mul_one]
        cases k with
        | zero => simp
        | succ k =>
            simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_one]
            rw [pow_succ]
            ring
      · simp [hij, pderiv_X]

lemma pderiv_pow (f : MvPolynomial (Fin n) R) (i : Fin n) :
    ∀ k : ℕ, pderiv i (f ^ k) = C (k : R) * f ^ (k - 1) * pderiv i f
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_pow f i k]
      cases k with
      | zero => simp
      | succ k =>
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_one]
          rw [pow_succ]
          ring

end PolyOps

section Models

/-- The first model family `A * x₀^m` (`r = 1`). -/
def planeModel {n : ℕ} [NeZero n] {R : Type*} [CommRing R] (A : R) (m : ℕ) :
    MvPolynomial (Fin n) R :=
  C A * X 0 ^ m

/-- Partial quadratic form `∑_{i < r} x_i²`. -/
def radialQuad (n r : ℕ) {R : Type*} [CommRing R] : MvPolynomial (Fin n) R :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < r), X i ^ 2

/-- The second model family `A * (∑_{i < r} x_i²)^k` (`m = 2k`). -/
def radialModel {n : ℕ} (r : ℕ) {R : Type*} [CommRing R] (A : R) (k : ℕ) :
    MvPolynomial (Fin n) R :=
  C A * (radialQuad n r) ^ k

lemma pderiv_planeModel {n : ℕ} [NeZero n] {R : Type*} [CommRing R] (A : R) (m : ℕ) (i : Fin n) :
    pderiv i (planeModel (n := n) A m) =
      if i = 0 then C (A * (m : R)) * X 0 ^ (m - 1) else 0 := by
  rw [planeModel, pderiv_C_mul, pderiv_X_pow]
  by_cases hi : i = 0
  · simp [hi, map_mul, mul_assoc]
  · simp [hi]

lemma gradSq_planeModel {n : ℕ} [NeZero n] {R : Type*} [CommRing R] (A : R) {m : ℕ} (hm : 1 ≤ m) :
    gradSq (planeModel (n := n) A m) = C (A ^ 2 * (m : R) ^ 2) * X 0 ^ (2 * m - 2) := by
  simp only [gradSq, pderiv_planeModel, ite_pow, zero_pow (by decide : 2 ≠ 0)]
  rw [Finset.sum_eq_single (0 : Fin n) (fun x _ hx => by simp [hx])
    (fun h => absurd (Finset.mem_univ (0 : Fin n)) h)]
  simp only [↓reduceIte, mul_pow, ← map_pow, ← pow_mul]
  have h2m : (m - 1) * 2 = 2 * m - 2 := by omega
  rw [h2m]

lemma laplacian_planeModel {n : ℕ} [NeZero n] {R : Type*} [CommRing R] (A : R) {m : ℕ}
    (hm : 2 ≤ m) :
    laplacian (planeModel (n := n) A m) =
      C (A * (m : R) * ((m : R) - 1)) * X 0 ^ (m - 2) := by
  simp only [laplacian, pderiv_planeModel]
  have hterm : ∀ i : Fin n,
      pderiv i (if i = 0 then C (A * (m : R)) * X 0 ^ (m - 1) else 0) =
        if i = 0 then C (A * (m : R) * ((m : R) - 1)) * X 0 ^ (m - 2) else 0 := by
    intro i
    by_cases hi : i = 0
    · subst hi
      simp only [↓reduceIte, pderiv_C_mul, pderiv_X_pow, ← mul_assoc, ← map_mul]
      have hm1 : ((m - 1 : ℕ) : R) = (m : R) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hm2 : m - 1 - 1 = m - 2 := by omega
      rw [hm1, hm2]
    · simp [hi]
  simp_rw [hterm]
  rw [Finset.sum_eq_single (0 : Fin n) (fun x _ hx => by simp [hx])
    (fun h => absurd (Finset.mem_univ (0 : Fin n)) h)]
  simp

lemma infLap_planeModel {n : ℕ} [NeZero n] {R : Type*} [CommRing R] (A : R) {m : ℕ} (hm : 2 ≤ m) :
    infLap (planeModel (n := n) A m) =
      (C (A * (m : R) * ((m : R) - 1)) * X 0 ^ (m - 2)) * gradSq (planeModel (n := n) A m) := by
  simp only [infLap, pderiv_planeModel]
  rw [Finset.sum_eq_single (0 : Fin n)
    (fun i _ hi => Finset.sum_eq_zero fun j _ => by simp [hi])
    (fun h => absurd (Finset.mem_univ (0 : Fin n)) h)]
  rw [Finset.sum_eq_single (0 : Fin n)
    (fun j _ hj => by simp [hj])
    (fun h => absurd (Finset.mem_univ (0 : Fin n)) h)]
  simp only [↓reduceIte, pderiv_C_mul, pderiv_X_pow]
  rw [gradSq_planeModel A (by omega)]
  have hm1 : ((m - 1 : ℕ) : R) = (m : R) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hm2 : m - 1 - 1 = m - 2 := by omega
  have h3m : (m - 1) + (m - 1) + (m - 2) = (m - 2) + (2 * m - 2) := by omega
  rw [hm1, hm2]
  calc
    (C (A * (m : R)) : MvPolynomial (Fin n) R) * X 0 ^ (m - 1) * (C (A * (m : R)) * X 0 ^ (m - 1)) *
        (C (A * (m : R)) * (C ((m : R) - 1) * X 0 ^ (m - 2)))
        = C ((A * (m : R) * ((m : R) - 1)) * (A ^ 2 * (m : R) ^ 2)) *
            X 0 ^ ((m - 1) + (m - 1) + (m - 2)) := by
          simp only [map_mul, map_pow]
          ring
    _ = C (A * (m : R) * ((m : R) - 1)) * X 0 ^ (m - 2) *
          (C (A ^ 2 * (m : R) ^ 2) * X 0 ^ (2 * m - 2)) := by
          rw [h3m, pow_add, map_mul]
          ring

lemma pLapPoly_planeModel {n : ℕ} [NeZero n] {R : Type*} [CommRing R] (p A : R) {m : ℕ}
    (hm : 2 ≤ m) :
    pLapPoly p (planeModel (n := n) A m) =
      C (A ^ 3 * (m : R) ^ 3 * ((m : R) - 1) * (p - 1)) * X 0 ^ (3 * m - 4) := by
  rw [pLapPoly, laplacian_planeModel A hm, infLap_planeModel A hm, gradSq_planeModel A (by omega)]
  have h3m : (2 * m - 2) + (m - 2) = 3 * m - 4 := by omega
  calc
    (C (A ^ 2 * (m : R) ^ 2) : MvPolynomial (Fin n) R) * X 0 ^ (2 * m - 2) *
          (C (A * (m : R) * ((m : R) - 1)) * X 0 ^ (m - 2)) +
        C (p - 2) *
          (C (A * (m : R) * ((m : R) - 1)) * X 0 ^ (m - 2) *
            (C (A ^ 2 * (m : R) ^ 2) * X 0 ^ (2 * m - 2)))
        = C (A ^ 3 * (m : R) ^ 3 * ((m : R) - 1) * (p - 1)) *
            X 0 ^ ((2 * m - 2) + (m - 2)) := by
          rw [pow_add]
          simp only [map_mul, map_pow, map_sub, map_one, map_ofNat]
          ring
    _ = C (A ^ 3 * (m : R) ^ 3 * ((m : R) - 1) * (p - 1)) * X 0 ^ (3 * m - 4) := by
          rw [h3m]

lemma planeModel_pLapPoly_ne_zero {n : ℕ} [NeZero n] (p A : ℝ) {m : ℕ}
    (hA : A ≠ 0) (hm : 2 ≤ m) (hp : 1 < p) :
    pLapPoly p (planeModel (n := n) A m) ≠ 0 := by
  intro hzero
  have hev := congr_arg (MvPolynomial.eval (fun _ : Fin n => (1 : ℝ))) hzero
  rw [pLapPoly_planeModel p A hm, map_mul, eval_C, map_pow, eval_X, one_pow, mul_one,
    map_zero] at hev
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1 : (m : ℝ) - 1 > 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hp1 : p - 1 > 0 := sub_pos.mpr hp
  have hprod : A ^ 3 * (m : ℝ) ^ 3 * ((m : ℝ) - 1) * (p - 1) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hA) (pow_ne_zero 3 hm0)) ?_) ?_
    · exact ne_of_gt hm1
    · exact ne_of_gt hp1
  exact hprod hev

lemma pderiv_radialQuad {n r : ℕ} {R : Type*} [CommRing R] (i : Fin n) :
    pderiv i (radialQuad n r : MvPolynomial (Fin n) R) =
      if i.val < r then C 2 * X i else 0 := by
  rw [radialQuad, map_sum (pderiv i)]
  have hterm : ∀ j : Fin n,
      (pderiv i) (X j ^ 2 : MvPolynomial (Fin n) R) =
        if j = i then C 2 * X i else 0 := by
    intro j
    rw [pderiv_X_pow]
    by_cases hji : j = i
    · subst hji; simp
    · have hij : i ≠ j := Ne.symm hji
      simp [hji, hij]
  simp_rw [hterm]
  by_cases hi : i.val < r
  · simp only [hi, ↓reduceIte]
    rw [Finset.sum_eq_single i (fun j _ hji => by simp [hji])
      (fun h => absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) h)]
    simp
  · simp only [hi, ↓reduceIte]
    refine Finset.sum_eq_zero fun j hj => ?_
    by_cases hji : j = i
    · subst hji; exact absurd (Finset.mem_filter.mp hj).2 hi
    · simp [hji]

lemma pderiv_radialModel {n r : ℕ} {R : Type*} [CommRing R] (A : R) (k : ℕ) (i : Fin n) :
    pderiv i (radialModel (n := n) r A k) =
      if i.val < r then C (2 * A * (k : R)) * (radialQuad n r) ^ (k - 1) * X i else 0 := by
  rw [radialModel, pderiv_C_mul, pderiv_pow, pderiv_radialQuad]
  by_cases hi : i.val < r
  · simp only [hi, ↓reduceIte, map_mul, map_ofNat]
    ring
  · simp [hi]

lemma card_filter_lt_r (n r : ℕ) (hr : r ≤ n) :
    (Finset.univ.filter (fun i : Fin n => i.val < r)).card = r := by
  have hbij : (Finset.univ.filter (fun i : Fin n => i.val < r)).card =
      (Finset.univ : Finset (Fin r)).card := by
    refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ h
      exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) h)
    · intro j _; refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hr⟩, ?_, by ext; rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
  rw [hbij, Finset.card_fin]

lemma gradSq_radialModel {n r : ℕ} {R : Type*} [CommRing R] (A : R) {k : ℕ} (hk : 1 ≤ k) :
    gradSq (radialModel (n := n) r A k) =
      C (4 * A ^ 2 * (k : R) ^ 2) * (radialQuad n r) ^ (2 * k - 1) := by
  simp only [gradSq, pderiv_radialModel, ite_pow, zero_pow (by decide : 2 ≠ 0)]
  have hite : ∀ i : Fin n,
      (if i.val < r then (C (2 * A * (k : R)) * (radialQuad n r) ^ (k - 1) * X i) ^ 2 else 0) =
        if i.val < r then C (4 * A ^ 2 * (k : R) ^ 2) * (radialQuad n r) ^ (2 * k - 2) * X i ^ 2
        else 0 := by
    intro i
    by_cases hi : i.val < r
    · simp only [hi, ↓reduceIte]
      have h2k : (k - 1) * 2 = 2 * k - 2 := by omega
      rw [mul_pow, mul_pow, ← pow_mul, h2k, ← map_pow, mul_pow, mul_pow]
      simp only [map_mul, map_pow, map_ofNat]
      ring
    · simp [hi]
  simp_rw [hite, ← Finset.sum_filter, ← Finset.mul_sum]
  change C (4 * A ^ 2 * (k : R) ^ 2) * radialQuad n r ^ (2 * k - 2) * radialQuad n r =
    C (4 * A ^ 2 * (k : R) ^ 2) * radialQuad n r ^ (2 * k - 1)
  have h2k1 : (2 * k - 2) + 1 = 2 * k - 1 := by omega
  rw [mul_assoc, ← pow_succ, h2k1]

lemma laplacian_radialModel {n r : ℕ} {R : Type*} [CommRing R] (hr : r ≤ n) (A : R) {k : ℕ}
    (hk : 1 ≤ k) :
    laplacian (radialModel (n := n) r A k) =
      C (2 * A * (k : R) * ((r : R) + 2 * (k : R) - 2)) * (radialQuad n r) ^ (k - 1) := by
  simp only [laplacian, pderiv_radialModel]
  set Q : MvPolynomial (Fin n) R := radialQuad n r
  have hterm : ∀ i : Fin n,
      pderiv i (if i.val < r then C (2 * A * (k : R)) * Q ^ (k - 1) * X i else 0) =
        if i.val < r then
          C (2 * A * (k : R)) * Q ^ (k - 1) +
            C (4 * A * (k : R) * ((k : R) - 1)) * Q ^ (k - 2) * X i ^ 2
        else 0 := by
    intro i
    by_cases hi : i.val < r
    · simp only [hi, ↓reduceIte]
      rw [mul_assoc, pderiv_C_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        pderiv_X, Pi.single_eq_same, mul_one, pderiv_pow, pderiv_radialQuad]
      simp only [hi, ↓reduceIte]
      have hkm1 : ((k - 1 : ℕ) : R) = (k : R) - 1 := by
        rw [Nat.cast_sub hk, Nat.cast_one]
      have hk2 : k - 1 - 1 = k - 2 := by omega
      rw [hkm1, hk2]
      simp only [map_mul, map_sub, map_one, map_ofNat]
      ring
    · simp [hi]
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_add_distrib, Finset.sum_const,
    card_filter_lt_r n r hr, nsmul_eq_mul, ← Finset.mul_sum]
  rw [← map_natCast C r]
  change C (r : R) * (C (2 * A * (k : R)) * Q ^ (k - 1)) +
      C (4 * A * (k : R) * ((k : R) - 1)) * Q ^ (k - 2) * Q =
    C (2 * A * (k : R) * ((r : R) + 2 * (k : R) - 2)) * Q ^ (k - 1)
  cases k with
  | zero => omega
  | succ k' =>
      cases k' with
      | zero =>
          simp only [zero_add, Nat.cast_one, sub_self, mul_zero,
            map_zero, zero_mul, add_zero, Nat.sub_self, pow_zero, mul_one]
          simp only [map_mul, map_add, map_sub, map_ofNat]
          ring
      | succ k'' =>
          have hsub1 : (k'' + 1 + 1) - 1 = k'' + 1 := by omega
          have hsub2 : (k'' + 1 + 1) - 2 = k'' := by omega
          rw [hsub1, hsub2, mul_assoc (C (4 * A * ((k'' + 1 + 1 : ℕ) : R) * (((k'' + 1 + 1 : ℕ) : R) - 1))), ← pow_succ]
          simp only [map_mul, map_add, map_sub, map_natCast, map_one, map_ofNat]
          ring

lemma infLap_radialModel {n r : ℕ} {R : Type*} [Field R] [CharZero R] (A : R) {k : ℕ}
    (hk : 1 ≤ k) :
    infLap (radialModel (n := n) r A k) =
      (C (2 * A * (k : R) * (2 * (k : R) - 1)) * (radialQuad n r) ^ (k - 1)) *
        gradSq (radialModel (n := n) r A k) := by
  have h2eq : 2 * infLap (radialModel (n := n) r A k) =
      2 * ((C (2 * A * (k : R) * (2 * (k : R) - 1)) * (radialQuad n r) ^ (k - 1)) *
        gradSq (radialModel (n := n) r A k)) := by
    rw [← gradDir_gradSq, gradDir, gradSq_radialModel A hk]
    simp_rw [pderiv_radialModel, pderiv_C_mul, pderiv_pow, pderiv_radialQuad]
    have hterm : ∀ i : Fin n,
        (if i.val < r then C (2 * A * (k : R)) * radialQuad n r ^ (k - 1) * X i else 0) *
          (C (4 * A ^ 2 * (k : R) ^ 2) *
            (C ((2 * k - 1 : ℕ) : R) * radialQuad n r ^ (2 * k - 1 - 1) *
              (if i.val < r then C 2 * X i else 0))) =
          if i.val < r then
            C (16 * A ^ 3 * (k : R) ^ 3 * (2 * (k : R) - 1)) *
              radialQuad n r ^ (3 * k - 3) * X i ^ 2
          else 0 := by
      intro i
      by_cases hi : i.val < r
      · simp only [hi, ↓reduceIte]
        have h2k1 : ((2 * k - 1 : ℕ) : R) = 2 * (k : R) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        have hpow : (k - 1) + (2 * k - 1 - 1) = 3 * k - 3 := by omega
        rw [h2k1]
        calc
          (C (2 * A * (k : R)) : MvPolynomial (Fin n) R) * radialQuad n r ^ (k - 1) * X i *
              (C (4 * A ^ 2 * (k : R) ^ 2) *
                (C (2 * (k : R) - 1) * radialQuad n r ^ (2 * k - 1 - 1) * (C 2 * X i)))
              = C (16 * A ^ 3 * (k : R) ^ 3 * (2 * (k : R) - 1)) *
                  (radialQuad n r ^ (k - 1) * radialQuad n r ^ (2 * k - 1 - 1)) * X i ^ 2 := by
                simp only [map_mul, map_pow, map_sub, map_one, map_ofNat]
                ring
          _ = C (16 * A ^ 3 * (k : R) ^ 3 * (2 * (k : R) - 1)) *
                  radialQuad n r ^ (3 * k - 3) * X i ^ 2 := by
                rw [← pow_add, hpow]
      · simp [hi]
    simp_rw [hterm, ← Finset.sum_filter, ← Finset.mul_sum]
    change C (16 * A ^ 3 * (k : R) ^ 3 * (2 * (k : R) - 1)) *
        radialQuad n r ^ (3 * k - 3) * radialQuad n r =
      2 * (C (2 * A * (k : R) * (2 * (k : R) - 1)) * radialQuad n r ^ (k - 1) *
        (C (4 * A ^ 2 * (k : R) ^ 2) * radialQuad n r ^ (2 * k - 1)))
    have hpowL : (3 * k - 3) + 1 = 3 * k - 2 := by omega
    have hpowR : (k - 1) + (2 * k - 1) = 3 * k - 2 := by omega
    rw [mul_assoc, ← pow_succ, hpowL]
    calc
      (C (16 * A ^ 3 * (k : R) ^ 3 * (2 * (k : R) - 1)) : MvPolynomial (Fin n) R) *
          radialQuad n r ^ (3 * k - 2)
          = C (2 * (2 * A * (k : R) * (2 * (k : R) - 1)) * (4 * A ^ 2 * (k : R) ^ 2)) *
              radialQuad n r ^ ((k - 1) + (2 * k - 1)) := by
            rw [hpowR]; congr 2; ring
      _ = 2 * (C (2 * A * (k : R) * (2 * (k : R) - 1)) * radialQuad n r ^ (k - 1) *
            (C (4 * A ^ 2 * (k : R) ^ 2) * radialQuad n r ^ (2 * k - 1))) := by
            rw [pow_add]
            have h2 : (2 : MvPolynomial (Fin n) R) = C 2 := by rw [map_ofNat]
            rw [h2]
            simp only [map_mul, map_pow, map_sub, map_one, map_ofNat]
            ring
  exact mul_left_cancel₀ (two_ne_zero : (2 : MvPolynomial (Fin n) R) ≠ 0) h2eq

lemma pLapPoly_radialModel {n r : ℕ} {R : Type*} [Field R] [CharZero R] (hr : r ≤ n) (p A : R)
    {k : ℕ} (hk : 1 ≤ k) :
    pLapPoly p (radialModel (n := n) r A k) =
      C (A ^ 3 * (2 * (k : R)) ^ 3 * ((r : R) - 1 + (p - 1) * (2 * (k : R) - 1))) *
        (radialQuad n r) ^ (3 * k - 2) := by
  rw [pLapPoly, laplacian_radialModel hr A hk, infLap_radialModel A hk, gradSq_radialModel A hk]
  have hpow : (2 * k - 1) + (k - 1) = 3 * k - 2 := by omega
  calc
    (C (4 * A ^ 2 * (k : R) ^ 2) : MvPolynomial (Fin n) R) * radialQuad n r ^ (2 * k - 1) *
          (C (2 * A * (k : R) * ((r : R) + 2 * (k : R) - 2)) * radialQuad n r ^ (k - 1)) +
        C (p - 2) *
          (C (2 * A * (k : R) * (2 * (k : R) - 1)) * radialQuad n r ^ (k - 1) *
            (C (4 * A ^ 2 * (k : R) ^ 2) * radialQuad n r ^ (2 * k - 1)))
        = C (A ^ 3 * (2 * (k : R)) ^ 3 * ((r : R) - 1 + (p - 1) * (2 * (k : R) - 1))) *
            (radialQuad n r ^ (2 * k - 1) * radialQuad n r ^ (k - 1)) := by
          simp only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat]
          ring
    _ = C (A ^ 3 * (2 * (k : R)) ^ 3 * ((r : R) - 1 + (p - 1) * (2 * (k : R) - 1))) *
            radialQuad n r ^ (3 * k - 2) := by
          rw [← pow_add, hpow]

lemma radialModel_pLapPoly_ne_zero {n r : ℕ} (hr_ge : 2 ≤ r) (hr_le : r ≤ n) (p A : ℝ)
    {k : ℕ} (hA : A ≠ 0) (hk : 1 ≤ k) (hp : 1 < p) :
    pLapPoly p (radialModel (n := n) r A k) ≠ 0 := by
  intro hzero
  have hev := congr_arg (MvPolynomial.eval (fun _ : Fin n => (1 : ℝ))) hzero
  rw [pLapPoly_radialModel hr_le p A hk, map_mul, eval_C, map_pow, radialQuad, map_sum,
    map_zero] at hev
  have hQ1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < r),
      MvPolynomial.eval (fun _ : Fin n => (1 : ℝ)) (X i ^ 2) = (r : ℝ) := by
    simp [map_pow, eval_X, card_filter_lt_r n r hr_le]
  rw [hQ1] at hev
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr1 : (1 : ℝ) ≤ (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge
    linarith
  have h2k1 : (1 : ℝ) ≤ 2 * (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hbr : (r : ℝ) - 1 + (p - 1) * (2 * (k : ℝ) - 1) > 0 := by
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    nlinarith
  have hprod : A ^ 3 * (2 * (k : ℝ)) ^ 3 * ((r : ℝ) - 1 + (p - 1) * (2 * (k : ℝ) - 1)) *
      (r : ℝ) ^ (3 * k - 2) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hA) ?_) (ne_of_gt hbr))
      (pow_ne_zero _ (ne_of_gt hrpos))
    exact pow_ne_zero 3 (by positivity)
  exact hprod hev

end Models

end LewisContact
