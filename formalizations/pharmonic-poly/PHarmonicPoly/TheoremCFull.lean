import LewisContact
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Theorem C — Full Projection Lemma (`avybc:full`) and Completion of Theorem C

This file formalizes lines 2018–2113 of `AVY_Dec20.tex`:
* `proj_scalar_on_normal_space` (`avybc:scalar`): a symmetric idempotent matrix `Π` satisfying
  `Π ν · ν = Π μ · μ` and `Π ν · μ = 0` for all orthogonal unit pairs `ν, μ ∈ N` restricts on
  `N` to a scalar multiple `λ ∈ [0, 1]` of the Euclidean inner product; if `N = ⊤` and `Π ≠ 0`,
  then `Π = 1`.
* `LocalSmoothGraphAt` and `lemma_full_projection` (**Lemma 5.5 / `avybc:full`**): if a nonempty
  compact set `C ⊂ ℝⁿ` has local `C²` graph charts of codimension `r ≥ 2` at every point and a
  nonzero real orthogonal projection `Π` restricts to a scalar multiple of the inner product on
  each normal space `N_y`, then `Π = 1` (by the second fundamental form contradiction at a point
  farthest from `y₀ = R₀(e + e')`).
* `exists_null_proj_of_theoremA` and `top_homog_radial_of_full_proj`: if a homogeneous polynomial
  of degree `d ≥ 2` satisfies Theorem A and has full complex null projection `Π = 1` (`n ≥ 2`),
  then `d` is even and `u_d = a₀ (x₁² + ⋯ + xₙ²)^(d/2)` with `a₀ ≠ 0`.
* `theoremC_domain_is_ball`: if `Ω ⊂ ℝⁿ` (`n ≥ 2`) is nonempty, open, bounded, with connected
  `frontier Ω` contained in `{x | U(|x - a|²) = 0}` for a nonconstant `U ∈ ℝ[t]`, then
  `Ω = {x | |x - a|² < R²}` for some `R > 0`.
* `theoremC_rhs_is_radial`: any multivariate polynomial `f ∈ ℝ[x₁,…,xₙ]` (`n ≥ 2`) invariant
  under all orthogonal transformations about `a` on an open ball `B_R(a)` (`R > 0`) is of the form
  `f = P(∑ i, (X i - C (a i))²)` for some univariate polynomial `P ∈ ℝ[t]`.
-/

noncomputable section

open scoped BigOperators Matrix Topology ContDiff
open MvPolynomial Matrix Filter LewisContact

namespace PHarmonicPoly.TheoremCFull

/-! ## Section 1: Concrete Euclidean Helpers on `Fin n → ℝ` -/

section EuclideanHelpers

/-- Standard Euclidean dot product on `ℝⁿ = Fin n → ℝ`. -/
def vecDot {n : ℕ} (v w : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, v i * w i

/-- Standard squared Euclidean norm on `ℝⁿ = Fin n → ℝ`. -/
def vecNormSq {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, v i ^ 2

lemma vecDot_comm {n : ℕ} (v w : Fin n → ℝ) : vecDot v w = vecDot w v := by
  simp only [vecDot, mul_comm]

lemma vecDot_self {n : ℕ} (v : Fin n → ℝ) : vecDot v v = vecNormSq v := by
  simp only [vecDot, vecNormSq, sq]

lemma vecNormSq_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun i _ => sq_nonneg (v i)

lemma vecNormSq_eq_zero_iff {n : ℕ} (v : Fin n → ℝ) : vecNormSq v = 0 ↔ v = 0 := by
  rw [vecNormSq, Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (v i)]
  simp [funext_iff]

lemma vecNormSq_pos_of_ne_zero {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) : 0 < vecNormSq v :=
  lt_of_le_of_ne (vecNormSq_nonneg v) (Ne.symm (mt (vecNormSq_eq_zero_iff v).mp hv))

@[simp]
lemma vecDot_zero_left {n : ℕ} (w : Fin n → ℝ) : vecDot 0 w = 0 := by
  simp [vecDot]

@[simp]
lemma vecDot_zero_right {n : ℕ} (v : Fin n → ℝ) : vecDot v 0 = 0 := by
  simp [vecDot]

@[simp]
lemma vecNormSq_zero {n : ℕ} : vecNormSq (0 : Fin n → ℝ) = 0 := by
  simp [vecNormSq]

@[simp]
lemma vecDot_add_left {n : ℕ} (u v w : Fin n → ℝ) :
    vecDot (u + v) w = vecDot u w + vecDot v w := by
  simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

@[simp]
lemma vecDot_add_right {n : ℕ} (u v w : Fin n → ℝ) :
    vecDot u (v + w) = vecDot u v + vecDot u w := by
  simp only [vecDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

@[simp]
lemma vecDot_sub_left {n : ℕ} (u v w : Fin n → ℝ) :
    vecDot (u - v) w = vecDot u w - vecDot v w := by
  simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

@[simp]
lemma vecDot_sub_right {n : ℕ} (u v w : Fin n → ℝ) :
    vecDot u (v - w) = vecDot u v - vecDot u w := by
  simp only [vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

@[simp]
lemma vecDot_neg_left {n : ℕ} (v w : Fin n → ℝ) : vecDot (-v) w = -vecDot v w := by
  simp only [vecDot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

@[simp]
lemma vecDot_neg_right {n : ℕ} (v w : Fin n → ℝ) : vecDot v (-w) = -vecDot v w := by
  simp only [vecDot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

@[simp]
lemma vecDot_smul_left {n : ℕ} (c : ℝ) (v w : Fin n → ℝ) :
    vecDot (c • v) w = c * vecDot v w := by
  simp only [vecDot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

@[simp]
lemma vecDot_smul_right {n : ℕ} (c : ℝ) (v w : Fin n → ℝ) :
    vecDot v (c • w) = c * vecDot v w := by
  rw [vecDot_comm, vecDot_smul_left, vecDot_comm]

lemma vecNormSq_smul {n : ℕ} (c : ℝ) (v : Fin n → ℝ) :
    vecNormSq (c • v) = c ^ 2 * vecNormSq v := by
  rw [← vecDot_self, vecDot_smul_left, vecDot_smul_right, vecDot_self, ← mul_assoc, sq]

lemma vecNormSq_neg {n : ℕ} (v : Fin n → ℝ) : vecNormSq (-v) = vecNormSq v := by
  simp [vecNormSq]

lemma vecNormSq_add {n : ℕ} (v w : Fin n → ℝ) :
    vecNormSq (v + w) = vecNormSq v + 2 * vecDot v w + vecNormSq w := by
  rw [← vecDot_self, vecDot_add_left, vecDot_add_right, vecDot_add_right,
    vecDot_comm w v, vecDot_self, vecDot_self]
  ring

lemma vecNormSq_sub {n : ℕ} (v w : Fin n → ℝ) :
    vecNormSq (v - w) = vecNormSq v - 2 * vecDot v w + vecNormSq w := by
  rw [← vecDot_self, vecDot_sub_left, vecDot_sub_right, vecDot_sub_right,
    vecDot_comm w v, vecDot_self, vecDot_self]
  ring

lemma vecDot_single_left {n : ℕ} (i : Fin n) (v : Fin n → ℝ) :
    vecDot (Pi.single i 1) v = v i := by
  simp [vecDot, Pi.single_apply]

lemma vecDot_single_right {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    vecDot v (Pi.single i 1) = v i := by
  rw [vecDot_comm, vecDot_single_left]

lemma vecNormSq_single {n : ℕ} (i : Fin n) :
    vecNormSq (Pi.single i (1 : ℝ)) = 1 := by
  rw [← vecDot_self, vecDot_single_left, Pi.single_eq_same]

lemma abs_vecDot_le_sum_normSq {n : ℕ} (v w : Fin n → ℝ) :
    |vecDot v w| ≤ vecNormSq v + vecNormSq w := by
  have h1 : ∀ i : Fin n, |v i * w i| ≤ v i ^ 2 + w i ^ 2 := by
    intro i
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (v i + w i), sq_nonneg (v i - w i)]
  calc
    |vecDot v w| = |∑ i : Fin n, v i * w i| := rfl
    _ ≤ ∑ i : Fin n, |v i * w i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, (v i ^ 2 + w i ^ 2) := Finset.sum_le_sum fun i _ => h1 i
    _ = vecNormSq v + vecNormSq w := Finset.sum_add_distrib

lemma vecDot_mulVec_eq_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin n → ℝ) (w : Fin m → ℝ) :
    vecDot (A.mulVec v) w = vecDot v (Aᵀ.mulVec w) := by
  simp only [vecDot, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  calc
    ∑ i : Fin m, (∑ j : Fin n, A i j * v j) * w i
        = ∑ i : Fin m, ∑ j : Fin n, A i j * v j * w i := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
    _ = ∑ j : Fin n, ∑ i : Fin m, A i j * v j * w i := Finset.sum_comm
    _ = ∑ j : Fin n, v j * ∑ i : Fin m, A i j * w i := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring

lemma vecDot_mulVec_symm {n : ℕ} {Proj : Matrix (Fin n) (Fin n) ℝ} (hsym : Projᵀ = Proj)
    (v w : Fin n → ℝ) :
    vecDot (Proj.mulVec v) w = vecDot v (Proj.mulVec w) := by
  rw [vecDot_mulVec_eq_transpose, hsym]

lemma vecDot_proj_self {n : ℕ} {Proj : Matrix (Fin n) (Fin n) ℝ}
    (hsym : Projᵀ = Proj) (hidem : Proj * Proj = Proj) (v : Fin n → ℝ) :
    vecDot (Proj.mulVec v) v = vecNormSq (Proj.mulVec v) := by
  rw [← vecDot_self (Proj.mulVec v), vecDot_mulVec_symm hsym v (Proj.mulVec v),
    Matrix.mulVec_mulVec, hidem, vecDot_comm]

lemma vecNormSq_proj_add_compl {n : ℕ} {Proj : Matrix (Fin n) (Fin n) ℝ}
    (hsym : Projᵀ = Proj) (hidem : Proj * Proj = Proj) (v : Fin n → ℝ) :
    vecNormSq (Proj.mulVec v) + vecNormSq ((1 - Proj).mulVec v) = vecNormSq v := by
  have hcompl_sym : (1 - Proj)ᵀ = 1 - Proj := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hsym]
  have hcompl_idem : (1 - Proj) * (1 - Proj) = 1 - Proj := by
    rw [mul_sub, mul_one, sub_mul, one_mul, hidem]
    abel
  rw [← vecDot_proj_self hsym hidem, ← vecDot_proj_self hcompl_sym hcompl_idem,
    ← vecDot_add_left, ← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec, vecDot_self]

lemma vecDot_proj_nonneg {n : ℕ} {Proj : Matrix (Fin n) (Fin n) ℝ}
    (hsym : Projᵀ = Proj) (hidem : Proj * Proj = Proj) (v : Fin n → ℝ) :
    0 ≤ vecDot (Proj.mulVec v) v := by
  rw [vecDot_proj_self hsym hidem]
  exact vecNormSq_nonneg _

lemma vecDot_proj_le_normSq {n : ℕ} {Proj : Matrix (Fin n) (Fin n) ℝ}
    (hsym : Projᵀ = Proj) (hidem : Proj * Proj = Proj) (v : Fin n → ℝ) :
    vecDot (Proj.mulVec v) v ≤ vecNormSq v := by
  rw [vecDot_proj_self hsym hidem]
  linarith [vecNormSq_proj_add_compl hsym hidem v, vecNormSq_nonneg ((1 - Proj).mulVec v)]

lemma orth_transpose_mul_self' {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q * Qᵀ = 1) :
    Qᵀ * Q = 1 :=
  mul_eq_one_comm.mp hQ

lemma vecDot_orth_mulVec {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q * Qᵀ = 1)
    (v w : Fin n → ℝ) :
    vecDot (Q.mulVec v) (Q.mulVec w) = vecDot v w := by
  rw [vecDot_mulVec_eq_transpose, Matrix.mulVec_mulVec, orth_transpose_mul_self' hQ,
    Matrix.one_mulVec]

lemma vecDot_orth_transpose_mulVec {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q * Qᵀ = 1)
    (v w : Fin n → ℝ) :
    vecDot (Qᵀ.mulVec v) (Qᵀ.mulVec w) = vecDot v w := by
  rw [vecDot_mulVec_eq_transpose, Matrix.transpose_transpose, Matrix.mulVec_mulVec, hQ,
    Matrix.one_mulVec]

lemma vecNormSq_orth_mulVec {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q * Qᵀ = 1)
    (v : Fin n → ℝ) :
    vecNormSq (Q.mulVec v) = vecNormSq v := by
  rw [← vecDot_self, vecDot_orth_mulVec hQ, vecDot_self]

lemma vecNormSq_orth_transpose_mulVec {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q * Qᵀ = 1)
    (v : Fin n → ℝ) :
    vecNormSq (Qᵀ.mulVec v) = vecNormSq v := by
  rw [← vecDot_self, vecDot_orth_transpose_mulVec hQ, vecDot_self]

lemma continuous_vecNormSq {n : ℕ} : Continuous (vecNormSq (n := n)) := by
  classical
  have hsum : ∀ s : Finset (Fin n), Continuous (fun v : Fin n → ℝ => ∑ i ∈ s, v i ^ 2) := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using (continuous_const : Continuous fun _ : Fin n → ℝ => (0 : ℝ))
    | insert a s ha ih =>
        have heq : (fun v : Fin n → ℝ => ∑ i ∈ insert a s, v i ^ 2) =
            fun v => v a ^ 2 + ∑ i ∈ s, v i ^ 2 := by
          ext v; exact Finset.sum_insert ha
        rw [heq]
        exact ((continuous_apply a).pow 2).add ih
  exact hsum Finset.univ

/-- Concatenate a normal vector `z ∈ ℝʳ` and a tangent vector `w ∈ ℝⁿ⁻ʳ` into `ℝⁿ`. -/
def combineVec {n r : ℕ} (hr : r ≤ n) (z : Fin r → ℝ) (w : Fin (n - r) → ℝ) : Fin n → ℝ :=
  fun i =>
    if h : i.val < r then z ⟨i.val, h⟩
    else w ⟨i.val - r, by omega⟩

/-- Extract the first `r` coordinates of a vector in `ℝⁿ`. -/
def splitNormal {n r : ℕ} (hr : r ≤ n) (u : Fin n → ℝ) : Fin r → ℝ :=
  fun i => u ⟨i.val, lt_of_lt_of_le i.isLt hr⟩

/-- Extract the remaining `n - r` coordinates of a vector in `ℝⁿ`. -/
def splitTangent {n r : ℕ} (hr : r ≤ n) (u : Fin n → ℝ) : Fin (n - r) → ℝ :=
  fun j => u ⟨r + j.val, by omega⟩

@[simp]
lemma splitNormal_combineVec {n r : ℕ} (hr : r ≤ n) (z : Fin r → ℝ) (w : Fin (n - r) → ℝ) :
    splitNormal hr (combineVec hr z w) = z := by
  ext i
  simp [splitNormal, combineVec, i.isLt]

@[simp]
lemma splitTangent_combineVec {n r : ℕ} (hr : r ≤ n) (z : Fin r → ℝ) (w : Fin (n - r) → ℝ) :
    splitTangent hr (combineVec hr z w) = w := by
  ext j
  have hnot : ¬ (r + j.val < r) := by omega
  simp [splitTangent, combineVec, hnot]

lemma combineVec_split {n r : ℕ} (hr : r ≤ n) (u : Fin n → ℝ) :
    combineVec hr (splitNormal hr u) (splitTangent hr u) = u := by
  ext i
  simp only [combineVec, splitNormal, splitTangent]
  split_ifs with h
  · rfl
  · congr 1
    ext
    dsimp
    omega

lemma combineVec_zero {n r : ℕ} (hr : r ≤ n) :
    combineVec hr (0 : Fin r → ℝ) (0 : Fin (n - r) → ℝ) = 0 := by
  ext i
  simp [combineVec]

lemma combineVec_add {n r : ℕ} (hr : r ≤ n) (z₁ z₂ : Fin r → ℝ) (w₁ w₂ : Fin (n - r) → ℝ) :
    combineVec hr (z₁ + z₂) (w₁ + w₂) = combineVec hr z₁ w₁ + combineVec hr z₂ w₂ := by
  ext i
  simp only [combineVec, Pi.add_apply]
  split_ifs <;> rfl

lemma combineVec_smul {n r : ℕ} (hr : r ≤ n) (c : ℝ) (z : Fin r → ℝ) (w : Fin (n - r) → ℝ) :
    combineVec hr (c • z) (c • w) = c • combineVec hr z w := by
  ext i
  simp only [combineVec, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> rfl

lemma vecDot_combineVec {n r : ℕ} (hr : r ≤ n) (z₁ z₂ : Fin r → ℝ) (w₁ w₂ : Fin (n - r) → ℝ) :
    vecDot (combineVec hr z₁ w₁) (combineVec hr z₂ w₂) = vecDot z₁ z₂ + vecDot w₁ w₂ := by
  classical
  simp only [vecDot]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.val < r)]
  congr 1
  · refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ h
      exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) h)
    · intro i _
      exact ⟨⟨i.val, lt_of_lt_of_le i.isLt hr⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
    · intro i hi
      have h : i.val < r := (Finset.mem_filter.mp hi).2
      simp [combineVec, h]
  · refine Finset.sum_bij (fun i hi => ⟨i.val - r, by
        have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb h
      have ha' : ¬ a.val < r := (Finset.mem_filter.mp ha).2
      have hb' : ¬ b.val < r := (Finset.mem_filter.mp hb).2
      have hv : a.val - r = b.val - r := congrArg (Fin.val : Fin (n - r) → ℕ) h
      exact Fin.ext (by omega)
    · intro j _
      refine ⟨⟨r + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change ¬ (r + j.val < r); omega⟩, ?_⟩
      ext; dsimp; omega
    · intro i hi
      have h : ¬ i.val < r := (Finset.mem_filter.mp hi).2
      simp [combineVec, h]

lemma vecNormSq_combineVec {n r : ℕ} (hr : r ≤ n) (z : Fin r → ℝ) (w : Fin (n - r) → ℝ) :
    vecNormSq (combineVec hr z w) = vecNormSq z + vecNormSq w := by
  rw [← vecDot_self, vecDot_combineVec, vecDot_self, vecDot_self]

/-- The normal subspace `N_x` spanned by the first `r` rows of `Q` (vectors whose `Q`-image has
zero tangent coordinates). -/
def normalSubspace {n r : ℕ} (hr : r ≤ n) (Q : Matrix (Fin n) (Fin n) ℝ) :
    Submodule ℝ (Fin n → ℝ) where
  carrier := {v | splitTangent hr (Q.mulVec v) = 0}
  add_mem' {u v} hu hv := by
    ext j
    have hu' := congr_fun hu j
    have hv' := congr_fun hv j
    simp only [splitTangent, Matrix.mulVec_add, Pi.add_apply, Pi.zero_apply] at hu' hv' ⊢
    rw [hu', hv', add_zero]
  zero_mem' := by
    ext j
    simp [splitTangent]
  smul_mem' c {v} hv := by
    ext j
    have hv' := congr_fun hv j
    simp only [splitTangent, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at hv' ⊢
    rw [hv', mul_zero]

/-- The tangent subspace `T_x` spanned by the last `n - r` rows of `Q` (vectors whose `Q`-image has
zero normal coordinates). -/
def tangentSubspace {n r : ℕ} (hr : r ≤ n) (Q : Matrix (Fin n) (Fin n) ℝ) :
    Submodule ℝ (Fin n → ℝ) where
  carrier := {v | splitNormal hr (Q.mulVec v) = 0}
  add_mem' {u v} hu hv := by
    ext i
    have hu' := congr_fun hu i
    have hv' := congr_fun hv i
    simp only [splitNormal, Matrix.mulVec_add, Pi.add_apply, Pi.zero_apply] at hu' hv' ⊢
    rw [hu', hv', add_zero]
  zero_mem' := by
    ext i
    simp [splitNormal]
  smul_mem' c {v} hv := by
    ext i
    have hv' := congr_fun hv i
    simp only [splitNormal, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at hv' ⊢
    rw [hv', mul_zero]

lemma mem_normalSubspace_iff {n r : ℕ} (hr : r ≤ n) (Q : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) :
    v ∈ normalSubspace hr Q ↔ splitTangent hr (Q.mulVec v) = 0 :=
  Iff.rfl

lemma mem_tangentSubspace_iff {n r : ℕ} (hr : r ≤ n) (Q : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) :
    v ∈ tangentSubspace hr Q ↔ splitNormal hr (Q.mulVec v) = 0 :=
  Iff.rfl

lemma combineVec_normal_mem {n r : ℕ} {hr : r ≤ n} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q * Qᵀ = 1) (z : Fin r → ℝ) :
    Qᵀ.mulVec (combineVec hr z 0) ∈ normalSubspace hr Q := by
  rw [mem_normalSubspace_iff, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec, splitTangent_combineVec]

lemma combineVec_tangent_mem {n r : ℕ} {hr : r ≤ n} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q * Qᵀ = 1) (w : Fin (n - r) → ℝ) :
    Qᵀ.mulVec (combineVec hr 0 w) ∈ tangentSubspace hr Q := by
  rw [mem_tangentSubspace_iff, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec, splitNormal_combineVec]

lemma normalSubspace_eq_span_rows {n r : ℕ} (hr : r ≤ n) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q * Qᵀ = 1) :
    normalSubspace hr Q =
      Submodule.span ℝ (Set.range (fun i : Fin r => fun k : Fin n =>
        Q ⟨i.val, lt_of_lt_of_le i.isLt hr⟩ k)) := by
  have hrow : ∀ i : Fin r,
      (fun k : Fin n => Q ⟨i.val, lt_of_lt_of_le i.isLt hr⟩ k) =
        Qᵀ.mulVec (combineVec hr (Pi.single i 1) 0) := by
    intro i
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    have hcomb : combineVec hr (Pi.single i (1 : ℝ)) 0 =
        Pi.single ⟨i.val, lt_of_lt_of_le i.isLt hr⟩ (1 : ℝ) := by
      ext j
      simp only [combineVec, Pi.single_apply]
      by_cases hj : j.val < r
      · simp only [hj, ↓reduceDIte]
        by_cases hji : (⟨j.val, hj⟩ : Fin r) = i
        · have hje : j = ⟨i.val, lt_of_lt_of_le i.isLt hr⟩ :=
            Fin.ext (congrArg (Fin.val : Fin r → ℕ) hji)
          simp [hje]
        · have hje : j ≠ ⟨i.val, lt_of_lt_of_le i.isLt hr⟩ := fun h =>
            hji (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
          simp [hji, hje]
      · simp only [hj, ↓reduceDIte, Pi.zero_apply]
        have hje : j ≠ ⟨i.val, lt_of_lt_of_le i.isLt hr⟩ := fun h => by
          subst h; exact hj i.isLt
        simp [hje]
    rw [hcomb]
    simp [Pi.single_apply]
  apply le_antisymm
  · intro v hv
    have hv_eq : v = ∑ i : Fin r,
        (splitNormal hr (Q.mulVec v) i) • (fun k : Fin n => Q ⟨i.val, lt_of_lt_of_le i.isLt hr⟩ k) := by
      have hv1 : v = Qᵀ.mulVec (combineVec hr (splitNormal hr (Q.mulVec v)) 0) := by
        have hsp : splitTangent hr (Q.mulVec v) = 0 := hv
        rw [← hsp, combineVec_split, Matrix.mulVec_mulVec, orth_transpose_mul_self' hQ,
          Matrix.one_mulVec]
      have hsum : combineVec hr (splitNormal hr (Q.mulVec v)) 0 =
          ∑ i : Fin r, (splitNormal hr (Q.mulVec v) i) • combineVec hr (Pi.single i 1) 0 := by
        ext j
        simp only [combineVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        split_ifs with hj
        · rw [Finset.sum_eq_single ⟨j.val, hj⟩]
          · simp
          · intro b _ hb
            have hne : (⟨j.val, hj⟩ : Fin r) ≠ b := Ne.symm hb
            simp [hne]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
        · simp
      have hsum_mv : ∀ (s : Finset (Fin r)) (f : Fin r → Fin n → ℝ),
          Qᵀ.mulVec (∑ i ∈ s, f i) = ∑ i ∈ s, Qᵀ.mulVec (f i) := by
        intro s f
        ext k
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply]
        calc
          ∑ j : Fin n, Qᵀ k j * ∑ i ∈ s, f i j
              = ∑ j : Fin n, ∑ i ∈ s, Qᵀ k j * f i j :=
                Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
          _ = ∑ i ∈ s, ∑ j : Fin n, Qᵀ k j * f i j := Finset.sum_comm
      conv_lhs => rw [hv1, hsum, hsum_mv]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mulVec_smul, hrow i]
    rw [hv_eq]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    dsimp only
    rw [hrow i]
    exact combineVec_normal_mem hQ (Pi.single i 1)

lemma normalSubspace_eq_top_of_eq {n r : ℕ} (hr : r ≤ n) (hrn : r = n)
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    normalSubspace hr Q = ⊤ := by
  subst hrn
  rw [eq_top_iff]
  intro v _
  rw [mem_normalSubspace_iff]
  ext j
  exact Fin.elim0 (Nat.sub_self r ▸ j)

lemma mem_tangentSubspace_of_orth_normalSubspace {n r : ℕ} {hr : r ≤ n}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q * Qᵀ = 1) {u : Fin n → ℝ}
    (horth : ∀ v ∈ normalSubspace hr Q, vecDot u v = 0) :
    u ∈ tangentSubspace hr Q := by
  rw [mem_tangentSubspace_iff]
  ext i
  have hv : Qᵀ.mulVec (combineVec hr (Pi.single i 1) 0) ∈ normalSubspace hr Q :=
    combineVec_normal_mem hQ _
  have h0 := horth _ hv
  rw [← vecDot_orth_mulVec hQ, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec] at h0
  rw [← combineVec_split hr (Q.mulVec u), vecDot_combineVec, vecDot_zero_right, add_zero,
    vecDot_single_right] at h0
  exact h0

/-- In `ℝʳ` with `r ≥ 2`, every unit vector admits an orthogonal unit vector. -/
lemma exists_unit_orth_fin {r : ℕ} (hr : 2 ≤ r) {ν : Fin r → ℝ} (hν : vecNormSq ν = 1) :
    ∃ μ : Fin r → ℝ, vecNormSq μ = 1 ∧ vecDot ν μ = 0 := by
  let i0 : Fin r := ⟨0, by omega⟩
  let i1 : Fin r := ⟨1, by omega⟩
  let e0 : Fin r → ℝ := Pi.single i0 1
  let e1 : Fin r → ℝ := Pi.single i1 1
  let u0 : Fin r → ℝ := e0 - ν i0 • ν
  let u1 : Fin r → ℝ := e1 - ν i1 • ν
  have horth0 : vecDot ν u0 = 0 := by
    simp only [u0, e0, vecDot_sub_right, vecDot_single_right, vecDot_smul_right, vecDot_self, hν]
    ring
  have horth1 : vecDot ν u1 = 0 := by
    simp only [u1, e1, vecDot_sub_right, vecDot_single_right, vecDot_smul_right, vecDot_self, hν]
    ring
  have hne : u0 ≠ 0 ∨ u1 ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have h00 : (e0 - ν i0 • ν) i0 = 0 := congr_fun hboth.1 i0
    have h01 : (e0 - ν i0 • ν) i1 = 0 := congr_fun hboth.1 i1
    have h11 : (e1 - ν i1 • ν) i1 = 0 := congr_fun hboth.2 i1
    have hi01 : i1 ≠ i0 := by
      intro h; have := congrArg (Fin.val : Fin r → ℕ) h; dsimp [i0, i1] at this; omega
    simp only [e0, e1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne hi01] at h00 h01 h11
    have hν0 : ν i0 ≠ 0 := by
      intro h; rw [h, zero_mul, sub_zero] at h00; exact one_ne_zero h00
    have hν1 : ν i1 = 0 := by
      have : ν i0 * ν i1 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hν0
    rw [hν1, zero_mul, sub_zero] at h11
    exact one_ne_zero h11
  rcases hne with hu | hu
  · have hpos : 0 < vecNormSq u0 := vecNormSq_pos_of_ne_zero hu
    refine ⟨(Real.sqrt (vecNormSq u0))⁻¹ • u0, ?_, ?_⟩
    · rw [vecNormSq_smul, inv_pow, Real.sq_sqrt (le_of_lt hpos), inv_mul_cancel₀ (ne_of_gt hpos)]
    · rw [vecDot_smul_right, horth0, mul_zero]
  · have hpos : 0 < vecNormSq u1 := vecNormSq_pos_of_ne_zero hu
    refine ⟨(Real.sqrt (vecNormSq u1))⁻¹ • u1, ?_, ?_⟩
    · rw [vecNormSq_smul, inv_pow, Real.sq_sqrt (le_of_lt hpos), inv_mul_cancel₀ (ne_of_gt hpos)]
    · rw [vecDot_smul_right, horth1, mul_zero]

end EuclideanHelpers

/-! ## Section 2: Algebraic Step `\eqref{avybc:scalar}` -/

section ScalarOnNormalSpace

/-- **Algebraic step `\eqref{avybc:scalar}`**: Let `Π` be a real symmetric idempotent matrix
(`Πᵀ = Π`, `Π * Π = Π`) and `N ≤ ℝⁿ` be a subspace. If for every pair of orthogonal unit vectors
`ν, μ ∈ N` we have `Π ν · ν = Π μ · μ` and `Π ν · μ = 0`, then there exists `λ ∈ [0, 1]` such that
`Π v · w = λ (v · w)` for all `v, w ∈ N`. -/
theorem proj_scalar_on_normal_space {n : ℕ} {Proj : Matrix (Fin n) (Fin n) ℝ}
    (hsym : Projᵀ = Proj) (hidem : Proj * Proj = Proj) (N : Submodule ℝ (Fin n → ℝ))
    (horth : ∀ ν ∈ N, ∀ μ ∈ N,
      vecNormSq ν = 1 → vecNormSq μ = 1 → vecDot ν μ = 0 →
      vecDot (Proj.mulVec ν) ν = vecDot (Proj.mulVec μ) μ ∧ vecDot (Proj.mulVec ν) μ = 0) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧
      ∀ v ∈ N, ∀ w ∈ N, vecDot (Proj.mulVec v) w = lam * vecDot v w := by
  by_cases hNbot : N = ⊥
  · refine ⟨0, le_rfl, zero_le_one, ?_⟩
    intro v hv w hw
    rw [hNbot] at hv hw
    simp only [Submodule.mem_bot] at hv hw
    rw [hv, hw]
    simp
  · obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNbot
    have hu₀_pos : 0 < vecNormSq u₀ := vecNormSq_pos_of_ne_zero hu₀_ne
    let e₀ : Fin n → ℝ := (Real.sqrt (vecNormSq u₀))⁻¹ • u₀
    have he₀_mem : e₀ ∈ N := N.smul_mem _ hu₀_mem
    have he₀_unit : vecNormSq e₀ = 1 := by
      rw [vecNormSq_smul, inv_pow, Real.sq_sqrt (le_of_lt hu₀_pos),
        inv_mul_cancel₀ (ne_of_gt hu₀_pos)]
    let lam : ℝ := vecDot (Proj.mulVec e₀) e₀
    have hlam_ge : 0 ≤ lam := vecDot_proj_nonneg hsym hidem e₀
    have hlam_le : lam ≤ 1 := calc
      lam = vecDot (Proj.mulVec e₀) e₀ := rfl
      _ ≤ vecNormSq e₀ := vecDot_proj_le_normSq hsym hidem e₀
      _ = 1 := he₀_unit
    -- First prove the quadratic identity `vecDot (Proj.mulVec v) v = lam * vecNormSq v` for all `v ∈ N`.
    have hquad : ∀ v ∈ N, vecDot (Proj.mulVec v) v = lam * vecNormSq v := by
      intro v hv
      let c : ℝ := vecDot v e₀
      let v_perp : Fin n → ℝ := v - c • e₀
      have hv_perp_mem : v_perp ∈ N := N.sub_mem hv (N.smul_mem c he₀_mem)
      have hv_perp_orth : vecDot e₀ v_perp = 0 := by
        simp only [v_perp, c, vecDot_sub_right, vecDot_smul_right, vecDot_self, he₀_unit,
          vecDot_comm e₀ v]
        ring
      have hv_split : v = c • e₀ + v_perp := by
        simp [v_perp]
      have hperp_quad : vecDot (Proj.mulVec v_perp) v_perp = lam * vecNormSq v_perp ∧
          vecDot (Proj.mulVec e₀) v_perp = 0 := by
        by_cases hvp0 : v_perp = 0
        · simp [hvp0]
        · have hvp_pos : 0 < vecNormSq v_perp := vecNormSq_pos_of_ne_zero hvp0
          let s : ℝ := Real.sqrt (vecNormSq v_perp)
          have hs_pos : 0 < s := Real.sqrt_pos.mpr hvp_pos
          let μ : Fin n → ℝ := s⁻¹ • v_perp
          have hμ_mem : μ ∈ N := N.smul_mem _ hv_perp_mem
          have hμ_unit : vecNormSq μ = 1 := by
            rw [vecNormSq_smul, inv_pow, Real.sq_sqrt (le_of_lt hvp_pos),
              inv_mul_cancel₀ (ne_of_gt hvp_pos)]
          have hμ_orth : vecDot e₀ μ = 0 := by
            rw [vecDot_smul_right, hv_perp_orth, mul_zero]
          obtain ⟨hdiag, hoff⟩ := horth e₀ he₀_mem μ hμ_mem he₀_unit hμ_unit hμ_orth
          have hvp_eq : v_perp = s • μ := by
            simp [μ, smul_smul, mul_inv_cancel₀ (ne_of_gt hs_pos)]
          constructor
          · rw [hvp_eq, Matrix.mulVec_smul, vecDot_smul_left, vecDot_smul_right, ← hdiag,
              vecNormSq_smul, hμ_unit, mul_one]
            dsimp [lam]; ring
          · rw [hvp_eq, vecDot_smul_right, hoff, mul_zero]
      have hv_norm : vecNormSq v = c ^ 2 + vecNormSq v_perp := by
        rw [hv_split, vecNormSq_add, vecNormSq_smul, he₀_unit, mul_one,
          vecDot_smul_left, hv_perp_orth, mul_zero, mul_zero, add_zero]
      have hdiag0 : vecDot (Proj.mulVec (c • e₀)) (c • e₀) = c ^ 2 * lam := by
        rw [Matrix.mulVec_smul, vecDot_smul_left, vecDot_smul_right]
        dsimp [lam]; ring
      have hcross1 : vecDot (Proj.mulVec (c • e₀)) v_perp = 0 := by
        rw [Matrix.mulVec_smul, vecDot_smul_left, hperp_quad.2, mul_zero]
      have hcross2 : vecDot (Proj.mulVec v_perp) (c • e₀) = 0 := by
        rw [vecDot_smul_right, vecDot_mulVec_symm hsym v_perp e₀,
          vecDot_comm v_perp (Proj.mulVec e₀), hperp_quad.2, mul_zero]
      rw [hv_norm]
      conv_lhs => rw [hv_split]
      rw [Matrix.mulVec_add, vecDot_add_left, vecDot_add_right, vecDot_add_right,
        hdiag0, hcross1, hcross2, hperp_quad.1]
      ring
    -- Polarize to obtain the bilinear identity for all `v, w ∈ N`.
    refine ⟨lam, hlam_ge, hlam_le, ?_⟩
    intro v hv w hw
    have hsum := hquad (v + w) (N.add_mem hv hw)
    have hv' := hquad v hv
    have hw' := hquad w hw
    rw [Matrix.mulVec_add, vecDot_add_left, vecDot_add_right, vecDot_add_right,
      vecDot_mulVec_symm hsym w v, vecDot_comm w (Proj.mulVec v), vecNormSq_add] at hsum
    linarith

/-- Point case (`r = n`): a nonzero symmetric idempotent matrix that acts as a scalar multiple of
the inner product on all of `ℝⁿ` must equal the identity `1`. -/
theorem proj_eq_one_of_scalar_top {n : ℕ} {Proj : Matrix (Fin n) (Fin n) ℝ}
    (hProj_ne : Proj ≠ 0) (hidem : Proj * Proj = Proj)
    (hscalar : ∃ lam : ℝ, ∀ v w : Fin n → ℝ, vecDot (Proj.mulVec v) w = lam * vecDot v w) :
    Proj = 1 := by
  obtain ⟨lam, hlam⟩ := hscalar
  have hmul : ∀ v : Fin n → ℝ, Proj.mulVec v = lam • v := by
    intro v
    have h0 : vecNormSq (Proj.mulVec v - lam • v) = 0 := by
      rw [← vecDot_self, vecDot_sub_left, vecDot_smul_left, hlam v (Proj.mulVec v - lam • v),
        sub_self]
    exact sub_eq_zero.mp ((vecNormSq_eq_zero_iff _).mp h0)
  have hProj_eq : Proj = lam • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    have hj := congr_fun (hmul (Pi.single j 1)) i
    simpa [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.one_apply, Pi.single_apply,
      eq_comm] using hj
  have hlam_ne : lam ≠ 0 := by
    intro h0
    apply hProj_ne
    rw [hProj_eq, h0, zero_smul]
  have hsq : (lam ^ 2 - lam) • (1 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
    have h1 : Proj * Proj - Proj = 0 := sub_eq_zero.mpr hidem
    rw [hProj_eq, Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, ← sq, ← sub_smul] at h1
    exact h1
  have h1_ne : (1 : Matrix (Fin n) (Fin n) ℝ) ≠ 0 := by
    intro h10
    apply hProj_ne
    rw [hProj_eq, h10, smul_zero]
  have hlam_one : lam = 1 := by
    have hsub : lam ^ 2 - lam = 0 := by
      by_contra hne
      apply h1_ne
      have := congr_arg ((lam ^ 2 - lam)⁻¹ • ·) hsq
      simpa [smul_smul, inv_mul_cancel₀ hne] using this
    have : lam * (lam - 1) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hlam_ne)
  rw [hProj_eq, hlam_one, one_smul]

/-- Point case directly from the orthogonal-unit hypothesis on `N = ⊤`. -/
theorem proj_eq_one_of_orth_unit_top {n : ℕ} {Proj : Matrix (Fin n) (Fin n) ℝ}
    (hProj_ne : Proj ≠ 0) (hsym : Projᵀ = Proj) (hidem : Proj * Proj = Proj)
    (horth : ∀ ν μ : Fin n → ℝ,
      vecNormSq ν = 1 → vecNormSq μ = 1 → vecDot ν μ = 0 →
      vecDot (Proj.mulVec ν) ν = vecDot (Proj.mulVec μ) μ ∧ vecDot (Proj.mulVec ν) μ = 0) :
    Proj = 1 := by
  obtain ⟨lam, _, _, hlam⟩ := proj_scalar_on_normal_space hsym hidem ⊤
    (fun ν _ μ _ hν hμ h0 => horth ν μ hν hμ h0)
  exact proj_eq_one_of_scalar_top hProj_ne hidem ⟨lam, fun v w => hlam v trivial w trivial⟩

end ScalarOnNormalSpace

/-! ## Section 3: Lemma 5.5 (`avybc:full`) — Second Fundamental Form Contradiction -/

section LemmaFullProjection

/-- The transpose `Dφ(w)ᵀ v ∈ ℝᵐ` of the Fréchet derivative `Dφ(w) : ℝᵐ →L[ℝ] ℝᵏ`,
defined explicitly by `(Dφ(w)ᵀ v)_j = v · Dφ(w)(e_j)`. -/
def fderivTranspose {m k : ℕ} (φ : (Fin m → ℝ) → (Fin k → ℝ)) (w : Fin m → ℝ)
    (v : Fin k → ℝ) : Fin m → ℝ :=
  fun j => vecDot v (fderiv ℝ φ w (Pi.single j 1))

lemma vecDot_fderivTranspose {m k : ℕ} (φ : (Fin m → ℝ) → (Fin k → ℝ)) (w : Fin m → ℝ)
    (v : Fin k → ℝ) (h : Fin m → ℝ) :
    vecDot (fderivTranspose φ w v) h = vecDot v (fderiv ℝ φ w h) := by
  have hh : h = ∑ j : Fin m, h j • Pi.single j (1 : ℝ) := by
    ext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single l]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ l))
  conv_rhs => rw [hh, map_sum]
  simp only [fderivTranspose, vecDot, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  calc
    ∑ j : Fin m, (∑ i : Fin k, v i * (fderiv ℝ φ w (Pi.single j 1)) i) * h j
        = ∑ j : Fin m, ∑ i : Fin k, v i * (h j * (fderiv ℝ φ w (Pi.single j 1)) i) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i : Fin k, ∑ j : Fin m, v i * (h j * (fderiv ℝ φ w (Pi.single j 1)) i) :=
          Finset.sum_comm
    _ = ∑ i : Fin k, v i * ∑ j : Fin m, h j * (fderiv ℝ φ w (Pi.single j 1)) i := by
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

lemma fderivTranspose_zero_of_fderiv_zero {m k : ℕ} {φ : (Fin m → ℝ) → (Fin k → ℝ)}
    (h0 : fderiv ℝ φ 0 = 0) (v : Fin k → ℝ) :
    fderivTranspose φ 0 v = 0 := by
  ext j
  simp [fderivTranspose, h0]

/-- Concrete local `C²` graph chart for a subset `C ⊂ ℝⁿ` with normal-space family `N`
at a point `x ∈ C` of codimension `r` (`r ≤ n`). In `Q`-coordinates, `N x` is the span of the
first `r` rows of `Q`, `C` contains the graph `γ(w) = x + Qᵀ (φ(w), w)` over `B_δ(0) ⊂ ℝⁿ⁻ʳ`
with `φ(0) = 0`, `Dφ(0) = 0`, and for every `v_z ∈ ℝʳ` the smooth normal field
`v(w) = Qᵀ (v_z, -Dφ(w)ᵀ v_z)` lies in `N (γ w)`. -/
structure LocalSmoothGraphAt {n : ℕ} (C : Set (Fin n → ℝ))
    (N : (Fin n → ℝ) → Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) (r : ℕ) where
  hr_le : r ≤ n
  Q : Matrix (Fin n) (Fin n) ℝ
  hQ : Q * Qᵀ = 1
  hN_eq : N x = normalSubspace hr_le Q
  δ : ℝ
  hδ : 0 < δ
  φ : (Fin (n - r) → ℝ) → (Fin r → ℝ)
  hφ_smooth : ContDiffOn ℝ 2 φ (Metric.ball 0 δ)
  hφ_zero : φ 0 = 0
  hfderiv_zero : fderiv ℝ φ 0 = 0
  hgraph_mem : ∀ w ∈ Metric.ball 0 δ,
    x + Qᵀ.mulVec (combineVec hr_le (φ w) w) ∈ C
  hnormal_field : ∀ w ∈ Metric.ball 0 δ, ∀ v_z : Fin r → ℝ,
    Qᵀ.mulVec (combineVec hr_le v_z (-fderivTranspose φ w v_z)) ∈
      N (x + Qᵀ.mulVec (combineVec hr_le (φ w) w))

/-! ### Helper 1D calculus lemmas for curves in `ℝⁿ` -/

private lemma hasDerivAt_vecDot {n : ℕ} {f g : ℝ → Fin n → ℝ} {f' g' : Fin n → ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => vecDot (f s) (g s)) (vecDot f' (g t) + vecDot (f t) g') t := by
  have hcoord : ∀ i : Fin n,
      HasDerivAt (fun s => f s i * g s i) (f' i * g t i + f t i * g' i) t := by
    intro i
    exact ((hasDerivAt_pi.mp hf i).mul (hasDerivAt_pi.mp hg i))
  simpa only [vecDot, Finset.sum_add_distrib] using HasDerivAt.fun_sum fun i _ => hcoord i

private lemma hasDerivAt_vecDot_const_left {n : ℕ} (a : Fin n → ℝ) {f : ℝ → Fin n → ℝ}
    {f' : Fin n → ℝ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => vecDot a (f s)) (vecDot a f') t := by
  simpa only [vecDot_zero_left, zero_add] using hasDerivAt_vecDot (hasDerivAt_const t a) hf

private lemma hasDerivAt_vecNormSq {n : ℕ} {f : ℝ → Fin n → ℝ} {f' : Fin n → ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => vecNormSq (f s)) (2 * vecDot (f t) f') t := by
  have h := hasDerivAt_vecDot hf hf
  have heq : (fun s => vecNormSq (f s)) = (fun s => vecDot (f s) (f s)) := by
    ext s; exact (vecDot_self _).symm
  rw [heq, show 2 * vecDot (f t) f' = vecDot f' (f t) + vecDot (f t) f' by
    rw [vecDot_comm f' (f t)]; ring]
  exact h

private lemma hasDerivAt_mulVec_const {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {f : ℝ → Fin n → ℝ} {f' : Fin n → ℝ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => A.mulVec (f s)) (A.mulVec f') t := by
  rw [hasDerivAt_pi]
  intro i
  have hterm : ∀ j : Fin n, HasDerivAt (fun s => A i j * f s j) (A i j * f' j) t :=
    fun j => (hasDerivAt_pi.mp hf j).const_mul (A i j)
  simpa [Matrix.mulVec, dotProduct] using HasDerivAt.fun_sum fun j _ => hterm j

private lemma hasDerivAt_combineVec {n r : ℕ} (hr : r ≤ n)
    {f : ℝ → Fin r → ℝ} {f' : Fin r → ℝ} {g : ℝ → Fin (n - r) → ℝ} {g' : Fin (n - r) → ℝ}
    {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => combineVec hr (f s) (g s)) (combineVec hr f' g') t := by
  rw [hasDerivAt_pi]
  intro i
  simp only [combineVec]
  split_ifs with h
  · exact hasDerivAt_pi.mp hf ⟨i.val, h⟩
  · exact hasDerivAt_pi.mp hg ⟨i.val - r, by omega⟩

/-- Second-derivative test at a local maximum: if `g` has a local max at `0`, `g'` is the
derivative of `g` near `0`, `g' 0 = 0`, and `HasDerivAt g' c 0`, then `c ≤ 0`. -/
private lemma second_deriv_nonpos_of_isLocalMax {g g' : ℝ → ℝ} {c : ℝ}
    (hmax : IsLocalMax g 0)
    (hg' : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (g' t) t)
    (hg'0 : g' 0 = 0)
    (hg'' : HasDerivAt g' c 0) :
    c ≤ 0 := by
  by_contra hc_not_le
  push Not at hc_not_le
  -- Since `g' 0 = 0` and `(g' t) / t → c > 0`, `g' t > 0` for small `t > 0`.
  have hsl : Tendsto (fun t : ℝ => t⁻¹ * g' t) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
    have h := hg''.tendsto_slope_zero_right
    simpa [hg'0, smul_eq_mul] using h
  have hpos_slope : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ * g' t :=
    hsl.eventually (Ioi_mem_nhds hc_not_le)
  have hpos_g' : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < g' t := by
    filter_upwards [hpos_slope, self_mem_nhdsWithin] with t ht htpos
    have ht0 : 0 < t := htpos
    have hmul := mul_pos ht0 ht
    rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt ht0), one_mul] at hmul
  -- Combine all eventual properties into an interval `(0, ε)`.
  have hcomb : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t ≤ g 0 ∧ HasDerivAt g (g' t) t ∧ 0 < g' t := by
    filter_upwards [nhdsWithin_le_nhds hmax, nhdsWithin_le_nhds hg', hpos_g'] with t h1 h2 h3
    exact ⟨h1, h2, h3⟩
  -- Also `g` is continuous at `0` because `HasDerivAt g (g' 0) 0`.
  have hg0_deriv : HasDerivAt g (g' 0) 0 := hg'.self_of_nhds
  obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhdsWithin_iff.mp hcomb
  have hε_apply : ∀ {t : ℝ}, dist t 0 < ε → 0 < t →
      g t ≤ g 0 ∧ HasDerivAt g (g' t) t ∧ 0 < g' t :=
    fun hd ht => hε ⟨hd, ht⟩
  have hhalf_pos : 0 < ε / 2 := half_pos hε_pos
  have hcont : ContinuousOn g (Set.Icc 0 (ε / 2)) := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0; exact hg0_deriv.continuousAt.continuousWithinAt
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have hdist : dist t 0 < ε := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        linarith [ht.2]
      exact (hε_apply hdist ht_pos).2.1.continuousAt.continuousWithinAt
  have hderiv_Ioo : ∀ t ∈ Set.Ioo 0 (ε / 2), HasDerivAt g (g' t) t := by
    intro t ht
    have hdist : dist t 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      linarith [ht.2]
    exact (hε_apply hdist ht.1).2.1
  obtain ⟨s, hs_mem, hs_eq⟩ := exists_hasDerivAt_eq_slope g g' hhalf_pos hcont hderiv_Ioo
  have hs_dist : dist s 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs_mem.1]
    linarith [hs_mem.2]
  have hs_pos : 0 < g' s := (hε_apply hs_dist hs_mem.1).2.2
  have hhalf_dist : dist (ε / 2) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hhalf_pos]
    linarith
  have hhalf_le : g (ε / 2) ≤ g 0 := (hε_apply hhalf_dist hhalf_pos).1
  have hsl_nonpos : (g (ε / 2) - g 0) / (ε / 2 - 0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hhalf_le) (by linarith)
  linarith

/-- Squeeze criterion for zero derivative at `0`: if `F 0 = 0`, `G 0 = 0`, `HasDerivAt G 0 0`,
and `|F t| ≤ G t` near `0`, then `HasDerivAt F 0 0`. -/
private lemma hasDerivAt_zero_of_abs_le {F G : ℝ → ℝ}
    (hF0 : F 0 = 0) (hG0 : G 0 = 0) (hG : HasDerivAt G 0 0)
    (hle : ∀ᶠ t in 𝓝 (0 : ℝ), |F t| ≤ G t) :
    HasDerivAt F 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hG_tend : Tendsto (fun t : ℝ => t⁻¹ * G t) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa [hG0, smul_eq_mul] using hG.tendsto_slope_zero
  have hG_norm : Tendsto (fun t : ℝ => ‖t⁻¹ * G t‖) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa using hG_tend.norm
  have hbound : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖t⁻¹ • (F (0 + t) - F 0)‖ ≤ ‖t⁻¹ * G t‖ := by
    filter_upwards [nhdsWithin_le_nhds hle] with t ht
    have hGt_nonneg : 0 ≤ G t := le_trans (abs_nonneg (F t)) ht
    simp only [zero_add, hF0, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv,
      abs_of_nonneg hGt_nonneg]
    exact mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr (abs_nonneg t))
  exact squeeze_zero_norm' hbound hG_norm

/-- Differentiate `t ↦ fderivTranspose φ (t • h) v` at `t = 0` when `φ` is `C²` on `B_δ(0)`. -/
private lemma hasDerivAt_fderivTranspose_line {m k : ℕ}
    {φ : (Fin m → ℝ) → (Fin k → ℝ)} {δ : ℝ} (hδ : 0 < δ)
    (hφ : ContDiffOn ℝ 2 φ (Metric.ball 0 δ))
    (h : Fin m → ℝ) (v : Fin k → ℝ) :
    HasDerivAt (fun t : ℝ => fderivTranspose φ (t • h) v)
      (fun j => vecDot v (fderiv ℝ (fderiv ℝ φ) 0 h (Pi.single j 1))) 0 := by
  have hφ_at : ContDiffAt ℝ 2 φ 0 :=
    hφ.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
  have hfd_at : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) 0) ((0 : ℝ) • h) := by
    rw [zero_smul]
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ φ) 0 :=
      hφ_at.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
    exact (h1.differentiableAt one_ne_zero).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => t • h) h 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const h
  have hcomp : HasDerivAt (fun t : ℝ => fderiv ℝ φ (t • h)) (fderiv ℝ (fderiv ℝ φ) 0 h) 0 :=
    hfd_at.comp_hasDerivAt 0 hline
  rw [hasDerivAt_pi]
  intro j
  let ev : ((Fin m → ℝ) →L[ℝ] (Fin k → ℝ)) →L[ℝ] (Fin k → ℝ) :=
    ContinuousLinearMap.apply ℝ (Fin k → ℝ) (Pi.single j 1)
  have heval : HasDerivAt (fun t : ℝ => fderiv ℝ φ (t • h) (Pi.single j 1))
      (fderiv ℝ (fderiv ℝ φ) 0 h (Pi.single j 1)) 0 :=
    ev.hasFDerivAt.comp_hasDerivAt 0 hcomp
  exact hasDerivAt_vecDot_const_left v heval

/-- **Lemma 5.5 (`avybc:full`)**: Let `n ≥ 2`, `C ⊂ ℝⁿ` be nonempty and compact, and `Π` be a
nonzero real symmetric idempotent matrix (`Πᵀ = Π`, `Π * Π = Π`). Suppose every `x ∈ C` admits a
local `C²` graph chart of codimension `r ≥ 2` with normal-space family `N`, and on every `N y`
(`y ∈ C`) the quadratic form of `Π` is a scalar multiple `λ(y) ∈ [0, 1]` of the Euclidean inner
product. Then `Π = 1`. -/
theorem lemma_full_projection {n : ℕ} (_hn : 2 ≤ n) {C : Set (Fin n → ℝ)}
    (hC_ne : C.Nonempty) (hC_compact : IsCompact C)
    {Proj : Matrix (Fin n) (Fin n) ℝ} (hProj_ne : Proj ≠ 0) (hsym : Projᵀ = Proj)
    (hidem : Proj * Proj = Proj)
    (N : (Fin n → ℝ) → Submodule ℝ (Fin n → ℝ))
    (hGraph : ∀ x ∈ C, ∃ r : ℕ, 2 ≤ r ∧ Nonempty (LocalSmoothGraphAt C N x r))
    (hScalar : ∀ y ∈ C, ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧
      ∀ v ∈ N y, ∀ w ∈ N y, vecDot (Proj.mulVec v) w = lam * vecDot v w) :
    Proj = 1 := by
  by_contra hProj_ne_one
  -- Step 1: Pick unit `e ∈ range Proj` and unit `e' ∈ ker Proj`.
  have hex_e : ∃ e : Fin n → ℝ, vecNormSq e = 1 ∧ Proj.mulVec e = e := by
    have hcol : ∃ j : Fin n, Proj.mulVec (Pi.single j 1) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hProj_ne
      ext i j
      have hj := congr_fun (hall j) i
      simpa [Matrix.mulVec_single_one, Matrix.col_apply] using hj
    obtain ⟨j, hj⟩ := hcol
    let u := Proj.mulVec (Pi.single j 1)
    have hu_pos : 0 < vecNormSq u := vecNormSq_pos_of_ne_zero hj
    refine ⟨(Real.sqrt (vecNormSq u))⁻¹ • u, ?_, ?_⟩
    · rw [vecNormSq_smul, inv_pow, Real.sq_sqrt (le_of_lt hu_pos),
        inv_mul_cancel₀ (ne_of_gt hu_pos)]
    · rw [Matrix.mulVec_smul]
      congr 1
      dsimp [u]
      rw [Matrix.mulVec_mulVec, hidem]
  have hex_e' : ∃ e' : Fin n → ℝ, vecNormSq e' = 1 ∧ Proj.mulVec e' = 0 := by
    have hne : (1 - Proj : Matrix (Fin n) (Fin n) ℝ) ≠ 0 := fun h =>
      hProj_ne_one (sub_eq_zero.mp h).symm
    have hcol : ∃ j : Fin n, (1 - Proj).mulVec (Pi.single j 1) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      ext i j
      have hj := congr_fun (hall j) i
      simpa [Matrix.mulVec_single_one, Matrix.col_apply] using hj
    obtain ⟨j, hj⟩ := hcol
    let u' := (1 - Proj).mulVec (Pi.single j 1)
    have hu'_pos : 0 < vecNormSq u' := vecNormSq_pos_of_ne_zero hj
    refine ⟨(Real.sqrt (vecNormSq u'))⁻¹ • u', ?_, ?_⟩
    · rw [vecNormSq_smul, inv_pow, Real.sq_sqrt (le_of_lt hu'_pos),
        inv_mul_cancel₀ (ne_of_gt hu'_pos)]
    · rw [Matrix.mulVec_smul]
      have h0 : Proj.mulVec u' = 0 := by
        dsimp [u']
        rw [Matrix.mulVec_mulVec, mul_sub, mul_one, hidem, sub_self, Matrix.zero_mulVec]
      rw [h0, smul_zero]
  obtain ⟨e, he_unit, he_fix⟩ := hex_e
  obtain ⟨e', he'_unit, he'_ker⟩ := hex_e'
  -- Step 2: Choose `R₀ > |z|` for all `z ∈ C`, and set `y₀ = R₀ (e + e')`.
  obtain ⟨z_max, _, hz_max⟩ :=
    hC_compact.exists_isMaxOn hC_ne (continuous_vecNormSq.sqrt.continuousOn)
  let R₀ : ℝ := Real.sqrt (vecNormSq z_max) + 1
  have hR₀_pos : 0 < R₀ := by
    have : 0 ≤ Real.sqrt (vecNormSq z_max) := Real.sqrt_nonneg _
    linarith
  have hR₀_bound : ∀ z ∈ C, vecNormSq z < R₀ ^ 2 := by
    intro z hz
    have hle : Real.sqrt (vecNormSq z) ≤ Real.sqrt (vecNormSq z_max) := hz_max hz
    have hlt : Real.sqrt (vecNormSq z) < R₀ := by linarith
    have hsq : (Real.sqrt (vecNormSq z)) ^ 2 < R₀ ^ 2 :=
      sq_lt_sq' (by linarith [Real.sqrt_nonneg (vecNormSq z)]) hlt
    rwa [Real.sq_sqrt (vecNormSq_nonneg z)] at hsq
  let y₀ : Fin n → ℝ := R₀ • (e + e')
  have hProjy₀ : Proj.mulVec y₀ = R₀ • e := by
    simp [y₀, Matrix.mulVec_smul, Matrix.mulVec_add, he_fix, he'_ker]
  have hcompl_y₀ : (1 - Proj).mulVec y₀ = R₀ • e' := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hProjy₀]
    ext i; simp [y₀]
  -- Step 3: Pick `x ∈ C` maximizing `vecNormSq (z - y₀)`.
  have hcont_dist : ContinuousOn (fun z : Fin n → ℝ => vecNormSq (z - y₀)) C :=
    (continuous_vecNormSq.comp (continuous_id.sub continuous_const)).continuousOn
  obtain ⟨x, hx_mem, hx_max⟩ := hC_compact.exists_isMaxOn hC_ne hcont_dist
  have hProj_diff_ne : Proj.mulVec (x - y₀) ≠ 0 := by
    intro h0
    have heq : Proj.mulVec x = Proj.mulVec y₀ := sub_eq_zero.mp (by rwa [← Matrix.mulVec_sub])
    have hsq : vecNormSq (Proj.mulVec x) = R₀ ^ 2 := by
      rw [heq, hProjy₀, vecNormSq_smul, he_unit, mul_one]
    have hle : vecNormSq (Proj.mulVec x) ≤ vecNormSq x := by
      rw [← vecDot_proj_self hsym hidem]; exact vecDot_proj_le_normSq hsym hidem x
    linarith [hR₀_bound x hx_mem]
  have hcompl_diff_ne : (1 - Proj).mulVec (x - y₀) ≠ 0 := by
    intro h0
    have heq : (1 - Proj).mulVec x = (1 - Proj).mulVec y₀ :=
      sub_eq_zero.mp (by rwa [← Matrix.mulVec_sub])
    have hsq : vecNormSq ((1 - Proj).mulVec x) = R₀ ^ 2 := by
      rw [heq, hcompl_y₀, vecNormSq_smul, he'_unit, mul_one]
    have hle : vecNormSq ((1 - Proj).mulVec x) ≤ vecNormSq x := by
      linarith [vecNormSq_proj_add_compl hsym hidem x, vecNormSq_nonneg (Proj.mulVec x)]
    linarith [hR₀_bound x hx_mem]
  have hdiff_ne : x - y₀ ≠ 0 := fun h => hProj_diff_ne (by rw [h, Matrix.mulVec_zero])
  let ρ : ℝ := Real.sqrt (vecNormSq (x - y₀))
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (vecNormSq_pos_of_ne_zero hdiff_ne)
  let ν : Fin n → ℝ := ρ⁻¹ • (x - y₀)
  have hν_unit : vecNormSq ν = 1 := by
    rw [vecNormSq_smul, inv_pow, Real.sq_sqrt (vecNormSq_nonneg _),
      inv_mul_cancel₀ (ne_of_gt (vecNormSq_pos_of_ne_zero hdiff_ne))]
  have hdiff_eq : x - y₀ = ρ • ν := by
    simp [ν, smul_smul, mul_inv_cancel₀ (ne_of_gt hρ_pos)]
  have hProjν_pos : 0 < vecDot (Proj.mulVec ν) ν := by
    rw [vecDot_proj_self hsym hidem]
    refine vecNormSq_pos_of_ne_zero fun h0 => hProj_diff_ne ?_
    rw [hdiff_eq, Matrix.mulVec_smul, h0, smul_zero]
  have hProjν_lt_one : vecDot (Proj.mulVec ν) ν < 1 := by
    have hcompl_pos : 0 < vecNormSq ((1 - Proj).mulVec ν) := by
      refine vecNormSq_pos_of_ne_zero fun h0 => hcompl_diff_ne ?_
      rw [hdiff_eq, Matrix.mulVec_smul, h0, smul_zero]
    rw [vecDot_proj_self hsym hidem]
    linarith [vecNormSq_proj_add_compl hsym hidem ν, hν_unit]
  -- Step 4: Extract the local smooth graph at `x` and rule out `r = n`.
  obtain ⟨r, hr2, ⟨G⟩⟩ := hGraph x hx_mem
  by_cases hrn : r = n
  · obtain ⟨lam, _, _, hlam⟩ := hScalar x hx_mem
    have hNtop : N x = ⊤ := by rw [G.hN_eq]; exact normalSubspace_eq_top_of_eq G.hr_le hrn G.Q
    have hProj1 : Proj = 1 := proj_eq_one_of_scalar_top hProj_ne hidem
      ⟨lam, fun v w => hlam v (by rw [hNtop]; trivial) w (by rw [hNtop]; trivial)⟩
    exact hProj_ne_one hProj1
  -- Step 5: First- and second-order maximality along the local graph `γ(w)`.
  let γ : (Fin (n - r) → ℝ) → (Fin n → ℝ) :=
    fun w => x + G.Qᵀ.mulVec (combineVec G.hr_le (G.φ w) w)
  let aN : Fin r → ℝ := splitNormal G.hr_le (G.Q.mulVec (x - y₀))
  let aT : Fin (n - r) → ℝ := splitTangent G.hr_le (G.Q.mulVec (x - y₀))
  have hγ_dist : ∀ w : Fin (n - r) → ℝ,
      vecNormSq (γ w - y₀) =
        vecNormSq aN + 2 * vecDot aN (G.φ w) + vecNormSq (G.φ w) +
          (vecNormSq aT + 2 * vecDot aT w + vecNormSq w) := by
    intro w
    have h1 : G.Q.mulVec (γ w - y₀) = combineVec G.hr_le (aN + G.φ w) (aT + w) := by
      have hsub : γ w - y₀ = (x - y₀) + G.Qᵀ.mulVec (combineVec G.hr_le (G.φ w) w) := by
        dsimp [γ]; abel
      rw [hsub, Matrix.mulVec_add, Matrix.mulVec_mulVec, G.hQ, Matrix.one_mulVec,
        ← combineVec_split G.hr_le (G.Q.mulVec (x - y₀)), ← combineVec_add]
    rw [← vecNormSq_orth_mulVec G.hQ, h1, vecNormSq_combineVec, vecNormSq_add, vecNormSq_add]
  have hφ_at : ContDiffAt ℝ 2 G.φ 0 :=
    G.hφ_smooth.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self G.hδ))
  have hφ_diff_ball : ∀ w ∈ Metric.ball (0 : Fin (n - r) → ℝ) G.δ,
      HasFDerivAt G.φ (fderiv ℝ G.φ w) w := fun w hw =>
    ((G.hφ_smooth.contDiffAt (Metric.isOpen_ball.mem_nhds hw)).differentiableAt
      two_ne_zero).hasFDerivAt
  let B : (Fin (n - r) → ℝ) →L[ℝ] (Fin (n - r) → ℝ) →L[ℝ] (Fin r → ℝ) :=
    fderiv ℝ (fderiv ℝ G.φ) 0
  have hB_symm : ∀ u v : Fin (n - r) → ℝ, B u v = B v u :=
    hφ_at.isSymmSndFDerivAt (by simp)
  have hfd_at : HasFDerivAt (fderiv ℝ G.φ) B 0 :=
    ((hφ_at.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt
      one_ne_zero).hasFDerivAt
  -- Helper: `t • w ∈ ball 0 G.δ` near `0`.
  have hball_nhds : ∀ w : Fin (n - r) → ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), t • w ∈ Metric.ball 0 G.δ := by
    intro w
    have hcont : Continuous (fun t : ℝ => t • w) := continuous_id.smul continuous_const
    have h0 : (0 : ℝ) • w ∈ Metric.ball (0 : Fin (n - r) → ℝ) G.δ := by
      rw [zero_smul]
      exact Metric.mem_ball_self G.hδ
    exact hcont.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds h0)
  -- First-order condition: `aT = 0`, so `ν ∈ N x`.
  have haT_zero : aT = 0 := by
    have horth_aT : ∀ w : Fin (n - r) → ℝ, vecDot aT w = 0 := by
      intro w
      let g : ℝ → ℝ := fun t => vecNormSq (γ (t • w) - y₀)
      have hg_max : IsLocalMax g 0 := by
        filter_upwards [hball_nhds w] with t ht
        have hmem : γ (t • w) ∈ C := G.hgraph_mem (t • w) ht
        have h0 : γ 0 = x := by
          simp [γ, G.hφ_zero, combineVec_zero]
        simpa [g, h0] using hx_max hmem
      have hψ0 : HasDerivAt (fun t : ℝ => G.φ (t • w)) 0 0 := by
        have hline : HasDerivAt (fun t : ℝ => t • w) w 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
        have hφ0 : HasFDerivAt G.φ (fderiv ℝ G.φ 0) ((0 : ℝ) • w) := by
          rw [zero_smul]
          exact hφ_diff_ball 0 (Metric.mem_ball_self G.hδ)
        have h0 : HasDerivAt (fun t : ℝ => G.φ (t • w)) ((fderiv ℝ G.φ 0) w) 0 :=
          hφ0.comp_hasDerivAt 0 hline
        rw [G.hfderiv_zero, zero_apply] at h0
        exact h0
      have hg_eq : g = fun t : ℝ =>
          vecNormSq aN + 2 * vecDot aN (G.φ (t • w)) + vecNormSq (G.φ (t • w)) +
            (vecNormSq aT + 2 * t * vecDot aT w + t ^ 2 * vecNormSq w) := by
        ext t
        dsimp [g]
        rw [hγ_dist (t • w), vecDot_smul_right, vecNormSq_smul]
        ring
      have hg_deriv : HasDerivAt g (2 * vecDot aT w) 0 := by
        rw [hg_eq]
        have h1 : HasDerivAt (fun t : ℝ => 2 * vecDot aN (G.φ (t • w))) 0 0 := by
          simpa using (hasDerivAt_vecDot_const_left aN hψ0).const_mul 2
        have h2 : HasDerivAt (fun t : ℝ => vecNormSq (G.φ (t • w))) 0 0 := by
          simpa [zero_smul, G.hφ_zero] using hasDerivAt_vecNormSq hψ0
        have h3 : HasDerivAt (fun t : ℝ => 2 * t * vecDot aT w) (2 * vecDot aT w) 0 := by
          have := ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (vecDot aT w)
          simpa [mul_assoc] using this
        have h4 : HasDerivAt (fun t : ℝ => t ^ 2 * vecNormSq w) 0 0 := by
          simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (vecNormSq w))
        have hleft := ((hasDerivAt_const (0 : ℝ) (vecNormSq aN)).fun_add h1).fun_add h2
        have hright := ((hasDerivAt_const (0 : ℝ) (vecNormSq aT)).fun_add h3).fun_add h4
        have hsum := hleft.fun_add hright
        convert hsum using 1
        ring
      have h0 := hg_max.hasDerivAt_eq_zero hg_deriv
      linarith
    have h0 := horth_aT aT
    rw [vecDot_self] at h0
    exact (vecNormSq_eq_zero_iff aT).mp h0
  have hν_mem : ν ∈ N x := by
    rw [G.hN_eq, mem_normalSubspace_iff]
    dsimp [ν]
    rw [Matrix.mulVec_smul]
    ext j
    simp only [splitTangent, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hj : aT j = 0 := congr_fun haT_zero j
    dsimp [aT, splitTangent] at hj
    rw [hj, mul_zero]
  let ν_z : Fin r → ℝ := splitNormal G.hr_le (G.Q.mulVec ν)
  have hν_eq : ν = G.Qᵀ.mulVec (combineVec G.hr_le ν_z 0) := by
    have htan : splitTangent G.hr_le (G.Q.mulVec ν) = 0 := by
      rwa [G.hN_eq, mem_normalSubspace_iff] at hν_mem
    rw [← htan, combineVec_split, Matrix.mulVec_mulVec, orth_transpose_mul_self' G.hQ,
      Matrix.one_mulVec]
  have hν_z_unit : vecNormSq ν_z = 1 := by
    have := vecNormSq_orth_transpose_mulVec G.hQ (combineVec G.hr_le ν_z 0)
    rw [← hν_eq, hν_unit, vecNormSq_combineVec, vecNormSq_zero, add_zero] at this
    exact this.symm
  have haN_eq : aN = ρ • ν_z := by
    ext i
    simp [aN, ν_z, splitNormal, hdiff_eq, Matrix.mulVec_smul]
  -- Second-order condition `\eqref{avybc:curv}`: `ν_z · B(w, w) ≤ -|w|² / ρ`.
  have hcurv : ∀ w : Fin (n - r) → ℝ, vecDot ν_z (B w w) ≤ -vecNormSq w / ρ := by
    intro w
    let g : ℝ → ℝ := fun t => vecNormSq (γ (t • w) - y₀)
    let ψ : ℝ → Fin r → ℝ := fun t => G.φ (t • w)
    let ψ' : ℝ → Fin r → ℝ := fun t => fderiv ℝ G.φ (t • w) w
    let g' : ℝ → ℝ := fun t =>
      2 * vecDot aN (ψ' t) + 2 * vecDot (ψ t) (ψ' t) + 2 * t * vecNormSq w
    have hg_eq : g = fun t : ℝ =>
        vecNormSq aN + 2 * vecDot aN (ψ t) + vecNormSq (ψ t) + t ^ 2 * vecNormSq w := by
      ext t
      dsimp [g, ψ]
      rw [hγ_dist (t • w), haT_zero, vecNormSq_zero, vecDot_zero_left, vecNormSq_smul]
      ring
    have hg_max : IsLocalMax g 0 := by
      filter_upwards [hball_nhds w] with t ht
      have hmem : γ (t • w) ∈ C := G.hgraph_mem (t • w) ht
      have h0 : γ 0 = x := by simp [γ, G.hφ_zero, combineVec_zero]
      simpa [g, h0] using hx_max hmem
    have hg'_ev : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (g' t) t := by
      filter_upwards [hball_nhds w] with t ht
      rw [hg_eq]
      have hline : HasDerivAt (fun s : ℝ => s • w) w t := by
        simpa using (hasDerivAt_id t).smul_const w
      have hψt : HasDerivAt ψ (ψ' t) t := (hφ_diff_ball (t • w) ht).comp_hasDerivAt t hline
      have h1 : HasDerivAt (fun s => 2 * vecDot aN (ψ s)) (2 * vecDot aN (ψ' t)) t :=
        (hasDerivAt_vecDot_const_left aN hψt).const_mul 2
      have h2 : HasDerivAt (fun s => vecNormSq (ψ s)) (2 * vecDot (ψ t) (ψ' t)) t :=
        hasDerivAt_vecNormSq hψt
      have h3 : HasDerivAt (fun s : ℝ => s ^ 2 * vecNormSq w) (2 * t * vecNormSq w) t := by
        simpa [pow_one] using (hasDerivAt_pow 2 t).mul_const (vecNormSq w)
      have hsum := (((hasDerivAt_const t (vecNormSq aN)).fun_add h1).fun_add h2).fun_add h3
      convert hsum using 1
      dsimp [g']; ring
    have hψ0_val : ψ 0 = 0 := by simp [ψ, G.hφ_zero]
    have hψ'0_val : ψ' 0 = 0 := by simp [ψ', G.hfderiv_zero]
    have hg'0 : g' 0 = 0 := by simp [g', hψ0_val, hψ'0_val]
    have hψ0_deriv : HasDerivAt ψ 0 0 := by
      have hline : HasDerivAt (fun s : ℝ => s • w) w 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
      have hφ0 : HasFDerivAt G.φ (fderiv ℝ G.φ 0) ((0 : ℝ) • w) := by
        rw [zero_smul]; exact hφ_diff_ball 0 (Metric.mem_ball_self G.hδ)
      have h0 : HasDerivAt ψ ((fderiv ℝ G.φ 0) w) 0 :=
        hφ0.comp_hasDerivAt 0 hline
      rw [G.hfderiv_zero, zero_apply] at h0
      exact h0
    have hψ'0_deriv : HasDerivAt ψ' (B w w) 0 := by
      have hline : HasDerivAt (fun s : ℝ => s • w) w 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
      have hfd0 : HasFDerivAt (fderiv ℝ G.φ) B ((0 : ℝ) • w) := by
        rw [zero_smul]; exact hfd_at
      have hcomp : HasDerivAt (fun s : ℝ => fderiv ℝ G.φ (s • w)) (B w) 0 :=
        hfd0.comp_hasDerivAt 0 hline
      let ev : ((Fin (n - r) → ℝ) →L[ℝ] (Fin r → ℝ)) →L[ℝ] (Fin r → ℝ) :=
        ContinuousLinearMap.apply ℝ (Fin r → ℝ) w
      exact ev.hasFDerivAt.comp_hasDerivAt 0 hcomp
    have hg'' : HasDerivAt g' (2 * vecDot aN (B w w) + 2 * vecNormSq w) 0 := by
      have h1 : HasDerivAt (fun s => 2 * vecDot aN (ψ' s)) (2 * vecDot aN (B w w)) 0 :=
        (hasDerivAt_vecDot_const_left aN hψ'0_deriv).const_mul 2
      have h2 : HasDerivAt (fun s => 2 * vecDot (ψ s) (ψ' s)) 0 0 := by
        simpa [hψ0_val, hψ'0_val] using (hasDerivAt_vecDot hψ0_deriv hψ'0_deriv).const_mul 2
      have h3 : HasDerivAt (fun s : ℝ => 2 * s * vecNormSq w) (2 * vecNormSq w) 0 := by
        simpa [mul_assoc] using ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (vecNormSq w)
      have hsum := (h1.fun_add h2).fun_add h3
      convert hsum using 1
      ring
    have hle0 : 2 * vecDot aN (B w w) + 2 * vecNormSq w ≤ 0 :=
      second_deriv_nonpos_of_isLocalMax hg_max hg'_ev hg'0 hg''
    rw [haN_eq, vecDot_smul_left] at hle0
    rw [le_div_iff₀ hρ_pos]
    linarith
  -- Step 6: Extract `lam_x ∈ (0, 1)` and tangent projection `T_tan : ℝʳ → ℝⁿ⁻ʳ`.
  obtain ⟨lam_x, _, _, hlam_x⟩ := hScalar x hx_mem
  have hlam_x_eq : lam_x = vecDot (Proj.mulVec ν) ν := by
    have h := hlam_x ν hν_mem ν hν_mem
    rw [vecDot_self, hν_unit, mul_one] at h
    exact h.symm
  have hlam_x_pos : 0 < lam_x := hlam_x_eq ▸ hProjν_pos
  have hlam_x_lt : lam_x < 1 := hlam_x_eq ▸ hProjν_lt_one
  let T_amb : (Fin n → ℝ) → (Fin n → ℝ) := fun v => Proj.mulVec v - lam_x • v
  have hT_mem : ∀ v ∈ N x, T_amb v ∈ tangentSubspace G.hr_le G.Q := by
    intro v hv
    refine mem_tangentSubspace_of_orth_normalSubspace G.hQ fun u hu => ?_
    have hu' : u ∈ N x := by rwa [G.hN_eq]
    simp only [T_amb, vecDot_sub_left, vecDot_smul_left, hlam_x v hv u hu', sub_self]
  let T_tan : (Fin r → ℝ) → (Fin (n - r) → ℝ) :=
    fun v_z => splitTangent G.hr_le (G.Q.mulVec (T_amb (G.Qᵀ.mulVec (combineVec G.hr_le v_z 0))))
  have hProj_lift : ∀ v_z : Fin r → ℝ,
      Proj.mulVec (G.Qᵀ.mulVec (combineVec G.hr_le v_z 0)) =
        G.Qᵀ.mulVec (combineVec G.hr_le (lam_x • v_z) (T_tan v_z)) := by
    intro v_z
    let v := G.Qᵀ.mulVec (combineVec G.hr_le v_z 0)
    have hv_mem : v ∈ N x := by rw [G.hN_eq]; exact combineVec_normal_mem G.hQ v_z
    have hT_zero_norm : splitNormal G.hr_le (G.Q.mulVec (T_amb v)) = 0 := hT_mem v hv_mem
    have hT_eq : T_amb v = G.Qᵀ.mulVec (combineVec G.hr_le 0 (T_tan v_z)) := by
      dsimp [T_tan]
      rw [← hT_zero_norm, combineVec_split, Matrix.mulVec_mulVec,
        orth_transpose_mul_self' G.hQ, Matrix.one_mulVec]
    have hsplit : Proj.mulVec v = lam_x • v + T_amb v := by simp [T_amb]
    rw [hsplit, hT_eq]
    dsimp [v]
    rw [← Matrix.mulVec_smul, ← Matrix.mulVec_add, ← combineVec_smul, ← combineVec_add,
      add_zero, smul_zero, zero_add]
  have hT_tan_normSq : ∀ v_z : Fin r → ℝ,
      vecNormSq (T_tan v_z) = lam_x * (1 - lam_x) * vecNormSq v_z := by
    intro v_z
    let v := G.Qᵀ.mulVec (combineVec G.hr_le v_z 0)
    have hv_mem : v ∈ N x := by rw [G.hN_eq]; exact combineVec_normal_mem G.hQ v_z
    have hT_zero_norm : splitNormal G.hr_le (G.Q.mulVec (T_amb v)) = 0 := hT_mem v hv_mem
    have hT_norm : vecNormSq (T_tan v_z) = vecNormSq (T_amb v) := by
      rw [← vecNormSq_orth_mulVec G.hQ (T_amb v),
        ← combineVec_split G.hr_le (G.Q.mulVec (T_amb v)), vecNormSq_combineVec,
        hT_zero_norm, vecNormSq_zero, zero_add]
    have hv_norm : vecNormSq v = vecNormSq v_z := by
      dsimp [v]
      rw [vecNormSq_orth_transpose_mulVec G.hQ, vecNormSq_combineVec, vecNormSq_zero, add_zero]
    rw [hT_norm, ← hv_norm]
    dsimp [T_amb]
    rw [vecNormSq_sub, ← vecDot_proj_self hsym hidem, vecDot_smul_right,
      vecNormSq_smul, hlam_x v hv_mem v hv_mem, vecDot_self]
    ring
  -- Step 7: Pick a unit `μ_z ∈ ℝʳ` perpendicular to `ν_z`.
  obtain ⟨μ_z, hμ_z_unit, hνμ_z_orth⟩ := exists_unit_orth_fin hr2 hν_z_unit
  -- Step 8: Differentiate the two `O(|w|²)` identities at `0` in any direction `h : Fin (n - r) → ℝ`.
  have hident : ∀ h : Fin (n - r) → ℝ,
      vecDot ν_z (B h (T_tan ν_z)) = vecDot μ_z (B h (T_tan μ_z)) ∧
      vecDot ν_z (B h (T_tan μ_z)) = -vecDot μ_z (B h (T_tan ν_z)) := by
    intro h
    let p : ℝ → Fin (n - r) → ℝ := fun t => fderivTranspose G.φ (t • h) ν_z
    let q : ℝ → Fin (n - r) → ℝ := fun t => fderivTranspose G.φ (t • h) μ_z
    let p' : Fin (n - r) → ℝ := fun j => vecDot ν_z (B h (Pi.single j 1))
    let q' : Fin (n - r) → ℝ := fun j => vecDot μ_z (B h (Pi.single j 1))
    have hp0 : p 0 = 0 := by simp [p, fderivTranspose_zero_of_fderiv_zero G.hfderiv_zero]
    have hq0 : q 0 = 0 := by simp [q, fderivTranspose_zero_of_fderiv_zero G.hfderiv_zero]
    have hp_deriv : HasDerivAt p p' 0 := hasDerivAt_fderivTranspose_line G.hδ G.hφ_smooth h ν_z
    have hq_deriv : HasDerivAt q q' 0 := hasDerivAt_fderivTranspose_line G.hδ G.hφ_smooth h μ_z
    have hp'_dot : ∀ t : Fin (n - r) → ℝ, vecDot p' t = vecDot ν_z (B h t) := by
      intro t
      have ht : t = ∑ j : Fin (n - r), t j • Pi.single j (1 : ℝ) := by
        ext l
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single l]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ l))
      conv_rhs => rw [ht, map_sum]
      simp only [p', vecDot, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
      calc
        ∑ j : Fin (n - r), (∑ i : Fin r, ν_z i * (B h (Pi.single j 1)) i) * t j
            = ∑ j : Fin (n - r), ∑ i : Fin r, ν_z i * (t j * (B h (Pi.single j 1)) i) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : Fin r, ∑ j : Fin (n - r), ν_z i * (t j * (B h (Pi.single j 1)) i) :=
              Finset.sum_comm
        _ = ∑ i : Fin r, ν_z i * ∑ j : Fin (n - r), t j * (B h (Pi.single j 1)) i := by
              refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have hq'_dot : ∀ t : Fin (n - r) → ℝ, vecDot q' t = vecDot μ_z (B h t) := by
      intro t
      have ht : t = ∑ j : Fin (n - r), t j • Pi.single j (1 : ℝ) := by
        ext l
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single l]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ l))
      conv_rhs => rw [ht, map_sum]
      simp only [q', vecDot, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
      calc
        ∑ j : Fin (n - r), (∑ i : Fin r, μ_z i * (B h (Pi.single j 1)) i) * t j
            = ∑ j : Fin (n - r), ∑ i : Fin r, μ_z i * (t j * (B h (Pi.single j 1)) i) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : Fin r, ∑ j : Fin (n - r), μ_z i * (t j * (B h (Pi.single j 1)) i) :=
              Finset.sum_comm
        _ = ∑ i : Fin r, μ_z i * ∑ j : Fin (n - r), t j * (B h (Pi.single j 1)) i := by
              refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    let ν_f : ℝ → Fin n → ℝ := fun t => G.Qᵀ.mulVec (combineVec G.hr_le ν_z (-p t))
    let μ_f : ℝ → Fin n → ℝ := fun t => G.Qᵀ.mulVec (combineVec G.hr_le μ_z (-q t))
    let ν_f' : Fin n → ℝ := G.Qᵀ.mulVec (combineVec G.hr_le 0 (-p'))
    let μ_f' : Fin n → ℝ := G.Qᵀ.mulVec (combineVec G.hr_le 0 (-q'))
    have hνf_deriv : HasDerivAt ν_f ν_f' 0 :=
      hasDerivAt_mulVec_const G.Qᵀ
        (hasDerivAt_combineVec G.hr_le (hasDerivAt_const 0 ν_z) hp_deriv.neg)
    have hμf_deriv : HasDerivAt μ_f μ_f' 0 :=
      hasDerivAt_mulVec_const G.Qᵀ
        (hasDerivAt_combineVec G.hr_le (hasDerivAt_const 0 μ_z) hq_deriv.neg)
    have hνf0 : ν_f 0 = G.Qᵀ.mulVec (combineVec G.hr_le ν_z 0) := by simp [ν_f, hp0]
    have hμf0 : μ_f 0 = G.Qᵀ.mulVec (combineVec G.hr_le μ_z 0) := by simp [μ_f, hq0]
    -- Bounding function `M(t) = |p(t)|² + |q(t)|²` with `M(0) = 0`, `M'(0) = 0`.
    let Mfun : ℝ → ℝ := fun t => vecNormSq (p t) + vecNormSq (q t)
    have hM0 : Mfun 0 = 0 := by simp [Mfun, hp0, hq0]
    have hM_deriv : HasDerivAt Mfun 0 0 := by
      have hp2 : HasDerivAt (fun t => vecNormSq (p t)) 0 0 := by
        simpa [hp0] using hasDerivAt_vecNormSq hp_deriv
      have hq2 : HasDerivAt (fun t => vecNormSq (q t)) 0 0 := by
        simpa [hq0] using hasDerivAt_vecNormSq hq_deriv
      simpa [Mfun] using hp2.fun_add hq2
    let F₁ : ℝ → ℝ := fun t =>
      vecDot (Proj.mulVec (ν_f t)) (ν_f t) - vecDot (Proj.mulVec (μ_f t)) (μ_f t)
    let F₂ : ℝ → ℝ := fun t => vecDot (Proj.mulVec (ν_f t)) (μ_f t)
    have hF_bounds : ∀ᶠ t in 𝓝 (0 : ℝ), |F₁ t| ≤ Mfun t ∧ |F₂ t| ≤ Mfun t := by
      filter_upwards [hball_nhds h] with t ht
      have hmem : γ (t • h) ∈ C := G.hgraph_mem (t • h) ht
      have hν_in : ν_f t ∈ N (γ (t • h)) := G.hnormal_field (t • h) ht ν_z
      have hμ_in : μ_f t ∈ N (γ (t • h)) := G.hnormal_field (t • h) ht μ_z
      obtain ⟨lam_t, hlam_t0, hlam_t1, hlam_t⟩ := hScalar (γ (t • h)) hmem
      have h1 : F₁ t = lam_t * (vecNormSq (p t) - vecNormSq (q t)) := by
        dsimp [F₁]
        rw [hlam_t _ hν_in _ hν_in, hlam_t _ hμ_in _ hμ_in, vecDot_self, vecDot_self]
        dsimp [ν_f, μ_f]
        rw [vecNormSq_orth_transpose_mulVec G.hQ, vecNormSq_orth_transpose_mulVec G.hQ,
          vecNormSq_combineVec, vecNormSq_combineVec, vecNormSq_neg, vecNormSq_neg,
          hν_z_unit, hμ_z_unit]
        ring
      have h2 : F₂ t = lam_t * vecDot (p t) (q t) := by
        dsimp [F₂]
        rw [hlam_t _ hν_in _ hμ_in]
        dsimp [ν_f, μ_f]
        rw [vecDot_orth_transpose_mulVec G.hQ, vecDot_combineVec, hνμ_z_orth, zero_add,
          vecDot_neg_left, vecDot_neg_right, neg_neg]
      constructor
      · rw [h1, abs_mul, abs_of_nonneg hlam_t0]
        have habs : |vecNormSq (p t) - vecNormSq (q t)| ≤ Mfun t := by
          rw [abs_le]
          dsimp [Mfun]
          constructor <;> linarith [vecNormSq_nonneg (p t), vecNormSq_nonneg (q t)]
        exact le_trans (mul_le_of_le_one_left (abs_nonneg _) hlam_t1) habs
      · rw [h2, abs_mul, abs_of_nonneg hlam_t0]
        exact le_trans (mul_le_of_le_one_left (abs_nonneg _) hlam_t1)
          (abs_vecDot_le_sum_normSq (p t) (q t))
    have hF1_0 : F₁ 0 = 0 := by
      have h := hF_bounds.self_of_nhds.1
      rw [hM0] at h
      exact abs_nonpos_iff.mp h
    have hF2_0 : F₂ 0 = 0 := by
      have h := hF_bounds.self_of_nhds.2
      rw [hM0] at h
      exact abs_nonpos_iff.mp h
    have hF1_deriv0 : HasDerivAt F₁ 0 0 :=
      hasDerivAt_zero_of_abs_le hF1_0 hM0 hM_deriv (hF_bounds.mono fun _ h => h.1)
    have hF2_deriv0 : HasDerivAt F₂ 0 0 :=
      hasDerivAt_zero_of_abs_le hF2_0 hM0 hM_deriv (hF_bounds.mono fun _ h => h.2)
    -- Compute the derivatives of `F₁` and `F₂` directly via product rule.
    have hdot_νν : vecDot ν_f' (Proj.mulVec (ν_f 0)) = -vecDot ν_z (B h (T_tan ν_z)) := by
      rw [hνf0, hProj_lift ν_z]
      dsimp [ν_f']
      rw [vecDot_orth_transpose_mulVec G.hQ, vecDot_combineVec, vecDot_zero_left, zero_add,
        vecDot_neg_left, hp'_dot]
    have hdot_μμ : vecDot μ_f' (Proj.mulVec (μ_f 0)) = -vecDot μ_z (B h (T_tan μ_z)) := by
      rw [hμf0, hProj_lift μ_z]
      dsimp [μ_f']
      rw [vecDot_orth_transpose_mulVec G.hQ, vecDot_combineVec, vecDot_zero_left, zero_add,
        vecDot_neg_left, hq'_dot]
    have hdot_νμ : vecDot ν_f' (Proj.mulVec (μ_f 0)) = -vecDot ν_z (B h (T_tan μ_z)) := by
      rw [hμf0, hProj_lift μ_z]
      dsimp [ν_f']
      rw [vecDot_orth_transpose_mulVec G.hQ, vecDot_combineVec, vecDot_zero_left, zero_add,
        vecDot_neg_left, hp'_dot]
    have hdot_μν : vecDot μ_f' (Proj.mulVec (ν_f 0)) = -vecDot μ_z (B h (T_tan ν_z)) := by
      rw [hνf0, hProj_lift ν_z]
      dsimp [μ_f']
      rw [vecDot_orth_transpose_mulVec G.hQ, vecDot_combineVec, vecDot_zero_left, zero_add,
        vecDot_neg_left, hq'_dot]
    have hF1_deriv : HasDerivAt F₁
        (2 * (-vecDot ν_z (B h (T_tan ν_z))) - 2 * (-vecDot μ_z (B h (T_tan μ_z)))) 0 := by
      have hν2 := hasDerivAt_vecDot (hasDerivAt_mulVec_const Proj hνf_deriv) hνf_deriv
      have hμ2 := hasDerivAt_vecDot (hasDerivAt_mulVec_const Proj hμf_deriv) hμf_deriv
      have hsub := hν2.sub hμ2
      have hsimp :
          vecDot (Proj.mulVec ν_f') (ν_f 0) + vecDot (Proj.mulVec (ν_f 0)) ν_f' -
            (vecDot (Proj.mulVec μ_f') (μ_f 0) + vecDot (Proj.mulVec (μ_f 0)) μ_f') =
          2 * (-vecDot ν_z (B h (T_tan ν_z))) - 2 * (-vecDot μ_z (B h (T_tan μ_z))) := by
        rw [vecDot_mulVec_symm hsym ν_f', vecDot_comm (Proj.mulVec (ν_f 0)) ν_f',
          vecDot_mulVec_symm hsym μ_f', vecDot_comm (Proj.mulVec (μ_f 0)) μ_f',
          hdot_νν, hdot_μμ]
        ring
      rwa [hsimp] at hsub
    have hF2_deriv : HasDerivAt F₂
        (-vecDot ν_z (B h (T_tan μ_z)) + -vecDot μ_z (B h (T_tan ν_z))) 0 := by
      have h12 := hasDerivAt_vecDot (hasDerivAt_mulVec_const Proj hνf_deriv) hμf_deriv
      have hsimp :
          vecDot (Proj.mulVec ν_f') (μ_f 0) + vecDot (Proj.mulVec (ν_f 0)) μ_f' =
          -vecDot ν_z (B h (T_tan μ_z)) + -vecDot μ_z (B h (T_tan ν_z)) := by
        rw [vecDot_mulVec_symm hsym ν_f', vecDot_comm (Proj.mulVec (ν_f 0)) μ_f',
          hdot_νμ, hdot_μν]
      rwa [hsimp] at h12
    have heq1 := hF1_deriv.unique hF1_deriv0
    have heq2 := hF2_deriv.unique hF2_deriv0
    constructor <;> linarith
  -- Step 9: Combine `h = T_tan ν_z` and `h = T_tan μ_z` with symmetry of `B` for the contradiction.
  have h1 := (hident (T_tan ν_z)).1
  have h2 := (hident (T_tan μ_z)).2
  rw [hB_symm (T_tan μ_z) (T_tan ν_z)] at h2
  have hsum_zero : vecDot ν_z (B (T_tan ν_z) (T_tan ν_z)) =
      -vecDot ν_z (B (T_tan μ_z) (T_tan μ_z)) := by linarith
  have hTν_pos : 0 < vecNormSq (T_tan ν_z) := by
    rw [hT_tan_normSq ν_z, hν_z_unit, mul_one]
    exact mul_pos hlam_x_pos (sub_pos.mpr hlam_x_lt)
  have hTμ_pos : 0 < vecNormSq (T_tan μ_z) := by
    rw [hT_tan_normSq μ_z, hμ_z_unit, mul_one]
    exact mul_pos hlam_x_pos (sub_pos.mpr hlam_x_lt)
  have hneg1 : vecDot ν_z (B (T_tan ν_z) (T_tan ν_z)) < 0 :=
    lt_of_le_of_lt (hcurv (T_tan ν_z)) (div_neg_of_neg_of_pos (neg_lt_zero.mpr hTν_pos) hρ_pos)
  have hneg2 : vecDot ν_z (B (T_tan μ_z) (T_tan μ_z)) < 0 :=
    lt_of_le_of_lt (hcurv (T_tan μ_z)) (div_neg_of_neg_of_pos (neg_lt_zero.mpr hTμ_pos) hρ_pos)
  linarith

/-- Wrapper for `lemma_full_projection` taking the orthogonal-unit-pair hypothesis directly
via `proj_scalar_on_normal_space`. -/
theorem lemma_full_projection_of_orth_unit {n : ℕ} (hn : 2 ≤ n) {C : Set (Fin n → ℝ)}
    (hC_ne : C.Nonempty) (hC_compact : IsCompact C)
    {Proj : Matrix (Fin n) (Fin n) ℝ} (hProj_ne : Proj ≠ 0) (hsym : Projᵀ = Proj)
    (hidem : Proj * Proj = Proj)
    (N : (Fin n → ℝ) → Submodule ℝ (Fin n → ℝ))
    (hGraph : ∀ x ∈ C, ∃ r : ℕ, 2 ≤ r ∧ Nonempty (LocalSmoothGraphAt C N x r))
    (horth : ∀ y ∈ C, ∀ ν ∈ N y, ∀ μ ∈ N y,
      vecNormSq ν = 1 → vecNormSq μ = 1 → vecDot ν μ = 0 →
      vecDot (Proj.mulVec ν) ν = vecDot (Proj.mulVec μ) μ ∧ vecDot (Proj.mulVec ν) μ = 0) :
    Proj = 1 :=
  lemma_full_projection hn hC_ne hC_compact hProj_ne hsym hidem N hGraph
    (fun y hy => proj_scalar_on_normal_space hsym hidem (N y) (horth y hy))

/-! ### Complex null projection and top homogeneous radial corollary -/

private lemma eval_ofRealPoly_orthSubst {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (u : MvPolynomial (Fin n) ℝ) (ζ : Fin n → ℂ) :
    MvPolynomial.eval ζ (ofRealPoly (orthSubst Q u)) =
      MvPolynomial.eval ((Q.map Complex.ofRealHom).mulVec ζ) (ofRealPoly u) := by
  induction u using MvPolynomial.induction_on with
  | C r => simp [ofRealPoly]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
      rw [map_mul, ofRealPoly, map_mul, MvPolynomial.eval_mul, map_mul, MvPolynomial.eval_mul]
      change MvPolynomial.eval ζ (ofRealPoly (orthSubst Q p)) *
          MvPolynomial.eval ζ (ofRealPoly (orthSubst Q (X i))) =
        MvPolynomial.eval ((Q.map Complex.ofRealHom).mulVec ζ) (ofRealPoly p) *
          MvPolynomial.eval ((Q.map Complex.ofRealHom).mulVec ζ) (ofRealPoly (X i))
      rw [hp, orthSubst_X, ofRealPoly, map_sum, MvPolynomial.eval_sum, MvPolynomial.map_X,
        MvPolynomial.eval_X]
      congr 1
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_mul, MvPolynomial.map_C,
        MvPolynomial.map_X, MvPolynomial.eval_C, MvPolynomial.eval_X]

private lemma cdotC_orth_mulVec {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q * Qᵀ = 1)
    (ζ η : Fin n → ℂ) :
    cdotC ((Q.map Complex.ofRealHom).mulVec ζ) ((Q.map Complex.ofRealHom).mulVec η) =
      cdotC ζ η := by
  have hmapT : (Q.map Complex.ofRealHom)ᵀ = Qᵀ.map Complex.ofRealHom := by ext i j; rfl
  have hQCT : (Q.map Complex.ofRealHom)ᵀ * Q.map Complex.ofRealHom = 1 := by
    rw [hmapT, ← Matrix.map_mul, orth_transpose_mul_self' hQ,
      Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)]
  simp only [cdotC, Matrix.mulVec, dotProduct]
  calc
    ∑ i : Fin n, (∑ j : Fin n, (Q.map Complex.ofRealHom) i j * ζ j) *
        (∑ k : Fin n, (Q.map Complex.ofRealHom) i k * η k)
        = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            ((Q.map Complex.ofRealHom)ᵀ j i * (Q.map Complex.ofRealHom) i k) * (ζ j * η k) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Matrix.transpose_apply]; ring
    _ = ∑ j : Fin n, ∑ k : Fin n,
            (∑ i : Fin n, (Q.map Complex.ofRealHom)ᵀ j i * (Q.map Complex.ofRealHom) i k) *
              (ζ j * η k) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ j : Fin n, ζ j * η j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single j]
          · have h := congr_fun (congr_fun hQCT j) j
            simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h
            rw [h, one_mul]
          · intro k _ hkj
            have h := congr_fun (congr_fun hQCT j) k
            simp only [Matrix.mul_apply, Matrix.one_apply_ne (Ne.symm hkj)] at h
            rw [h, zero_mul]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ j))

/-- Full quadratic form `∑ i, X i ^ 2` is invariant under every orthogonal substitution. -/
lemma orthSubst_radialQuad_full {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q * Qᵀ = 1) :
    orthSubst Q (radialQuad n n) = radialQuad n n := by
  have hfilt : (Finset.univ.filter fun i : Fin n => i.val < n) = Finset.univ := by
    ext i; simp
  have hQT : Qᵀ * Q = 1 := orth_transpose_mul_self' hQ
  simp only [radialQuad, hfilt, map_sum, map_pow, orthSubst_X]
  calc
    ∑ i : Fin n, (∑ j : Fin n, C (Q i j) * X j) ^ 2
        = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, C (Qᵀ j i * Q i k) * (X j * X k) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [pow_two, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Matrix.transpose_apply, map_mul]; ring
    _ = ∑ j : Fin n, ∑ k : Fin n, C (∑ i : Fin n, Qᵀ j i * Q i k) * (X j * X k) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_mul, ← map_sum]
    _ = ∑ j : Fin n, X j ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single j]
          · have h := congr_fun (congr_fun hQT j) j
            simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h
            rw [h, map_one, one_mul, pow_two]
          · intro k _ hkj
            have h := congr_fun (congr_fun hQT j) k
            simp only [Matrix.mul_apply, Matrix.one_apply_ne (Ne.symm hkj)] at h
            rw [h, map_zero, zero_mul]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ j))

/-- Every Theorem A model (`planeModel` or `radialModel` after orthogonal `Q`) admits a nonzero
real symmetric idempotent matrix `Π` describing its complex zero cone:
`u_d(ζ) = 0 ↔ ζ · Π ζ = 0`. -/
theorem exists_null_proj_of_theoremA {n d : ℕ} [NeZero n] {u_d : MvPolynomial (Fin n) ℝ}
    (hd : 2 ≤ d)
    (hA : (∃ (Q : Matrix (Fin n) (Fin n) ℝ) (A : ℝ), Q * Qᵀ = 1 ∧ A ≠ 0 ∧
            orthSubst Q u_d = planeModel A d) ∨
          (∃ (Q : Matrix (Fin n) (Fin n) ℝ) (r k : ℕ) (A : ℝ),
            Q * Qᵀ = 1 ∧ 2 ≤ r ∧ r ≤ n ∧ d = 2 * k ∧ A ≠ 0 ∧
            orthSubst Q u_d = radialModel r A k)) :
    ∃ Proj : Matrix (Fin n) (Fin n) ℝ,
      Proj ≠ 0 ∧ Projᵀ = Proj ∧ Proj * Proj = Proj ∧
      ∀ ζ : Fin n → ℂ, MvPolynomial.eval ζ (ofRealPoly u_d) = 0 ↔
        cdotC ζ ((Proj.map Complex.ofRealHom).mulVec ζ) = 0 := by
  have hproj_for_r : ∀ (Q : Matrix (Fin n) (Fin n) ℝ) (r : ℕ),
      Q * Qᵀ = 1 → 1 ≤ r → r ≤ n →
      ∃ Proj : Matrix (Fin n) (Fin n) ℝ,
        Proj ≠ 0 ∧ Projᵀ = Proj ∧ Proj * Proj = Proj ∧
        ∀ ζ : Fin n → ℂ,
          cdotC ζ ((Proj.map Complex.ofRealHom).mulVec ζ) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < r),
              ((Qᵀ.map Complex.ofRealHom).mulVec ζ i) ^ 2 := by
    intro Q r hQ hr1 hrn
    let D : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.diagonal fun i : Fin n => if i.val < r then (1 : ℝ) else 0
    have hD_sym : Dᵀ = D := Matrix.diagonal_transpose _
    have hD_idem : D * D = D := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext i; split_ifs <;> simp
    let Proj : Matrix (Fin n) (Fin n) ℝ := Q * D * Qᵀ
    have hProj_sym : Projᵀ = Proj := by
      dsimp [Proj]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hD_sym, mul_assoc]
    have hProj_idem : Proj * Proj = Proj := by
      dsimp [Proj]
      calc (Q * D * Qᵀ) * (Q * D * Qᵀ)
          = Q * D * (Qᵀ * Q) * D * Qᵀ := by simp only [mul_assoc]
        _ = Q * (D * D) * Qᵀ := by rw [orth_transpose_mul_self' hQ, mul_one]; simp only [mul_assoc]
        _ = Q * D * Qᵀ := by rw [hD_idem]
    have hProj_ne : Proj ≠ 0 := by
      intro h0
      have hD0 : D = 0 := by
        have := congr_arg (fun M => Qᵀ * M * Q) h0
        simp only [Proj, mul_zero, zero_mul] at this
        have hl : Qᵀ * (Q * D * Qᵀ) * Q = (Qᵀ * Q) * D * (Qᵀ * Q) := by simp only [mul_assoc]
        rw [hl, orth_transpose_mul_self' hQ, one_mul, mul_one] at this
        exact this
      have h00 := congr_fun (congr_fun hD0 ⟨0, by omega⟩) ⟨0, by omega⟩
      have hrpos : 0 < r := by omega
      simp [D, hrpos] at h00
    refine ⟨Proj, hProj_ne, hProj_sym, hProj_idem, fun ζ => ?_⟩
    let η : Fin n → ℂ := (Qᵀ.map Complex.ofRealHom).mulVec ζ
    have hmap : Proj.map Complex.ofRealHom =
        (Q.map Complex.ofRealHom) * (D.map Complex.ofRealHom) * (Qᵀ.map Complex.ofRealHom) := by
      dsimp [Proj]
      rw [Matrix.map_mul, Matrix.map_mul]
    rw [hmap, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hstep :
        cdotC ζ ((Q.map Complex.ofRealHom).mulVec ((D.map Complex.ofRealHom).mulVec η)) =
          cdotC η ((D.map Complex.ofRealHom).mulVec η) := by
      have hQT_orth : Qᵀ * Qᵀᵀ = 1 := by
        rw [Matrix.transpose_transpose]
        exact orth_transpose_mul_self' hQ
      have := cdotC_orth_mulVec (Q := Qᵀ) hQT_orth ζ
        ((Q.map Complex.ofRealHom).mulVec ((D.map Complex.ofRealHom).mulVec η))
      rw [← this, Matrix.mulVec_mulVec, ← Matrix.map_mul, orth_transpose_mul_self' hQ,
        Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _), Matrix.one_mulVec]
    rw [hstep]
    simp only [cdotC, D, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.diagonal_apply]
    have hinner : ∀ i : Fin n,
        η i * (∑ j : Fin n, (Complex.ofRealHom (if i = j then if i.val < r then (1 : ℝ) else 0 else 0)) * η j) =
          if i.val < r then η i ^ 2 else 0 := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]; split_ifs <;> simp [sq]
      · intro j _ hji; simp [Ne.symm hji]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ i))
    simp_rw [hinner, ← Finset.sum_filter]
    rfl
  rcases hA with ⟨Q, A, hQ, hA0, hplane⟩ | ⟨Q, r, k, A, hQ, hr2, hrn, hd2k, hA0, hrad⟩
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
    obtain ⟨Proj, hProj_ne, hsym, hidem, hquad⟩ := hproj_for_r Q 1 hQ le_rfl hn1
    refine ⟨Proj, hProj_ne, hsym, hidem, fun ζ => ?_⟩
    have hev : MvPolynomial.eval ζ (ofRealPoly u_d) =
        (A : ℂ) * ((Qᵀ.map Complex.ofRealHom).mulVec ζ 0) ^ d := by
      have hu : u_d = orthSubst Qᵀ (planeModel A d) := by
        rw [← hplane, orthSubst_transpose_orthSubst hQ]
      rw [hu, eval_ofRealPoly_orthSubst, planeModel]
      simp [ofRealPoly]
    have hfilt1 : (Finset.univ.filter fun i : Fin n => i.val < 1) = {0} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hi
        have h0val : (0 : Fin n).val = 0 := rfl
        exact Fin.ext (by omega)
      · rintro rfl; simp
    rw [hev, hquad, hfilt1, Finset.sum_singleton]
    have hAC : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA0
    simp [hAC, show d ≠ 0 by omega]
  · obtain ⟨Proj, hProj_ne, hsym, hidem, hquad⟩ := hproj_for_r Q r hQ (by omega) hrn
    refine ⟨Proj, hProj_ne, hsym, hidem, fun ζ => ?_⟩
    have hev : MvPolynomial.eval ζ (ofRealPoly u_d) =
        (A : ℂ) * (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < r),
          ((Qᵀ.map Complex.ofRealHom).mulVec ζ i) ^ 2) ^ k := by
      have hu : u_d = orthSubst Qᵀ (radialModel r A k) := by
        rw [← hrad, orthSubst_transpose_orthSubst hQ]
      rw [hu, eval_ofRealPoly_orthSubst, radialModel, radialQuad]
      simp [ofRealPoly]
    rw [hev, hquad]
    have hAC : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA0
    have hk0 : k ≠ 0 := by omega
    simp [hAC, hk0]

/-- **Corollary (`top_homog_radial_of_full_proj`)**: If `u_d` is a real homogeneous polynomial of
degree `d ≥ 2` in `n ≥ 2` variables satisfying Theorem A whose complex null projection `Π` equals
`1` (equivalently `u_d(ζ) = 0 ↔ ζ · ζ = 0`), then `Even d` and `u_d = a₀ (x₁² + ⋯ + xₙ²)^(d/2)`
for some `a₀ ≠ 0`. -/
theorem top_homog_radial_of_full_proj {n d : ℕ} [NeZero n] (hn : 2 ≤ n) (hd : 2 ≤ d)
    {u_d : MvPolynomial (Fin n) ℝ}
    (hA : (∃ (Q : Matrix (Fin n) (Fin n) ℝ) (A : ℝ), Q * Qᵀ = 1 ∧ A ≠ 0 ∧
            orthSubst Q u_d = planeModel A d) ∨
          (∃ (Q : Matrix (Fin n) (Fin n) ℝ) (r k : ℕ) (A : ℝ),
            Q * Qᵀ = 1 ∧ 2 ≤ r ∧ r ≤ n ∧ d = 2 * k ∧ A ≠ 0 ∧
            orthSubst Q u_d = radialModel r A k))
    (hfull : ∀ ζ : Fin n → ℂ, MvPolynomial.eval ζ (ofRealPoly u_d) = 0 ↔ cdotC ζ ζ = 0) :
    Even d ∧ ∃ a₀ : ℝ, a₀ ≠ 0 ∧ u_d = radialModel n a₀ (d / 2) := by
  rcases hA with ⟨Q, A, hQ, _, hplane⟩ | ⟨Q, r, k, A, hQ, _, hrn, hd2k, hA0, hrad⟩
  · -- `planeModel` is impossible when `n ≥ 2`: test `ζ = Qᵀ e₁`.
    exfalso
    let η : Fin n → ℂ := Pi.single ⟨1, by omega⟩ 1
    let ζ : Fin n → ℂ := (Q.map Complex.ofRealHom).mulVec η
    have hev : MvPolynomial.eval ζ (ofRealPoly u_d) = 0 := by
      rw [← eval_ofRealPoly_orthSubst Q u_d η, hplane, planeModel]
      simp [ofRealPoly, η, show d ≠ 0 by omega]
    have hdot : cdotC ζ ζ = 1 := by
      rw [cdotC_orth_mulVec hQ]
      simp [cdotC, η, Pi.single_apply]
    have h0 := (hfull ζ).mp hev
    rw [hdot] at h0
    exact one_ne_zero h0
  · -- In `radialModel r A k`, full projection forces `r = n`.
    have hr_eq : r = n := by
      by_contra hr_ne
      have hr_lt : r < n := lt_of_le_of_ne hrn hr_ne
      let η : Fin n → ℂ := Pi.single ⟨r, hr_lt⟩ 1
      let ζ : Fin n → ℂ := (Q.map Complex.ofRealHom).mulVec η
      have hev : MvPolynomial.eval ζ (ofRealPoly u_d) = 0 := by
        rw [← eval_ofRealPoly_orthSubst Q u_d η, hrad, radialModel, radialQuad]
        simp only [ofRealPoly, map_mul, MvPolynomial.map_C, map_pow, map_sum, MvPolynomial.map_X,
          MvPolynomial.eval_C, MvPolynomial.eval_X]
        have hsum0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < r), η i ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hilt : i.val < r := (Finset.mem_filter.mp hi).2
          have hne : i ≠ ⟨r, hr_lt⟩ := fun h => by
            have := congrArg (Fin.val : Fin n → ℕ) h; dsimp at this; omega
          simp [η, Pi.single_eq_of_ne hne]
        rw [hsum0, zero_pow (by omega : k ≠ 0), mul_zero]
      have hdot : cdotC ζ ζ = 1 := by
        rw [cdotC_orth_mulVec hQ]
        simp [cdotC, η, Pi.single_apply]
      have h0 := (hfull ζ).mp hev
      rw [hdot] at h0
      exact one_ne_zero h0
    rw [hr_eq] at hrad
    have hk_eq : k = d / 2 := by omega
    refine ⟨⟨k, by omega⟩, A, hA0, ?_⟩
    have hu : u_d = orthSubst Qᵀ (radialModel n A k) := by
      rw [← hrad, orthSubst_transpose_orthSubst hQ]
    rw [hu, radialModel, map_mul, orthSubst_C, map_pow,
      orthSubst_radialQuad_full (orth_transpose_mul_self' hQ), ← hk_eq]
    rfl

end LemmaFullProjection

/-! ## Section 4: Completion of Theorem C — Ball Domain and Radial Right-Hand Side -/

section CompletionOfTheoremC

/-- Auxiliary: the open ball `{x | vecNormSq (x - a) < R²}` (`R > 0`) is convex, hence
preconnected. -/
private lemma isPreconnected_openBall_euclid {n : ℕ} (a : Fin n → ℝ) {R : ℝ} :
    IsPreconnected {x : Fin n → ℝ | vecNormSq (x - a) < R ^ 2} := by
  refine Convex.isPreconnected ?_
  intro x hx y hy s t hs ht hst
  have hcomb : (s • x + t • y) - a = s • (x - a) + t • (y - a) := by
    ext i
    have h1 : (s + t) * a i = a i := by rw [hst, one_mul]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hnorm : vecNormSq (s • (x - a) + t • (y - a)) ≤
      s * vecNormSq (x - a) + t * vecNormSq (y - a) := by
    have hpt : ∀ i : Fin n,
        (s * (x i - a i) + t * (y i - a i)) ^ 2 + s * t * ((x i - a i) - (y i - a i)) ^ 2 =
          s * (x i - a i) ^ 2 + t * (y i - a i) ^ 2 := by
      intro i
      have hs1 : s = 1 - t := by linarith
      rw [hs1]; ring
    simp only [vecNormSq, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hnn : 0 ≤ s * t * ((x i - a i) - (y i - a i)) ^ 2 := by positivity
    linarith [hpt i]
  have hlt : s * vecNormSq (x - a) + t * vecNormSq (y - a) < R ^ 2 := by
    have hx' : vecNormSq (x - a) < R ^ 2 := hx
    have hy' : vecNormSq (y - a) < R ^ 2 := hy
    by_cases hs0 : s = 0
    · have ht1 : t = 1 := by linarith
      rw [hs0, ht1, zero_mul, one_mul, zero_add]; exact hy'
    · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
      have h1 : s * vecNormSq (x - a) < s * R ^ 2 := mul_lt_mul_of_pos_left hx' hs_pos
      have h2 : t * vecNormSq (y - a) ≤ t * R ^ 2 := mul_le_mul_of_nonneg_left (le_of_lt hy') ht
      have h3 : s * R ^ 2 + t * R ^ 2 = R ^ 2 := by rw [← add_mul, hst, one_mul]
      linarith
  exact lt_of_le_of_lt (hcomb ▸ hnorm) hlt

/-- Auxiliary: the exterior `{x | R² < vecNormSq (x - a)}` (`R > 0`, `n ≥ 2`) is preconnected,
proved via an explicit 3-segment piecewise linear path to `a + (2 R) e₀`. -/
private lemma isPreconnected_exterior_euclid {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ)
    {R : ℝ} (hR : 0 < R) :
    IsPreconnected {x : Fin n → ℝ | R ^ 2 < vecNormSq (x - a)} := by
  let E : Set (Fin n → ℝ) := {x : Fin n → ℝ | R ^ 2 < vecNormSq (x - a)}
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h; have := congrArg (Fin.val : Fin n → ℕ) h; dsimp [i0, i1] at this; omega
  let e0 : Fin n → ℝ := Pi.single i0 1
  let e1 : Fin n → ℝ := Pi.single i1 1
  let p0 : Fin n → ℝ := a + (2 * R) • e0
  have hp0_mem : p0 ∈ E := by
    change R ^ 2 < vecNormSq ((a + (2 * R) • e0) - a)
    rw [add_sub_cancel_left, vecNormSq_smul, vecNormSq_single, mul_one]
    nlinarith
  -- Helper: a straight segment inside `E` cannot split across `U` and `V`.
  have hseg_step : ∀ {U V : Set (Fin n → ℝ)} (_ : IsOpen U) (_ : IsOpen V)
      (_ : E ⊆ U ∪ V) (_ : (E ∩ (U ∩ V)).Nonempty → False)
      {p q : Fin n → ℝ},
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • p + t • q ∈ E) →
      q ∈ U → p ∈ U := by
    intro U V hU hV hsub hdisj p q hseg hqU
    have hpre : IsPreconnected (segment ℝ p q) := (convex_segment p q).isPreconnected
    have hseg_sub : segment ℝ p q ⊆ E := by
      rintro z ⟨s, t, hs, ht, hst, rfl⟩
      have hs' : s = 1 - t := by linarith
      rw [hs']
      exact hseg t ht (by linarith)
    have hsubUV : segment ℝ p q ⊆ U ∪ V := hseg_sub.trans hsub
    have hq_seg : q ∈ segment ℝ p q := right_mem_segment ℝ p q
    have hp_seg : p ∈ segment ℝ p q := left_mem_segment ℝ p q
    by_contra hp_notU
    have hpV : p ∈ V := (hsubUV hp_seg).resolve_left hp_notU
    have hneU : (segment ℝ p q ∩ U).Nonempty := ⟨q, hq_seg, hqU⟩
    have hneV : (segment ℝ p q ∩ V).Nonempty := ⟨p, hp_seg, hpV⟩
    obtain ⟨z, hz_seg, hzU, hzV⟩ := hpre U V hU hV hsubUV hneU hneV
    exact hdisj ⟨z, hseg_sub hz_seg, hzU, hzV⟩
  -- Check the `IsPreconnected` definition directly using `p0` as anchor.
  intro U V hU hV hsub hneU hneV
  by_contra hdisj
  have hp0_case : p0 ∈ U ∨ p0 ∈ V := hsub hp0_mem
  have hall_same : ∀ {U' V' : Set (Fin n → ℝ)}, IsOpen U' → IsOpen V' →
      E ⊆ U' ∪ V' → ((E ∩ (U' ∩ V')).Nonempty → False) → p0 ∈ U' → ∀ x ∈ E, x ∈ U' := by
    intro U' V' hU' hV' hsub' hdisj' hp0U' x hxE
    let u : Fin n → ℝ := x - a
    have hu : R ^ 2 < vecNormSq u := hxE
    let σ : ℝ := if 0 ≤ u i1 then 1 else -1
    have hσ_sq : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
    have hσ_u1 : 0 ≤ σ * u i1 := by
      dsimp [σ]; split_ifs with h
      · linarith
      · push Not at h; linarith
    let x1 : Fin n → ℝ := a + u + (2 * R * σ) • e1
    let x2 : Fin n → ℝ := a + (2 * R * σ) • e1
    -- Segment 3: `x2` to `p0`.
    have hx2U' : x2 ∈ U' := by
      refine hseg_step hU' hV' hsub' hdisj' (p := x2) (q := p0) ?_ hp0U'
      intro t ht0 ht1
      change R ^ 2 < vecNormSq (((1 - t) • x2 + t • p0) - a)
      let z := ((1 - t) • x2 + t • p0) - a
      have hz0 : z i0 = t * (2 * R) := by
        simp [z, x2, p0, e0, e1, Pi.single_eq_same, Pi.single_eq_of_ne hi01]; ring
      have hz1 : z i1 = (1 - t) * (2 * R * σ) := by
        simp [z, x2, p0, e0, e1, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hi01)]; ring
      have hpair : z i0 ^ 2 + z i1 ^ 2 ≤ vecNormSq z := by
        have hsub2 : ({i0, i1} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub2
          (fun i _ _ => sq_nonneg (z i))
        simpa [Finset.sum_pair hi01, vecNormSq] using hsum_le
      have hlb : R ^ 2 < z i0 ^ 2 + z i1 ^ 2 := by
        rw [hz0, hz1]
        have h1 : (t * (2 * R)) ^ 2 + ((1 - t) * (2 * R * σ)) ^ 2 =
            4 * R ^ 2 * (t ^ 2 + (1 - t) ^ 2) := by
          have : (2 * R * σ) ^ 2 = 4 * R ^ 2 := by
            calc (2 * R * σ) ^ 2 = 4 * R ^ 2 * σ ^ 2 := by ring
              _ = 4 * R ^ 2 := by rw [hσ_sq, mul_one]
          nlinarith
        have h2 : (1 : ℝ) / 2 ≤ t ^ 2 + (1 - t) ^ 2 := by nlinarith [sq_nonneg (2 * t - 1)]
        rw [h1]
        nlinarith [sq_pos_of_pos hR]
      exact lt_of_lt_of_le hlb hpair
    -- Segment 2: `x1` to `x2`.
    have hx1U' : x1 ∈ U' := by
      refine hseg_step hU' hV' hsub' hdisj' (p := x1) (q := x2) ?_ hx2U'
      intro t ht0 ht1
      change R ^ 2 < vecNormSq (((1 - t) • x1 + t • x2) - a)
      let z := ((1 - t) • x1 + t • x2) - a
      have hz1 : z i1 = (1 - t) * u i1 + 2 * R * σ := by
        simp [z, x1, x2, e1, Pi.single_eq_same]; ring
      have hge1 : z i1 ^ 2 ≤ vecNormSq z :=
        Finset.single_le_sum (fun i _ => sq_nonneg (z i)) (Finset.mem_univ i1)
      have hsq1 : 4 * R ^ 2 ≤ z i1 ^ 2 := by
        have hfac : σ * z i1 = (1 - t) * (σ * u i1) + 2 * R := by
          rw [hz1]
          calc σ * ((1 - t) * u i1 + 2 * R * σ)
              = (1 - t) * (σ * u i1) + 2 * R * σ ^ 2 := by ring
            _ = (1 - t) * (σ * u i1) + 2 * R := by rw [hσ_sq, mul_one]
        have hge2R : 2 * R ≤ σ * z i1 := by
          rw [hfac]
          have : 0 ≤ (1 - t) * (σ * u i1) := mul_nonneg (by linarith) hσ_u1
          linarith
        have hsq : (2 * R) ^ 2 ≤ (σ * z i1) ^ 2 := by nlinarith
        calc 4 * R ^ 2 = (2 * R) ^ 2 := by ring
          _ ≤ (σ * z i1) ^ 2 := hsq
          _ = σ ^ 2 * z i1 ^ 2 := by ring
          _ = z i1 ^ 2 := by rw [hσ_sq, one_mul]
      nlinarith [sq_pos_of_pos hR]
    -- Segment 1: `x` to `x1`.
    refine hseg_step hU' hV' hsub' hdisj' (p := x) (q := x1) ?_ hx1U'
    intro t ht0 ht1
    change R ^ 2 < vecNormSq (((1 - t) • x + t • x1) - a)
    have hdiff : ((1 - t) • x + t • x1) - a = u + (2 * R * σ * t) • e1 := by
      ext i
      simp only [x1, u, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hdiff, vecNormSq_add, vecDot_smul_right, vecDot_single_right, vecNormSq_smul,
      vecNormSq_single, mul_one]
    have hcross : 0 ≤ 2 * (2 * R * σ * t * u i1) := by
      have : 2 * (2 * R * σ * t * u i1) = 4 * R * t * (σ * u i1) := by ring
      rw [this]
      exact mul_nonneg (mul_nonneg (by linarith) ht0) hσ_u1
    have hsq_nn : 0 ≤ (2 * R * σ * t) ^ 2 := sq_nonneg _
    linarith
  rcases hp0_case with hp0U | hp0V
  · obtain ⟨y, hyE, hyV⟩ := hneV
    have hyU : y ∈ U := hall_same hU hV hsub hdisj hp0U y hyE
    exact hdisj ⟨y, hyE, hyU, hyV⟩
  · obtain ⟨y, hyE, hyU⟩ := hneU
    have hsub' : E ⊆ V ∪ U := fun z hz => (hsub hz).symm
    have hdisj' : (E ∩ (V ∩ U)).Nonempty → False := fun ⟨z, hzE, hzV, hzU⟩ =>
      hdisj ⟨z, hzE, hzU, hzV⟩
    have hyV : y ∈ V := hall_same hV hU hsub' hdisj' hp0V y hyE
    exact hdisj ⟨y, hyE, hyU, hyV⟩

/-- If `S` is preconnected and disjoint from `frontier Ω` (`Ω` open), then either `S ⊆ Ω` or
`S ∩ Ω = ∅`. -/
private lemma preconnected_subset_or_disjoint_of_disjoint_frontier {X : Type*} [TopologicalSpace X]
    {Ω S : Set X} (hΩ : IsOpen Ω) (hS : IsPreconnected S) (hdisj : Disjoint S (frontier Ω)) :
    S ⊆ Ω ∨ Disjoint S Ω := by
  by_cases hmeet : (S ∩ Ω).Nonempty
  · left
    intro x hx
    by_contra hx_not
    have hx_not_cl : x ∉ closure Ω := by
      intro hcl
      have hfr : x ∈ frontier Ω := ⟨hcl, by rwa [hΩ.interior_eq]⟩
      exact Set.disjoint_left.mp hdisj hx hfr
    have hsub : S ⊆ Ω ∪ (closure Ω)ᶜ := by
      intro y hy
      by_cases hyΩ : y ∈ Ω
      · exact Or.inl hyΩ
      · right
        intro hcl
        have hfr : y ∈ frontier Ω := ⟨hcl, by rwa [hΩ.interior_eq]⟩
        exact Set.disjoint_left.mp hdisj hy hfr
    obtain ⟨z, _, hzΩ, hz_not_cl⟩ :=
      hS Ω (closure Ω)ᶜ hΩ isClosed_closure.isOpen_compl hsub hmeet ⟨x, hx, hx_not_cl⟩
    exact hz_not_cl (subset_closure hzΩ)
  · right
    rw [Set.disjoint_iff_inter_eq_empty]
    exact Set.not_nonempty_iff_eq_empty.mp hmeet

/-- **Completion of Theorem C (`theoremC_domain_is_ball`)**: Let `n ≥ 2`, `Ω ⊂ ℝⁿ` be nonempty,
open, bounded, with connected `frontier Ω`. If a nonconstant polynomial `U ∈ ℝ[t]` satisfies
`U(|x - a|²) = 0` for every `x ∈ frontier Ω`, then `Ω = {x | |x - a|² < R²}` for some `R > 0`. -/
theorem theoremC_domain_is_ball {n : ℕ} (hn : 2 ≤ n) {Ω : Set (Fin n → ℝ)}
    (hΩ_ne : Ω.Nonempty) (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hfr_conn : IsConnected (frontier Ω)) (a : Fin n → ℝ)
    {U : Polynomial ℝ} (hU_deg : 1 ≤ U.natDegree)
    (hU_zero : ∀ x ∈ frontier Ω, U.eval (∑ i : Fin n, (x i - a i) ^ 2) = 0) :
    ∃ R : ℝ, 0 < R ∧ Ω = {x : Fin n → ℝ | ∑ i : Fin n, (x i - a i) ^ 2 < R ^ 2} := by
  have hU_ne : U ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hU_deg; omega
  let f : (Fin n → ℝ) → ℝ := fun x => vecNormSq (x - a)
  have hf_cont : Continuous f := continuous_vecNormSq.comp (continuous_id.sub continuous_const)
  -- Step 1: `f` is constant on the connected set `frontier Ω` because `U` has finitely many roots.
  have himg_conn : IsConnected (f '' frontier Ω) :=
    hfr_conn.image f hf_cont.continuousOn
  have himg_fin : (f '' frontier Ω).Finite := by
    refine (Polynomial.finite_setOfPred_isRoot hU_ne).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hU_zero x hx
  obtain ⟨x₀, hx₀_fr⟩ := hfr_conn.nonempty
  let s₀ : ℝ := f x₀
  have hconst : ∀ x ∈ frontier Ω, f x = s₀ := by
    intro x hx
    by_contra hne
    have hord : Set.OrdConnected (f '' frontier Ω) := himg_conn.isPreconnected.ordConnected
    have hx_im : f x ∈ f '' frontier Ω := ⟨x, hx, rfl⟩
    have hx₀_im : s₀ ∈ f '' frontier Ω := ⟨x₀, hx₀_fr, rfl⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Set.Icc_infinite hlt (himg_fin.subset (hord.out hx_im hx₀_im))
    · exact Set.Icc_infinite hgt (himg_fin.subset (hord.out hx₀_im hx_im))
  let R : ℝ := Real.sqrt s₀
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg s₀
  have hR_sq : R ^ 2 = s₀ := Real.sq_sqrt (vecNormSq_nonneg (x₀ - a))
  -- Step 2: Prove `R > 0` by exiting `Ω` along a ray from `a` through a point `x₁ ∈ Ω \ {a}`.
  have hR_pos : 0 < R := by
    let e0 : Fin n → ℝ := Pi.single ⟨0, by omega⟩ 1
    have he0_norm : ‖e0‖ = 1 := by
      rw [Pi.norm_def]
      have hsup : (Finset.univ.sup fun i : Fin n => ‖e0 i‖₊) = 1 := by
        apply le_antisymm
        · refine Finset.sup_le fun i _ => ?_
          by_cases hi : i = ⟨0, by omega⟩
          · subst hi; simp [e0]
          · simp [e0, Pi.single_eq_of_ne hi]
        · have hle := Finset.le_sup (f := fun i : Fin n => ‖e0 i‖₊) (Finset.mem_univ ⟨0, by omega⟩)
          simpa [e0] using hle
      simp [hsup]
    have hex_ne : ∃ x₁ ∈ Ω, x₁ ≠ a := by
      obtain ⟨y, hyΩ⟩ := hΩ_ne
      by_cases hya : y = a
      · subst hya
        obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hΩ_open y hyΩ
        refine ⟨y + (ε / 2) • e0, hball ?_, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he0_norm,
            mul_one, Real.norm_eq_abs, abs_of_pos (half_pos hε_pos)]
          linarith
        · intro h
          have h0 : (ε / 2) • e0 = 0 := add_left_cancel (h.trans (add_zero y).symm)
          have h00 := congr_fun h0 ⟨0, by omega⟩
          simp [e0] at h00
          linarith
      · exact ⟨y, hyΩ, hya⟩
    obtain ⟨x₁, hx₁_mem, hx₁_ne⟩ := hex_ne
    let v : Fin n → ℝ := x₁ - a
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr hx₁_ne
    have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ a + t • v ∈ Ω}
    have hS_ne : S.Nonempty := ⟨1, zero_le_one, by simpa [v] using hx₁_mem⟩
    have hS_bdd : BddAbove S := by
      obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall a).mp hΩ_bdd
      refine ⟨M / ‖v‖, fun t ht => ?_⟩
      have hdist : ‖(a + t • v) - a‖ ≤ M := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hM ht.2
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at hdist
      exact (le_div_iff₀ hv_norm_pos).mpr hdist
    let tStar : ℝ := sSup S
    have htStar_ge : 1 ≤ tStar := le_csSup hS_bdd ⟨zero_le_one, by simpa [v] using hx₁_mem⟩
    have htStar_pos : 0 < tStar := by linarith
    let y : Fin n → ℝ := a + tStar • v
    have hy_cl : y ∈ closure Ω := by
      rw [Metric.mem_closure_iff]
      intro ε hε_pos
      have hlt : tStar - ε / (2 * ‖v‖) < tStar := by
        have : 0 < ε / (2 * ‖v‖) := by positivity
        linarith
      obtain ⟨t, htS, ht_gt⟩ := exists_lt_of_lt_csSup hS_ne hlt
      have ht_le : t ≤ tStar := le_csSup hS_bdd htS
      refine ⟨a + t • v, htS.2, ?_⟩
      rw [dist_eq_norm]
      have hsub : y - (a + t • v) = (tStar - t) • v := by
        dsimp [y]; rw [sub_smul]; abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      have hdiff_lt : tStar - t < ε / (2 * ‖v‖) := by linarith
      calc (tStar - t) * ‖v‖ < (ε / (2 * ‖v‖)) * ‖v‖ :=
            mul_lt_mul_of_pos_right hdiff_lt hv_norm_pos
        _ = ε / 2 := by field_simp
        _ < ε := half_lt_self hε_pos
    have hy_not_Ω : y ∉ Ω := by
      intro hyΩ
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hΩ_open y hyΩ
      let t' : ℝ := tStar + δ / (2 * ‖v‖)
      have ht'_gt : tStar < t' := by
        have : 0 < δ / (2 * ‖v‖) := by positivity
        linarith
      have ht'_mem : t' ∈ S := by
        refine ⟨by linarith, hball ?_⟩
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : (a + t' • v) - y = (δ / (2 * ‖v‖)) • v := by
          dsimp [y, t']; rw [add_smul]; abel
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < δ / (2 * ‖v‖))]
        calc (δ / (2 * ‖v‖)) * ‖v‖ = δ / 2 := by field_simp
          _ < δ := half_lt_self hδ_pos
      exact absurd (le_csSup hS_bdd ht'_mem) (not_le_of_gt ht'_gt)
    have hy_fr : y ∈ frontier Ω := ⟨hy_cl, by rwa [hΩ_open.interior_eq]⟩
    have hfy : f y = R ^ 2 := by rw [hR_sq]; exact hconst y hy_fr
    have hfy_pos : 0 < f y := by
      dsimp [f, y]
      rw [add_sub_cancel_left, vecNormSq_smul]
      exact mul_pos (sq_pos_of_pos htStar_pos) (vecNormSq_pos_of_ne_zero hv_ne)
    rw [hfy] at hfy_pos
    exact lt_of_le_of_ne hR_nonneg fun h0 => by rw [← h0, zero_pow two_ne_zero] at hfy_pos; exact lt_irrefl 0 hfy_pos
  -- Step 3: Exterior and interior of the sphere miss `frontier Ω` and are connected.
  let B : Set (Fin n → ℝ) := {x : Fin n → ℝ | vecNormSq (x - a) < R ^ 2}
  let E : Set (Fin n → ℝ) := {x : Fin n → ℝ | R ^ 2 < vecNormSq (x - a)}
  have hE_disj_fr : Disjoint E (frontier Ω) := by
    rw [Set.disjoint_left]
    intro x hxE hxfr
    have hfx : f x = R ^ 2 := by rw [hR_sq]; exact hconst x hxfr
    change R ^ 2 < f x at hxE
    rw [hfx] at hxE
    exact lt_irrefl _ hxE
  have hB_disj_fr : Disjoint B (frontier Ω) := by
    rw [Set.disjoint_left]
    intro x hxB hxfr
    have hfx : f x = R ^ 2 := by rw [hR_sq]; exact hconst x hxfr
    change f x < R ^ 2 at hxB
    rw [hfx] at hxB
    exact lt_irrefl _ hxB
  -- Boundedness excludes `E`.
  have hE_disj_Ω : Disjoint E Ω := by
    rcases preconnected_subset_or_disjoint_of_disjoint_frontier hΩ_open
      (isPreconnected_exterior_euclid hn a hR_pos) hE_disj_fr with hE_sub | hE_disj
    · exfalso
      obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall a).mp hΩ_bdd
      let e0 : Fin n → ℝ := Pi.single ⟨0, by omega⟩ 1
      let t : ℝ := max (R + 1) (|M| + 1)
      have ht_pos : 0 < t := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have ht_gt_R : R < t := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have ht_gt_M : M < t := lt_of_lt_of_le (lt_of_le_of_lt (le_abs_self M) (by linarith))
        (le_max_right _ _)
      let z : Fin n → ℝ := a + t • e0
      have hzE : z ∈ E := by
        change R ^ 2 < vecNormSq ((a + t • e0) - a)
        rw [add_sub_cancel_left, vecNormSq_smul, vecNormSq_single, mul_one]
        nlinarith
      have hzM : ‖z - a‖ ≤ M := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hM (hE_sub hzE)
      have hznorm : ‖z - a‖ = t := by
        dsimp [z]
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
        have he0 : ‖e0‖ = 1 := by
          rw [Pi.norm_def]
          have hsup : (Finset.univ.sup fun i : Fin n => ‖e0 i‖₊) = 1 := by
            apply le_antisymm
            · refine Finset.sup_le fun i _ => ?_
              by_cases hi : i = ⟨0, by omega⟩
              · subst hi; simp [e0]
              · simp [e0, Pi.single_eq_of_ne hi]
            · simpa [e0] using Finset.le_sup (f := fun i : Fin n => ‖e0 i‖₊)
                (Finset.mem_univ ⟨0, by omega⟩)
          simp [hsup]
        rw [he0, mul_one]
      linarith
    · exact hE_disj
  -- Openness excludes the sphere `{f x = R²}`, so `Ω ⊆ B`.
  have hΩ_sub_B : Ω ⊆ B := by
    intro x hxΩ
    change vecNormSq (x - a) < R ^ 2
    by_contra hge
    push Not at hge
    rcases lt_or_eq_of_le hge with hgt | heq
    · exact Set.disjoint_left.mp hE_disj_Ω hgt hxΩ
    · obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hΩ_open x hxΩ
      have hx_ne : x - a ≠ 0 := by
        intro h0
        rw [h0, vecNormSq_zero] at heq
        linarith [sq_pos_of_pos hR_pos]
      have hnorm_pos : 0 < ‖x - a‖ := norm_pos_iff.mpr hx_ne
      let ε : ℝ := δ / (2 * ‖x - a‖)
      have hε_pos : 0 < ε := by positivity
      let z : Fin n → ℝ := x + ε • (x - a)
      have hzΩ : z ∈ Ω := by
        refine hball ?_
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : z - x = ε • (x - a) := by dsimp [z]; abel
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
        calc ε * ‖x - a‖ = δ / 2 := by dsimp [ε]; field_simp
          _ < δ := half_lt_self hδ_pos
      have hzE : z ∈ E := by
        change R ^ 2 < vecNormSq (z - a)
        have hsub : z - a = (1 + ε) • (x - a) := by
          dsimp [z]; rw [add_smul, one_smul]; abel
        rw [hsub, vecNormSq_smul, ← heq]
        have h1 : 1 < (1 + ε) ^ 2 := by nlinarith
        nlinarith [sq_pos_of_pos hR_pos]
      exact Set.disjoint_left.mp hE_disj_Ω hzE hzΩ
  -- Nonemptiness of `Ω ⊆ B` forces `B ⊆ Ω`.
  have hB_sub_Ω : B ⊆ Ω := by
    rcases preconnected_subset_or_disjoint_of_disjoint_frontier hΩ_open
      (isPreconnected_openBall_euclid a) hB_disj_fr with hsub | hdisj
    · exact hsub
    · exfalso
      obtain ⟨y, hyΩ⟩ := hΩ_ne
      exact Set.disjoint_left.mp hdisj (hΩ_sub_B hyΩ) hyΩ
  refine ⟨R, hR_pos, Set.Subset.antisymm hΩ_sub_B hB_sub_Ω⟩

/-! ### Radiality of an orthogonally invariant polynomial on a ball -/

/-- Householder reflection: for any unit vector `u ∈ ℝⁿ` (`n ≥ 1`), there is an orthogonal matrix
`Q` (`Q * Qᵀ = 1`) mapping `e₀` to `u`. -/
lemma householder_orth_map_e0 {n : ℕ} [NeZero n] {u : Fin n → ℝ} (hu : vecNormSq u = 1) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, Q * Qᵀ = 1 ∧ Q.mulVec (Pi.single 0 1) = u := by
  let e0 : Fin n → ℝ := Pi.single 0 1
  by_cases hue : u = e0
  · refine ⟨1, by simp, by rw [Matrix.one_mulVec, hue]⟩
  · let v : Fin n → ℝ := u - e0
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr hue
    have hv_pos : 0 < vecNormSq v := vecNormSq_pos_of_ne_zero hv_ne
    have hv_ne0 : vecNormSq v ≠ 0 := ne_of_gt hv_pos
    let Q : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun i j => (if i = j then (1 : ℝ) else 0) - (2 / vecNormSq v) * v i * v j
    have hQ_sym : Qᵀ = Q := by
      ext i j; simp only [Q, Matrix.transpose_apply, Matrix.of_apply, eq_comm]; ring
    have hQ_sq : Q * Q = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hterm : ∀ k : Fin n,
          Q i k * Q k j =
            (if i = k then (if k = j then (1 : ℝ) else 0) else 0)
            - (if i = k then (2 / vecNormSq v) * v k * v j else 0)
            - (if k = j then (2 / vecNormSq v) * v i * v k else 0)
            + (4 / vecNormSq v ^ 2) * v i * v j * v k ^ 2 := by
        intro k
        simp only [Q, Matrix.of_apply]
        split_ifs <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hs1 : (∑ k : Fin n, if i = k then (if k = j then (1 : ℝ) else 0) else 0) =
          if i = j then 1 else 0 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [Ne.symm hki]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ i))
      have hs2 : (∑ k : Fin n, if i = k then (2 / vecNormSq v) * v k * v j else 0) =
          (2 / vecNormSq v) * v i * v j := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [Ne.symm hki]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ i))
      have hs3 : (∑ k : Fin n, if k = j then (2 / vecNormSq v) * v i * v k else 0) =
          (2 / vecNormSq v) * v i * v j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [hkj]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ j))
      have hs4 : (∑ k : Fin n, (4 / vecNormSq v ^ 2) * v i * v j * v k ^ 2) =
          (4 / vecNormSq v) * v i * v j := by
        rw [← Finset.mul_sum]
        change (4 / vecNormSq v ^ 2) * v i * v j * vecNormSq v = (4 / vecNormSq v) * v i * v j
        field_simp
      rw [hs1, hs2, hs3, hs4]
      ring
    have hQe0 : Q.mulVec e0 = u := by
      have hv_norm : vecNormSq v = -2 * v 0 := by
        dsimp [v]
        rw [vecNormSq_sub, hu, vecNormSq_single, vecDot_single_right]
        simp [e0]; ring
      ext i
      rw [Matrix.mulVec_single_one, Matrix.col_apply]
      simp only [Q, Matrix.of_apply]
      have hfrac : (2 / vecNormSq v) * v i * v 0 = -v i := by
        rw [hv_norm]
        have hv0_ne : v 0 ≠ 0 := by intro h0; rw [h0, mul_zero] at hv_norm; exact hv_ne0 hv_norm
        field_simp
      rw [hfrac]
      dsimp [v, e0]
      simp only [Pi.single_apply]
      split_ifs <;> ring
    exact ⟨Q, by rw [hQ_sym, hQ_sq], hQe0⟩

/-- Every even univariate real polynomial `q` (`q(-X) = q(X)`) is of the form `P(X²)`. -/
lemma even_polynomial_eq_comp_X_sq {q : Polynomial ℝ}
    (heven : q.comp (-Polynomial.X) = q) :
    ∃ P : Polynomial ℝ, q = P.comp (Polynomial.X ^ 2) := by
  have hcoeff_neg : ∀ (p : Polynomial ℝ) (k : ℕ),
      (p.comp (-Polynomial.X)).coeff k = (-1) ^ k * p.coeff k := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
        intro k
        rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, h₁ k, h₂ k, mul_add]
    | monomial m c =>
        intro k
        conv_lhs =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
            Polynomial.pow_comp, Polynomial.X_comp, show (-Polynomial.X : Polynomial ℝ) =
              Polynomial.C (-1) * Polynomial.X by simp, mul_pow, ← mul_assoc, ← map_pow,
            ← map_mul, Polynomial.C_mul_X_pow_eq_monomial]
        simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
        split_ifs with h
        · subst h; ring
        · ring
  have hodd : ∀ k : ℕ, Odd k → q.coeff k = 0 := by
    intro k ⟨m, hm⟩
    subst hm
    have hc := congr_arg (fun r : Polynomial ℝ => r.coeff (2 * m + 1)) heven
    rw [hcoeff_neg q (2 * m + 1), pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one,
      neg_one_mul] at hc
    linarith
  let P : Polynomial ℝ :=
    ∑ m ∈ Finset.range (q.natDegree / 2 + 1), Polynomial.monomial m (q.coeff (2 * m))
  refine ⟨P, ?_⟩
  ext k
  have hP_comp : P.comp (Polynomial.X ^ 2) =
      ∑ m ∈ Finset.range (q.natDegree / 2 + 1), Polynomial.monomial (2 * m) (q.coeff (2 * m)) := by
    dsimp [P]
    rw [Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, mul_comm 2 m,
      Polynomial.C_mul_X_pow_eq_monomial]
  have hsum_coeff : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℝ) (k : ℕ),
      (∑ m ∈ s, f m).coeff k = ∑ m ∈ s, (f m).coeff k := by
    intro s f k
    exact map_sum (Polynomial.lcoeff ℝ k) f s
  rw [hP_comp, hsum_coeff]
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | hodd_k
  · have hm2 : k = 2 * m := by omega
    rw [hm2]
    by_cases hlt : m < q.natDegree / 2 + 1
    · rw [Finset.sum_eq_single m]
      · simp
      · intro j _ hjm
        have hne : 2 * j ≠ 2 * m := by omega
        simp [Polynomial.coeff_monomial, hne]
      · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr hlt))
    · have hgt : q.natDegree < 2 * m := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Finset.sum_eq_zero]
      intro j hj
      have hjlt : j < q.natDegree / 2 + 1 := Finset.mem_range.mp hj
      have hne : 2 * j ≠ 2 * m := by omega
      simp [Polynomial.coeff_monomial, hne]
  · rw [hodd k hodd_k, Finset.sum_eq_zero]
    intro j _
    rcases hodd_k with ⟨m, hm⟩
    have hne : 2 * j ≠ k := by omega
    simp [Polynomial.coeff_monomial, hne]

/-- A real multivariate polynomial vanishing on an open cube `(-δ, δ)ⁿ` (`δ > 0`) is zero. -/
private lemma mvPolynomial_eq_zero_of_eval_cube_zero :
    ∀ {n : ℕ} {δ : ℝ} (_ : 0 < δ) {F : MvPolynomial (Fin n) ℝ},
      (∀ y : Fin n → ℝ, (∀ i : Fin n, |y i| < δ) → MvPolynomial.eval y F = 0) →
      F = 0
  | 0, _, _, F, hzero => by
      have h0 : MvPolynomial.eval (0 : Fin 0 → ℝ) F = 0 :=
        hzero 0 fun i => Fin.elim0 i
      have hC : F = C (F.coeff 0) := by
        ext d
        have hd : d = 0 := Subsingleton.elim d 0
        subst hd; simp
      rw [hC, eval_C] at h0
      rw [hC, h0, map_zero]
  | n + 1, δ, hδ, F, hzero => by
      let P : Polynomial (MvPolynomial (Fin n) ℝ) := MvPolynomial.finSuccEquiv ℝ n F
      have hP0 : P = 0 := by
        rw [AddMonoidAlgebra.ext_iff, DFunLike.ext_iff]
        intro k
        change P.coeff k = 0
        refine mvPolynomial_eq_zero_of_eval_cube_zero hδ fun y' hy' => ?_
        let p_y : Polynomial ℝ := Polynomial.map (MvPolynomial.eval y') P
        have hpy_zero : p_y = 0 := by
          refine Polynomial.eq_zero_of_infinite_isRoot p_y ?_
          refine (Set.Ioo_infinite (by linarith : -δ < δ)).mono ?_
          intro t ht
          change Polynomial.eval t (Polynomial.map (MvPolynomial.eval y') P) = 0
          rw [← MvPolynomial.eval_eq_eval_mv_eval' y' t F]
          refine hzero (Fin.cons t y') fun i => ?_
          refine Fin.cases ?_ ?_ i
          · simpa [abs_lt] using ht
          · intro j; simpa using hy' j
        have hc := congr_arg (fun r : Polynomial ℝ => r.coeff k) hpy_zero
        simpa [p_y] using hc
      exact (MvPolynomial.finSuccEquiv ℝ n).injective (by simpa [P] using hP0)

/-- A real multivariate polynomial vanishing on an open Euclidean ball `{|y|² < R²}` (`R > 0`) is
identically zero. -/
lemma mvPolynomial_eq_zero_of_eval_ball_zero {n : ℕ} {R : ℝ} (hR : 0 < R)
    {F : MvPolynomial (Fin n) ℝ}
    (hzero : ∀ y : Fin n → ℝ, ∑ i : Fin n, y i ^ 2 < R ^ 2 → MvPolynomial.eval y F = 0) :
    F = 0 := by
  let δ : ℝ := R / ((n : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  refine mvPolynomial_eq_zero_of_eval_cube_zero hδ fun y hy => hzero y ?_
  have hterm : ∀ i : Fin n, y i ^ 2 ≤ δ ^ 2 := by
    intro i
    have hi : |y i| < δ := hy i
    have hsq : |y i| ^ 2 ≤ δ ^ 2 := sq_le_sq' (by linarith [abs_nonneg (y i)]) (le_of_lt hi)
    rwa [sq_abs] at hsq
  have hsum : ∑ i : Fin n, y i ^ 2 ≤ (n : ℝ) * δ ^ 2 := by
    calc ∑ i : Fin n, y i ^ 2 ≤ ∑ _ : Fin n, δ ^ 2 := Finset.sum_le_sum fun i _ => hterm i
      _ = (n : ℝ) * δ ^ 2 := by simp
  have hlt : (n : ℝ) * δ ^ 2 < R ^ 2 := by
    dsimp [δ]
    have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
    rw [div_pow, ← mul_div_assoc, div_lt_iff₀ hpos]
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hlt1 : (n : ℝ) < ((n : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith [sq_pos_of_pos hR]
  exact lt_of_le_of_lt hsum hlt

/-- **Completion of Theorem C (`theoremC_rhs_is_radial`)**: Let `n ≥ 2`, `a ∈ ℝⁿ`, `R > 0`, and
`f ∈ ℝ[x₁,…,xₙ]`. If `f` is invariant under all orthogonal transformations about `a` on the open
ball `B_R(a)`, then `f = P(∑ i, (X i - C (a i))²)` for some univariate polynomial `P ∈ ℝ[t]`. -/
theorem theoremC_rhs_is_radial {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) {R : ℝ} (hR : 0 < R)
    (f : MvPolynomial (Fin n) ℝ)
    (hinv : ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q * Qᵀ = 1 →
      ∀ x : Fin n → ℝ, ∑ i : Fin n, (x i - a i) ^ 2 < R ^ 2 →
      MvPolynomial.eval (a + Q.mulVec (x - a)) f = MvPolynomial.eval x f) :
    ∃ P : Polynomial ℝ, f = Polynomial.aeval (∑ i : Fin n, (X i - C (a i)) ^ 2) P := by
  have : NeZero n := ⟨by omega⟩
  -- Step 1: Translate `f` to `g(y) = f(y + a)`.
  let g : MvPolynomial (Fin n) ℝ := MvPolynomial.aeval (fun i : Fin n => X i + C (a i)) f
  have hg_eval : ∀ y : Fin n → ℝ, MvPolynomial.eval y g = MvPolynomial.eval (a + y) f := by
    intro y
    dsimp [g]
    have hcomp : (MvPolynomial.eval y).comp
        (MvPolynomial.aeval (fun i : Fin n => X i + C (a i))).toRingHom =
        MvPolynomial.eval (a + y) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro i; simp [add_comm]
    exact RingHom.congr_fun hcomp f
  have hg_inv : ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q * Qᵀ = 1 →
      ∀ y : Fin n → ℝ, vecNormSq y < R ^ 2 →
      MvPolynomial.eval (Q.mulVec y) g = MvPolynomial.eval y g := by
    intro Q hQ y hy
    rw [hg_eval, hg_eval]
    have hy' : ∑ i : Fin n, ((a + y) i - a i) ^ 2 < R ^ 2 := by
      simpa [vecNormSq] using hy
    simpa using hinv Q hQ (a + y) hy'
  -- Step 2: Restrict `g` to the line `t • e₀` and verify it is an even polynomial.
  let e0 : Fin n → ℝ := Pi.single 0 1
  let q : Polynomial ℝ :=
    MvPolynomial.aeval (fun i : Fin n => if i = 0 then Polynomial.X else 0) g
  have hq_eval : ∀ t : ℝ, q.eval t = MvPolynomial.eval (t • e0) g := by
    intro t
    dsimp [q]
    rw [MvPolynomial.aeval_eq_eval₂Hom]
    change Polynomial.eval t (MvPolynomial.eval₂Hom Polynomial.C
      (fun i : Fin n => if i = 0 then Polynomial.X else 0) g) = _
    have hcomp : (Polynomial.evalRingHom t).comp
        (MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin n => if i = 0 then Polynomial.X else 0)) =
        MvPolynomial.eval (t • e0) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro i
        simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', Polynomial.coe_evalRingHom,
          MvPolynomial.eval_X, Pi.smul_apply, smul_eq_mul, e0, Pi.single_apply]
        split_ifs <;> simp
    exact RingHom.congr_fun hcomp g
  have hq_even : q.comp (-Polynomial.X) = q := by
    apply sub_eq_zero.mp
    refine Polynomial.eq_zero_of_infinite_isRoot (q.comp (-Polynomial.X) - q) ?_
    refine (Set.Ioo_infinite (by linarith : -R < R)).mono ?_
    intro t ht
    change Polynomial.eval t (q.comp (-Polynomial.X) - q) = 0
    rw [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X,
      hq_eval (-t), hq_eval t]
    have ht_sq : vecNormSq (t • e0) < R ^ 2 := by
      rw [vecNormSq_smul, vecNormSq_single, mul_one]
      have habs : |t| < R := abs_lt.mpr ht
      have hsq := sq_lt_sq' (by linarith [abs_nonneg t]) habs
      rwa [sq_abs] at hsq
    have hneg_orth : (-1 : Matrix (Fin n) (Fin n) ℝ) * (-1)ᵀ = 1 := by simp
    have hneg_vec : (-1 : Matrix (Fin n) (Fin n) ℝ).mulVec (t • e0) = (-t) • e0 := by
      rw [Matrix.neg_mulVec, Matrix.one_mulVec, neg_smul]
    have heq := hg_inv (-1) hneg_orth (t • e0) ht_sq
    rw [hneg_vec] at heq
    exact sub_eq_zero.mpr heq
  -- Step 3: Write `q = P(X²)` and show `g = P(∑ Xᵢ²)` on `B_R(0)`, hence everywhere.
  obtain ⟨P, hP_eq⟩ := even_polynomial_eq_comp_X_sq hq_even
  let rad0 : MvPolynomial (Fin n) ℝ := ∑ i : Fin n, X i ^ 2
  have hg_eq : g = Polynomial.aeval rad0 P := by
    apply sub_eq_zero.mp
    refine mvPolynomial_eq_zero_of_eval_ball_zero hR fun y hy => ?_
    rw [map_sub]
    apply sub_eq_zero.mpr
    have hrhs : MvPolynomial.eval y (Polynomial.aeval rad0 P) = P.eval (vecNormSq y) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range,
        map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [rad0, vecNormSq]
    rw [hrhs]
    by_cases hy0 : y = 0
    · subst hy0
      have h0 := hq_eval 0
      rw [hP_eq, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, zero_pow two_ne_zero,
        zero_smul] at h0
      rw [vecNormSq_zero, h0]
    · let r : ℝ := Real.sqrt (vecNormSq y)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (vecNormSq_pos_of_ne_zero hy0)
      have hr_sq : r ^ 2 = vecNormSq y := Real.sq_sqrt (vecNormSq_nonneg y)
      let u : Fin n → ℝ := r⁻¹ • y
      have hu_unit : vecNormSq u = 1 := by
        rw [vecNormSq_smul, inv_pow, hr_sq, inv_mul_cancel₀ (ne_of_gt (vecNormSq_pos_of_ne_zero hy0))]
      obtain ⟨Q, hQ, hQe0⟩ := householder_orth_map_e0 hu_unit
      have hQr : Q.mulVec (r • e0) = y := by
        rw [Matrix.mulVec_smul, hQe0]
        simp [u, smul_smul, mul_inv_cancel₀ (ne_of_gt hr_pos)]
      have hre0_ball : vecNormSq (r • e0) < R ^ 2 := by
        rw [vecNormSq_smul, vecNormSq_single, mul_one, hr_sq]
        exact hy
      calc MvPolynomial.eval y g
          = MvPolynomial.eval (Q.mulVec (r • e0)) g := by rw [hQr]
        _ = MvPolynomial.eval (r • e0) g := hg_inv Q hQ (r • e0) hre0_ball
        _ = q.eval r := (hq_eval r).symm
        _ = P.eval (r ^ 2) := by rw [hP_eq, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X]
        _ = P.eval (vecNormSq y) := by rw [hr_sq]
  -- Step 4: Translate back to `f`.
  refine ⟨P, ?_⟩
  let τ : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
    MvPolynomial.aeval (fun i : Fin n => X i - C (a i))
  have hτg : τ g = f := by
    dsimp [τ, g]
    have hid : (MvPolynomial.aeval (fun i : Fin n => X i - C (a i))).comp
        (MvPolynomial.aeval (fun i : Fin n => X i + C (a i))) =
        AlgHom.id ℝ (MvPolynomial (Fin n) ℝ) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp
    exact AlgHom.congr_fun hid f
  have hτrad : τ rad0 = ∑ i : Fin n, (X i - C (a i)) ^ 2 := by
    simp [τ, rad0, map_sum, map_pow]
  have hcomp := congr_arg τ hg_eq
  rw [hτg] at hcomp
  rw [hcomp]
  have hP_map : τ (Polynomial.aeval rad0 P) = Polynomial.aeval (τ rad0) P := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
      Polynomial.eval₂_eq_sum_range, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  rw [hP_map, hτrad]

end CompletionOfTheoremC

end PHarmonicPoly.TheoremCFull
