import LewisContact
import PHarmonicPoly.WeakPHarmonic
import PHarmonicPoly.TheoremB
import PHarmonicPoly.TheoremCSetup
import PHarmonicPoly.TheoremCSmooth
import PHarmonicPoly.TheoremCLines
import PHarmonicPoly.TheoremCFull
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Theorem C (`avybc:thmc`) — Complete Unconditional Assembly

This module wires together all six verified components (`WeakPHarmonic`, `TheoremB`,
`TheoremCSetup`, `TheoremCSmooth`, `TheoremCLines`, `TheoremCFull`) and `LewisContact`
(Theorem A) to prove **Theorem C** (`avybc:thmc`) of `AVY_Dec20.tex` unconditionally:

* `theoremC_solution_radial`: every real polynomial weak solution `u` of
  `-div(|∇u|^{p-2} ∇u) = f` in a bounded domain `Ω ⊂ ℝⁿ` (`n ≥ 2`, connected `∂Ω`) with `u = 0`
  on `∂Ω`, `f > 0` in `Ω`, and `1 < p`, `p ≠ 2`, forces `Ω = B_R(a)`, `f(x) = P(|x - a|²)`,
  `p = 2k / (2k - 1)` (`k ≥ 2`), and `u(x) = U(|x - a|²)`.
* `theoremC_iff`: full if-and-only-if statement of Theorem C (`avybc:thmc`), combining the
  forward direction with the explicit converse polynomial construction.
* `theoremC_unique_on_ball`: uniqueness of real polynomial weak solutions of the `p`-Poisson
  Dirichlet problem on any Euclidean ball `B_R(a)` (`n ≥ 1`, `1 < p`) via smooth radial cutoff
  approximation, dominated convergence, and strict monotonicity of `ξ ↦ |ξ|^{p-2} ξ`.
-/

noncomputable section

open scoped BigOperators Matrix Topology ContDiff
open MvPolynomial LewisContact Filter Set MeasureTheory

namespace PHarmonicPoly.TheoremC

/-! ## Section 1: Euclidean Balls, Affine Orthogonal Maps, and Polynomial Helpers -/

section BasicHelpers

private lemma orth_transpose_mul_self {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q * Qᵀ = 1) :
    Qᵀ * Q = 1 :=
  TheoremCFull.orth_transpose_mul_self' hQ

private lemma isOpen_euclidBall {n : ℕ} (a : Fin n → ℝ) (R : ℝ) :
    IsOpen {x : Fin n → ℝ | ∑ i : Fin n, (x i - a i) ^ 2 < R ^ 2} := by
  have hcont : Continuous (fun x : Fin n → ℝ => ∑ i : Fin n, (x i - a i) ^ 2) :=
    continuous_finsetSum Finset.univ fun i _ => ((continuous_apply i).sub continuous_const).pow 2
  exact isOpen_lt hcont continuous_const

private lemma isBounded_euclidBall {n : ℕ} (a : Fin n → ℝ) {R : ℝ} (hR : 0 < R) :
    Bornology.IsBounded {x : Fin n → ℝ | ∑ i : Fin n, (x i - a i) ^ 2 < R ^ 2} := by
  rw [Metric.isBounded_iff_subset_closedBall a]
  refine ⟨R, fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hR.le]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs]
  have hsq : (x i - a i) ^ 2 ≤ R ^ 2 :=
    le_trans (Finset.single_le_sum (fun j _ => sq_nonneg (x j - a j)) (Finset.mem_univ i))
      (le_of_lt hx)
  nlinarith [sq_abs (x i - a i), abs_nonneg (x i - a i)]

private lemma mem_frontier_euclidBall_iff {n : ℕ} (a : Fin n → ℝ) {R : ℝ} (hR : 0 < R)
    (x : Fin n → ℝ) :
    x ∈ frontier {y : Fin n → ℝ | ∑ i : Fin n, (y i - a i) ^ 2 < R ^ 2} ↔
      ∑ i : Fin n, (x i - a i) ^ 2 = R ^ 2 := by
  let B : Set (Fin n → ℝ) := {y : Fin n → ℝ | ∑ i : Fin n, (y i - a i) ^ 2 < R ^ 2}
  have hB_open : IsOpen B := isOpen_euclidBall a R
  have hcont : Continuous (fun y : Fin n → ℝ => ∑ i : Fin n, (y i - a i) ^ 2) :=
    continuous_finsetSum Finset.univ fun i _ => ((continuous_apply i).sub continuous_const).pow 2
  constructor
  · intro hx
    have hcl : x ∈ closure B := hx.1
    have hnot : x ∉ B := by
      have := hx.2
      rwa [hB_open.interior_eq] at this
    have hle : ∑ i : Fin n, (x i - a i) ^ 2 ≤ R ^ 2 := by
      have hsub : B ⊆ {y : Fin n → ℝ | ∑ i : Fin n, (y i - a i) ^ 2 ≤ R ^ 2} :=
        fun y (hy : ∑ i : Fin n, (y i - a i) ^ 2 < R ^ 2) =>
          show ∑ i : Fin n, (y i - a i) ^ 2 ≤ R ^ 2 from le_of_lt hy
      have hclosed : IsClosed {y : Fin n → ℝ | ∑ i : Fin n, (y i - a i) ^ 2 ≤ R ^ 2} :=
        isClosed_le hcont continuous_const
      exact closure_minimal hsub hclosed hcl
    have hge : R ^ 2 ≤ ∑ i : Fin n, (x i - a i) ^ 2 := not_lt.mp hnot
    exact le_antisymm hle hge
  · intro heq
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closure_iff]
      intro ε hε
      let t : ℝ := max (1 / 2 : ℝ) (1 - ε / (2 * (‖x - a‖ + 1)))
      have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have ht_lt1 : t < 1 := by
        refine max_lt (by norm_num) ?_
        have hpos : 0 < ε / (2 * (‖x - a‖ + 1)) := by positivity
        linarith
      let y : Fin n → ℝ := a + t • (x - a)
      refine ⟨y, ?_, ?_⟩
      · change ∑ i : Fin n, (y i - a i) ^ 2 < R ^ 2
        have hy_sub : ∀ i : Fin n, (y i - a i) ^ 2 = t ^ 2 * (x i - a i) ^ 2 := by
          intro i
          simp only [y, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          ring
        simp_rw [hy_sub, ← Finset.mul_sum, heq]
        have ht2 : t ^ 2 < 1 := by nlinarith
        nlinarith [sq_pos_of_pos hR]
      · rw [dist_eq_norm]
        have hxy : x - y = (1 - t) • (x - a) := by
          ext i
          simp only [y, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [hxy, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht_lt1)]
        have h1t : 1 - t ≤ ε / (2 * (‖x - a‖ + 1)) := by
          have : 1 - ε / (2 * (‖x - a‖ + 1)) ≤ t := le_max_right _ _
          linarith
        calc (1 - t) * ‖x - a‖
            ≤ (ε / (2 * (‖x - a‖ + 1))) * ‖x - a‖ :=
              mul_le_mul_of_nonneg_right h1t (norm_nonneg _)
          _ < (ε / (2 * (‖x - a‖ + 1))) * (‖x - a‖ + 1) := by
              exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
          _ = ε / 2 := by
              have hne : ‖x - a‖ + 1 ≠ 0 := by positivity
              field_simp [hne]
          _ < ε := half_lt_self hε
    · rw [hB_open.interior_eq]
      change ¬ (∑ i : Fin n, (x i - a i) ^ 2 < R ^ 2)
      rw [heq]
      exact lt_irrefl _

private lemma continuous_mulVec_const {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Continuous (fun v : Fin n → ℝ => A.mulVec v) := by
  refine continuous_pi fun i => ?_
  simpa [Matrix.mulVec, dotProduct] using
    continuous_finsetSum Finset.univ fun j _ => continuous_const.mul (continuous_apply j)

/-- Affine orthogonal homeomorphism `w ↦ b + Q w` on `ℝⁿ`. -/
private def affineOrthHomeo {n : ℕ} (b : Fin n → ℝ) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q * Qᵀ = 1) : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) where
  toFun w := b + Q.mulVec w
  invFun x := Qᵀ.mulVec (x - b)
  left_inv w := by
    simp only [add_sub_cancel_left, Matrix.mulVec_mulVec, orth_transpose_mul_self hQ,
      Matrix.one_mulVec]
  right_inv x := by
    simp only [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec, add_sub_cancel]
  continuous_toFun := continuous_const.add (continuous_mulVec_const Q)
  continuous_invFun := (continuous_mulVec_const Qᵀ).comp (continuous_id.sub continuous_const)

private lemma isBounded_preimage_affineOrthHomeo {n : ℕ} (b : Fin n → ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q * Qᵀ = 1) {Ω : Set (Fin n → ℝ)}
    (hΩ_bdd : Bornology.IsBounded Ω) :
    Bornology.IsBounded ((affineOrthHomeo b hQ) ⁻¹' Ω) := by
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall b).mp hΩ_bdd
  have hM_nn : 0 ≤ max M 0 := le_max_right M 0
  let C_Q : ℝ := ∑ i : Fin n, ∑ j : Fin n, |Qᵀ i j|
  have hCQ_nn : 0 ≤ C_Q :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [Metric.isBounded_iff_subset_closedBall (0 : Fin n → ℝ)]
  refine ⟨C_Q * max M 0, fun w hw => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (mul_nonneg hCQ_nn hM_nn)]
  intro i
  have hdist : ‖Q.mulVec w‖ ≤ M := by
    have hw' : b + Q.mulVec w ∈ Metric.closedBall b M := hM hw
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left] at hw'
    exact hw'
  have hdist' : ‖Q.mulVec w‖ ≤ max M 0 := le_trans hdist (le_max_left M 0)
  have hw_eq : w = Qᵀ.mulVec (Q.mulVec w) := by
    rw [Matrix.mulVec_mulVec, orth_transpose_mul_self hQ, Matrix.one_mulVec]
  conv_lhs => rw [hw_eq]
  rw [Real.norm_eq_abs]
  calc |Qᵀ.mulVec (Q.mulVec w) i|
      = |∑ j : Fin n, Qᵀ i j * (Q.mulVec w) j| := rfl
    _ ≤ ∑ j : Fin n, |Qᵀ i j * (Q.mulVec w) j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin n, |Qᵀ i j| * max M 0 := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (le_trans (norm_le_pi_norm (Q.mulVec w) j) hdist') (abs_nonneg _)
    _ = (∑ j : Fin n, |Qᵀ i j|) * max M 0 := (Finset.sum_mul _ _ _).symm
    _ ≤ C_Q * max M 0 := by
        refine mul_le_mul_of_nonneg_right ?_ hM_nn
        exact Finset.single_le_sum (f := fun a : Fin n => ∑ j : Fin n, |Qᵀ a j|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)

private lemma isConnected_frontier_preimage_affineOrthHomeo {n : ℕ} (b : Fin n → ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q * Qᵀ = 1) {Ω : Set (Fin n → ℝ)}
    (hfront_conn : IsConnected (frontier Ω)) :
    IsConnected (frontier ((affineOrthHomeo b hQ) ⁻¹' Ω)) := by
  let T := affineOrthHomeo b hQ
  rw [← T.preimage_frontier Ω]
  have himg : T ⁻¹' frontier Ω = T.symm '' frontier Ω := by
    ext w
    constructor
    · intro hw
      exact ⟨T w, hw, T.symm_apply_apply w⟩
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
  rw [himg]
  exact hfront_conn.image T.symm T.symm.continuous.continuousOn

private lemma eval_ofRealPoly_shiftPoly {n : ℕ} (b : Fin n → ℝ) (u : MvPolynomial (Fin n) ℝ)
    (ζ : Fin n → ℂ) :
    MvPolynomial.eval ζ (LewisContact.ofRealPoly (TheoremCSetup.shiftPoly b u)) =
      MvPolynomial.eval (fun i => (b i : ℂ) + ζ i) (LewisContact.ofRealPoly u) := by
  induction u using MvPolynomial.induction_on with
  | C r => simp [LewisContact.ofRealPoly]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
      simp only [map_mul, TheoremCSetup.shiftPoly_X, map_add,
        LewisContact.ofRealPoly, MvPolynomial.map_X, MvPolynomial.map_C, MvPolynomial.eval_X,
        MvPolynomial.eval_C, Complex.ofRealHom_eq_coe] at hp ⊢
      rw [hp]
      ring

private lemma eval_ofRealPoly_orthSubst {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (u : MvPolynomial (Fin n) ℝ) (ζ : Fin n → ℂ) :
    MvPolynomial.eval ζ (LewisContact.ofRealPoly (orthSubst Q u)) =
      MvPolynomial.eval ((Q.map Complex.ofRealHom).mulVec ζ) (LewisContact.ofRealPoly u) := by
  induction u using MvPolynomial.induction_on with
  | C r => simp [LewisContact.ofRealPoly]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
      simp only [map_mul, orthSubst_X, LewisContact.ofRealPoly, map_sum, MvPolynomial.map_C,
        MvPolynomial.map_X, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.mulVec, dotProduct,
        Matrix.map_apply] at hp ⊢
      rw [hp]

private lemma pLapPoly_orthSubst {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q * Qᵀ = 1)
    (p : ℝ) (u : MvPolynomial (Fin n) ℝ) :
    pLapPoly p (orthSubst Q u) = orthSubst Q (pLapPoly p u) := by
  simp only [pLapPoly, map_add, map_mul, orthSubst_C,
    gradSq_orthSubst hQ, laplacian_orthSubst hQ, infLap_orthSubst hQ]

private lemma gradSq_dvd_infLap_shift_orth {n : ℕ} (b : Fin n → ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q * Qᵀ = 1) {u : MvPolynomial (Fin n) ℝ}
    (hdvd : gradSq u ∣ infLap u) :
    gradSq (orthSubst Q (TheoremCSetup.shiftPoly b u)) ∣
      infLap (orthSubst Q (TheoremCSetup.shiftPoly b u)) := by
  rw [gradSq_orthSubst hQ, infLap_orthSubst hQ,
    TheoremCSetup.gradSq_shiftPoly, TheoremCSetup.infLap_shiftPoly]
  exact map_dvd (orthSubst Q) (map_dvd (TheoremCSetup.shiftPoly b) hdvd)

private lemma homogeneousComponent_totalDegree_ne_zero {n : ℕ} {u : MvPolynomial (Fin n) ℝ}
    (hu : u ≠ 0) :
    MvPolynomial.homogeneousComponent u.totalDegree u ≠ 0 := by
  have hne : u.support.Nonempty := MvPolynomial.support_nonempty.mpr hu
  obtain ⟨α, hα_mem, hα_eq⟩ := Finset.exists_mem_eq_sup u.support hne Finsupp.degree
  intro h0
  have hc := congr_arg (fun P : MvPolynomial (Fin n) ℝ => P.coeff α) h0
  have hdeg : α.degree = u.totalDegree := by
    change α.degree = u.support.sup Finsupp.degree
    exact hα_eq.symm
  simp only [MvPolynomial.coeff_homogeneousComponent, hdeg, ↓reduceIte] at hc
  exact (MvPolynomial.mem_support_iff.mp hα_mem) hc

end BasicHelpers

/-! ## Section 2: Hessian Matrix, Canonical Normal Spaces, and Local Chart Alignment -/

section NormalSpaceAndCharts

/-- Hessian matrix `(∂ᵢ ∂ⱼ L)(x)` of a real polynomial `L` at `x ∈ ℝⁿ`. -/
def hessMat {n : ℕ} (L : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv j L))

/-- Canonical normal space family `N_x = range (D² L(x))` of the zero set `{L = 0}`. -/
def normalSpaceOf {n : ℕ} (L : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    Submodule ℝ (Fin n → ℝ) :=
  LinearMap.range (Matrix.toLin' (hessMat L x))

private lemma hessMat_transpose {n : ℕ} (L : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    (hessMat L x)ᵀ = hessMat L x := by
  ext i j
  simp only [hessMat, Matrix.transpose_apply, Matrix.of_apply, MvPolynomial.pderiv_comm]

private lemma hessMat_orthSubst_shiftPoly {n : ℕ} (b w : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (L : MvPolynomial (Fin n) ℝ) :
    hessMat (orthSubst Q (TheoremCSetup.shiftPoly b L)) w =
      Qᵀ * hessMat L (b + Q.mulVec w) * Q := by
  ext i j
  simp only [hessMat, Matrix.of_apply]
  have hp2 : pderiv i (pderiv j (orthSubst Q (TheoremCSetup.shiftPoly b L))) =
      ∑ a : Fin n, ∑ c : Fin n,
        C (Q a i * Q c j) * orthSubst Q (TheoremCSetup.shiftPoly b (pderiv a (pderiv c L))) := by
    rw [pderiv_orthSubst, map_sum]
    calc
      ∑ c : Fin n, pderiv i (C (Q c j) * orthSubst Q (pderiv c (TheoremCSetup.shiftPoly b L)))
          = ∑ c : Fin n, ∑ a : Fin n,
              C (Q a i * Q c j) *
                orthSubst Q (TheoremCSetup.shiftPoly b (pderiv a (pderiv c L))) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [MvPolynomial.pderiv_C_mul, pderiv_orthSubst, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [TheoremCSetup.pderiv_shiftPoly, TheoremCSetup.pderiv_shiftPoly, map_mul]
            ring
      _ = ∑ a : Fin n, ∑ c : Fin n,
              C (Q a i * Q c j) *
                orthSubst Q (TheoremCSetup.shiftPoly b (pderiv a (pderiv c L))) :=
            Finset.sum_comm
  rw [hp2, map_sum]
  simp only [map_sum, map_mul, eval_C, TheoremCSetup.eval_orthSubst, TheoremCSetup.eval_shiftPoly,
    Matrix.mul_apply, Matrix.transpose_apply]
  calc
    ∑ a : Fin n, ∑ c : Fin n,
        Q a i * Q c j * MvPolynomial.eval (b + Q.mulVec w) (pderiv a (pderiv c L))
        = ∑ c : Fin n, ∑ a : Fin n,
            Q a i * MvPolynomial.eval (b + Q.mulVec w) (pderiv a (pderiv c L)) * Q c j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ c : Fin n, (∑ a : Fin n,
            Q a i * MvPolynomial.eval (b + Q.mulVec w) (pderiv a (pderiv c L))) * Q c j := by
          refine Finset.sum_congr rfl fun c _ => (Finset.sum_mul _ _ _).symm

private lemma hessMat_zero_of_radialQuad {n r : ℕ} {L_b : MvPolynomial (Fin n) ℝ} {h : ℝ}
    (hL_lead : homogeneousComponent 2 L_b = C h * radialQuad n r) :
    hessMat L_b 0 = Matrix.diagonal (fun i : Fin n => if i.val < r then 2 * h else 0) := by
  ext i j
  simp only [hessMat, Matrix.of_apply, Matrix.diagonal_apply]
  rw [TheoremCSmooth.eval_zero_hess_eq L_b i j, hL_lead, TheoremCSmooth.eval_zero_hess_radialQuad]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- At any point `b` where `L_b = orthSubst Q (shiftPoly b L)` has leading quadratic part
`h * radialQuad n r` (`h > 0`), `normalSpaceOf L b = normalSubspace hr_le Qᵀ`, and the orthogonal
projection `P_b = Q * diag(1_{i < r}) * Qᵀ` fixes every vector in `normalSpaceOf L b`. -/
private lemma normalSpaceOf_eq_normalSubspace_and_proj {n r : ℕ} (hr_le : r ≤ n)
    {b : Fin n → ℝ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q * Qᵀ = 1)
    {L : MvPolynomial (Fin n) ℝ} {h : ℝ} (hh : 0 < h)
    (hL_lead : homogeneousComponent 2 (orthSubst Q (TheoremCSetup.shiftPoly b L)) =
      C h * radialQuad n r) :
    normalSpaceOf L b = TheoremCFull.normalSubspace hr_le Qᵀ ∧
    let P_b : Matrix (Fin n) (Fin n) ℝ :=
      Q * Matrix.diagonal (fun i : Fin n => if i.val < r then (1 : ℝ) else 0) * Qᵀ
    (∀ v ∈ normalSpaceOf L b, P_b.mulVec v = v) ∧
    (∀ v : Fin n → ℝ, TheoremCFull.vecDot (P_b.mulVec v) v =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < r), (Qᵀ.mulVec v i) ^ 2) := by
  let L_b := orthSubst Q (TheoremCSetup.shiftPoly b L)
  have hH0 : hessMat L_b 0 = Matrix.diagonal (fun i : Fin n => if i.val < r then 2 * h else 0) :=
    hessMat_zero_of_radialQuad hL_lead
  have hHb_rel : hessMat L_b 0 = Qᵀ * hessMat L b * Q := by
    have := hessMat_orthSubst_shiftPoly b 0 Q L
    simpa [L_b, Matrix.mulVec_zero, add_zero] using this
  have hHb : hessMat L b = Q * hessMat L_b 0 * Qᵀ := by
    calc hessMat L b
        = (Q * Qᵀ) * hessMat L b * (Q * Qᵀ) := by rw [hQ, one_mul, mul_one]
      _ = Q * (Qᵀ * hessMat L b * Q) * Qᵀ := by simp only [mul_assoc]
      _ = Q * hessMat L_b 0 * Qᵀ := by rw [← hHb_rel]
  let D : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal (fun i : Fin n => if i.val < r then (1 : ℝ) else 0)
  let P_b : Matrix (Fin n) (Fin n) ℝ := Q * D * Qᵀ
  have hD_idem : D * D = D := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i; split_ifs <;> simp
  have hH0_eq : hessMat L_b 0 = (2 * h) • D := by
    rw [hH0]
    ext i j
    simp only [D, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  have hHb_eq : hessMat L b = (2 * h) • P_b := by
    rw [hHb, hH0_eq, Matrix.mul_smul, Matrix.smul_mul]
  have hPb_idem : P_b * P_b = P_b := by
    dsimp [P_b]
    calc (Q * D * Qᵀ) * (Q * D * Qᵀ)
        = Q * D * (Qᵀ * Q) * D * Qᵀ := by simp only [mul_assoc]
      _ = Q * (D * D) * Qᵀ := by rw [orth_transpose_mul_self hQ, mul_one]; simp only [mul_assoc]
      _ = Q * D * Qᵀ := by rw [hD_idem]
  have hN_eq : normalSpaceOf L b = TheoremCFull.normalSubspace hr_le Qᵀ := by
    ext v
    rw [normalSpaceOf, LinearMap.mem_range, TheoremCFull.mem_normalSubspace_iff]
    constructor
    · rintro ⟨w, rfl⟩
      change TheoremCFull.splitTangent hr_le (Qᵀ.mulVec ((hessMat L b).mulVec w)) = 0
      rw [hHb, Matrix.mulVec_mulVec]
      have hQ1 : Qᵀ * (Q * hessMat L_b 0 * Qᵀ) = hessMat L_b 0 * Qᵀ := by
        calc Qᵀ * (Q * hessMat L_b 0 * Qᵀ)
            = (Qᵀ * Q) * hessMat L_b 0 * Qᵀ := by simp only [mul_assoc]
          _ = hessMat L_b 0 * Qᵀ := by rw [orth_transpose_mul_self hQ, one_mul]
      rw [hQ1, ← Matrix.mulVec_mulVec, hH0]
      ext j
      simp [TheoremCFull.splitTangent, Matrix.mulVec_diagonal,
        show ¬ (r + j.val < r) by omega]
    · intro hv
      let u : Fin n → ℝ := Q.mulVec ((2 * h)⁻¹ • Qᵀ.mulVec v)
      refine ⟨u, ?_⟩
      change (hessMat L b).mulVec u = v
      rw [hHb_eq, Matrix.smul_mulVec]
      dsimp [u, P_b]
      have hP_Q : (Q * D * Qᵀ) * Q = Q * D := by
        calc (Q * D * Qᵀ) * Q
            = Q * D * (Qᵀ * Q) := by simp only [mul_assoc]
          _ = Q * D := by rw [orth_transpose_mul_self hQ, mul_one]
      rw [Matrix.mulVec_mulVec, hP_Q, ← Matrix.mulVec_mulVec]
      have hDv : D.mulVec (Qᵀ.mulVec v) = Qᵀ.mulVec v := by
        ext i
        simp only [D, Matrix.mulVec_diagonal]
        by_cases hi : i.val < r
        · simp [hi]
        · simp only [hi, ↓reduceIte, zero_mul]
          have hj := congr_fun hv ⟨i.val - r, by omega⟩
          simp only [TheoremCFull.splitTangent, Pi.zero_apply] at hj
          have hidx : (⟨r + (i.val - r), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
          rw [hidx] at hj
          exact hj.symm
      rw [Matrix.mulVec_smul, hDv, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec,
        smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  refine ⟨hN_eq, ?_, ?_⟩
  · intro v hv
    rw [normalSpaceOf, LinearMap.mem_range] at hv
    obtain ⟨w, rfl⟩ := hv
    change P_b.mulVec ((hessMat L b).mulVec w) = (hessMat L b).mulVec w
    rw [hHb_eq, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hPb_idem]
  · intro v
    change TheoremCFull.vecDot ((Q * D * Qᵀ).mulVec v) v = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      TheoremCFull.vecDot_mulVec_eq_transpose]
    simp only [D, TheoremCFull.vecDot, Matrix.mulVec_diagonal]
    have hterm : ∀ i : Fin n,
        (if i.val < r then (1 : ℝ) else 0) * Qᵀ.mulVec v i * Qᵀ.mulVec v i =
          if i.val < r then (Qᵀ.mulVec v i) ^ 2 else 0 := by
      intro i
      split_ifs <;> ring
    simp_rw [hterm, ← Finset.sum_filter]

/-- Along any local smooth graph `γ(y) = (φ(y), y)` lying inside `{L_b = 0}` where `L_b ≥ 0`,
every tangent vector `t_j(y) = (∂_j φ(y), e_j)` lies in the kernel of `hessMat L_b (γ y)`. -/
private lemma hessMat_mulVec_tangent_eq_zero {n r : ℕ} (hr_le : r ≤ n)
    {L_b : MvPolynomial (Fin n) ℝ} (hL_nonneg : ∀ x : Fin n → ℝ, 0 ≤ MvPolynomial.eval x L_b)
    {U_y : Set (Fin (n - r) → ℝ)} (hUy_open : IsOpen U_y)
    {φ : (Fin (n - r) → ℝ) → Fin r → ℝ} (hφ_cd : ContDiffOn ℝ 2 φ U_y)
    (hL_zero : ∀ y ∈ U_y, MvPolynomial.eval (TheoremCSmooth.combineGraph hr_le φ y) L_b = 0)
    {y : Fin (n - r) → ℝ} (hy : y ∈ U_y) (j : Fin (n - r)) :
    (hessMat L_b (TheoremCSmooth.combineGraph hr_le φ y)).mulVec
      (TheoremCFull.combineVec hr_le (fderiv ℝ φ y (Pi.single j 1)) (Pi.single j 1)) = 0 := by
  have hgrad_zero : ∀ y' ∈ U_y, ∀ i : Fin n,
      MvPolynomial.eval (TheoremCSmooth.combineGraph hr_le φ y') (pderiv i L_b) = 0 := by
    intro y' hy' i
    let x' := TheoremCSmooth.combineGraph hr_le φ y'
    have hmin : IsLocalMin (fun x => MvPolynomial.eval x L_b) x' :=
      Filter.Eventually.of_forall fun x => by
        change MvPolynomial.eval x' L_b ≤ MvPolynomial.eval x L_b
        rw [hL_zero y' hy']
        exact hL_nonneg x
    have hfd0 := hmin.fderiv_eq_zero
    have h1 := congr_arg (fun T : (Fin n → ℝ) →L[ℝ] ℝ => T (Pi.single i 1)) hfd0
    rw [zero_apply, TheoremCSmooth.fderiv_eval_apply] at h1
    rw [Finset.sum_eq_single i] at h1
    · simpa using h1
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro hm; exact False.elim (hm (Finset.mem_univ i))
  have hφ_diff : DifferentiableAt ℝ φ y :=
    (hφ_cd.differentiableOn (by simp)).differentiableAt (hUy_open.mem_nhds hy)
  let γ : (Fin (n - r) → ℝ) → Fin n → ℝ := TheoremCSmooth.combineGraph hr_le φ
  let Dγ : (Fin (n - r) → ℝ) →L[ℝ] Fin n → ℝ :=
    ContinuousLinearMap.pi fun k : Fin n =>
      if hk : k.val < r then
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) ⟨k.val, hk⟩).comp
          (fderiv ℝ φ y)
      else
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n - r) => ℝ) ⟨k.val - r, by omega⟩
  have hγ_deriv : HasFDerivAt γ Dγ y := by
    rw [hasFDerivAt_pi]
    intro k
    change HasFDerivAt (fun y' =>
      if hk : k.val < r then φ y' ⟨k.val, hk⟩ else y' ⟨k.val - r, by omega⟩) _ y
    split_ifs with hk
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ)
        ⟨k.val, hk⟩).hasFDerivAt.comp y hφ_diff.hasFDerivAt
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n - r) => ℝ)
        ⟨k.val - r, by omega⟩).hasFDerivAt
  have hDγ_ej : Dγ (Pi.single j 1) =
      TheoremCFull.combineVec hr_le (fderiv ℝ φ y (Pi.single j 1)) (Pi.single j 1) := by
    ext k
    simp only [Dγ, ContinuousLinearMap.pi_apply, TheoremCFull.combineVec]
    split_ifs with hk <;> simp
  ext i
  simp only [Pi.zero_apply]
  have hg_ev : (fun y' => MvPolynomial.eval (γ y') (pderiv i L_b)) =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem (hUy_open.mem_nhds hy) fun y' hy' => hgrad_zero y' hy' i
  have hg_d0 : HasFDerivAt (fun y' => MvPolynomial.eval (γ y') (pderiv i L_b))
      (0 : (Fin (n - r) → ℝ) →L[ℝ] ℝ) y :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y).congr_of_eventuallyEq hg_ev
  have hg_d1 := (TheoremCSmooth.hasFDerivAt_eval (pderiv i L_b) (γ y)).comp y hγ_deriv
  have heq := hg_d1.unique hg_d0
  have hval := congr_arg (fun T : (Fin (n - r) → ℝ) →L[ℝ] ℝ => T (Pi.single j 1)) heq
  simp only [ContinuousLinearMap.comp_apply, zero_apply, FunLike.coe_sum,
    Finset.sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, hDγ_ej] at hval
  dsimp only [γ] at hval
  rw [← hval]
  simp only [hessMat, Matrix.mulVec, dotProduct, Matrix.of_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.pderiv_comm i k]

/-- Explicit block-matrix normal reconstruction: if `H` is symmetric, kills all graph tangent
vectors `(∂_j φ(y), e_j)`, and its `r × r` upper-left block `A` is invertible, then
`H.mulVec (combineVec (A⁻¹ v_z) 0) = combineVec v_z (-fderivTranspose φ y v_z)` for every `v_z`,
and every vector orthogonal to all graph tangent vectors lies in `range H`. -/
private lemma combineVec_normal_mem_range_hessMat {n r : ℕ} (hr_le : r ≤ n)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH_sym : Hᵀ = H)
    (φ : (Fin (n - r) → ℝ) → Fin r → ℝ) (y : Fin (n - r) → ℝ)
    (hker : ∀ j : Fin (n - r),
      H.mulVec (TheoremCFull.combineVec hr_le (fderiv ℝ φ y (Pi.single j 1)) (Pi.single j 1)) = 0)
    (hdet : (Matrix.of (fun a b : Fin r =>
      H ⟨a.val, lt_of_lt_of_le a.isLt hr_le⟩ ⟨b.val, lt_of_lt_of_le b.isLt hr_le⟩)).det ≠ 0) :
    (∀ v_z : Fin r → ℝ,
      let A : Matrix (Fin r) (Fin r) ℝ :=
        Matrix.of fun a b : Fin r =>
          H ⟨a.val, lt_of_lt_of_le a.isLt hr_le⟩ ⟨b.val, lt_of_lt_of_le b.isLt hr_le⟩
      H.mulVec (TheoremCFull.combineVec hr_le (A⁻¹.mulVec v_z) 0) =
        TheoremCFull.combineVec hr_le v_z (-TheoremCFull.fderivTranspose φ y v_z)) ∧
    (∀ w : Fin n → ℝ,
      (∀ j : Fin (n - r),
        TheoremCFull.vecDot w
          (TheoremCFull.combineVec hr_le (fderiv ℝ φ y (Pi.single j 1)) (Pi.single j 1)) = 0) →
      w ∈ LinearMap.range (Matrix.toLin' H)) := by
  let A : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.of fun a b : Fin r =>
      H ⟨a.val, lt_of_lt_of_le a.isLt hr_le⟩ ⟨b.val, lt_of_lt_of_le b.isLt hr_le⟩
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet)
  have hH_sym_ij : ∀ p q : Fin n, H p q = H q p := fun p q => by
    have := congr_fun (congr_fun hH_sym q) p
    simpa [Matrix.transpose_apply] using this
  have hA_sym : ∀ a b : Fin r, A a b = A b a := fun a b => hH_sym_ij _ _
  -- From `H * t_j = 0` at row `castZ b`, express the off-diagonal block `H (castZ b) (castY j)`.
  have hoff : ∀ (b : Fin r) (j : Fin (n - r)),
      H ⟨b.val, lt_of_lt_of_le b.isLt hr_le⟩ ⟨r + j.val, by omega⟩ =
        -(∑ a : Fin r, A b a * (fderiv ℝ φ y (Pi.single j 1)) a) := by
    intro b j
    have h0 := congr_fun (hker j) ⟨b.val, lt_of_lt_of_le b.isLt hr_le⟩
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h0
    rw [TheoremCSmooth.sum_fin_split hr_le] at h0
    have h1 : (∑ a : Fin r, H ⟨b.val, lt_of_lt_of_le b.isLt hr_le⟩ (TheoremCSmooth.castZ hr_le a) *
        TheoremCFull.combineVec hr_le (fderiv ℝ φ y (Pi.single j 1)) (Pi.single j 1)
          (TheoremCSmooth.castZ hr_le a)) =
        ∑ a : Fin r, A b a * (fderiv ℝ φ y (Pi.single j 1)) a := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [A, TheoremCSmooth.castZ, TheoremCFull.combineVec, a.isLt]
    have h2 : (∑ l : Fin (n - r), H ⟨b.val, lt_of_lt_of_le b.isLt hr_le⟩ (TheoremCSmooth.castY r l) *
        TheoremCFull.combineVec hr_le (fderiv ℝ φ y (Pi.single j 1)) (Pi.single j 1)
          (TheoremCSmooth.castY r l)) =
        H ⟨b.val, lt_of_lt_of_le b.isLt hr_le⟩ ⟨r + j.val, by omega⟩ := by
      rw [Finset.sum_eq_single j]
      · have hnot : ¬ (r + j.val < r) := by omega
        have hsub : r + j.val - r = j.val := by omega
        simp [TheoremCSmooth.castY, TheoremCFull.combineVec, hnot, hsub]
      · intro l _ hlj
        have hnot : ¬ (r + l.val < r) := by omega
        simp [TheoremCSmooth.castY, TheoremCFull.combineVec, hnot, Pi.single_eq_of_ne hlj]
      · intro hm; exact False.elim (hm (Finset.mem_univ j))
    rw [h1, h2] at h0
    linarith
  have hmain : ∀ v_z : Fin r → ℝ,
      H.mulVec (TheoremCFull.combineVec hr_le (A⁻¹.mulVec v_z) 0) =
        TheoremCFull.combineVec hr_le v_z (-TheoremCFull.fderivTranspose φ y v_z) := by
    intro v_z
    let u : Fin r → ℝ := A⁻¹.mulVec v_z
    have hAu : A.mulVec u = v_z := by
      dsimp [u]; rw [Matrix.mulVec_mulVec, hAAinv, Matrix.one_mulVec]
    ext k
    simp only [Matrix.mulVec, dotProduct]
    rw [TheoremCSmooth.sum_fin_split hr_le]
    have hY0 : (∑ l : Fin (n - r), H k (TheoremCSmooth.castY r l) *
        TheoremCFull.combineVec hr_le u 0 (TheoremCSmooth.castY r l)) = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      have hnot : ¬ (r + l.val < r) := by omega
      simp [TheoremCSmooth.castY, TheoremCFull.combineVec, hnot]
    rw [hY0, add_zero]
    by_cases hk : k.val < r
    · conv_rhs => simp only [TheoremCFull.combineVec, hk, ↓reduceDIte]
      have hsum : (∑ b : Fin r, H k (TheoremCSmooth.castZ hr_le b) *
          TheoremCFull.combineVec hr_le u 0 (TheoremCSmooth.castZ hr_le b)) =
          (A.mulVec u) ⟨k.val, hk⟩ := by
        simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp [TheoremCSmooth.castZ, TheoremCFull.combineVec, b.isLt]
      rw [hsum, hAu]
    · conv_rhs =>
        simp only [TheoremCFull.combineVec, hk, ↓reduceDIte, Pi.neg_apply,
          TheoremCFull.fderivTranspose, TheoremCFull.vecDot]
      let j : Fin (n - r) := ⟨k.val - r, by omega⟩
      have hk_eq : k = ⟨r + j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      calc
        ∑ b : Fin r, H k (TheoremCSmooth.castZ hr_le b) *
            TheoremCFull.combineVec hr_le u 0 (TheoremCSmooth.castZ hr_le b)
            = ∑ b : Fin r, H ⟨b.val, lt_of_lt_of_le b.isLt hr_le⟩ ⟨r + j.val, by omega⟩ * u b := by
              refine Finset.sum_congr rfl fun b _ => ?_
              have hH_entry : H (TheoremCSmooth.castZ hr_le b) k =
                  H ⟨b.val, lt_of_lt_of_le b.isLt hr_le⟩ ⟨r + j.val, by omega⟩ :=
                congrArg (H (TheoremCSmooth.castZ hr_le b)) hk_eq
              rw [hH_sym_ij k (TheoremCSmooth.castZ hr_le b), hH_entry]
              simp [TheoremCSmooth.castZ, TheoremCFull.combineVec, b.isLt]
        _ = ∑ b : Fin r, (-(∑ a : Fin r, A b a * (fderiv ℝ φ y (Pi.single j 1)) a)) * u b := by
              refine Finset.sum_congr rfl fun b _ => by rw [hoff b j]
        _ = -(∑ b : Fin r, ∑ a : Fin r, A a b * u b * (fderiv ℝ φ y (Pi.single j 1)) a) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [neg_mul, Finset.sum_mul, neg_inj]
              refine Finset.sum_congr rfl fun a _ => by rw [hA_sym b a]; ring
        _ = -(∑ a : Fin r, (∑ b : Fin r, A a b * u b) * (fderiv ℝ φ y (Pi.single j 1)) a) := by
              rw [Finset.sum_comm]
              congr 1
              refine Finset.sum_congr rfl fun a _ => (Finset.sum_mul _ _ _).symm
        _ = -(∑ a : Fin r, v_z a * (fderiv ℝ φ y (Pi.single j 1)) a) := by
              congr 1
              refine Finset.sum_congr rfl fun a _ => ?_
              have ha := congr_fun hAu a
              simp only [Matrix.mulVec, dotProduct] at ha
              rw [ha]
  refine ⟨hmain, fun w hw => ?_⟩
  let v_z : Fin r → ℝ := TheoremCFull.splitNormal hr_le w
  have hw_eq : w = TheoremCFull.combineVec hr_le v_z (-TheoremCFull.fderivTranspose φ y v_z) := by
    have htan : TheoremCFull.splitTangent hr_le w = -TheoremCFull.fderivTranspose φ y v_z := by
      ext j
      have h0 := hw j
      rw [← TheoremCFull.combineVec_split hr_le w, TheoremCFull.vecDot_combineVec,
        TheoremCFull.vecDot_single_right] at h0
      simp only [Pi.neg_apply, TheoremCFull.fderivTranspose, v_z]
      linarith
    rw [← htan, TheoremCFull.combineVec_split]
  rw [hw_eq, LinearMap.mem_range]
  exact ⟨TheoremCFull.combineVec hr_le (A⁻¹.mulVec v_z) 0, hmain v_z⟩

private lemma ofReal_eval_eq {m : ℕ} (P : MvPolynomial (Fin m) ℝ) (z : Fin m → ℝ) :
    (MvPolynomial.eval z P : ℂ) =
      MvPolynomial.eval (fun i => (z i : ℂ)) (TheoremCLines.ofRealPoly P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [TheoremCLines.ofRealPoly]
  | add p q hp hq => simp [TheoremCLines.ofRealPoly, map_add, hp, hq]
  | mul_X p i hp => simp [TheoremCLines.ofRealPoly, map_mul, hp]

/-- Pullback of a real polynomial along normal coordinates evaluated at real `z`. -/
private lemma eval_vPullbackAt_real {n r : ℕ} {hr : r ≤ n} (nc : TheoremCLines.NormalCoords n r hr)
    (y : Fin (n - r) → ℝ) (v : MvPolynomial (Fin n) ℝ) (z : Fin r → ℝ) :
    MvPolynomial.eval z (TheoremCLines.vPullbackAt nc y v) =
      MvPolynomial.eval (nc.X y z) v := by
  apply Complex.ofReal_injective
  have h1 : (MvPolynomial.eval z (TheoremCLines.vPullbackAt nc y v) : ℂ) =
      MvPolynomial.eval (fun i => (z i : ℂ))
        (TheoremCLines.ofRealPoly (TheoremCLines.vPullbackAt nc y v)) :=
    ofReal_eval_eq (TheoremCLines.vPullbackAt nc y v) z
  have h2 : (MvPolynomial.eval (nc.X y z) v : ℂ) =
      MvPolynomial.eval (nc.Xℂ y (fun i => (z i : ℂ))) (TheoremCLines.ofRealPoly v) := by
    have hX : nc.Xℂ y (fun i => (z i : ℂ)) = fun p => (nc.X y z p : ℂ) := by
      ext p; exact nc.Xℂ_ofReal y z p
    rw [hX]
    exact ofReal_eval_eq v (nc.X y z)
  rw [h1, h2, TheoremCLines.eval_ofRealPoly_vPullbackAt]

/-- Linear pullback `MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin r) ℝ` commutes with
`homogeneousComponent`. -/
private lemma homogeneousComponent_linearPullback {n r : ℕ} (V : Fin r → Fin n → ℝ) (d : ℕ)
    (w : MvPolynomial (Fin n) ℝ) :
    let Φ : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin r) ℝ :=
      MvPolynomial.aeval (fun p : Fin n => ∑ i : Fin r, C (V i p) * X i)
    homogeneousComponent d (Φ w) = Φ (homogeneousComponent d w) := by
  intro Φ
  have hlin : ∀ p : Fin n,
      (∑ i : Fin r, C (V i p) * X i : MvPolynomial (Fin r) ℝ).IsHomogeneous 1 := fun p =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => (MvPolynomial.isHomogeneous_X ℝ i).C_mul _
  have hhom : ∀ m : ℕ, (Φ (homogeneousComponent m w)).IsHomogeneous m := fun m => by
    simpa only [Φ, one_mul] using (homogeneousComponent_isHomogeneous m w).aeval _ hlin
  conv_lhs => rw [← sum_homogeneousComponent w, map_sum, map_sum]
  have hterm : ∀ m ∈ Finset.range (w.totalDegree + 1),
      homogeneousComponent d (Φ (homogeneousComponent m w)) =
        if d = m then Φ (homogeneousComponent m w) else 0 :=
    fun m _ => homogeneousComponent_of_mem (hhom m)
  rw [Finset.sum_congr rfl hterm]
  by_cases hd : d ∈ Finset.range (w.totalDegree + 1)
  · rw [Finset.sum_eq_single d]
    · simp
    · intro m _ hmd; simp [Ne.symm hmd]
    · intro hm; exact False.elim (hm hd)
  · rw [Finset.sum_eq_zero]
    · have hgt : w.totalDegree < d := by rw [Finset.mem_range] at hd; omega
      rw [homogeneousComponent_eq_zero d w hgt, map_zero]
    · intro m hm
      have hne : d ≠ m := fun h => hd (h ▸ hm)
      simp [hne]

/-- On a normal-coordinate patch around `b ∈ ℳ`, if `Q (nc.ν i y) ∈ normalSpaceOf L x_y` and `x_y`
has the local Theorem C radial normal form of order `2k` with coefficient `c_y < 0`, then
`vPullbackAt nc y (u_b - C M)` vanishes below degree `2k` and has degree-`2k` homogeneous part
`(c_y / (2k)) * (quadFull r)^k`. -/
private lemma pullback_normal_homog_of_local {n r k r_y : ℕ} {hr_le : r ≤ n}
    (nc : TheoremCLines.NormalCoords n r hr_le) {y : Fin (n - r) → ℝ} (hy : y ∈ nc.U₀)
    {b : Fin n → ℝ} {Q Q_y : Matrix (Fin n) (Fin n) ℝ} (hQ : Q * Qᵀ = 1) (hQy : Q_y * Q_yᵀ = 1)
    (hry_le : r_y ≤ n) {u L : MvPolynomial (Fin n) ℝ} {M c_y h_y : ℝ} (hhy : 0 < h_y)
    (hν_mem : ∀ i : Fin r, Q.mulVec (nc.ν i y) ∈ normalSpaceOf L (b + Q.mulVec (nc.σ y)))
    (hu_ord : TheoremCSetup.polyOrder
      (TheoremCSetup.shiftPoly (b + Q.mulVec (nc.σ y)) u - C M) = 2 * k)
    (hu_lead : orthSubst Q_y (TheoremCSetup.lowestHomog
      (TheoremCSetup.shiftPoly (b + Q.mulVec (nc.σ y)) u - C M)) =
      radialModel r_y (c_y / (2 * (k : ℝ))) k)
    (hL_lead : homogeneousComponent 2
      (orthSubst Q_y (TheoremCSetup.shiftPoly (b + Q.mulVec (nc.σ y)) L)) =
      C h_y * radialQuad n r_y) :
    let u_b := orthSubst Q (TheoremCSetup.shiftPoly b u)
    (∀ d < 2 * k, (TheoremCLines.vPullbackAt nc y (u_b - C M)).homogeneousComponent d = 0) ∧
    (TheoremCLines.vPullbackAt nc y (u_b - C M)).homogeneousComponent (2 * k) =
      C (c_y / (2 * (k : ℝ))) * (TheoremCLines.quadFull r) ^ k := by
  intro u_b
  let x_y : Fin n → ℝ := b + Q.mulVec (nc.σ y)
  let w_y : MvPolynomial (Fin n) ℝ := TheoremCSetup.shiftPoly x_y u - C M
  let V : Fin r → Fin n → ℝ := fun i => Q.mulVec (nc.ν i y)
  let Φ : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin r) ℝ :=
    MvPolynomial.aeval (fun p : Fin n => ∑ i : Fin r, C (V i p) * X i)
  have hΦ_eval : ∀ (P : MvPolynomial (Fin n) ℝ) (z : Fin r → ℝ),
      MvPolynomial.eval z (Φ P) = MvPolynomial.eval (∑ i : Fin r, z i • V i) P := by
    intro P z
    induction P using MvPolynomial.induction_on with
    | C a => simp [Φ]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p j hp =>
        simp only [Φ, map_mul, MvPolynomial.aeval_X, map_sum, eval_C, eval_X, hp,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        congr 1
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hpull_eq : TheoremCLines.vPullbackAt nc y (u_b - C M) = Φ w_y := by
    refine MvPolynomial.funext fun z => ?_
    rw [eval_vPullbackAt_real, hΦ_eval]
    simp only [u_b, w_y, map_sub, eval_C, TheoremCSetup.eval_orthSubst,
      TheoremCSetup.eval_shiftPoly]
    congr 1
    refine congrArg (fun x => MvPolynomial.eval x u) ?_
    have hQsum : Q.mulVec (∑ i : Fin r, z i • nc.ν i y) = ∑ i : Fin r, z i • V i := by
      ext p
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, V]
      calc ∑ q : Fin n, Q p q * ∑ i : Fin r, z i * nc.ν i y q
          = ∑ q : Fin n, ∑ i : Fin r, z i * (Q p q * nc.ν i y q) := by
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : Fin r, ∑ q : Fin n, z i * (Q p q * nc.ν i y q) := Finset.sum_comm
        _ = ∑ i : Fin r, z i * ∑ q : Fin n, Q p q * nc.ν i y q := by
            refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    dsimp [TheoremCLines.NormalCoords.X, x_y]
    rw [Matrix.mulVec_add, hQsum, add_assoc]
  have hlow : ∀ d < 2 * k,
      (TheoremCLines.vPullbackAt nc y (u_b - C M)).homogeneousComponent d = 0 := by
    intro d hd
    rw [hpull_eq, homogeneousComponent_linearPullback V d w_y]
    have h0 : homogeneousComponent d w_y = 0 :=
      (hu_ord ▸ TheoremCSetup.hasOrderAtLeast_polyOrder w_y) d hd
    rw [h0, map_zero]
  have hlead : (TheoremCLines.vPullbackAt nc y (u_b - C M)).homogeneousComponent (2 * k) =
      C (c_y / (2 * (k : ℝ))) * (TheoremCLines.quadFull r) ^ k := by
    rw [hpull_eq, homogeneousComponent_linearPullback V (2 * k) w_y]
    have hcomp_eq : homogeneousComponent (2 * k) w_y = TheoremCSetup.lowestHomog w_y := by
      rw [TheoremCSetup.lowestHomog, hu_ord]
    rw [hcomp_eq]
    obtain ⟨_, hPb_fix, hPb_dot⟩ :=
      normalSpaceOf_eq_normalSubspace_and_proj hry_le hQy hhy hL_lead
    refine MvPolynomial.funext fun z => ?_
    rw [hΦ_eval]
    let v : Fin n → ℝ := ∑ i : Fin r, z i • V i
    have hv_mem : v ∈ normalSpaceOf L x_y :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (z i) (hν_mem i)
    have hv_eval : MvPolynomial.eval v (TheoremCSetup.lowestHomog w_y) =
        (c_y / (2 * (k : ℝ))) * (TheoremCFull.vecDot v v) ^ k := by
      have h1 : MvPolynomial.eval v (TheoremCSetup.lowestHomog w_y) =
          MvPolynomial.eval (Q_yᵀ.mulVec v) (orthSubst Q_y (TheoremCSetup.lowestHomog w_y)) := by
        rw [TheoremCSetup.eval_orthSubst, Matrix.mulVec_mulVec, hQy, Matrix.one_mulVec]
      rw [h1, hu_lead, radialModel, radialQuad, map_mul, eval_C, map_pow, map_sum]
      simp only [map_pow, eval_X]
      have hdot := hPb_dot v
      rw [hPb_fix v hv_mem] at hdot
      rw [← hdot]
    have hv_norm : TheoremCFull.vecDot v v = ∑ i : Fin r, z i ^ 2 := by
      have hv_Q : v = Q.mulVec (∑ i : Fin r, z i • nc.ν i y) := by
        ext p
        simp only [v, V, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        calc ∑ i : Fin r, z i * ∑ q : Fin n, Q p q * nc.ν i y q
            = ∑ i : Fin r, ∑ q : Fin n, z i * (Q p q * nc.ν i y q) :=
              Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
          _ = ∑ q : Fin n, ∑ i : Fin r, z i * (Q p q * nc.ν i y q) := Finset.sum_comm
          _ = ∑ q : Fin n, Q p q * ∑ i : Fin r, z i * nc.ν i y q := by
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
      rw [hv_Q, TheoremCFull.vecDot_orth_mulVec hQ]
      change TheoremCLines.dotR (∑ i : Fin r, z i • nc.ν i y) (∑ j : Fin r, z j • nc.ν j y) = _
      rw [TheoremCLines.dotR_sum_left]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TheoremCLines.dotR_smul_left, TheoremCLines.dotR_sum_right, Finset.sum_eq_single i]
      · rw [TheoremCLines.dotR_smul_right, nc.hν_ortho y hy i i]; simp [sq]
      · intro j _ hji
        rw [TheoremCLines.dotR_smul_right, nc.hν_ortho y hy i j]; simp [Ne.symm hji]
      · intro hm; exact False.elim (hm (Finset.mem_univ i))
    rw [hv_eval, hv_norm]
    simp [TheoremCLines.quadFull, map_mul, map_pow, map_sum]
  exact ⟨hlow, hlead⟩

end NormalSpaceAndCharts

/-! ## Section 3: Top-Degree Coefficient Extraction and Complex Projection Identity -/

section TopDegreeAndProj

private lemma poly_coeff_mul_top {f g : Polynomial ℂ} {a b : ℕ}
    (hf : f.natDegree ≤ a) (hg : g.natDegree ≤ b) :
    (f * g).coeff (a + b) = f.coeff a * g.coeff b := by
  rw [Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (a, b)]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    by_cases hia : a < i
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf hia), zero_mul]
    · have hjb : b < j := by
        by_contra hle
        apply hne
        exact Prod.ext (by omega) (by omega)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hg hjb), mul_zero]
  · intro hm
    exact False.elim (hm (Finset.mem_antidiagonal.mpr rfl))

private lemma linePoly_monomial_top {n : ℕ} (b : Fin n → ℝ) (ξ : Fin n → ℂ)
    (α : Fin n →₀ ℕ) (c : ℂ) :
    let L : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Polynomial ℂ :=
      MvPolynomial.aeval (fun j : Fin n => Polynomial.C (b j : ℂ) + Polynomial.C (ξ j) * Polynomial.X)
    (L (monomial α c)).natDegree ≤ α.degree ∧
      (L (monomial α c)).coeff α.degree = c * α.prod (fun j e => ξ j ^ e) := by
  intro L
  induction α using Finsupp.induction with
  | zero =>
      simp only [monomial_zero', map_zero, Finsupp.prod_zero_index, mul_one]
      have hC : L (C c) = Polynomial.C c := AlgHom.commutes L c
      rw [hC, Polynomial.natDegree_C, Polynomial.coeff_C_zero]
      exact ⟨le_rfl, rfl⟩
  | single_add j e β _ _ ih =>
      have hmon : monomial (Finsupp.single j e + β) c = monomial β c * X j ^ e := by
        rw [add_comm, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
      have hdeg : (Finsupp.single j e + β).degree = β.degree + e := by
        rw [map_add, Finsupp.degree_single, add_comm]
      have hprod : (Finsupp.single j e + β).prod (fun i k => ξ i ^ k) =
          β.prod (fun i k => ξ i ^ k) * ξ j ^ e := by
        rw [Finsupp.prod_add_index' (h := fun i k => ξ i ^ k)
          (fun i => pow_zero (ξ i)) (fun i a b => pow_add (ξ i) a b),
          Finsupp.prod_single_index (h := fun i k => ξ i ^ k) (pow_zero (ξ j)), mul_comm]
      have hlin_deg : (Polynomial.C (b j : ℂ) + Polynomial.C (ξ j) * Polynomial.X).natDegree ≤ 1 := by
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · simp
        · exact le_trans Polynomial.natDegree_mul_le (by simp)
      have hlin_c1 : (Polynomial.C (b j : ℂ) + Polynomial.C (ξ j) * Polynomial.X).coeff 1 = ξ j := by
        simp [Polynomial.coeff_C]
      have hpow : ∀ m : ℕ,
          ((Polynomial.C (b j : ℂ) + Polynomial.C (ξ j) * Polynomial.X) ^ m).natDegree ≤ m ∧
          ((Polynomial.C (b j : ℂ) + Polynomial.C (ξ j) * Polynomial.X) ^ m).coeff m = ξ j ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
            rw [pow_succ, pow_succ]
            refine ⟨le_trans Polynomial.natDegree_mul_le (by omega), ?_⟩
            rw [poly_coeff_mul_top ihm.1 hlin_deg, ihm.2, hlin_c1]
      rw [hmon, map_mul, map_pow, hdeg, hprod]
      have hXj : L (X j) = Polynomial.C (b j : ℂ) + Polynomial.C (ξ j) * Polynomial.X :=
        MvPolynomial.aeval_X _ j
      rw [hXj]
      refine ⟨le_trans Polynomial.natDegree_mul_le (Nat.add_le_add ih.1 (hpow e).1), ?_⟩
      rw [poly_coeff_mul_top ih.1 (hpow e).1, ih.2, (hpow e).2, mul_assoc]

/-- If `u(b + t ξ) = M` for all `t : ℂ`, then the top homogeneous component `u_d` (`d ≥ 1`)
satisfies `u_d(ξ) = 0`. -/
private lemma eval_top_homog_eq_zero_of_line_const {n : ℕ} (u : MvPolynomial (Fin n) ℝ)
    (hdeg_pos : 1 ≤ u.totalDegree) (b : Fin n → ℝ) (ξ : Fin n → ℂ) (M : ℝ)
    (hline : ∀ t : ℂ,
      MvPolynomial.eval (fun j => (b j : ℂ) + t * ξ j) (LewisContact.ofRealPoly u) = (M : ℂ)) :
    MvPolynomial.eval ξ (LewisContact.ofRealPoly (MvPolynomial.homogeneousComponent u.totalDegree u)) =
      0 := by
  let d := u.totalDegree
  let L : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Polynomial ℂ :=
    MvPolynomial.aeval (fun j : Fin n => Polynomial.C (b j : ℂ) + Polynomial.C (ξ j) * Polynomial.X)
  let q : Polynomial ℂ := L (LewisContact.ofRealPoly u)
  have hq_eval : ∀ t : ℂ, q.eval t = (M : ℂ) := by
    intro t
    have hcomp : (Polynomial.evalRingHom t).comp L.toRingHom =
        MvPolynomial.eval (fun j : Fin n => (b j : ℂ) + t * ξ j) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [L]
      · intro j
        simp only [L, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          MvPolynomial.aeval_X, Polynomial.coe_evalRingHom, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, MvPolynomial.eval_X]
        ring
    have h1 := RingHom.congr_fun hcomp (LewisContact.ofRealPoly u)
    simpa [q] using h1.trans (hline t)
  have hq_const : q = Polynomial.C (M : ℂ) := by
    apply sub_eq_zero.mp
    refine Polynomial.eq_zero_of_infinite_isRoot (q - Polynomial.C (M : ℂ)) ?_
    refine Set.infinite_univ.mono fun t _ => ?_
    simp [Polynomial.IsRoot, hq_eval t]
  have hq_cd : q.coeff d = 0 := by
    rw [hq_const, Polynomial.coeff_C]
    simp [show d ≠ 0 by omega]
  have hq_top : q.coeff d =
      MvPolynomial.eval ξ (LewisContact.ofRealPoly (homogeneousComponent d u)) := by
    have hsum : q = ∑ α ∈ (LewisContact.ofRealPoly u).support,
        L (monomial α ((LewisContact.ofRealPoly u).coeff α)) := by
      dsimp [q]
      conv_lhs => rw [(LewisContact.ofRealPoly u).as_sum, map_sum]
    have hcoeff_sum : q.coeff d = ∑ α ∈ (LewisContact.ofRealPoly u).support,
        (L (monomial α ((LewisContact.ofRealPoly u).coeff α))).coeff d := by
      rw [hsum]
      exact map_sum (Polynomial.lcoeff ℂ d) _ _
    rw [hcoeff_sum]
    have hdeg_ofReal : (LewisContact.ofRealPoly u).totalDegree = d :=
      LewisContact.totalDegree_ofRealPoly u
    have hterm : ∀ α ∈ (LewisContact.ofRealPoly u).support,
        (L (monomial α ((LewisContact.ofRealPoly u).coeff α))).coeff d =
          if α.degree = d then
            ((LewisContact.ofRealPoly u).coeff α) * α.prod (fun j e => ξ j ^ e)
          else 0 := by
      intro α hα
      have hle : α.degree ≤ d := by
        rw [← hdeg_ofReal]
        exact MvPolynomial.le_totalDegree hα
      by_cases hEq : α.degree = d
      · simp only [hEq, ↓reduceIte]
        rw [← hEq]
        exact (linePoly_monomial_top b ξ α _).2
      · simp only [hEq, ↓reduceIte]
        have hlt : α.degree < d := lt_of_le_of_ne hle hEq
        exact Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (linePoly_monomial_top b ξ α _).1 hlt)
    rw [Finset.sum_congr rfl hterm]
    have hcomp_ofReal : LewisContact.ofRealPoly (homogeneousComponent d u) =
        homogeneousComponent d (LewisContact.ofRealPoly u) := by
      ext α
      simp only [LewisContact.ofRealPoly, MvPolynomial.coeff_map,
        MvPolynomial.coeff_homogeneousComponent]
      split_ifs <;> simp
    rw [hcomp_ofReal]
    conv_rhs => rw [(homogeneousComponent d (LewisContact.ofRealPoly u)).as_sum, map_sum]
    simp only [MvPolynomial.eval_monomial, MvPolynomial.coeff_homogeneousComponent]
    rw [← Finset.sum_filter]
    have hsupp_eq : (homogeneousComponent d (LewisContact.ofRealPoly u)).support =
        (LewisContact.ofRealPoly u).support.filter (fun α => α.degree = d) :=
      MvPolynomial.support_homogeneousComponent d (LewisContact.ofRealPoly u)
    rw [hsupp_eq]
    refine Finset.sum_congr rfl fun α hα => ?_
    have hd_eq : α.degree = d := (Finset.mem_filter.mp hα).2
    simp [hd_eq]
  rw [← hq_top, hq_cd]

private lemma proj_orth_of_cdotC_add_I_eq_zero {n : ℕ} {Proj : Matrix (Fin n) (Fin n) ℝ}
    (hsym : Projᵀ = Proj) {ν μ : Fin n → ℝ}
    (h0 : cdotC (fun j => (ν j : ℂ) + Complex.I * (μ j : ℂ))
      ((Proj.map Complex.ofRealHom).mulVec (fun j => (ν j : ℂ) + Complex.I * (μ j : ℂ))) = 0) :
    TheoremCFull.vecDot (Proj.mulVec ν) ν = TheoremCFull.vecDot (Proj.mulVec μ) μ ∧
      TheoremCFull.vecDot (Proj.mulVec ν) μ = 0 := by
  have hmv : ∀ j : Fin n,
      (Proj.map Complex.ofRealHom).mulVec (fun k => (ν k : ℂ) + Complex.I * (μ k : ℂ)) j =
        (Proj.mulVec ν j : ℂ) + Complex.I * (Proj.mulVec μ j : ℂ) := by
    intro j
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe,
      Complex.ofReal_sum, Complex.ofReal_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => by ring
  have hexpand : cdotC (fun j => (ν j : ℂ) + Complex.I * (μ j : ℂ))
      ((Proj.map Complex.ofRealHom).mulVec (fun j => (ν j : ℂ) + Complex.I * (μ j : ℂ))) =
      ((TheoremCFull.vecDot (Proj.mulVec ν) ν - TheoremCFull.vecDot (Proj.mulVec μ) μ : ℝ) : ℂ) +
        Complex.I * ((2 * TheoremCFull.vecDot (Proj.mulVec ν) μ : ℝ) : ℂ) := by
    simp only [cdotC, hmv]
    have hterm : ∀ j : Fin n,
        ((ν j : ℂ) + Complex.I * (μ j : ℂ)) * ((Proj.mulVec ν j : ℂ) + Complex.I * (Proj.mulVec μ j : ℂ)) =
          ((Proj.mulVec ν j * ν j - Proj.mulVec μ j * μ j : ℝ) : ℂ) +
            Complex.I * ((Proj.mulVec ν j * μ j + Proj.mulVec μ j * ν j : ℝ) : ℂ) := by
      intro j
      push_cast
      calc ((ν j : ℂ) + Complex.I * (μ j : ℂ)) * ((Proj.mulVec ν j : ℂ) + Complex.I * (Proj.mulVec μ j : ℂ))
          = (Proj.mulVec ν j : ℂ) * (ν j : ℂ) + Complex.I ^ 2 * ((Proj.mulVec μ j : ℂ) * (μ j : ℂ)) +
              Complex.I * ((Proj.mulVec ν j : ℂ) * (μ j : ℂ) + (Proj.mulVec μ j : ℂ) * (ν j : ℂ)) := by ring
        _ = ((Proj.mulVec ν j : ℂ) * (ν j : ℂ) - (Proj.mulVec μ j : ℂ) * (μ j : ℂ)) +
              Complex.I * ((Proj.mulVec ν j : ℂ) * (μ j : ℂ) + (Proj.mulVec μ j : ℂ) * (ν j : ℂ)) := by
              rw [Complex.I_sq]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum]
    have hsym_dot : TheoremCFull.vecDot (Proj.mulVec μ) ν = TheoremCFull.vecDot (Proj.mulVec ν) μ := by
      rw [TheoremCFull.vecDot_mulVec_symm hsym μ ν, TheoremCFull.vecDot_comm]
    congr 1
    · congr 1
      simp only [TheoremCFull.vecDot, Finset.sum_sub_distrib]
    · congr 2
      have h1 : (∑ j : Fin n, (Proj.mulVec ν j * μ j + Proj.mulVec μ j * ν j)) =
          TheoremCFull.vecDot (Proj.mulVec ν) μ + TheoremCFull.vecDot (Proj.mulVec μ) ν := by
        simp only [TheoremCFull.vecDot, Finset.sum_add_distrib]
      rw [h1, hsym_dot]
      ring
  rw [hexpand] at h0
  have hre := congr_arg Complex.re h0
  have him := congr_arg Complex.im h0
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, Complex.zero_re,
    Complex.add_im, Complex.mul_im, one_mul, zero_add, Complex.zero_im] at hre him
  exact ⟨sub_eq_zero.mp hre, by linarith⟩

end TopDegreeAndProj

/-! ## Section 4: Theorem C — Forward Direction (`theoremC_solution_radial`) and Full `theoremC_iff` -/

section TheoremCMain

/-- **Theorem C (Radiality and Characterization of Solutions)**:
Every real polynomial weak solution `u` of `-div(|∇u|^{p-2} ∇u) = f` in a bounded domain `Ω ⊂ ℝⁿ`
(`n ≥ 2`, connected `∂Ω`) with `u = 0` on `∂Ω`, `f > 0` in `Ω`, and `1 < p`, `p ≠ 2`, forces
`Ω = B_R(a)`, `f(x) = P(|x - a|²)`, `p = 2k / (2k - 1)` (`k ≥ 2`), and `u(x) = U(|x - a|²)`. -/
theorem theoremC_solution_radial {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2)
    {Ω : Set (Fin n → ℝ)} (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hfront_conn : IsConnected (frontier Ω))
    {f u : MvPolynomial (Fin n) ℝ} (hf_pos : ∀ x ∈ Ω, 0 < MvPolynomial.eval x f)
    (hu_bdry : ∀ x ∈ frontier Ω, MvPolynomial.eval x u = 0)
    (hu_sol : WeakPHarmonic.IsWeakPPoisson p Ω (fun x => MvPolynomial.eval x f)
      (fun x => MvPolynomial.eval x u)) :
    ∃ (a : Fin n → ℝ) (R : ℝ) (P U : Polynomial ℝ) (k : ℕ),
      0 < R ∧ 2 ≤ k ∧
      Ω = {x : Fin n → ℝ | ∑ i : Fin n, (x i - a i) ^ 2 < R ^ 2} ∧
      f = Polynomial.aeval (∑ i : Fin n, (MvPolynomial.X i - MvPolynomial.C (a i)) ^ 2) P ∧
      p = (2 * (k : ℝ)) / (2 * (k : ℝ) - 1) ∧
      u = Polynomial.aeval (∑ i : Fin n, (MvPolynomial.X i - MvPolynomial.C (a i)) ^ 2) U := by
  have _ := hΩ_conn
  have : NeZero n := ⟨by omega⟩
  -- Step 1: `u ≠ 0` and pointwise PDE on `{x ∈ Ω | 0 < eval x (gradSq u)}`.
  have hu_ne : u ≠ 0 := by
    intro h0
    subst h0
    have horth : ∀ φ, WeakPHarmonic.IsTestFun Ω φ →
        ∫ x in Ω, MvPolynomial.eval x f * φ x = 0 := by
      intro φ hφ
      have h1 := hu_sol φ hφ
      have hgrad0 : ∀ x, WeakPHarmonic.gradVec (fun _ : Fin n → ℝ => (0 : ℝ)) x = 0 := by
        intro x; ext i; simp [WeakPHarmonic.gradVec]
      simp only [map_zero, hgrad0, WeakPHarmonic.pFlux_zero, WeakPHarmonic.vecDot_zero_left,
        integral_zero] at h1
      exact h1.symm
    obtain ⟨x₀, hx₀⟩ := hΩ_ne
    have hf0 := WeakPHarmonic.eq_zero_of_integral_mul_testFun_eq_zero hΩ_open
      (WeakPHarmonic.contDiff_mvPoly (k := ⊤) f).continuous.continuousOn horth x₀ hx₀
    linarith [hf_pos x₀ hx₀]
  have hpde : ∀ x ∈ Ω, 0 < MvPolynomial.eval x (gradSq u) →
      -MvPolynomial.eval x (pLapPoly p u) =
        MvPolynomial.eval x f * (MvPolynomial.eval x (gradSq u)) ^ ((4 - p) / 2) := by
    intro x hx hGpos
    have hgrad_ne : WeakPHarmonic.gradVec (fun y => MvPolynomial.eval y u) x ≠ 0 := by
      intro h0
      have hG0 : MvPolynomial.eval x (gradSq u) = 0 := by
        rw [← WeakPHarmonic.gradSqFun_mvPoly, WeakPHarmonic.gradSqFun, h0]
        simp [WeakPHarmonic.vecNormSq]
      linarith
    have hpt := WeakPHarmonic.weakPPoisson_pointwise_eq hΩ_open
      (WeakPHarmonic.contDiff_mvPoly (k := 2) u).contDiffOn
      (WeakPHarmonic.contDiff_mvPoly (k := ⊤) f).continuous.continuousOn hu_sol hx hgrad_ne
    rw [WeakPHarmonic.pLapPoly_eval, ← WeakPHarmonic.gradSqFun_mvPoly]
    exact hpt
  -- Step 2: Exponent, UFD root `L`, divisibility `G ∣ q`, no interior minima, local normal form.
  obtain ⟨k, L, hk, hp_eq, h2k_le_deg, _, hG_eq, hL_nonneg, _, hdvd_q, htop_dvd,
    hno_min, hpos_Ω, hlocal⟩ :=
    TheoremCSetup.theoremC_exponent_and_factorization hn hp hp2 hΩ_ne hΩ_open hΩ_bdd
      hu_ne hf_pos hu_bdry hpde
  -- Step 3: Compact nonempty maximum set `ℳ = {x ∈ closure Ω | eval x u = M} ⊆ Ω`.
  have hcl_comp : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  obtain ⟨b₀, hb₀_cl, hb₀_max⟩ :=
    hcl_comp.exists_isMaxOn (hΩ_ne.mono subset_closure)
      (TheoremCSmooth.continuous_eval u).continuousOn
  set M : ℝ := MvPolynomial.eval b₀ u
  have hM_pos : 0 < M := by
    obtain ⟨x₀, hx₀⟩ := hΩ_ne
    exact lt_of_lt_of_le (hpos_Ω x₀ hx₀) (hb₀_max (subset_closure hx₀))
  let ℳ : Set (Fin n → ℝ) := {x ∈ closure Ω | MvPolynomial.eval x u = M}
  have hℳ_ne : ℳ.Nonempty := ⟨b₀, hb₀_cl, rfl⟩
  have hℳ_compact : IsCompact ℳ :=
    hcl_comp.of_isClosed_subset
      (isClosed_closure.inter (isClosed_eq (TheoremCSmooth.continuous_eval u) continuous_const))
      (fun _ hx => hx.1)
  have hℳ_sub_Ω : ℳ ⊆ Ω := by
    intro x hx
    have hdecomp : closure Ω = Ω ∪ frontier Ω := by
      calc closure Ω = interior Ω ∪ frontier Ω := closure_eq_interior_union_frontier Ω
        _ = Ω ∪ frontier Ω := by rw [hΩ_open.interior_eq]
    have hx_or : x ∈ Ω ∨ x ∈ frontier Ω := by
      rw [← Set.mem_union, ← hdecomp]
      exact hx.1
    rcases hx_or with hxΩ | hxfr
    · exact hxΩ
    · exfalso; linarith [hu_bdry x hxfr, hx.2]
  have hu_le_M : ∀ x ∈ Ω, MvPolynomial.eval x u ≤ M :=
    fun x hx => hb₀_max (subset_closure hx)
  have hℳ_localMax : ∀ x ∈ ℳ, IsLocalMax (fun y => MvPolynomial.eval y u) x := by
    intro x hx
    refine Filter.eventually_of_mem (hΩ_open.mem_nhds (hℳ_sub_Ω hx)) fun y hy => ?_
    change MvPolynomial.eval y u ≤ MvPolynomial.eval x u
    rw [hx.2]
    exact hu_le_M y hy
  -- Step 4: At every `b ∈ ℳ`, codimension `r ≥ 2`, local smooth graph in `normalSpaceOf L`,
  -- and complex null normal lines along `N_b`.
  have hℳ_geom : ∀ b ∈ ℳ,
      (∃ r : ℕ, 2 ≤ r ∧ Nonempty (TheoremCFull.LocalSmoothGraphAt ℳ (normalSpaceOf L) b r)) ∧
      (∀ ν ∈ normalSpaceOf L b, ∀ μ ∈ normalSpaceOf L b,
        TheoremCFull.vecNormSq ν = 1 → TheoremCFull.vecNormSq μ = 1 →
        TheoremCFull.vecDot ν μ = 0 →
        ∀ t : ℂ,
          MvPolynomial.eval
            (fun j => (b j : ℂ) + t * ((ν j : ℂ) + Complex.I * (μ j : ℂ)))
            (LewisContact.ofRealPoly u) = (M : ℂ)) := by
    intro b hb
    have hb_Ω : b ∈ Ω := hℳ_sub_Ω hb
    have hb_u : MvPolynomial.eval b u = M := hb.2
    obtain ⟨hord_b, _, Q, r, c, h, hQ, hr1, hrn, hc_neg, hh_pos, _, _, hQP, hL_ord, hL_low⟩ :=
      hlocal b hb_Ω (Or.inl (hℳ_localMax b hb))
    let T := affineOrthHomeo b hQ
    let Ω_b : Set (Fin n → ℝ) := T ⁻¹' Ω
    let u_b : MvPolynomial (Fin n) ℝ := orthSubst Q (TheoremCSetup.shiftPoly b u)
    let L_b : MvPolynomial (Fin n) ℝ := orthSubst Q (TheoremCSetup.shiftPoly b L)
    have hu_b_eval : ∀ w : Fin n → ℝ, MvPolynomial.eval w u_b = MvPolynomial.eval (T w) u :=
      fun w => by
        dsimp only [u_b]
        rw [TheoremCSetup.eval_orthSubst, TheoremCSetup.eval_shiftPoly]
        rfl
    have hL_b_eval : ∀ w : Fin n → ℝ, MvPolynomial.eval w L_b = MvPolynomial.eval (T w) L :=
      fun w => by
        dsimp only [L_b]
        rw [TheoremCSetup.eval_orthSubst, TheoremCSetup.eval_shiftPoly]
        rfl
    have hu_b_sub : u_b - C M = orthSubst Q (TheoremCSetup.shiftPoly b u - C M) := by
      simp [u_b]
    have hord_M : TheoremCSetup.polyOrder (TheoremCSetup.shiftPoly b u - C M) = 2 * k := by
      rw [← hb_u]; exact hord_b
    have hu_b_low : ∀ j < 2 * k, homogeneousComponent j (u_b - C M) = 0 := by
      intro j hj
      rw [hu_b_sub, TheoremCSetup.homogeneousComponent_orthSubst]
      have h0 : homogeneousComponent j (TheoremCSetup.shiftPoly b u - C M) = 0 :=
        TheoremCSetup.hasOrderAtLeast_polyOrder _ j (by omega)
      rw [h0, map_zero]
    have hu_b_lead : homogeneousComponent (2 * k) (u_b - C M) =
        radialModel r (c / (2 * (k : ℝ))) k := by
      rw [hu_b_sub, TheoremCSetup.homogeneousComponent_orthSubst]
      have : homogeneousComponent (2 * k) (TheoremCSetup.shiftPoly b u - C M) =
          TheoremCSetup.lowestHomog (TheoremCSetup.shiftPoly b u - C (MvPolynomial.eval b u)) := by
        rw [hb_u, TheoremCSetup.lowestHomog, hord_M]
      rw [this]
      exact hQP
    have hL_b_low : ∀ j < 2, homogeneousComponent j L_b = 0 :=
      fun j hj => (hL_ord ▸ TheoremCSetup.hasOrderAtLeast_polyOrder L_b) j hj
    have hL_b_lead : homogeneousComponent 2 L_b = C h * radialQuad n r := by
      simpa [L_b, TheoremCSetup.lowestHomog, hL_ord] using hL_low
    have hgrad_b : gradSq u_b = L_b ^ (2 * k - 1) := by
      dsimp [u_b, L_b]
      rw [gradSq_orthSubst hQ, TheoremCSetup.gradSq_shiftPoly, hG_eq, map_pow, map_pow]
    have hdvd_ub : gradSq u_b ∣ infLap u_b := gradSq_dvd_infLap_shift_orth b hQ hdvd_q
    -- Prove `2 ≤ r` using `TheoremCSmooth.lemma_codim_ge_two_of_local_graph`.
    have hΩb_open : IsOpen Ω_b := hΩ_open.preimage T.continuous
    have hΩb_bdd : Bornology.IsBounded Ω_b := isBounded_preimage_affineOrthHomeo b hQ hΩ_bdd
    have hΩb_fr : IsConnected (frontier Ω_b) :=
      isConnected_frontier_preimage_affineOrthHomeo b hQ hfront_conn
    have h0_Ωb : (0 : Fin n → ℝ) ∈ Ω_b := by
      change b + Q.mulVec 0 ∈ Ω; simpa using hb_Ω
    have hub_bdry : ∀ w ∈ frontier Ω_b, MvPolynomial.eval w u_b = 0 := by
      intro w hw
      rw [hu_b_eval]
      have hTw : T w ∈ frontier Ω := by
        have := T.preimage_frontier Ω
        rw [← this] at hw
        exact hw
      exact hu_bdry (T w) hTw
    have hub_no_min : ∀ w ∈ Ω_b, ¬ IsLocalMin (fun y => MvPolynomial.eval y u_b) w := by
      intro w hw hmin
      have hmin_u : IsLocalMin (fun x => MvPolynomial.eval x u) (T w) := by
        have hcont : ContinuousAt T.symm (T w) := T.symm.continuous.continuousAt
        have hmin' : ∀ᶠ y in 𝓝 (T.symm (T w)), MvPolynomial.eval w u_b ≤ MvPolynomial.eval y u_b := by
          rw [T.symm_apply_apply]; exact hmin
        filter_upwards [hcont.eventually hmin'] with x hx
        change MvPolynomial.eval (T w) u ≤ MvPolynomial.eval x u
        rw [← hu_b_eval w, ← T.apply_symm_apply x, ← hu_b_eval (T.symm x)]
        exact hx
      exact hno_min (T w) hw hmin_u
    have hr2 : 2 ≤ r :=
      TheoremCSmooth.lemma_codim_ge_two_of_local_graph hn hr1 hrn hk hΩb_open hΩb_bdd hΩb_fr
        h0_Ωb hM_pos hc_neg hh_pos hgrad_b (fun w => by rw [hL_b_eval]; exact hL_nonneg (T w))
        hub_bdry (fun w hw => by rw [hu_b_eval]; exact hu_le_M (T w) hw)
        hub_no_min hu_b_low hu_b_lead hL_b_low hL_b_lead
    have hN_b_eq : normalSpaceOf L b = TheoremCFull.normalSubspace hrn Qᵀ :=
      (normalSpaceOf_eq_normalSubspace_and_proj hrn hQ hh_pos hL_b_lead).1
    have hQT_orth : Qᵀ * Qᵀᵀ = 1 := by
      rw [Matrix.transpose_transpose]
      exact orth_transpose_mul_self hQ
    -- Split into `r = n` (point case) vs `2 ≤ r < n` (positive-dimensional local smooth graph).
    rcases eq_or_lt_of_le hrn with hr_eq | hr_lt
    · -- Case `r = n`: trivial chart and `lemma_complex_null_normal_lines_point`.
      subst r
      refine ⟨⟨n, hr2, ⟨{
        hr_le := le_rfl
        Q := Qᵀ
        hQ := hQT_orth
        hN_eq := hN_b_eq
        δ := 1
        hδ := zero_lt_one
        φ := fun _ => 0
        hφ_smooth := contDiffOn_const
        hφ_zero := rfl
        hfderiv_zero := fderiv_const_apply (0 : Fin n → ℝ)
        hgraph_mem := fun w _ => by
          have hcomb0 : TheoremCFull.combineVec le_rfl (0 : Fin n → ℝ) w = 0 := by
            ext i; simp [TheoremCFull.combineVec, i.isLt]
          simpa [hcomb0, Matrix.mulVec_zero] using hb
        hnormal_field := fun w _ _ => by
          have hcomb0 : TheoremCFull.combineVec le_rfl (0 : Fin n → ℝ) w = 0 := by
            ext i; simp [TheoremCFull.combineVec, i.isLt]
          rw [hcomb0, Matrix.mulVec_zero, add_zero, hN_b_eq,
            TheoremCFull.normalSubspace_eq_top_of_eq le_rfl rfl Qᵀ]
          trivial
      }⟩⟩, ?_⟩
      intro ν _ μ _ hν hμ hνμ t
      let ν' : Fin n → ℝ := Qᵀ.mulVec ν
      let μ' : Fin n → ℝ := Qᵀ.mulVec μ
      let ζ : Fin n → ℂ := fun i => (ν' i : ℂ) + Complex.I * (μ' i : ℂ)
      have hζ_null : cdotC ζ ζ = 0 := by
        have hν' : TheoremCFull.vecNormSq ν' = 1 := by
          rw [TheoremCFull.vecNormSq_orth_transpose_mulVec hQ, hν]
        have hμ' : TheoremCFull.vecNormSq μ' = 1 := by
          rw [TheoremCFull.vecNormSq_orth_transpose_mulVec hQ, hμ]
        have hνμ' : TheoremCFull.vecDot ν' μ' = 0 := by
          rw [TheoremCFull.vecDot_orth_transpose_mulVec hQ, hνμ]
        simp only [cdotC, ζ]
        have hterm : ∀ i : Fin n,
            ((ν' i : ℂ) + Complex.I * (μ' i : ℂ)) * ((ν' i : ℂ) + Complex.I * (μ' i : ℂ)) =
              ((ν' i ^ 2 - μ' i ^ 2 : ℝ) : ℂ) + Complex.I * ((2 * (ν' i * μ' i) : ℝ) : ℂ) := by
          intro i
          push_cast
          calc ((ν' i : ℂ) + Complex.I * (μ' i : ℂ)) * ((ν' i : ℂ) + Complex.I * (μ' i : ℂ))
              = (ν' i : ℂ) ^ 2 + Complex.I ^ 2 * (μ' i : ℂ) ^ 2 +
                  Complex.I * (2 * ((ν' i : ℂ) * (μ' i : ℂ))) := by ring
            _ = ((ν' i : ℂ) ^ 2 - (μ' i : ℂ) ^ 2) +
                  Complex.I * (2 * ((ν' i : ℂ) * (μ' i : ℂ))) := by rw [Complex.I_sq]; ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum]
        have hs1 : (∑ i : Fin n, (ν' i ^ 2 - μ' i ^ 2)) = 0 := by
          rw [Finset.sum_sub_distrib]
          change TheoremCFull.vecNormSq ν' - TheoremCFull.vecNormSq μ' = 0
          linarith
        have hs2 : (∑ i : Fin n, 2 * (ν' i * μ' i)) = 0 := by
          rw [← Finset.mul_sum]
          change 2 * TheoremCFull.vecDot ν' μ' = 0
          linarith
        rw [hs1, hs2]; simp
      have hlead_n : (u_b - C M).homogeneousComponent (2 * k) =
          C (c / (2 * (k : ℝ))) * (TheoremCLines.quadFull n) ^ k := by
        rw [hu_b_lead, radialModel, radialQuad, TheoremCLines.quadFull]
        congr 2
        have hfilt : (Finset.univ.filter fun i : Fin n => i.val < n) = Finset.univ := by
          ext i; simp
        rw [hfilt]
      have hline := TheoremCLines.lemma_complex_null_normal_lines_point hr2 hk hdvd_ub M c hc_neg
        hu_b_low hlead_n hζ_null t
      change MvPolynomial.eval (fun j => t * ζ j) (LewisContact.ofRealPoly u_b) = (M : ℂ) at hline
      dsimp [u_b] at hline
      rw [eval_ofRealPoly_orthSubst, eval_ofRealPoly_shiftPoly] at hline
      have hQζ : (Q.map Complex.ofRealHom).mulVec (fun j => t * ζ j) =
          fun j => t * ((ν j : ℂ) + Complex.I * (μ j : ℂ)) := by
        ext j
        have hQν : Q.mulVec ν' = ν := by
          dsimp [ν']; rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
        have hQμ : Q.mulVec μ' = μ := by
          dsimp [μ']; rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe, ζ]
        calc ∑ l : Fin n, (Q j l : ℂ) * (t * ((ν' l : ℂ) + Complex.I * (μ' l : ℂ)))
            = t * ((∑ l : Fin n, (Q j l : ℂ) * (ν' l : ℂ)) +
                Complex.I * (∑ l : Fin n, (Q j l : ℂ) * (μ' l : ℂ))) := by
              rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun l _ => by ring
          _ = t * ((Q.mulVec ν' j : ℂ) + Complex.I * (Q.mulVec μ' j : ℂ)) := by
              simp [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
          _ = t * ((ν j : ℂ) + Complex.I * (μ j : ℂ)) := by rw [hQν, hQμ]
      rw [hQζ] at hline
      exact hline
    · -- Case `2 ≤ r < n`: local smooth graph via `TheoremCSmooth.lemma_smooth_local_graph`.
      have hu_max_nhds : ∀ᶠ w in 𝓝 (0 : Fin n → ℝ), MvPolynomial.eval w u_b ≤ M :=
        Filter.eventually_of_mem (hΩb_open.mem_nhds h0_Ωb) fun w hw => by
          rw [hu_b_eval]; exact hu_le_M (T w) hw
      obtain ⟨U_y, _, φ, hUy_open, h0_Uy, _, _, hφ_cd, hφ0, hDφ0, hUy_spec, _, _⟩ :=
        TheoremCSmooth.lemma_smooth_local_graph hr1 hr_lt hk hc_neg hh_pos hgrad_b
          (fun w => by rw [hL_b_eval]; exact hL_nonneg (T w))
          hu_max_nhds hu_b_low hu_b_lead hL_b_low hL_b_lead
      -- Shrink `U_y` to an open ball `Metric.ball 0 ρ` where the graph stays in `Ω_b`
      -- and the `r × r` upper-left Hessian block `A(y)` of `L_b` has nonzero determinant.
      let A_block : (Fin (n - r) → ℝ) → Matrix (Fin r) (Fin r) ℝ := fun y =>
        Matrix.of fun a i =>
          hessMat L_b (TheoremCSmooth.combineGraph hrn φ y)
            ⟨a.val, lt_of_lt_of_le a.isLt hrn⟩ ⟨i.val, lt_of_lt_of_le i.isLt hrn⟩
      have hcomb_cont : ContinuousOn (TheoremCSmooth.combineGraph hrn φ) U_y := by
        have hpair : ContinuousOn (fun y : Fin (n - r) → ℝ => (y, φ y)) U_y :=
          continuousOn_id.prodMk hφ_cd.continuousOn
        exact (TheoremCSmooth.splitEquiv hrn).continuous.comp_continuousOn hpair
      have hdet_cont : ContinuousOn (fun y => (A_block y).det) U_y := by
        have hA_cont : ContinuousOn A_block U_y := by
          refine continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun i => ?_
          exact (TheoremCSmooth.continuous_eval _).comp_continuousOn hcomb_cont
        exact Continuous.comp_continuousOn continuous_id.matrix_det hA_cont
      have hA0 : A_block 0 = Matrix.diagonal (fun _ : Fin r => 2 * h) := by
        have hg0 : TheoremCSmooth.combineGraph hrn φ 0 = 0 := by
          dsimp [TheoremCSmooth.combineGraph]; rw [hφ0, TheoremCSmooth.combineZY_zero]
        ext a i
        simp only [A_block, Matrix.of_apply, hg0, hessMat_zero_of_radialQuad hL_b_lead,
          Matrix.diagonal_apply, a.isLt, ↓reduceIte]
        have hiff : (⟨a.val, lt_of_lt_of_le a.isLt hrn⟩ : Fin n) =
            ⟨i.val, lt_of_lt_of_le i.isLt hrn⟩ ↔ a = i :=
          ⟨fun heq => Fin.ext (congrArg (Fin.val : Fin n → ℕ) heq), fun heq => by rw [heq]⟩
        by_cases hai : a = i
        · subst hai; simp
        · simp [hai, mt hiff.mp hai]
      have hdet0_ne : (A_block 0).det ≠ 0 := by
        rw [hA0, Matrix.det_diagonal]
        exact Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
      have hcomb0_Ωb : TheoremCSmooth.combineGraph hrn φ 0 ∈ Ω_b := by
        have hg0 : TheoremCSmooth.combineGraph hrn φ 0 = 0 := by
          dsimp [TheoremCSmooth.combineGraph]; rw [hφ0, TheoremCSmooth.combineZY_zero]
        rw [hg0]; exact h0_Ωb
      have hev_patch : ∀ᶠ y in 𝓝 (0 : Fin (n - r) → ℝ),
          y ∈ U_y ∧ TheoremCSmooth.combineGraph hrn φ y ∈ Ω_b ∧ (A_block y).det ≠ 0 := by
        have h1 : U_y ∈ 𝓝 (0 : Fin (n - r) → ℝ) := hUy_open.mem_nhds h0_Uy
        have h2 : ∀ᶠ y in 𝓝 (0 : Fin (n - r) → ℝ), TheoremCSmooth.combineGraph hrn φ y ∈ Ω_b :=
          (hcomb_cont.continuousAt h1).eventually (hΩb_open.mem_nhds hcomb0_Ωb)
        have h3 : ∀ᶠ y in 𝓝 (0 : Fin (n - r) → ℝ), (A_block y).det ≠ 0 :=
          (hdet_cont.continuousAt h1).eventually (isOpen_ne.mem_nhds hdet0_ne)
        exact Filter.Eventually.and (Filter.eventually_of_mem h1 fun _ hy => hy) (h2.and h3)
      obtain ⟨ρ, hρ_pos, hρ_spec⟩ := Metric.eventually_nhds_iff.mp hev_patch
      have hball_sub : Metric.ball (0 : Fin (n - r) → ℝ) ρ ⊆ U_y :=
        fun y hy => (hρ_spec (by simpa [Metric.mem_ball] using hy)).1
      have hball_Ωb : ∀ y ∈ Metric.ball (0 : Fin (n - r) → ℝ) ρ,
          TheoremCSmooth.combineGraph hrn φ y ∈ Ω_b :=
        fun y hy => (hρ_spec (by simpa [Metric.mem_ball] using hy)).2.1
      have hball_det : ∀ y ∈ Metric.ball (0 : Fin (n - r) → ℝ) ρ, (A_block y).det ≠ 0 :=
        fun y hy => (hρ_spec (by simpa [Metric.mem_ball] using hy)).2.2
      have hcomb_eq_vec : ∀ y : Fin (n - r) → ℝ,
          TheoremCFull.combineVec hrn (φ y) y = TheoremCSmooth.combineGraph hrn φ y :=
        fun _ => rfl
      have hker_ball : ∀ y ∈ Metric.ball (0 : Fin (n - r) → ℝ) ρ, ∀ j : Fin (n - r),
          (hessMat L_b (TheoremCSmooth.combineGraph hrn φ y)).mulVec
            (TheoremCFull.combineVec hrn (fderiv ℝ φ y (Pi.single j 1)) (Pi.single j 1)) = 0 :=
        fun y hy j =>
          hessMat_mulVec_tangent_eq_zero hrn
            (fun w => by rw [hL_b_eval]; exact hL_nonneg (T w))
            hUy_open (hφ_cd.of_le le_top)
            (fun y' hy' => (hUy_spec y' hy').1) (hball_sub hy) j
      -- Helper: lifting vectors from `range (hessMat L_b (γ y))` to `normalSpaceOf L (T (γ y))`.
      have hlift_range : ∀ (w : Fin n → ℝ) (v : Fin n → ℝ),
          v ∈ LinearMap.range (Matrix.toLin' (hessMat L_b w)) →
          Q.mulVec v ∈ normalSpaceOf L (b + Q.mulVec w) := by
        intro w v hv
        rw [LinearMap.mem_range] at hv
        obtain ⟨z, rfl⟩ := hv
        rw [normalSpaceOf, LinearMap.mem_range]
        refine ⟨Q.mulVec z, ?_⟩
        change (hessMat L (b + Q.mulVec w)).mulVec (Q.mulVec z) =
          Q.mulVec ((hessMat L_b w).mulVec z)
        rw [hessMat_orthSubst_shiftPoly b w Q L, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        have hQeq : Q * (Qᵀ * hessMat L (b + Q.mulVec w) * Q) = hessMat L (b + Q.mulVec w) * Q := by
          calc Q * (Qᵀ * hessMat L (b + Q.mulVec w) * Q)
              = (Q * Qᵀ) * hessMat L (b + Q.mulVec w) * Q := by simp only [mul_assoc]
            _ = hessMat L (b + Q.mulVec w) * Q := by rw [hQ, one_mul]
        rw [hQeq]
      -- Construct `LocalSmoothGraphAt ℳ (normalSpaceOf L) b r`!
      have hchart : TheoremCFull.LocalSmoothGraphAt ℳ (normalSpaceOf L) b r :=
        { hr_le := hrn
          Q := Qᵀ
          hQ := hQT_orth
          hN_eq := hN_b_eq
          δ := ρ
          hδ := hρ_pos
          φ := φ
          hφ_smooth := (hφ_cd.mono hball_sub).of_le le_top
          hφ_zero := hφ0
          hfderiv_zero := hDφ0
          hgraph_mem := fun y hy => by
            rw [Matrix.transpose_transpose, hcomb_eq_vec]
            refine ⟨subset_closure (hball_Ωb y hy), ?_⟩
            have := (hUy_spec y (hball_sub hy)).2
            rwa [hu_b_eval] at this
          hnormal_field := fun y hy v_z => by
            rw [Matrix.transpose_transpose, hcomb_eq_vec]
            have hblk := (combineVec_normal_mem_range_hessMat hrn
              (hessMat_transpose L_b _) φ y (hker_ball y hy) (hball_det y hy)).1 v_z
            exact hlift_range _ _ ⟨_, hblk⟩ }
      -- Construct smooth normal coordinates `nc` and restrict to `ρ' = min nc.ρ₀ ρ` so `nc'.U₀ ⊆ ball 0 ρ`.
      let nc := TheoremCLines.mkNormalCoords hrn hρ_pos φ
        ((hφ_cd.mono hball_sub).of_le le_top) hφ0 hDφ0
      let ρ' : ℝ := min nc.ρ₀ ρ
      have hρ'_pos : 0 < ρ' := lt_min nc.hρ₀ hρ_pos
      let nc' : TheoremCLines.NormalCoords n r hrn :=
        { ρ₀ := ρ'
          hρ₀ := hρ'_pos
          φ := nc.φ
          hφ_smooth := nc.hφ_smooth.mono (Metric.ball_subset_ball (min_le_left _ _))
          hφ0 := nc.hφ0
          hDφ0 := nc.hDφ0
          ν := nc.ν
          hν_smooth := fun i => (nc.hν_smooth i).mono (Metric.ball_subset_ball (min_le_left _ _))
          hν0 := nc.hν0
          hν_ortho := fun y hy => nc.hν_ortho y (Metric.ball_subset_ball (min_le_left _ _) hy)
          hν_normal := fun y hy => nc.hν_normal y (Metric.ball_subset_ball (min_le_left _ _) hy) }
      have hnc'_sub : nc'.U₀ ⊆ Metric.ball 0 ρ := Metric.ball_subset_ball (min_le_right _ _)
      -- At every `y ∈ nc'.U₀`, `x_y = b + Q.mulVec (nc'.σ y) ∈ ℳ ⊆ Ω`, giving local data `(Q_y, r_y, c_y, h_y)`.
      have hpatch_data : ∀ y ∈ nc'.U₀,
          ∃ (Q_y : Matrix (Fin n) (Fin n) ℝ) (r_y : ℕ) (c_y h_y : ℝ),
            Q_y * Q_yᵀ = 1 ∧ r_y ≤ n ∧ c_y < 0 ∧ 0 < h_y ∧
            TheoremCSetup.polyOrder
              (TheoremCSetup.shiftPoly (b + Q.mulVec (nc'.σ y)) u - C M) = 2 * k ∧
            orthSubst Q_y (TheoremCSetup.lowestHomog
              (TheoremCSetup.shiftPoly (b + Q.mulVec (nc'.σ y)) u - C M)) =
              radialModel r_y (c_y / (2 * (k : ℝ))) k ∧
            homogeneousComponent 2
              (orthSubst Q_y (TheoremCSetup.shiftPoly (b + Q.mulVec (nc'.σ y)) L)) =
              C h_y * radialQuad n r_y := by
        intro y hy
        have hyρ : y ∈ Metric.ball 0 ρ := hnc'_sub hy
        have hxy_Ω : b + Q.mulVec (nc'.σ y) ∈ Ω := hball_Ωb y hyρ
        have hxy_u : MvPolynomial.eval (b + Q.mulVec (nc'.σ y)) u = M := by
          have := (hUy_spec y (hball_sub hyρ)).2
          rwa [hu_b_eval] at this
        have hxy_ℳ : b + Q.mulVec (nc'.σ y) ∈ ℳ := ⟨subset_closure hxy_Ω, hxy_u⟩
        obtain ⟨hord_y, _, Q_y, r_y, c_y, h_y, hQy, _, hry_n, hcy, hhy, _, _, hQyP, hLy_ord, hLy_low⟩ :=
          hlocal (b + Q.mulVec (nc'.σ y)) hxy_Ω (Or.inl (hℳ_localMax _ hxy_ℳ))
        rw [hxy_u] at hord_y hQyP
        refine ⟨Q_y, r_y, c_y, h_y, hQy, hry_n, hcy, hhy, hord_y, hQyP, ?_⟩
        simpa [TheoremCSetup.lowestHomog, hLy_ord] using hLy_low
      classical
      let c_fn : (Fin (n - r) → ℝ) → ℝ := fun y =>
        if hy : y ∈ nc'.U₀ then
          (Classical.choose (Classical.choose_spec (Classical.choose_spec (hpatch_data y hy))))
        else -1
      have hc_fn_neg : ∀ y ∈ nc'.U₀, c_fn y < 0 := by
        intro y hy
        simp only [c_fn, hy, ↓reduceDIte]
        exact (Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec (Classical.choose_spec (hpatch_data y hy))))).2.2.1
      have hν_mem_patch : ∀ y ∈ nc'.U₀, ∀ i : Fin r,
          Q.mulVec (nc'.ν i y) ∈ normalSpaceOf L (b + Q.mulVec (nc'.σ y)) := by
        intro y hy i
        have hyρ : y ∈ Metric.ball 0 ρ := hnc'_sub hy
        have horth_j : ∀ j : Fin (n - r),
            TheoremCFull.vecDot (nc'.ν i y)
              (TheoremCFull.combineVec hrn (fderiv ℝ φ y (Pi.single j 1)) (Pi.single j 1)) = 0 :=
          fun j => nc'.hν_normal y hy i j
        have hmem_Lb := (combineVec_normal_mem_range_hessMat hrn
          (hessMat_transpose L_b _) φ y (hker_ball y hyρ) (hball_det y hyρ)).2 (nc'.ν i y) horth_j
        exact hlift_range _ _ hmem_Lb
      have hpull_patch : ∀ y ∈ nc'.U₀,
          (∀ d < 2 * k, (TheoremCLines.vPullbackAt nc' y (u_b - C M)).homogeneousComponent d = 0) ∧
          (TheoremCLines.vPullbackAt nc' y (u_b - C M)).homogeneousComponent (2 * k) =
            C (c_fn y / (2 * (k : ℝ))) * (TheoremCLines.quadFull r) ^ k := by
        intro y hy
        let hpd := hpatch_data y hy
        let Q_y := Classical.choose hpd
        let h1 := Classical.choose_spec hpd
        let r_y := Classical.choose h1
        let h2 := Classical.choose_spec h1
        let c_y := Classical.choose h2
        let h3 := Classical.choose_spec h2
        let h_y := Classical.choose h3
        have hspec := Classical.choose_spec h3
        have hcfn : c_fn y = c_y := by
          trans (Classical.choose (Classical.choose_spec (Classical.choose_spec (hpatch_data y hy))))
          · simp only [c_fn, hy, ↓reduceDIte]
          · rfl
        rw [hcfn]
        exact pullback_normal_homog_of_local nc' hy hQ hspec.1 hspec.2.1 hspec.2.2.2.1
          (hν_mem_patch y hy) hspec.2.2.2.2.1 hspec.2.2.2.2.2.1 hspec.2.2.2.2.2.2
      refine ⟨⟨r, hr2, ⟨hchart⟩⟩, ?_⟩
      intro ν hν_mem μ hμ_mem hν hμ hνμ t
      -- Express `ν, μ ∈ normalSpaceOf L b = normalSubspace hrn Qᵀ` in normal coordinates `ν_z, μ_z ∈ ℝʳ`.
      rw [hN_b_eq, TheoremCFull.mem_normalSubspace_iff] at hν_mem hμ_mem
      let ν_z : Fin r → ℝ := TheoremCFull.splitNormal hrn (Qᵀ.mulVec ν)
      let μ_z : Fin r → ℝ := TheoremCFull.splitNormal hrn (Qᵀ.mulVec μ)
      have hν_eq : Qᵀ.mulVec ν = TheoremCFull.combineVec hrn ν_z 0 := by
        conv_lhs => rw [← TheoremCFull.combineVec_split hrn (Qᵀ.mulVec ν), hν_mem]
      have hμ_eq : Qᵀ.mulVec μ = TheoremCFull.combineVec hrn μ_z 0 := by
        conv_lhs => rw [← TheoremCFull.combineVec_split hrn (Qᵀ.mulVec μ), hμ_mem]
      have hνz_unit : TheoremCFull.vecNormSq ν_z = 1 := by
        have h1 : TheoremCFull.vecNormSq (Qᵀ.mulVec ν) = 1 := by
          rw [TheoremCFull.vecNormSq_orth_transpose_mulVec hQ, hν]
        rw [hν_eq, TheoremCFull.vecNormSq_combineVec, TheoremCFull.vecNormSq_zero, add_zero] at h1
        exact h1
      have hμz_unit : TheoremCFull.vecNormSq μ_z = 1 := by
        have h1 : TheoremCFull.vecNormSq (Qᵀ.mulVec μ) = 1 := by
          rw [TheoremCFull.vecNormSq_orth_transpose_mulVec hQ, hμ]
        rw [hμ_eq, TheoremCFull.vecNormSq_combineVec, TheoremCFull.vecNormSq_zero, add_zero] at h1
        exact h1
      have hνμz_orth : TheoremCFull.vecDot ν_z μ_z = 0 := by
        have h1 : TheoremCFull.vecDot (Qᵀ.mulVec ν) (Qᵀ.mulVec μ) = 0 := by
          rw [TheoremCFull.vecDot_orth_transpose_mulVec hQ, hνμ]
        rw [hν_eq, hμ_eq, TheoremCFull.vecDot_combineVec, TheoremCFull.vecDot_zero_left,
          add_zero] at h1
        exact h1
      let ζ : Fin r → ℂ := fun i => (ν_z i : ℂ) + Complex.I * (μ_z i : ℂ)
      have hζ_null : cdotC ζ ζ = 0 := by
        simp only [cdotC, ζ]
        have hterm : ∀ i : Fin r,
            ((ν_z i : ℂ) + Complex.I * (μ_z i : ℂ)) * ((ν_z i : ℂ) + Complex.I * (μ_z i : ℂ)) =
              ((ν_z i ^ 2 - μ_z i ^ 2 : ℝ) : ℂ) + Complex.I * ((2 * (ν_z i * μ_z i) : ℝ) : ℂ) := by
          intro i
          push_cast
          calc ((ν_z i : ℂ) + Complex.I * (μ_z i : ℂ)) * ((ν_z i : ℂ) + Complex.I * (μ_z i : ℂ))
              = (ν_z i : ℂ) ^ 2 + Complex.I ^ 2 * (μ_z i : ℂ) ^ 2 +
                  Complex.I * (2 * ((ν_z i : ℂ) * (μ_z i : ℂ))) := by ring
            _ = ((ν_z i : ℂ) ^ 2 - (μ_z i : ℂ) ^ 2) +
                  Complex.I * (2 * ((ν_z i : ℂ) * (μ_z i : ℂ))) := by rw [Complex.I_sq]; ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum]
        have hs1 : (∑ i : Fin r, (ν_z i ^ 2 - μ_z i ^ 2)) = 0 := by
          rw [Finset.sum_sub_distrib]
          change TheoremCFull.vecNormSq ν_z - TheoremCFull.vecNormSq μ_z = 0
          linarith
        have hs2 : (∑ i : Fin r, 2 * (ν_z i * μ_z i)) = 0 := by
          rw [← Finset.mul_sum]
          change 2 * TheoremCFull.vecDot ν_z μ_z = 0
          linarith
        rw [hs1, hs2]; simp
      have hline := TheoremCLines.lemma_complex_null_normal_lines nc' hr2 hk hdvd_ub M c_fn hc_fn_neg
        (fun y hy => (hpull_patch y hy).1) (fun y hy => (hpull_patch y hy).2) hζ_null t
      change MvPolynomial.eval (fun j => t * TheoremCLines.liftNormal (fun i => nc'.ν i 0) ζ j)
        (LewisContact.ofRealPoly u_b) = (M : ℂ) at hline
      dsimp [u_b] at hline
      rw [eval_ofRealPoly_orthSubst, eval_ofRealPoly_shiftPoly] at hline
      have hlift_eq : TheoremCLines.liftNormal (fun i => nc'.ν i 0) ζ =
          fun l => (Qᵀ.mulVec ν l : ℂ) + Complex.I * (Qᵀ.mulVec μ l : ℂ) := by
        ext l
        rw [hν_eq, hμ_eq]
        simp only [TheoremCLines.liftNormal, nc'.hν0, TheoremCLines.combine, TheoremCFull.combineVec]
        by_cases hl : l.val < r
        · simp only [hl, ↓reduceDIte]
          rw [Finset.sum_eq_single ⟨l.val, hl⟩]
          · simp [ζ]
          · intro i _ hi
            have hne : (⟨l.val, hl⟩ : Fin r) ≠ i := Ne.symm hi
            simp [Pi.single_eq_of_ne hne]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        · simp [hl]
      have hQlift : (Q.map Complex.ofRealHom).mulVec
            (fun j => t * TheoremCLines.liftNormal (fun i => nc'.ν i 0) ζ j) =
          fun j => t * ((ν j : ℂ) + Complex.I * (μ j : ℂ)) := by
        rw [hlift_eq]
        ext j
        have hQν : Q.mulVec (Qᵀ.mulVec ν) = ν := by
          rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
        have hQμ : Q.mulVec (Qᵀ.mulVec μ) = μ := by
          rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe]
        calc ∑ l : Fin n, (Q j l : ℂ) * (t * ((Qᵀ.mulVec ν l : ℂ) + Complex.I * (Qᵀ.mulVec μ l : ℂ)))
            = t * ((∑ l : Fin n, (Q j l : ℂ) * (Qᵀ.mulVec ν l : ℂ)) +
                Complex.I * (∑ l : Fin n, (Q j l : ℂ) * (Qᵀ.mulVec μ l : ℂ))) := by
              rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun l _ => by ring
          _ = t * ((Q.mulVec (Qᵀ.mulVec ν) j : ℂ) + Complex.I * (Q.mulVec (Qᵀ.mulVec μ) j : ℂ)) := by
              simp [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
          _ = t * ((ν j : ℂ) + Complex.I * (μ j : ℂ)) := by rw [hQν, hQμ]
      rw [hQlift] at hline
      exact hline
  -- Step 5: Theorem A on `u_d` + Lemma 5.5 (`lemma_full_projection_of_orth_unit`) → `u_d` radial!
  set d : ℕ := u.totalDegree
  have hd2 : 2 ≤ d := by omega
  set u_d : MvPolynomial (Fin n) ℝ := homogeneousComponent d u
  have hud_ne : u_d ≠ 0 := homogeneousComponent_totalDegree_ne_zero hu_ne
  have hud_hom : u_d.IsHomogeneous d := homogeneousComponent_isHomogeneous d u
  have hA := LewisContact.main_classification hud_ne hd2 hud_hom htop_dvd
  obtain ⟨Proj, hProj_ne, hProj_sym, hProj_idem, hProj_iff⟩ :=
    TheoremCFull.exists_null_proj_of_theoremA hd2 hA
  have hProj_orth : ∀ b ∈ ℳ, ∀ ν ∈ normalSpaceOf L b, ∀ μ ∈ normalSpaceOf L b,
      TheoremCFull.vecNormSq ν = 1 → TheoremCFull.vecNormSq μ = 1 →
      TheoremCFull.vecDot ν μ = 0 →
      TheoremCFull.vecDot (Proj.mulVec ν) ν = TheoremCFull.vecDot (Proj.mulVec μ) μ ∧
        TheoremCFull.vecDot (Proj.mulVec ν) μ = 0 := by
    intro b hb ν hνm μ hμm hν hμ hνμ
    have hline := (hℳ_geom b hb).2 ν hνm μ hμm hν hμ hνμ
    have hud0 := eval_top_homog_eq_zero_of_line_const u (by omega) b
      (fun j => (ν j : ℂ) + Complex.I * (μ j : ℂ)) M hline
    have hcdot0 := (hProj_iff _).mp hud0
    exact proj_orth_of_cdotC_add_I_eq_zero hProj_sym hcdot0
  have hProj_one : Proj = 1 :=
    TheoremCFull.lemma_full_projection_of_orth_unit hn hℳ_ne hℳ_compact hProj_ne hProj_sym
      hProj_idem (normalSpaceOf L) (fun b hb => (hℳ_geom b hb).1) hProj_orth
  have hfull_null : ∀ ζ : Fin n → ℂ,
      MvPolynomial.eval ζ (LewisContact.ofRealPoly u_d) = 0 ↔ cdotC ζ ζ = 0 := by
    intro ζ
    rw [hProj_iff ζ, hProj_one, Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _),
      Matrix.one_mulVec]
  obtain ⟨⟨m, hm_eq⟩, a₀, ha₀_ne, hud_rad⟩ :=
    TheoremCFull.top_homog_radial_of_full_proj hn hd2 hA hfull_null
  have hd_2m : d = 2 * m := by omega
  have hm1 : 1 ≤ m := by omega
  have hd_div : d / 2 = m := by omega
  rw [hd_div] at hud_rad
  -- Step 6: Theorem B → `u(x) = U(|x - a|²)`.
  obtain ⟨a, U, hu_rad⟩ :=
    (TheoremB.theoremB_iff hn hm1 hd_2m ha₀_ne (hd_2m ▸ hud_rad)).mp hdvd_q
  have hU_deg : 1 ≤ U.natDegree := by
    by_contra hlt
    have h0 : U.natDegree = 0 := by omega
    have hUC : U = Polynomial.C (U.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
    have huC : u = C (U.coeff 0) := by
      conv_lhs => rw [hu_rad, hUC, Polynomial.aeval_C]
      rfl
    have hdeg0 : u.totalDegree = 0 := by rw [huC, MvPolynomial.totalDegree_C]
    omega
  -- Step 7: `theoremC_domain_is_ball` → `Ω = B_R(a)`.
  have hU_bdry : ∀ x ∈ frontier Ω, U.eval (∑ i : Fin n, (x i - a i) ^ 2) = 0 := by
    intro x hx
    have h1 := hu_bdry x hx
    rw [hu_rad, TheoremCSetup.eval_poly_aeval] at h1
    simpa [map_sum, map_pow, map_sub, eval_X, eval_C] using h1
  obtain ⟨R, hR_pos, hΩ_ball⟩ :=
    TheoremCFull.theoremC_domain_is_ball hn hΩ_ne hΩ_open hΩ_bdd hfront_conn a hU_deg hU_bdry
  -- Step 8: Rotational invariance of `f` on `B_R(a)` → `f(x) = P(|x - a|²)`.
  have hG_ne : gradSq u ≠ 0 := by
    intro hG0
    have hL0 : L = 0 := by
      refine MvPolynomial.funext fun x => eq_zero_of_pow_eq_zero (n := 2 * k - 1) ?_
      have := congr_arg (MvPolynomial.eval x) hG_eq
      rw [hG0, map_zero, map_pow] at this
      exact this.symm
    obtain ⟨_, _, _, r_b, _, h_b, _, hr1_b, _, _, hh_b, _, _, _, _, hL_low⟩ :=
      hlocal b₀ (hℳ_sub_Ω ⟨hb₀_cl, rfl⟩) (Or.inl (hℳ_localMax b₀ ⟨hb₀_cl, rfl⟩))
    rw [hL0, map_zero, map_zero, TheoremCSetup.lowestHomog, map_zero] at hL_low
    have hev := congr_arg (MvPolynomial.eval (Pi.single (0 : Fin n) (1 : ℝ))) hL_low
    rw [map_zero, map_mul, eval_C, TheoremCSetup.eval_pi_single_radialQuad hr1_b,
      mul_one] at hev
    linarith
  let U_nz : Set (Fin n → ℝ) := {x ∈ Ω | 0 < MvPolynomial.eval x (gradSq u)}
  have hUnz_open : IsOpen U_nz := by
    change IsOpen (Ω ∩ {x : Fin n → ℝ | (0 : ℝ) < MvPolynomial.eval x (gradSq u)})
    exact hΩ_open.inter (isOpen_lt continuous_const (TheoremCSmooth.continuous_eval (gradSq u)))
  have hUnz_ne : U_nz.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hG0_Ω : ∀ x ∈ Ω, MvPolynomial.eval x (gradSq u) = 0 := by
      intro x hx
      have hnn : 0 ≤ MvPolynomial.eval x (gradSq u) := by
        simp only [gradSq, map_sum, map_pow]
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      refine le_antisymm ?_ hnn
      by_contra hpos
      have hx_mem : x ∈ U_nz := ⟨hx, not_le.mp hpos⟩
      rw [hemp] at hx_mem
      exact hx_mem
    exact hG_ne (WeakPHarmonic.mvPoly_eq_zero_of_eval_eq_zero_on_open hΩ_open hΩ_ne (gradSq u) hG0_Ω)
  have hf_inv : ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q * Qᵀ = 1 →
      ∀ x : Fin n → ℝ, ∑ i : Fin n, (x i - a i) ^ 2 < R ^ 2 →
      MvPolynomial.eval (a + Q.mulVec (x - a)) f = MvPolynomial.eval x f := by
    intro Q hQ
    have hu_shift : TheoremCSetup.shiftPoly a u = Polynomial.aeval (radialQuad n n) U := by
      rw [hu_rad, ← Polynomial.aeval_algHom_apply]
      refine congrArg (fun g => Polynomial.aeval g U) ?_
      rw [radialQuad]
      have hfilt : (Finset.univ.filter fun i : Fin n => i.val < n) = Finset.univ := by
        ext i; simp
      rw [hfilt, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_pow, map_sub, TheoremCSetup.shiftPoly_X, TheoremCSetup.shiftPoly_C,
        add_sub_cancel_right]
    have hu_orth : orthSubst Q (TheoremCSetup.shiftPoly a u) = TheoremCSetup.shiftPoly a u := by
      rw [hu_shift, ← Polynomial.aeval_algHom_apply, TheoremCFull.orthSubst_radialQuad_full hQ]
    have hG_orth : ∀ x : Fin n → ℝ,
        MvPolynomial.eval (a + Q.mulVec (x - a)) (gradSq u) = MvPolynomial.eval x (gradSq u) := by
      intro x
      have h1 : orthSubst Q (TheoremCSetup.shiftPoly a (gradSq u)) =
          TheoremCSetup.shiftPoly a (gradSq u) := by
        rw [← TheoremCSetup.gradSq_shiftPoly, ← gradSq_orthSubst hQ, hu_orth,
          TheoremCSetup.gradSq_shiftPoly]
      have hev := congr_arg (MvPolynomial.eval (x - a)) h1
      simpa [TheoremCSetup.eval_orthSubst, TheoremCSetup.eval_shiftPoly, add_sub_cancel] using hev
    have hpLap_orth : ∀ x : Fin n → ℝ,
        MvPolynomial.eval (a + Q.mulVec (x - a)) (pLapPoly p u) =
          MvPolynomial.eval x (pLapPoly p u) := by
      intro x
      have h1 : orthSubst Q (TheoremCSetup.shiftPoly a (pLapPoly p u)) =
          TheoremCSetup.shiftPoly a (pLapPoly p u) := by
        rw [← TheoremCSetup.pLapPoly_shiftPoly, ← pLapPoly_orthSubst hQ, hu_orth,
          TheoremCSetup.pLapPoly_shiftPoly]
      have hev := congr_arg (MvPolynomial.eval (x - a)) h1
      simpa [TheoremCSetup.eval_orthSubst, TheoremCSetup.eval_shiftPoly, add_sub_cancel] using hev
    let Δf : MvPolynomial (Fin n) ℝ :=
      orthSubst Q (TheoremCSetup.shiftPoly a f) - TheoremCSetup.shiftPoly a f
    let V_nz : Set (Fin n → ℝ) := {y : Fin n → ℝ | a + y ∈ U_nz}
    have hVnz_open : IsOpen V_nz := hUnz_open.preimage (continuous_const.add continuous_id)
    have hVnz_ne : V_nz.Nonempty := by
      obtain ⟨x, hx⟩ := hUnz_ne
      exact ⟨x - a, by simpa [V_nz, add_sub_cancel] using hx⟩
    have hΔf_zero : Δf = 0 := by
      refine WeakPHarmonic.mvPoly_eq_zero_of_eval_eq_zero_on_open hVnz_open hVnz_ne Δf fun y hy => ?_
      set x := a + y
      have hx_Ω : x ∈ Ω := hy.1
      have hx_G : 0 < MvPolynomial.eval x (gradSq u) := hy.2
      have hx'_Ω : a + Q.mulVec (x - a) ∈ Ω := by
        rw [hΩ_ball] at hx_Ω ⊢
        change TheoremCFull.vecNormSq ((a + Q.mulVec (x - a)) - a) < R ^ 2
        rw [add_sub_cancel_left, TheoremCFull.vecNormSq_orth_mulVec hQ]
        exact hx_Ω
      have hx'_G : 0 < MvPolynomial.eval (a + Q.mulVec (x - a)) (gradSq u) := by
        rwa [hG_orth x]
      have hp1 := hpde x hx_Ω hx_G
      have hp2 := hpde (a + Q.mulVec (x - a)) hx'_Ω hx'_G
      rw [hpLap_orth x, hG_orth x] at hp2
      have heq_mul : MvPolynomial.eval (a + Q.mulVec (x - a)) f *
            (MvPolynomial.eval x (gradSq u)) ^ ((4 - p) / 2) =
          MvPolynomial.eval x f * (MvPolynomial.eval x (gradSq u)) ^ ((4 - p) / 2) := by
        linarith
      have hpow_ne : (MvPolynomial.eval x (gradSq u)) ^ ((4 - p) / 2) ≠ 0 :=
        ne_of_gt (Real.rpow_pos_of_pos hx_G _)
      have hfeq := mul_right_cancel₀ hpow_ne heq_mul
      dsimp [Δf]
      rw [map_sub, TheoremCSetup.eval_orthSubst, TheoremCSetup.eval_shiftPoly,
        TheoremCSetup.eval_shiftPoly]
      have hy_eq : x - a = y := add_sub_cancel_left a y
      have hxy_eq : a + y = x := rfl
      rw [hxy_eq, ← hy_eq, hfeq, sub_self]
    intro x _
    have hev := congr_arg (MvPolynomial.eval (x - a)) hΔf_zero
    simp only [Δf, map_sub, map_zero, TheoremCSetup.eval_orthSubst,
      TheoremCSetup.eval_shiftPoly, add_sub_cancel] at hev
    exact sub_eq_zero.mp hev
  obtain ⟨P, hf_rad⟩ := TheoremCFull.theoremC_rhs_is_radial hn a hR_pos f hf_inv
  exact ⟨a, R, P, U, k, hR_pos, hk, hΩ_ball, hf_rad, hp_eq, hu_rad⟩

/-- **Theorem C (`avybc:thmc`)**: Let `Ω ⊂ ℝⁿ` (`n ≥ 2`) be a bounded domain with connected
boundary, `1 < p < ∞`, `p ≠ 2`, and `f` a real polynomial with `f > 0` in `Ω`. The Dirichlet
problem `-div(|∇u|^{p-2} ∇u) = f` in `Ω`, `u = 0` on `∂Ω`, has a real polynomial weak solution
if and only if `Ω = B_R(a)`, `f(x) = P(|x - a|²)`, and `p = 2k / (2k - 1)` for some `a ∈ ℝⁿ`,
`R > 0`, univariate real polynomial `P`, and integer `k ≥ 2`. -/
theorem theoremC_iff {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2)
    {Ω : Set (Fin n → ℝ)} (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hfront_conn : IsConnected (frontier Ω))
    {f : MvPolynomial (Fin n) ℝ} (hf_pos : ∀ x ∈ Ω, 0 < MvPolynomial.eval x f) :
    (∃ u : MvPolynomial (Fin n) ℝ,
      (∀ x ∈ frontier Ω, MvPolynomial.eval x u = 0) ∧
      WeakPHarmonic.IsWeakPPoisson p Ω (fun x => MvPolynomial.eval x f)
        (fun x => MvPolynomial.eval x u)) ↔
    (∃ (a : Fin n → ℝ) (R : ℝ) (P : Polynomial ℝ) (k : ℕ),
      0 < R ∧ 2 ≤ k ∧
      Ω = {x : Fin n → ℝ | ∑ i : Fin n, (x i - a i) ^ 2 < R ^ 2} ∧
      f = Polynomial.aeval (∑ i : Fin n, (MvPolynomial.X i - MvPolynomial.C (a i)) ^ 2) P ∧
      p = (2 * (k : ℝ)) / (2 * (k : ℝ) - 1)) := by
  constructor
  · rintro ⟨u, hu_bdry, hu_sol⟩
    obtain ⟨a, R, P, _, k, hR, hk, hΩ_ball, hf_rad, hp_eq, _⟩ :=
      theoremC_solution_radial hn hp hp2 hΩ_open hΩ_conn hΩ_ne hΩ_bdd hfront_conn
        hf_pos hu_bdry hu_sol
    exact ⟨a, R, P, k, hR, hk, hΩ_ball, hf_rad, hp_eq⟩
  · rintro ⟨a, R, P, k, hR, hk, hΩ_ball, hf_rad, hp_eq⟩
    obtain ⟨u, Q, _, _, _, _, _, _, hu_sph, _, hu_flux, hu_div⟩ :=
      TheoremCSetup.theoremC_converse_poly hn hk hp_eq a hR P
    refine ⟨u, ?_, ?_⟩
    · intro x hx
      rw [hΩ_ball, mem_frontier_euclidBall_iff a hR] at hx
      exact hu_sph x hx
    · intro φ hφ
      let F : (Fin n → ℝ) → (Fin n → ℝ) :=
        fun y i => -(Q.eval (∑ j : Fin n, (y j - a j) ^ 2)) * (y i - a i)
      have hF_c1 : ContDiffOn ℝ 1 F Ω := by
        refine contDiffOn_pi.mpr fun i => ?_
        let FP : MvPolynomial (Fin n) ℝ :=
          -(Polynomial.aeval (∑ j : Fin n, (X j - C (a j)) ^ 2) Q) * (X i - C (a i))
        have hFP : (fun y => F y i) = fun y => MvPolynomial.eval y FP := by
          ext y
          simp only [F, FP, map_mul, map_neg, TheoremCSetup.eval_poly_aeval, map_sum, map_pow,
            map_sub, eval_X, eval_C]
        rw [hFP]
        exact (WeakPHarmonic.contDiff_mvPoly (k := 1) FP).contDiffOn
      have hflux_eq : ∀ x : Fin n → ℝ,
          WeakPHarmonic.pFlux p (WeakPHarmonic.gradVec (fun y => MvPolynomial.eval y u) x) =
            F x := by
        intro x
        have hgv : WeakPHarmonic.gradVec (fun y => MvPolynomial.eval y u) x =
            fun i => MvPolynomial.eval x (pderiv i u) :=
          funext fun i => WeakPHarmonic.gradVec_mvPoly u x i
        rw [hgv]
        simpa [WeakPHarmonic.pFlux, WeakPHarmonic.vecNormSq, gradSq, map_sum, map_pow, F]
          using hu_flux x
      simp_rw [hflux_eq]
      rw [WeakPHarmonic.integral_vecDot_gradVec_eq_neg_integral_div hΩ_open hF_c1 hφ,
        ← integral_neg]
      refine setIntegral_congr_fun hΩ_open.measurableSet fun x _ => ?_
      rw [← neg_mul, hu_div x, hf_rad, TheoremCSetup.eval_poly_aeval]
      simp [map_sum, map_pow, map_sub, eval_X, eval_C]

end TheoremCMain

/-! ## Section 5: Uniqueness of Polynomial Solutions on `B_R(a)` (`theoremC_unique_on_ball`) -/

section UniquenessOnBall

/-- Derivative properties of `Real.smoothTransition`: uniformly bounded on `ℝ` and supported
strictly inside `(0, 1)`. -/
private lemma smoothTransition_deriv_props :
    ∃ M_ψ : ℝ, 0 ≤ M_ψ ∧
      (∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M_ψ) ∧
      (∀ t : ℝ, deriv Real.smoothTransition t ≠ 0 → 0 < t ∧ t < 1) := by
  have hsm_c1 : ContDiff ℝ 1 Real.smoothTransition :=
    Real.smoothTransition.contDiff (n := 1)
  have hcont : Continuous (deriv Real.smoothTransition) := hsm_c1.continuous_deriv le_rfl
  have hzero_neg : ∀ t < (0 : ℝ), deriv Real.smoothTransition t = 0 := by
    intro t ht
    have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds ht) fun s hs =>
        Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
    rw [hev.deriv_eq, deriv_const]
  have hzero_gt1 : ∀ t > (1 : ℝ), deriv Real.smoothTransition t = 0 := by
    intro t ht
    have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr ht)) fun s hs =>
        Real.smoothTransition.one_of_one_le (le_of_lt (Set.mem_Ioi.mp hs))
    rw [hev.deriv_eq, deriv_const]
  have hzero_le0 : ∀ t ≤ (0 : ℝ), deriv Real.smoothTransition t = 0 := by
    intro t ht
    rcases lt_or_eq_of_le ht with hlt | rfl
    · exact hzero_neg t hlt
    · have hmem : (0 : ℝ) ∈ closure (Set.Iio (0 : ℝ)) := by
        rw [closure_Iio]; exact Set.mem_Iic.mpr le_rfl
      have hsub : Set.Iio (0 : ℝ) ⊆ {s : ℝ | deriv Real.smoothTransition s = 0} :=
        fun s hs => hzero_neg s hs
      exact closure_minimal hsub (isClosed_eq hcont continuous_const) hmem
  have hzero_ge1 : ∀ t ≥ (1 : ℝ), deriv Real.smoothTransition t = 0 := by
    intro t ht
    rcases lt_or_eq_of_le ht with hgt | rfl
    · exact hzero_gt1 t hgt
    · have hmem : (1 : ℝ) ∈ closure (Set.Ioi (1 : ℝ)) := by
        rw [closure_Ioi]; exact Set.mem_Ici.mpr le_rfl
      have hsub : Set.Ioi (1 : ℝ) ⊆ {s : ℝ | deriv Real.smoothTransition s = 0} :=
        fun s hs => hzero_gt1 s hs
      exact closure_minimal hsub (isClosed_eq hcont continuous_const) hmem
  obtain ⟨M_ψ, hM_ψ⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M_ψ 0, le_max_right _ _, fun t => ?_, fun t ht => ?_⟩
  · by_cases h0 : t ≤ 0
    · rw [hzero_le0 t h0, abs_zero]; exact le_max_right _ _
    · by_cases h1 : 1 ≤ t
      · rw [hzero_ge1 t h1, abs_zero]; exact le_max_right _ _
      · have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt (not_le.mp h0), le_of_lt (not_le.mp h1)⟩
        rw [← Real.norm_eq_abs]
        exact le_trans (hM_ψ t ht_icc) (le_max_left M_ψ 0)
  · constructor
    · by_contra hle; exact ht (hzero_le0 t (not_lt.mp hle))
    · by_contra hge; exact ht (hzero_ge1 t (not_lt.mp hge))

/-- **Uniqueness on a Euclidean ball (`theoremC_unique_on_ball`)**:
For `n ≥ 1`, `1 < p`, `a ∈ ℝⁿ`, `R > 0`, and any polynomial `f`, there is at most one real
polynomial weak solution `u` of `-div(|∇u|^{p-2} ∇u) = f` in `B_R(a)` vanishing on `∂B_R(a)`. -/
theorem theoremC_unique_on_ball {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 < p)
    (a : Fin n → ℝ) {R : ℝ} (hR : 0 < R)
    (f u₁ u₂ : MvPolynomial (Fin n) ℝ)
    (hu₁_bdry : ∀ x ∈ frontier {x : Fin n → ℝ | ∑ i : Fin n, (x i - a i) ^ 2 < R ^ 2},
      MvPolynomial.eval x u₁ = 0)
    (hu₂_bdry : ∀ x ∈ frontier {x : Fin n → ℝ | ∑ i : Fin n, (x i - a i) ^ 2 < R ^ 2},
      MvPolynomial.eval x u₂ = 0)
    (hu₁_sol : WeakPHarmonic.IsWeakPPoisson p
      {x : Fin n → ℝ | ∑ i : Fin n, (x i - a i) ^ 2 < R ^ 2}
      (fun x => MvPolynomial.eval x f) (fun x => MvPolynomial.eval x u₁))
    (hu₂_sol : WeakPHarmonic.IsWeakPPoisson p
      {x : Fin n → ℝ | ∑ i : Fin n, (x i - a i) ^ 2 < R ^ 2}
      (fun x => MvPolynomial.eval x f) (fun x => MvPolynomial.eval x u₂)) :
    u₁ = u₂ := by
  let B : Set (Fin n → ℝ) := {x : Fin n → ℝ | ∑ i : Fin n, (x i - a i) ^ 2 < R ^ 2}
  let sFun : (Fin n → ℝ) → ℝ := fun x => ∑ i : Fin n, (x i - a i) ^ 2
  have hB_open : IsOpen B := isOpen_euclidBall a R
  have hB_bdd : Bornology.IsBounded B := isBounded_euclidBall a hR
  have hB_meas : MeasurableSet B := hB_open.measurableSet
  have hB_vol_lt : volume B < ⊤ := hB_bdd.measure_lt_top
  have hclB_comp : IsCompact (closure B) := hB_bdd.isCompact_closure
  have hs_cont : Continuous sFun :=
    continuous_finsetSum Finset.univ fun i _ => ((continuous_apply i).sub continuous_const).pow 2
  have hs_cd : ContDiff ℝ (⊤ : ℕ∞) sFun := by
    refine ContDiff.sum fun i _ => ?_
    exact ((contDiff_apply ℝ (fun _ : Fin n => ℝ) i).sub contDiff_const).pow 2
  have hB_convex : Convex ℝ B := by
    intro x hx y hy s t hs ht hst
    change ∑ i : Fin n, ((s • x + t • y) i - a i) ^ 2 < R ^ 2
    have hcomb : ∀ i : Fin n,
        ((s • x + t • y) i - a i) ^ 2 + s * t * ((x i - a i) - (y i - a i)) ^ 2 =
          s * (x i - a i) ^ 2 + t * (y i - a i) ^ 2 := by
      intro i
      have hs1 : s = 1 - t := by linarith
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hs1]
      ring
    have hle : ∑ i : Fin n, ((s • x + t • y) i - a i) ^ 2 ≤
        s * sFun x + t * sFun y := by
      dsimp [sFun]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hnn : 0 ≤ s * t * ((x i - a i) - (y i - a i)) ^ 2 := by positivity
      have hci := hcomb i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hci
      linarith
    have hlt : s * sFun x + t * sFun y < R ^ 2 := by
      by_cases hs0 : s = 0
      · have ht1 : t = 1 := by linarith
        rw [hs0, ht1, zero_mul, one_mul, zero_add]; exact hy
      · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
        have h1 : s * sFun x < s * R ^ 2 := mul_lt_mul_of_pos_left hx hs_pos
        have h2 : t * sFun y ≤ t * R ^ 2 := mul_le_mul_of_nonneg_left (le_of_lt hy) ht
        have h3 : s * R ^ 2 + t * R ^ 2 = R ^ 2 := by rw [← add_mul, hst, one_mul]
        linarith
    exact lt_of_le_of_lt hle hlt
  have hclB_convex : Convex ℝ (closure B) := hB_convex.closure
  -- Difference polynomial `W = u₁ - u₂` and its function `w`.
  let W : MvPolynomial (Fin n) ℝ := u₁ - u₂
  let w : (Fin n → ℝ) → ℝ := fun x => MvPolynomial.eval x W
  have hw_cd : ContDiff ℝ (⊤ : ℕ∞) w := WeakPHarmonic.contDiff_mvPoly (k := (⊤ : ℕ∞)) W
  have hw_bdry : ∀ x ∈ frontier B, w x = 0 := by
    intro x hx
    simp only [w, W, map_sub, hu₁_bdry x hx, hu₂_bdry x hx, sub_self]
  -- Step 1: Boundary decay `|w x| ≤ C_w * (R² - sFun x)` for all `x ∈ B`.
  obtain ⟨M_w, hMw⟩ := hclB_comp.exists_bound_of_continuousOn hw_cd.continuous.continuousOn
  have hfd_w_cont : Continuous (fderiv ℝ w) :=
    (WeakPHarmonic.contDiff_mvPoly (k := 1) W).continuous_fderiv one_ne_zero
  obtain ⟨M_dw, hMdw⟩ := hclB_comp.exists_bound_of_continuousOn hfd_w_cont.continuousOn
  let M_w' : ℝ := max M_w 0
  let M_dw' : ℝ := max M_dw 0
  let C_w : ℝ := max (2 * M_w' / R ^ 2) (M_dw' / R)
  have hCw_nn : 0 ≤ C_w := le_trans (by positivity : (0 : ℝ) ≤ M_dw' / R) (le_max_right _ _)
  have hw_decay : ∀ x ∈ B, |w x| ≤ C_w * (R ^ 2 - sFun x) := by
    intro x hxB
    have hR2_pos : 0 < R ^ 2 := sq_pos_of_pos hR
    by_cases hhalf : sFun x ≤ R ^ 2 / 2
    · have h1 : |w x| ≤ M_w' := by
        rw [← Real.norm_eq_abs]
        exact le_trans (hMw x (subset_closure hxB)) (le_max_left M_w 0)
      have h2 : M_w' ≤ (2 * M_w' / R ^ 2) * (R ^ 2 - sFun x) := by
        have hgap : R ^ 2 / 2 ≤ R ^ 2 - sFun x := by linarith
        calc M_w' = (2 * M_w' / R ^ 2) * (R ^ 2 / 2) := by field_simp [ne_of_gt hR2_pos]
          _ ≤ (2 * M_w' / R ^ 2) * (R ^ 2 - sFun x) :=
              mul_le_mul_of_nonneg_left hgap (by positivity)
      exact le_trans h1 (le_trans h2
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr (le_of_lt hxB))))
    · have hs_pos : 0 < sFun x := by linarith
      set r : ℝ := Real.sqrt (sFun x)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hs_pos
      have hr_sq : r ^ 2 = sFun x := Real.sq_sqrt (le_of_lt hs_pos)
      have hr_lt : r < R := by
        have : r ^ 2 < R ^ 2 := by rw [hr_sq]; exact hxB
        nlinarith
      let y : Fin n → ℝ := a + (R / r) • (x - a)
      have hy_s : sFun y = R ^ 2 := by
        have hterm : ∀ i : Fin n, (y i - a i) ^ 2 = (R / r) ^ 2 * (x i - a i) ^ 2 := by
          intro i
          simp only [y, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          ring
        dsimp only [sFun]
        simp_rw [hterm, ← Finset.mul_sum]
        change (R / r) ^ 2 * sFun x = R ^ 2
        rw [← hr_sq, div_pow, div_mul_cancel₀ _ (ne_of_gt (sq_pos_of_pos hr_pos))]
      have hy_fr : y ∈ frontier B := (mem_frontier_euclidBall_iff a hR y).mpr hy_s
      have hwy : w y = 0 := hw_bdry y hy_fr
      have hmvt : ‖w x - w y‖ ≤ M_dw' * ‖x - y‖ :=
        hclB_convex.norm_image_sub_le_of_norm_fderiv_le
          (fun z _ => ((WeakPHarmonic.contDiff_mvPoly (k := 1) W).differentiable one_ne_zero).differentiableAt)
          (fun z hz => le_trans (hMdw z hz) (le_max_left M_dw 0))
          hy_fr.1 (subset_closure hxB)
      rw [hwy, sub_zero, Real.norm_eq_abs] at hmvt
      have hxy_norm : ‖x - y‖ ≤ (R ^ 2 - sFun x) / R := by
        have hle_Rr : ‖x - y‖ ≤ R - r := by
          rw [pi_norm_le_iff_of_nonneg (by linarith)]
          intro i
          have hcoord : (x - y) i = -((R - r) / r) * (x i - a i) := by
            simp only [y, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            field_simp [ne_of_gt hr_pos]; ring
          rw [hcoord, Real.norm_eq_abs, abs_mul, abs_neg,
            abs_of_pos (div_pos (sub_pos.mpr hr_lt) hr_pos)]
          have hxi : |x i - a i| ≤ r := by
            have hsq : (x i - a i) ^ 2 ≤ r ^ 2 := by
              rw [hr_sq]
              exact Finset.single_le_sum (fun j _ => sq_nonneg (x j - a j)) (Finset.mem_univ i)
            nlinarith [sq_abs (x i - a i), abs_nonneg (x i - a i)]
          calc ((R - r) / r) * |x i - a i|
              ≤ ((R - r) / r) * r := mul_le_mul_of_nonneg_left hxi (by positivity)
            _ = R - r := div_mul_cancel₀ _ (ne_of_gt hr_pos)
        have hRr_le : R - r ≤ (R ^ 2 - sFun x) / R := by
          rw [← hr_sq, le_div_iff₀ hR]
          nlinarith
        exact le_trans hle_Rr hRr_le
      calc |w x| ≤ M_dw' * ‖x - y‖ := hmvt
        _ ≤ M_dw' * ((R ^ 2 - sFun x) / R) := mul_le_mul_of_nonneg_left hxy_norm (le_max_right _ _)
        _ = (M_dw' / R) * (R ^ 2 - sFun x) := by ring
        _ ≤ C_w * (R ^ 2 - sFun x) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr (le_of_lt hxB))
  -- Step 2: Smooth radial cutoffs `χ m x = smoothTransition ((R² - sFun x) / ε_m - 1)` and `φ m = χ m * w`.
  obtain ⟨M_ψ, hMψ_nn, hMψ_bd, hMψ_supp⟩ := smoothTransition_deriv_props
  let eps : ℕ → ℝ := fun m => R ^ 2 / ((m : ℝ) + 2)
  have heps_pos : ∀ m : ℕ, 0 < eps m := fun m => by dsimp [eps]; positivity
  let tArg : ℕ → (Fin n → ℝ) → ℝ := fun m x => (R ^ 2 - sFun x) / eps m - 1
  let χ : ℕ → (Fin n → ℝ) → ℝ := fun m x => Real.smoothTransition (tArg m x)
  let φ : ℕ → (Fin n → ℝ) → ℝ := fun m x => χ m x * w x
  have hχ_cd : ∀ m : ℕ, ContDiff ℝ (⊤ : ℕ∞) (χ m) := fun m =>
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
      (((contDiff_const.sub hs_cd).div_const (eps m)).sub contDiff_const)
  have hφ_test : ∀ m : ℕ, WeakPHarmonic.IsTestFun B (φ m) := by
    intro m
    let K : Set (Fin n → ℝ) := {x : Fin n → ℝ | sFun x ≤ R ^ 2 - eps m}
    have hK_closed : IsClosed K := isClosed_le hs_cont continuous_const
    have hK_sub_B : K ⊆ B := fun x hx => by
      change sFun x < R ^ 2
      have hx' : sFun x ≤ R ^ 2 - eps m := hx
      linarith [heps_pos m]
    have hK_comp : IsCompact K :=
      hclB_comp.of_isClosed_subset hK_closed (hK_sub_B.trans subset_closure)
    have hsupp_K : Function.support (φ m) ⊆ K := by
      intro x hx
      by_contra hnot
      have hgt : R ^ 2 - eps m < sFun x := not_le.mp hnot
      have ht_nonpos : tArg m x ≤ 0 := by
        dsimp [tArg]
        have h1 : (R ^ 2 - sFun x) / eps m ≤ 1 := (div_le_one (heps_pos m)).mpr (by linarith)
        linarith
      have hχ0 : χ m x = 0 := Real.smoothTransition.zero_of_nonpos ht_nonpos
      exact hx (by simp [φ, hχ0])
    have htsupp_K : tsupport (φ m) ⊆ K := closure_minimal hsupp_K hK_closed
    exact ⟨(hχ_cd m).mul hw_cd, HasCompactSupport.of_support_subset_isCompact hK_comp hsupp_K,
      htsupp_K.trans hK_sub_B⟩
  -- Compute `gradVec (φ m) x` and bound it uniformly in `m` and `x ∈ B`.
  have hgrad_φ : ∀ (m : ℕ) (x : Fin n → ℝ) (i : Fin n),
      WeakPHarmonic.gradVec (φ m) x i =
        χ m x * WeakPHarmonic.gradVec w x i +
          w x * (deriv Real.smoothTransition (tArg m x) * (-(2 * (x i - a i)) / eps m)) := by
    intro m x i
    have hs_has : HasFDerivAt sFun
        (∑ j : Fin n, (2 * (x j - a j)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) x := by
      refine HasFDerivAt.fun_sum fun j _ => ?_
      have hlin : HasFDerivAt (fun y : Fin n → ℝ => y j - a j)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).hasFDerivAt.sub_const (a j)
      have hsq := hlin.pow 2
      simpa [Nat.cast_ofNat, mul_comm, mul_smul] using hsq
    have ht_has : HasFDerivAt (tArg m)
        ((-(eps m)⁻¹) • ∑ j : Fin n, (2 * (x j - a j)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) x := by
      have h1 : HasFDerivAt (fun y => (R ^ 2 - sFun y) * (eps m)⁻¹ - 1)
          ((-(eps m)⁻¹) • ∑ j : Fin n, (2 * (x j - a j)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) x := by
        have hsub := (hasFDerivAt_const (R ^ 2) x).sub hs_has
        have hmul := hsub.mul_const (eps m)⁻¹
        have hsub1 := hmul.sub_const (1 : ℝ)
        convert hsub1 using 1
        ext v; simp [smul_eq_mul]
      simpa [tArg, div_eq_mul_inv] using h1
    have hsm_d : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (tArg m x)) (tArg m x) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero).differentiableAt.hasDerivAt
    have hχ_has : HasFDerivAt (χ m)
        (deriv Real.smoothTransition (tArg m x) •
          (-(eps m)⁻¹ • ∑ j : Fin n, (2 * (x j - a j)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j)) x :=
      hsm_d.comp_hasFDerivAt x ht_has
    have hw_has : HasFDerivAt w (fderiv ℝ w x) x :=
      ((WeakPHarmonic.contDiff_mvPoly (k := 1) W).differentiable one_ne_zero).differentiableAt.hasFDerivAt
    have hφ_has : HasFDerivAt (φ m)
        (χ m x • fderiv ℝ w x +
          w x • (deriv Real.smoothTransition (tArg m x) •
            (-(eps m)⁻¹ • ∑ j : Fin n, (2 * (x j - a j)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j))) x :=
      hχ_has.mul hw_has
    rw [WeakPHarmonic.gradVec, hφ_has.fderiv]
    simp only [add_apply, smul_apply,
      FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    have hsum_i : (∑ j : Fin n, 2 * (x j - a j) * ((Pi.single i (1 : ℝ) : Fin n → ℝ) j)) =
        2 * (x i - a i) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hm; exact False.elim (hm (Finset.mem_univ i))
    rw [hsum_i]
    dsimp [WeakPHarmonic.gradVec]
    ring
  -- Uniform bound on `‖gradVec w x‖` and `‖pFlux p (gradVec u₁ x) - pFlux p (gradVec u₂ x)‖` on `closure B`.
  let g₁ : (Fin n → ℝ) → Fin n → ℝ := WeakPHarmonic.gradVec (fun x => MvPolynomial.eval x u₁)
  let g₂ : (Fin n → ℝ) → Fin n → ℝ := WeakPHarmonic.gradVec (fun x => MvPolynomial.eval x u₂)
  have hg₁_eq : ∀ x i, g₁ x i = MvPolynomial.eval x (pderiv i u₁) := fun x i =>
    WeakPHarmonic.gradVec_mvPoly u₁ x i
  have hg₂_eq : ∀ x i, g₂ x i = MvPolynomial.eval x (pderiv i u₂) := fun x i =>
    WeakPHarmonic.gradVec_mvPoly u₂ x i
  have hgw_eq : ∀ x, WeakPHarmonic.gradVec w x = g₁ x - g₂ x := by
    intro x; ext i
    change WeakPHarmonic.gradVec (fun y => MvPolynomial.eval y W) x i = g₁ x i - g₂ x i
    rw [WeakPHarmonic.gradVec_mvPoly W x i, hg₁_eq, hg₂_eq]
    simp only [W, map_sub]
  have hg₁_cont : Continuous g₁ :=
    continuous_pi fun i => by simp_rw [hg₁_eq]; exact TheoremCSmooth.continuous_eval _
  have hg₂_cont : Continuous g₂ :=
    continuous_pi fun i => by simp_rw [hg₂_eq]; exact TheoremCSmooth.continuous_eval _
  have hgw_cont : Continuous (WeakPHarmonic.gradVec w) := by
    have hfun : WeakPHarmonic.gradVec w = fun x => g₁ x - g₂ x := funext hgw_eq
    rw [hfun]
    exact hg₁_cont.sub hg₂_cont
  let Fdiff : (Fin n → ℝ) → Fin n → ℝ :=
    fun x => WeakPHarmonic.pFlux p (g₁ x) - WeakPHarmonic.pFlux p (g₂ x)
  have hFdiff_cont : Continuous Fdiff :=
    ((WeakPHarmonic.continuous_pFlux hp).comp hg₁_cont).sub
      ((WeakPHarmonic.continuous_pFlux hp).comp hg₂_cont)
  obtain ⟨M_gw, hMgw⟩ := hclB_comp.exists_bound_of_continuousOn hgw_cont.continuousOn
  obtain ⟨M_F, hMF⟩ := hclB_comp.exists_bound_of_continuousOn hFdiff_cont.continuousOn
  let M_gw' : ℝ := max M_gw 0
  let M_F' : ℝ := max M_F 0
  have hgrad_φ_bd : ∀ (m : ℕ) (x : Fin n → ℝ), x ∈ B →
      ‖WeakPHarmonic.gradVec (φ m) x‖ ≤ M_gw' + 4 * C_w * M_ψ * R := by
    intro m x hxB
    rw [pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ M_gw' + 4 * C_w * M_ψ * R)]
    intro i
    rw [hgrad_φ m x i, Real.norm_eq_abs]
    refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      calc χ m x * |WeakPHarmonic.gradVec w x i|
          ≤ 1 * ‖WeakPHarmonic.gradVec w x‖ :=
            mul_le_mul (Real.smoothTransition.le_one _)
              (norm_le_pi_norm _ i) (abs_nonneg _) zero_le_one
        _ = ‖WeakPHarmonic.gradVec w x‖ := one_mul _
        _ ≤ M_gw' := le_trans (hMgw x (subset_closure hxB)) (le_max_left _ _)
    · by_cases hd0 : deriv Real.smoothTransition (tArg m x) = 0
      · rw [hd0, zero_mul, mul_zero, abs_zero]
        positivity
      · have h01 := hMψ_supp (tArg m x) hd0
        have hgap : R ^ 2 - sFun x < 2 * eps m := by
          have h1 : (R ^ 2 - sFun x) / eps m < 2 := by dsimp [tArg] at h01; linarith
          exact (div_lt_iff₀ (heps_pos m)).mp h1
        have hxi_le : |x i - a i| ≤ R := by
          have hsq : (x i - a i) ^ 2 ≤ R ^ 2 :=
            le_trans (Finset.single_le_sum (fun j _ => sq_nonneg (x j - a j)) (Finset.mem_univ i))
              (le_of_lt hxB)
          nlinarith [sq_abs (x i - a i), abs_nonneg (x i - a i)]
        rw [abs_mul, abs_mul, abs_div, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (heps_pos m)]
        have hw_le : |w x| ≤ C_w * (2 * eps m) :=
          le_trans (hw_decay x hxB) (mul_le_mul_of_nonneg_left (le_of_lt hgap) hCw_nn)
        have hfac : |deriv Real.smoothTransition (tArg m x)| * (2 * |x i - a i| / eps m) ≤
            M_ψ * (2 * R / eps m) :=
          mul_le_mul (hMψ_bd _)
            (div_le_div_of_nonneg_right (by linarith) (le_of_lt (heps_pos m)))
            (by positivity) hMψ_nn
        calc |w x| * (|deriv Real.smoothTransition (tArg m x)| * (2 * |x i - a i| / eps m))
            ≤ (C_w * (2 * eps m)) * (M_ψ * (2 * R / eps m)) :=
              mul_le_mul hw_le hfac (by positivity) (by positivity)
          _ = 4 * C_w * M_ψ * R := by field_simp [ne_of_gt (heps_pos m)]; ring
  -- Step 3: Pointwise convergence `gradVec (φ m) x → gradVec w x` for every `x ∈ B`.
  have hgrad_φ_lim : ∀ x ∈ B,
      Tendsto (fun m => WeakPHarmonic.gradVec (φ m) x) atTop (𝓝 (WeakPHarmonic.gradVec w x)) := by
    intro x hxB
    have hgap_pos : 0 < R ^ 2 - sFun x := sub_pos.mpr hxB
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * R ^ 2 / (R ^ 2 - sFun x))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N] with m hm
    have hm_gt : 2 * R ^ 2 / (R ^ 2 - sFun x) < (m : ℝ) + 2 := by
      have hmR : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have ht_gt1 : 1 < tArg m x := by
      dsimp [tArg, eps]
      have hdiv : 2 < (R ^ 2 - sFun x) / (R ^ 2 / ((m : ℝ) + 2)) := by
        rw [div_div_eq_mul_div, lt_div_iff₀ (sq_pos_of_pos hR)]
        have := (div_lt_iff₀ hgap_pos).mp hm_gt
        linarith
      linarith
    have hχ1 : χ m x = 1 := Real.smoothTransition.one_of_one_le (le_of_lt ht_gt1)
    have hd0 : deriv Real.smoothTransition (tArg m x) = 0 := by
      by_contra hne
      linarith [(hMψ_supp (tArg m x) hne).2]
    ext i
    rw [hgrad_φ m x i, hχ1, hd0]
    ring
  -- Step 4: Dominated convergence gives `∫ x in B, vecDot (Fdiff x) (gradVec w x) = 0`.
  let G_seq : ℕ → (Fin n → ℝ) → ℝ :=
    fun m x => WeakPHarmonic.vecDot (Fdiff x) (WeakPHarmonic.gradVec (φ m) x)
  let G_lim : (Fin n → ℝ) → ℝ :=
    fun x => WeakPHarmonic.vecDot (Fdiff x) (WeakPHarmonic.gradVec w x)
  have hGseq_zero : ∀ m : ℕ, ∫ x in B, G_seq m x = 0 := by
    intro m
    have h1 := hu₁_sol (φ m) (hφ_test m)
    have h2 := hu₂_sol (φ m) (hφ_test m)
    have hgrad_φ_cont : Continuous (WeakPHarmonic.gradVec (φ m)) := by
      refine continuous_pi fun i => ?_
      exact (((hφ_test m).1.of_le (by simp)).continuous_fderiv one_ne_zero).clm_apply
        continuous_const
    have hint1 : IntegrableOn
        (fun x => WeakPHarmonic.vecDot (WeakPHarmonic.pFlux p (g₁ x))
          (WeakPHarmonic.gradVec (φ m) x)) B := by
      have hc : Continuous (fun x => WeakPHarmonic.vecDot (WeakPHarmonic.pFlux p (g₁ x))
          (WeakPHarmonic.gradVec (φ m) x)) :=
        continuous_finsetSum Finset.univ fun i _ =>
          ((continuous_apply i).comp ((WeakPHarmonic.continuous_pFlux hp).comp hg₁_cont)).mul
            ((continuous_apply i).comp hgrad_φ_cont)
      exact (hc.continuousOn.integrableOn_compact hclB_comp).mono_set subset_closure
    have hint2 : IntegrableOn
        (fun x => WeakPHarmonic.vecDot (WeakPHarmonic.pFlux p (g₂ x))
          (WeakPHarmonic.gradVec (φ m) x)) B := by
      have hc : Continuous (fun x => WeakPHarmonic.vecDot (WeakPHarmonic.pFlux p (g₂ x))
          (WeakPHarmonic.gradVec (φ m) x)) :=
        continuous_finsetSum Finset.univ fun i _ =>
          ((continuous_apply i).comp ((WeakPHarmonic.continuous_pFlux hp).comp hg₂_cont)).mul
            ((continuous_apply i).comp hgrad_φ_cont)
      exact (hc.continuousOn.integrableOn_compact hclB_comp).mono_set subset_closure
    have hsub_fun : G_seq m = fun x =>
        WeakPHarmonic.vecDot (WeakPHarmonic.pFlux p (g₁ x)) (WeakPHarmonic.gradVec (φ m) x) -
          WeakPHarmonic.vecDot (WeakPHarmonic.pFlux p (g₂ x)) (WeakPHarmonic.gradVec (φ m) x) := by
      ext x
      simp only [G_seq, Fdiff, WeakPHarmonic.vecDot, Pi.sub_apply, sub_mul,
        Finset.sum_sub_distrib]
    rw [hsub_fun, integral_sub hint1 hint2]
    change (∫ x in B, WeakPHarmonic.vecDot (WeakPHarmonic.pFlux p (g₁ x))
        (WeakPHarmonic.gradVec (φ m) x)) -
      (∫ x in B, WeakPHarmonic.vecDot (WeakPHarmonic.pFlux p (g₂ x))
        (WeakPHarmonic.gradVec (φ m) x)) = 0
    rw [h1, h2, sub_self]
  let C_dom : ℝ := (n : ℝ) * M_F' * (M_gw' + 4 * C_w * M_ψ * R)
  have hDCT : Tendsto (fun m => ∫ x in B, G_seq m x) atTop (𝓝 (∫ x in B, G_lim x)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C_dom) ?_ ?_ ?_ ?_
    · intro m
      have hgrad_φ_cont : Continuous (WeakPHarmonic.gradVec (φ m)) := by
        refine continuous_pi fun i => ?_
        exact (((hφ_test m).1.of_le (by simp)).continuous_fderiv one_ne_zero).clm_apply
          continuous_const
      have hc : Continuous (G_seq m) :=
        continuous_finsetSum Finset.univ fun i _ =>
          ((continuous_apply i).comp hFdiff_cont).mul ((continuous_apply i).comp hgrad_φ_cont)
      exact hc.aestronglyMeasurable
    · exact integrableOn_const (hs := hB_vol_lt.ne)
    · intro m
      refine ae_restrict_of_forall_mem hB_meas fun x hxB => ?_
      rw [Real.norm_eq_abs]
      calc |G_seq m x|
          ≤ (n : ℝ) * ‖Fdiff x‖ * ‖WeakPHarmonic.gradVec (φ m) x‖ :=
            WeakPHarmonic.abs_vecDot_le _ _
        _ ≤ (n : ℝ) * M_F' * (M_gw' + 4 * C_w * M_ψ * R) := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left (le_trans (hMF x (subset_closure hxB)) (le_max_left _ _))
                (Nat.cast_nonneg n))
              (hgrad_φ_bd m x hxB) (norm_nonneg _) (by positivity)
    · refine ae_restrict_of_forall_mem hB_meas fun x hxB => ?_
      dsimp [G_seq, G_lim, WeakPHarmonic.vecDot]
      refine tendsto_finsetSum Finset.univ fun i _ => ?_
      exact tendsto_const_nhds.mul ((continuous_apply i).continuousAt.tendsto.comp
        (hgrad_φ_lim x hxB))
  have hInt_zero : ∫ x in B, G_lim x = 0 := by
    have h0 : Tendsto (fun m => ∫ x in B, G_seq m x) atTop (𝓝 0) := by
      simp_rw [hGseq_zero]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hDCT h0
  -- Step 5: Strict monotonicity + continuity of `G_lim` forces `∇u₁ = ∇u₂` on `B`, hence `u₁ = u₂`.
  have hGlim_cont : Continuous G_lim :=
    continuous_finsetSum Finset.univ fun i _ =>
      ((continuous_apply i).comp hFdiff_cont).mul ((continuous_apply i).comp hgw_cont)
  have hGlim_int : IntegrableOn G_lim B :=
    (hGlim_cont.continuousOn.integrableOn_compact hclB_comp).mono_set subset_closure
  have hGlim_eq_mono : ∀ x : Fin n → ℝ,
      G_lim x = ∑ i : Fin n,
        (TheoremCSetup.pFlux p (g₁ x) i - TheoremCSetup.pFlux p (g₂ x) i) * (g₁ x i - g₂ x i) := by
    intro x
    simp only [G_lim, Fdiff, WeakPHarmonic.vecDot, hgw_eq, Pi.sub_apply]
    rfl
  have hGlim_nn : ∀ x : Fin n → ℝ, 0 ≤ G_lim x := fun x => by
    rw [hGlim_eq_mono]
    exact (TheoremCSetup.pFlux_strict_mono hp (g₁ x) (g₂ x)).1
  have hGlim_zero : ∀ x ∈ B, G_lim x = 0 := by
    intro x₀ hx₀
    refine le_antisymm ?_ (hGlim_nn x₀)
    by_contra hpos
    have hgt : 0 < G_lim x₀ := not_le.mp hpos
    have hmem : B ∩ {x | G_lim x₀ / 2 ≤ G_lim x} ∈ 𝓝 x₀ :=
      Filter.inter_mem (hB_open.mem_nhds hx₀)
        (hGlim_cont.continuousAt.eventually (Ici_mem_nhds (by linarith)))
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hmem
    have hball_sub : Metric.ball x₀ r ⊆ B := hr_sub.trans inter_subset_left
    have hle1 : ∫ _x in Metric.ball x₀ r, (G_lim x₀ / 2) ≤ ∫ x in Metric.ball x₀ r, G_lim x :=
      setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
        (hGlim_int.mono_set hball_sub) measurableSet_ball fun x hx => (hr_sub hx).2
    have hle2 : ∫ x in Metric.ball x₀ r, G_lim x ≤ ∫ x in B, G_lim x :=
      setIntegral_mono_set hGlim_int
        (ae_restrict_of_forall_mem hB_meas fun x _ => hGlim_nn x)
        (Filter.Eventually.of_forall fun _ hx => hball_sub hx)
    have hvol_pos : 0 < (volume (Metric.ball x₀ r)).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ hr_pos).ne' measure_ball_lt_top.ne
    have hconst_pos : 0 < ∫ _x in Metric.ball x₀ r, (G_lim x₀ / 2) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def]
      exact mul_pos hvol_pos (by linarith)
    linarith
  have hB_ne : B.Nonempty := ⟨a, by change ∑ i : Fin n, (a i - a i) ^ 2 < R ^ 2; simpa using sq_pos_of_pos hR⟩
  have hpderiv_W : ∀ i : Fin n, pderiv i W = 0 := by
    intro i
    refine WeakPHarmonic.mvPoly_eq_zero_of_eval_eq_zero_on_open hB_open hB_ne (pderiv i W) fun x hx => ?_
    have h0 := hGlim_zero x hx
    rw [hGlim_eq_mono] at h0
    have hg_eq : g₁ x = g₂ x := (TheoremCSetup.pFlux_strict_mono hp (g₁ x) (g₂ x)).2.mp h0
    have hi := congr_fun hg_eq i
    rw [hg₁_eq, hg₂_eq] at hi
    simp [W, map_sub, hi]
  have hfderiv_w : ∀ x : Fin n → ℝ, fderiv ℝ w x = 0 := by
    intro x
    rw [(WeakPHarmonic.hasFDerivAt_mvPoly W x).fderiv]
    simp [hpderiv_W]
  let x_b : Fin n → ℝ := a + R • Pi.single ⟨0, by omega⟩ 1
  have hxb_fr : x_b ∈ frontier B := by
    rw [mem_frontier_euclidBall_iff a hR]
    dsimp [x_b]
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have hw_all_zero : ∀ x : Fin n → ℝ, w x = 0 := by
    intro x
    have hconst := convex_univ.is_const_of_fderivWithin_eq_zero
      ((WeakPHarmonic.contDiff_mvPoly (k := 1) W).differentiable one_ne_zero).differentiableOn
      (fun y _ => by rw [fderivWithin_univ, hfderiv_w y])
      (Set.mem_univ x) (Set.mem_univ x_b)
    change MvPolynomial.eval x W = 0
    rw [hconst]
    exact hw_bdry x_b hxb_fr
  have hW_zero : W = 0 := MvPolynomial.funext hw_all_zero
  exact sub_eq_zero.mp hW_zero

end UniquenessOnBall

end PHarmonicPoly.TheoremC
