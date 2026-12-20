import LewisContact
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Weak `p`-Harmonic / `p`-Poisson Framework, Corollary 1.7, and Corollary 1.8 (Lewis's Conjecture)

This module formalizes the weak PDE framework and the analytic corollaries from
`AVY_Dec20.tex`:
* Gradient `gradVec`, squared Euclidean norm `vecNormSq`, dot product `vecDot`, `p`-Laplace flux
  `pFlux` (`|ξ|^{p-2} ξ`, continuous everywhere for `p > 1`), test functions `IsTestFun`,
  and weak `p`-Poisson (`IsWeakPPoisson`) / weak `p`-harmonic (`IsWeakPHarmonic`) equations.
* Integration by parts on open subsets of `ℝⁿ` (`integral_vecDot_gradVec_eq_neg_integral_div`),
  the Fundamental Lemma of the Calculus of Variations (`eq_zero_of_integral_mul_testFun_eq_zero`),
  and the classical divergence identity on `{∇u ≠ 0}` (`weakPPoisson_pointwise_eq`).
* **Corollary 1.7 (`cor:p`)**:
  - `corollary_p_weak`: every real polynomial that is weakly `p`-harmonic (`1 < p`, `p ≠ 2`)
    on a nonempty open subset of `ℝⁿ` (`n ≥ 2`) is affine (`u.totalDegree ≤ 1`).
  - `corollary_p_homogeneous`: every homogeneous weakly `p`-harmonic polynomial of degree `m ≥ 2`
    vanishes identically.
* **Corollary 1.8 (`cor:analytic`) & Conjecture 1.1 (Lewis's Conjecture)**:
  - `corollary_smooth_infinite_order`: at any critical point `x₀ ∈ Ω` of a smooth weakly
    `p`-harmonic function (`1 < p`, `p ≠ 2`, `n ≥ 2`), all derivatives of order `k ≥ 1` vanish.
  - `corollary_analytic_no_critical_points`: a nonconstant real analytic weakly `p`-harmonic
    function on a connected open set `Ω ⊆ ℝⁿ` (`n ≥ 2`, `1 < p`, `p ≠ 2`) has no critical points.
-/

noncomputable section

open scoped BigOperators Topology
open MeasureTheory Filter Set

namespace PHarmonicPoly.WeakPHarmonic

/-! ### Section 1: Gradient, Flux, Test Functions, and Weak PDE Definitions -/

section WeakDefs

/-- Gradient vector `∇u(x)` on `Fin n → ℝ`, defined via `fderiv`. -/
def gradVec {n : ℕ} (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => fderiv ℝ u x (Pi.single i 1)

/-- Squared Euclidean norm `∑ i, ξ i ^ 2` on `Fin n → ℝ`. -/
def vecNormSq {n : ℕ} (ξ : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (ξ i) ^ 2

/-- Standard Euclidean dot product `∑ i, ξ i * η i` on `Fin n → ℝ`. -/
def vecDot {n : ℕ} (ξ η : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ξ i * η i

/-- The `p`-Laplace flux `|ξ|^{p-2} ξ`, defined to be `0` at `ξ = 0`. -/
def pFlux {n : ℕ} (p : ℝ) (ξ : Fin n → ℝ) : Fin n → ℝ :=
  if ξ = 0 then 0 else (vecNormSq ξ) ^ ((p - 2) / 2) • ξ

/-- Smooth compactly supported test functions on `Ω ⊆ ℝⁿ`. -/
def IsTestFun {n : ℕ} (Ω : Set (Fin n → ℝ)) (φ : (Fin n → ℝ) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- Weak solution of `-div(|∇u|^{p-2} ∇u) = f` on `Ω`. -/
def IsWeakPPoisson {n : ℕ} (p : ℝ) (Ω : Set (Fin n → ℝ)) (f u : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ φ, IsTestFun Ω φ →
    ∫ x in Ω, vecDot (pFlux p (gradVec u x)) (gradVec φ x) = ∫ x in Ω, f x * φ x

/-- Weak `p`-harmonic function `div(|∇u|^{p-2} ∇u) = 0` on `Ω`. -/
def IsWeakPHarmonic {n : ℕ} (p : ℝ) (Ω : Set (Fin n → ℝ)) (u : (Fin n → ℝ) → ℝ) : Prop :=
  IsWeakPPoisson p Ω 0 u

lemma vecNormSq_nonneg {n : ℕ} (ξ : Fin n → ℝ) : 0 ≤ vecNormSq ξ :=
  Finset.sum_nonneg fun i _ => sq_nonneg (ξ i)

lemma vecNormSq_eq_zero_iff {n : ℕ} (ξ : Fin n → ℝ) : vecNormSq ξ = 0 ↔ ξ = 0 := by
  rw [vecNormSq, Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (ξ i)]
  simp [funext_iff]

lemma vecNormSq_pos {n : ℕ} {ξ : Fin n → ℝ} (hξ : ξ ≠ 0) : 0 < vecNormSq ξ :=
  lt_of_le_of_ne (vecNormSq_nonneg ξ) (Ne.symm (mt (vecNormSq_eq_zero_iff ξ).mp hξ))

@[fun_prop]
lemma continuous_vecNormSq {n : ℕ} : Continuous (vecNormSq (n := n)) := by
  unfold vecNormSq
  fun_prop

lemma vecDot_comm {n : ℕ} (ξ η : Fin n → ℝ) : vecDot ξ η = vecDot η ξ := by
  simp only [vecDot, mul_comm]

lemma vecDot_self {n : ℕ} (ξ : Fin n → ℝ) : vecDot ξ ξ = vecNormSq ξ := by
  simp only [vecDot, vecNormSq, sq]

@[simp]
lemma vecDot_zero_left {n : ℕ} (η : Fin n → ℝ) : vecDot 0 η = 0 := by
  simp [vecDot]

@[simp]
lemma vecDot_zero_right {n : ℕ} (ξ : Fin n → ℝ) : vecDot ξ 0 = 0 := by
  simp [vecDot]

@[simp]
lemma vecDot_smul_left {n : ℕ} (c : ℝ) (ξ η : Fin n → ℝ) :
    vecDot (c • ξ) η = c * vecDot ξ η := by
  simp only [vecDot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

@[simp]
lemma vecDot_smul_right {n : ℕ} (c : ℝ) (ξ η : Fin n → ℝ) :
    vecDot ξ (c • η) = c * vecDot ξ η := by
  rw [vecDot_comm, vecDot_smul_left, vecDot_comm]

lemma abs_vecDot_le {n : ℕ} (ξ η : Fin n → ℝ) :
    |vecDot ξ η| ≤ (n : ℝ) * ‖ξ‖ * ‖η‖ := by
  calc
    |vecDot ξ η| = |∑ i : Fin n, ξ i * η i| := rfl
    _ ≤ ∑ i : Fin n, |ξ i * η i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, ‖ξ‖ * ‖η‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul]
      exact mul_le_mul (norm_le_pi_norm ξ i) (norm_le_pi_norm η i) (abs_nonneg _) (norm_nonneg _)
    _ = (n : ℝ) * (‖ξ‖ * ‖η‖) := by simp
    _ = (n : ℝ) * ‖ξ‖ * ‖η‖ := by ring

@[simp]
lemma pFlux_zero {n : ℕ} (p : ℝ) : pFlux (n := n) p 0 = 0 := by
  simp [pFlux]

lemma pFlux_smul_pos {n : ℕ} {p c : ℝ} (hc : 0 < c) (ξ : Fin n → ℝ) :
    pFlux p (c • ξ) = c ^ (p - 1) • pFlux p ξ := by
  by_cases hξ : ξ = 0
  · subst hξ; simp [pFlux]
  · have hcξ : c • ξ ≠ 0 := smul_ne_zero hc.ne' hξ
    have hns : vecNormSq (c • ξ) = c ^ 2 * vecNormSq ξ := by
      simp only [vecNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
    have hGpos : 0 < vecNormSq ξ := vecNormSq_pos hξ
    simp only [pFlux, hξ, hcξ, ↓reduceIte, hns, smul_smul]
    rw [Real.mul_rpow (sq_nonneg c) hGpos.le, ← Real.rpow_natCast c 2,
      ← Real.rpow_mul hc.le]
    have hexp : ((2 : ℕ) : ℝ) * ((p - 2) / 2) = p - 2 := by push_cast; ring
    rw [hexp]
    have hmul : c ^ (p - 2) * (vecNormSq ξ) ^ ((p - 2) / 2) * c =
        c ^ (p - 1) * (vecNormSq ξ) ^ ((p - 2) / 2) := by
      have h1 : c ^ (p - 2) * c = c ^ (p - 1) := by
        calc
          c ^ (p - 2) * c = c ^ (p - 2) * c ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = c ^ ((p - 2) + 1) := (Real.rpow_add hc _ _).symm
          _ = c ^ (p - 1) := by congr 1; ring
      calc
        c ^ (p - 2) * (vecNormSq ξ) ^ ((p - 2) / 2) * c
            = (c ^ (p - 2) * c) * (vecNormSq ξ) ^ ((p - 2) / 2) := by ring
        _ = c ^ (p - 1) * (vecNormSq ξ) ^ ((p - 2) / 2) := by rw [h1]
    rw [hmul]

lemma norm_pFlux_le {n : ℕ} {p : ℝ} (hp : 1 < p) (ξ : Fin n → ℝ) :
    ‖pFlux p ξ‖ ≤ (vecNormSq ξ) ^ ((p - 1) / 2) := by
  by_cases hξ : ξ = 0
  · subst hξ
    have hp1 : (p - 1) / 2 ≠ 0 := by linarith
    simp [pFlux, vecNormSq, Real.zero_rpow hp1]
  · have hGpos : 0 < vecNormSq ξ := vecNormSq_pos hξ
    rw [pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hGpos.le _)]
    intro i
    simp only [pFlux, hξ, ↓reduceIte, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hGpos _)]
    have hi_le : |ξ i| ≤ (vecNormSq ξ) ^ ((1 : ℝ) / 2) := by
      have hsq : (ξ i) ^ 2 ≤ vecNormSq ξ :=
        Finset.single_le_sum (fun j _ => sq_nonneg (ξ j)) (Finset.mem_univ i)
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    calc
      (vecNormSq ξ) ^ ((p - 2) / 2) * |ξ i|
          ≤ (vecNormSq ξ) ^ ((p - 2) / 2) * (vecNormSq ξ) ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left hi_le (Real.rpow_nonneg hGpos.le _)
      _ = (vecNormSq ξ) ^ ((p - 2) / 2 + 1 / 2) := (Real.rpow_add hGpos _ _).symm
      _ = (vecNormSq ξ) ^ ((p - 1) / 2) := by congr 1; ring

/-- For `1 < p`, the `p`-Laplace flux `ξ ↦ |ξ|^{p-2} ξ` is continuous on all of `ℝⁿ`,
including at `ξ = 0`. -/
theorem continuous_pFlux {n : ℕ} {p : ℝ} (hp : 1 < p) : Continuous (pFlux (n := n) p) := by
  rw [continuous_iff_continuousAt]
  intro ξ
  by_cases hξ : ξ = 0
  · subst hξ
    rw [ContinuousAt, pFlux_zero, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (norm_pFlux_le hp) ?_
    have hcont : Continuous (fun η : Fin n → ℝ => (vecNormSq η) ^ ((p - 1) / 2)) :=
      continuous_vecNormSq.rpow_const fun _ => Or.inr (by linarith)
    have hval : (vecNormSq (0 : Fin n → ℝ)) ^ ((p - 1) / 2) = 0 := by
      have hp1 : (p - 1) / 2 ≠ 0 := by linarith
      simp [vecNormSq, Real.zero_rpow hp1]
    simpa [ContinuousAt, hval] using hcont.continuousAt (x := 0)
  · have hopen : IsOpen ({η : Fin n → ℝ | η ≠ 0}) := isOpen_ne
    have hev : pFlux p =ᶠ[𝓝 ξ] fun η => (vecNormSq η) ^ ((p - 2) / 2) • η := by
      filter_upwards [hopen.mem_nhds hξ] with η hη
      simp [pFlux, hη]
    refine ContinuousAt.congr ?_ hev.symm
    have hns_ne : vecNormSq ξ ≠ 0 := (vecNormSq_pos hξ).ne'
    exact (continuous_vecNormSq.continuousAt.rpow_const (Or.inl hns_ne)).smul continuousAt_id

lemma IsWeakPHarmonic_iff {n : ℕ} {p : ℝ} {Ω : Set (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ} :
    IsWeakPHarmonic p Ω u ↔
      ∀ φ, IsTestFun Ω φ → ∫ x in Ω, vecDot (pFlux p (gradVec u x)) (gradVec φ x) = 0 := by
  simp [IsWeakPHarmonic, IsWeakPPoisson]

lemma gradVec_eq_zero_of_notMem_tsupport {n : ℕ} {φ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hx : x ∉ tsupport φ) : gradVec φ x = 0 := by
  have hev : φ =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  ext i
  simp [gradVec, hev.fderiv_eq]

lemma IsTestFun.mono {n : ℕ} {U Ω : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ}
    (hφ : IsTestFun U φ) (hUΩ : U ⊆ Ω) : IsTestFun Ω φ :=
  ⟨hφ.1, hφ.2.1, hφ.2.2.trans hUΩ⟩

lemma IsWeakPPoisson.mono {n : ℕ} {p : ℝ} {U Ω : Set (Fin n → ℝ)} {f u : (Fin n → ℝ) → ℝ}
    (h : IsWeakPPoisson p Ω f u) (hUΩ : U ⊆ Ω) : IsWeakPPoisson p U f u := by
  intro φ hφ
  have h1 := h φ (hφ.mono hUΩ)
  have hL_U : ∫ x in U, vecDot (pFlux p (gradVec u x)) (gradVec φ x) =
      ∫ x, vecDot (pFlux p (gradVec u x)) (gradVec φ x) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      have hx' : x ∉ tsupport φ := fun hmem => hx (hφ.2.2 hmem)
      simp [gradVec_eq_zero_of_notMem_tsupport hx']
  have hL_Ω : ∫ x in Ω, vecDot (pFlux p (gradVec u x)) (gradVec φ x) =
      ∫ x, vecDot (pFlux p (gradVec u x)) (gradVec φ x) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      have hx' : x ∉ tsupport φ := fun hmem => hx (hUΩ (hφ.2.2 hmem))
      simp [gradVec_eq_zero_of_notMem_tsupport hx']
  have hR_U : ∫ x in U, f x * φ x = ∫ x, f x * φ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      have hx' : x ∉ tsupport φ := fun hmem => hx (hφ.2.2 hmem)
      simp [image_eq_zero_of_notMem_tsupport hx']
  have hR_Ω : ∫ x in Ω, f x * φ x = ∫ x, f x * φ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      have hx' : x ∉ tsupport φ := fun hmem => hx (hUΩ (hφ.2.2 hmem))
      simp [image_eq_zero_of_notMem_tsupport hx']
  rw [hL_U, hR_U, ← hL_Ω, ← hR_Ω]
  exact h1

lemma IsWeakPHarmonic.mono {n : ℕ} {p : ℝ} {U Ω : Set (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ}
    (h : IsWeakPHarmonic p Ω u) (hUΩ : U ⊆ Ω) : IsWeakPHarmonic p U u :=
  IsWeakPPoisson.mono h hUΩ

end WeakDefs

/-! ### Section 2: Classical Differential Operators & `MvPolynomial` Bridge -/

section DiffOpsAndPoly

/-- Hessian entry `∂ᵢ ∂ⱼ u(x)` on `Fin n → ℝ`. -/
def hessEntry {n : ℕ} (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i j : Fin n) : ℝ :=
  fderiv ℝ (fun y => gradVec u y j) x (Pi.single i 1)

/-- Laplacian `Δu(x) = ∑ i, ∂ᵢ ∂ᵢ u(x)`. -/
def laplacianFun {n : ℕ} (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, hessEntry u x i i

/-- Squared gradient norm `G(u)(x) = |∇u(x)|²`. -/
def gradSqFun {n : ℕ} (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  vecNormSq (gradVec u x)

/-- Infinity-Laplacian numerator `q(u)(x) = ∑ i, ∑ j, ∂ᵢu(x) ∂ⱼu(x) ∂ᵢ∂ⱼu(x)`. -/
def infLapFun {n : ℕ} (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, gradVec u x i * gradVec u x j * hessEntry u x i j

lemma contDiff_mvPoly {n : ℕ} {k : WithTop ℕ∞} (u : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ k (fun x : Fin n → ℝ => MvPolynomial.eval x u) := by
  induction u using MvPolynomial.induction_on with
  | C a =>
    simpa only [MvPolynomial.eval_C] using contDiff_const
  | add p q hp hq =>
    simpa only [map_add] using hp.add hq
  | mul_X p j hp =>
    have hX : ContDiff ℝ k (fun x : Fin n → ℝ => x j) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).contDiff
    simpa only [map_mul, MvPolynomial.eval_X] using hp.mul hX

lemma hasFDerivAt_mvPoly {n : ℕ} (u : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ => MvPolynomial.eval y u)
      (∑ j : Fin n, (MvPolynomial.eval x (MvPolynomial.pderiv j u)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) x := by
  induction u using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero, zero_smul, Finset.sum_const_zero]
    exact hasFDerivAt_const a x
  | add p q hp hq =>
    have hfun : (fun y : Fin n → ℝ => MvPolynomial.eval y (p + q)) =
        (fun y => MvPolynomial.eval y p) + (fun y => MvPolynomial.eval y q) := by
      ext y; simp
    have hsum :
        (∑ j : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv j (p + q)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) =
        (∑ j : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv j p) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) +
        (∑ j : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv j q) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) := by
      simp only [map_add, add_smul, Finset.sum_add_distrib]
    rw [hfun, hsum]
    exact hp.add hq
  | mul_X p k hp =>
    have hX : HasFDerivAt (fun y : Fin n → ℝ => y k)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k).hasFDerivAt
    have hfun : (fun y : Fin n → ℝ => MvPolynomial.eval y (p * MvPolynomial.X k)) =
        (fun y => MvPolynomial.eval y p) * (fun y => y k) := by
      ext y; simp
    have hderiv :
        (∑ j : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv j (p * MvPolynomial.X k)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) =
        (MvPolynomial.eval x p) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k +
        (x k) • (∑ j : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv j p) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) := by
      ext v
      simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, apply_ite (MvPolynomial.eval x),
        map_add, map_mul, map_zero, MvPolynomial.eval_X, mul_ite, mul_one, mul_zero,
        add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hfun, hderiv]
    exact hp.mul hX

lemma gradVec_mvPoly {n : ℕ} (u : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin n) :
    gradVec (fun y => MvPolynomial.eval y u) x i = MvPolynomial.eval x (MvPolynomial.pderiv i u) := by
  rw [gradVec, (hasFDerivAt_mvPoly u x).fderiv]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma hessEntry_mvPoly {n : ℕ} (u : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    hessEntry (fun y => MvPolynomial.eval y u) x i j =
      MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv j u)) := by
  have hfun : (fun y => gradVec (fun z => MvPolynomial.eval z u) y j) =
      fun y => MvPolynomial.eval y (MvPolynomial.pderiv j u) := by
    ext y; exact gradVec_mvPoly u y j
  rw [hessEntry, hfun]
  exact gradVec_mvPoly (MvPolynomial.pderiv j u) x i

lemma gradSqFun_mvPoly {n : ℕ} (u : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    gradSqFun (fun y => MvPolynomial.eval y u) x = MvPolynomial.eval x (LewisContact.gradSq u) := by
  simp only [gradSqFun, vecNormSq, LewisContact.gradSq, map_sum, map_pow, gradVec_mvPoly]

lemma laplacianFun_mvPoly {n : ℕ} (u : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    laplacianFun (fun y => MvPolynomial.eval y u) x =
      MvPolynomial.eval x (LewisContact.laplacian u) := by
  simp only [laplacianFun, LewisContact.laplacian, map_sum, hessEntry_mvPoly]

lemma infLapFun_mvPoly {n : ℕ} (u : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    infLapFun (fun y => MvPolynomial.eval y u) x = MvPolynomial.eval x (LewisContact.infLap u) := by
  simp only [infLapFun, LewisContact.infLap, map_sum, map_mul, gradVec_mvPoly, hessEntry_mvPoly]

lemma pLapPoly_eval {n : ℕ} (p : ℝ) (u : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval x (LewisContact.pLapPoly p u) =
      gradSqFun (fun y => MvPolynomial.eval y u) x *
          laplacianFun (fun y => MvPolynomial.eval y u) x +
        (p - 2) * infLapFun (fun y => MvPolynomial.eval y u) x := by
  simp only [LewisContact.pLapPoly, map_add, map_mul, MvPolynomial.eval_C,
    gradSqFun_mvPoly, laplacianFun_mvPoly, infLapFun_mvPoly]

/-- A real multivariate polynomial vanishing on a nonempty open set in `ℝⁿ` is identically zero. -/
lemma mvPoly_eq_zero_of_eval_eq_zero_on_open {n : ℕ} {Ω : Set (Fin n → ℝ)}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (P : MvPolynomial (Fin n) ℝ)
    (hP : ∀ x ∈ Ω, MvPolynomial.eval x P = 0) : P = 0 := by
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ_open x₀ hx₀
  refine MvPolynomial.funext_set (fun i => Set.Ioo (x₀ i - r) (x₀ i + r))
    (fun i => Set.Ioo_infinite (by linarith)) ?_
  intro x hx
  have hx_ball : x ∈ Metric.ball x₀ r := by
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro i
    have hi := hx i (Set.mem_univ i)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hi.1, hi.2]
  simpa using hP x (hball hx_ball)

end DiffOpsAndPoly

/-! ### Section 3: Integration by Parts, Fundamental Lemma, and Classical Expansion -/

section WeakToClassical

private lemma continuous_mul_testFun {n : ℕ} {U : Set (Fin n → ℝ)}
    {g φ : (Fin n → ℝ) → ℝ} (hU : IsOpen U) (hg : ContinuousOn g U) (hφ : IsTestFun U φ) :
    Continuous (fun x => g x * φ x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ U
  · exact (hg.continuousAt (hU.mem_nhds hx)).mul hφ.1.continuous.continuousAt
  · have hx' : x ∉ tsupport φ := fun hmem => hx (hφ.2.2 hmem)
    have hev : (fun y => g y * φ y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx'] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
    exact continuousAt_const.congr hev.symm

private lemma hasCompactSupport_mul_testFun {n : ℕ} {U : Set (Fin n → ℝ)}
    {g φ : (Fin n → ℝ) → ℝ} (hφ : IsTestFun U φ) :
    HasCompactSupport (fun x => g x * φ x) :=
  hφ.2.1.mul_left

private lemma continuous_gradVec_of_contDiff {n : ℕ} {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 φ) : Continuous (gradVec φ) := by
  refine continuous_pi fun i => ?_
  exact (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma continuous_vecDot_testFun {n : ℕ} {U : Set (Fin n → ℝ)}
    {F : (Fin n → ℝ) → (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ}
    (hU : IsOpen U) (hF : ContinuousOn F U) (hφ : IsTestFun U φ) :
    Continuous (fun x => vecDot (F x) (gradVec φ x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ U
  · have hF_at : ContinuousAt F x := hF.continuousAt (hU.mem_nhds hx)
    have hg_at : ContinuousAt (gradVec φ) x :=
      (continuous_gradVec_of_contDiff (hφ.1.of_le (by simp))).continuousAt
    unfold vecDot
    exact tendsto_finsetSum _ fun i _ =>
      ((continuous_apply i).continuousAt.comp hF_at).mul
        ((continuous_apply i).continuousAt.comp hg_at)
  · have hx' : x ∉ tsupport φ := fun hmem => hx (hφ.2.2 hmem)
    have hev : (fun y => vecDot (F y) (gradVec φ y)) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx'] with y hy
      simp [gradVec_eq_zero_of_notMem_tsupport hy]
    exact continuousAt_const.congr hev.symm

/-- **Integration by parts** on an open set `U ⊆ ℝⁿ` for a `C¹` vector field `F` and a test
function `φ ∈ C_c^∞(U)`. -/
theorem integral_vecDot_gradVec_eq_neg_integral_div {n : ℕ} {U : Set (Fin n → ℝ)}
    {F : (Fin n → ℝ) → (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) (hφ : IsTestFun U φ) :
    ∫ x in U, vecDot (F x) (gradVec φ x) =
      - ∫ x in U, (∑ i : Fin n, fderiv ℝ (fun y => F y i) x (Pi.single i 1)) * φ x := by
  cases n with
  | zero =>
    simp [vecDot]
  | succ k =>
    -- Define G_i(x) = φ(x) * F(x)_i and its derivative everywhere on ℝ^{k+1}.
    let G : Fin (k + 1) → (Fin (k + 1) → ℝ) → ℝ := fun i x => φ x * F x i
    let G' : Fin (k + 1) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) →L[ℝ] ℝ :=
      fun i x => φ x • fderiv ℝ (fun y => F y i) x + (F x i) • fderiv ℝ φ x
    have hφ_c1 : ContDiff ℝ 1 φ := hφ.1.of_le (by simp)
    have hG_hasFDeriv : ∀ x i, HasFDerivAt (G i) (G' i x) x := by
      intro x i
      by_cases hx : x ∈ U
      · have hFi_c1 : ContDiffAt ℝ 1 (fun y => F y i) x :=
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => ℝ) i).contDiff.comp_contDiffOn
            hF).contDiffAt (hU.mem_nhds hx)
        have h1 : HasFDerivAt φ (fderiv ℝ φ x) x :=
          (hφ_c1.differentiable one_ne_zero x).hasFDerivAt
        have h2 : HasFDerivAt (fun y => F y i) (fderiv ℝ (fun y => F y i) x) x :=
          (hFi_c1.differentiableAt one_ne_zero).hasFDerivAt
        have hG_eq : G i = φ * fun y => F y i := rfl
        rw [hG_eq]
        exact h1.mul h2
      · have hx' : x ∉ tsupport φ := fun hmem => hx (hφ.2.2 hmem)
        have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx'
        have hdf0 : fderiv ℝ φ x = 0 := by
          have hev : φ =ᶠ[𝓝 x] 0 := by
            filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx'] with y hy
            exact image_eq_zero_of_notMem_tsupport hy
          simp [hev.fderiv_eq]
        have hevG : G i =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx'] with y hy
          simp [G, image_eq_zero_of_notMem_tsupport hy]
        have hG'0 : G' i x = 0 := by simp [G', hφ0, hdf0]
        rw [hG'0]
        exact (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hevG
    have hG_cont : ∀ i, Continuous (G i) := fun i =>
      continuous_iff_continuousAt.mpr fun x => (hG_hasFDeriv x i).continuousAt
    -- Continuity of the two integrand pieces.
    have hdiv_contOn : ContinuousOn
        (fun x => ∑ i : Fin (k + 1), fderiv ℝ (fun y => F y i) x (Pi.single i 1)) U := by
      refine continuousOn_finsetSum _ fun i _ => ?_
      have hFi_c1 : ContDiffOn ℝ 1 (fun y => F y i) U :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => ℝ) i).contDiff.comp_contDiffOn hF
      intro x hx
      have h_at := (hFi_c1.contDiffAt (hU.mem_nhds hx)).continuousAt_fderiv one_ne_zero
      exact (h_at.clm_apply continuousAt_const).continuousWithinAt
    have hterm1_cont : Continuous
        (fun x => (∑ i : Fin (k + 1), fderiv ℝ (fun y => F y i) x (Pi.single i 1)) * φ x) :=
      continuous_mul_testFun hU hdiv_contOn hφ
    have hterm2_cont : Continuous (fun x => vecDot (F x) (gradVec φ x)) :=
      continuous_vecDot_testFun hU hF.continuousOn hφ
    have hterm1_int : Integrable
        (fun x => (∑ i : Fin (k + 1), fderiv ℝ (fun y => F y i) x (Pi.single i 1)) * φ x) :=
      hterm1_cont.integrable_of_hasCompactSupport (hasCompactSupport_mul_testFun hφ)
    have hterm2_int : Integrable (fun x => vecDot (F x) (gradVec φ x)) := by
      refine hterm2_cont.integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact hφ.2.1 fun x hx => ?_
      by_contra hnot
      exact hx (by simp [gradVec_eq_zero_of_notMem_tsupport hnot])
    -- Enclose `tsupport φ` in a box `[-R, R]^{k+1}` so `G` vanishes on all faces.
    obtain ⟨R, hR_sub⟩ := hφ.2.1.isBounded.subset_ball (0 : Fin (k + 1) → ℝ)
    let R' : ℝ := max R 1
    have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    have htsupp_ball : tsupport φ ⊆ Metric.ball (0 : Fin (k + 1) → ℝ) R' :=
      hR_sub.trans (Metric.ball_subset_ball (le_max_left R 1))
    let a : Fin (k + 1) → ℝ := fun _ => -R'
    let b : Fin (k + 1) → ℝ := fun _ => R'
    have hab : a ≤ b := fun _ => by dsimp [a, b]; linarith
    have hsum_eq : ∀ x, (∑ i : Fin (k + 1), G' i x (Pi.single i 1)) =
        (∑ i : Fin (k + 1), fderiv ℝ (fun y => F y i) x (Pi.single i 1)) * φ x +
          vecDot (F x) (gradVec φ x) := by
      intro x
      simp only [G', add_apply, smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, Finset.sum_mul, vecDot, gradVec]
      congr 1
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hHi : IntegrableOn (fun x => ∑ i : Fin (k + 1), G' i x (Pi.single i 1)) (Icc a b) := by
      simp_rw [hsum_eq]
      exact (hterm1_int.add hterm2_int).integrableOn
    have hdiv_box := integral_divergence_of_hasFDerivAt_off_countable' a b hab G G' ∅
      countable_empty (fun i => (hG_cont i).continuousOn)
      (fun x _ i => hG_hasFDeriv x i) hHi
    have hfaces_zero : ∀ i : Fin (k + 1),
        (∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), G i (i.insertNth (b i) x)) -
        (∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), G i (i.insertNth (a i) x)) = 0 := by
      intro i
      have hfront : ∀ y : Fin k → ℝ, G i (i.insertNth (b i) y) = 0 := by
        intro y
        let z : Fin (k + 1) → ℝ := i.insertNth (b i) y
        have hnot : z ∉ tsupport φ := by
          intro hmem
          have hlt := mem_ball_zero_iff.mp (htsupp_ball hmem)
          have hle : |b i| ≤ ‖z‖ := by
            have hz : z i = b i := Fin.insertNth_apply_same (α := fun _ => ℝ) i (b i) y
            simpa [hz] using norm_le_pi_norm z i
          have : R' < R' := by
            have hb : |b i| = R' := abs_of_pos hR'_pos
            linarith
          exact lt_irrefl _ this
        exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hnot) _
      have hback : ∀ y : Fin k → ℝ, G i (i.insertNth (a i) y) = 0 := by
        intro y
        let z : Fin (k + 1) → ℝ := i.insertNth (a i) y
        have hnot : z ∉ tsupport φ := by
          intro hmem
          have hlt := mem_ball_zero_iff.mp (htsupp_ball hmem)
          have hle : |a i| ≤ ‖z‖ := by
            have hz : z i = a i := Fin.insertNth_apply_same (α := fun _ => ℝ) i (a i) y
            simpa [hz] using norm_le_pi_norm z i
          have : R' < R' := by
            have ha : |a i| = R' := by simp [a, abs_of_pos hR'_pos]
            linarith
          exact lt_irrefl _ this
        exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hnot) _
      simp [hfront, hback]
    have hbox_zero : ∫ x in Icc a b, (∑ i : Fin (k + 1), G' i x (Pi.single i 1)) = 0 := by
      rw [hdiv_box]
      exact Finset.sum_eq_zero fun i _ => hfaces_zero i
    have htsupp_Icc : tsupport φ ⊆ Icc a b := by
      intro x hx
      have hlt := mem_ball_zero_iff.mp (htsupp_ball hx)
      refine ⟨fun i => ?_, fun i => ?_⟩
      · have := (abs_lt.mp (lt_of_le_of_lt (norm_le_pi_norm x i) hlt)).1
        exact le_of_lt this
      · have := (abs_lt.mp (lt_of_le_of_lt (norm_le_pi_norm x i) hlt)).2
        exact le_of_lt this
    have hall_zero : ∫ x, ((∑ i : Fin (k + 1), fderiv ℝ (fun y => F y i) x (Pi.single i 1)) * φ x +
        vecDot (F x) (gradVec φ x)) = 0 := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc a b)]
      · simp_rw [← hsum_eq]; exact hbox_zero
      · intro x hx
        have hx' : x ∉ tsupport φ := fun hmem => hx (htsupp_Icc hmem)
        simp [image_eq_zero_of_notMem_tsupport hx', gradVec_eq_zero_of_notMem_tsupport hx']
    rw [integral_add hterm1_int hterm2_int] at hall_zero
    have hL_eq : ∫ x in U, vecDot (F x) (gradVec φ x) = ∫ x, vecDot (F x) (gradVec φ x) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        have hx' : x ∉ tsupport φ := fun hmem => hx (hφ.2.2 hmem)
        simp [gradVec_eq_zero_of_notMem_tsupport hx']
    have hR_eq : ∫ x in U, (∑ i : Fin (k + 1), fderiv ℝ (fun y => F y i) x (Pi.single i 1)) * φ x =
        ∫ x, (∑ i : Fin (k + 1), fderiv ℝ (fun y => F y i) x (Pi.single i 1)) * φ x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        have hx' : x ∉ tsupport φ := fun hmem => hx (hφ.2.2 hmem)
        simp [image_eq_zero_of_notMem_tsupport hx']
    rw [hL_eq, hR_eq]
    linarith

private lemma not_pos_of_integral_mul_testFun_eq_zero {n : ℕ} {U : Set (Fin n → ℝ)}
    {h : (Fin n → ℝ) → ℝ} (hU : IsOpen U) (hh : ContinuousOn h U)
    (hint : ∀ φ, IsTestFun U φ → ∫ x in U, h x * φ x = 0)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ U) : ¬ 0 < h x₀ := by
  intro hpos
  have hcont : ContinuousAt h x₀ := hh.continuousAt (hU.mem_nhds hx₀)
  have hmem : {x | h x₀ / 2 ≤ h x} ∈ 𝓝 x₀ :=
    hcont.eventually (Ici_mem_nhds (by linarith))
  have hinter : U ∩ {x | h x₀ / 2 ≤ h x} ∈ 𝓝 x₀ :=
    Filter.inter_mem (hU.mem_nhds hx₀) hmem
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hinter
  let b : ContDiffBump x₀ := ⟨r / 2, r, by linarith, by linarith⟩
  have hb_test : IsTestFun U b := by
    refine ⟨b.contDiff, b.hasCompactSupport, ?_⟩
    rw [b.tsupport_eq]
    exact hr_sub.trans inter_subset_left
  have hzero : ∫ x in U, h x * b x = 0 := hint b hb_test
  have hcont_hb : Continuous (fun x => h x * b x) := continuous_mul_testFun hU hh hb_test
  have hint_hb : IntegrableOn (fun x => h x * b x) U :=
    (hcont_hb.integrable_of_hasCompactSupport (hasCompactSupport_mul_testFun hb_test)).integrableOn
  have hnonneg : ∀ x ∈ U, 0 ≤ h x * b x := by
    intro x _
    by_cases hx : x ∈ Metric.closedBall x₀ r
    · have hge : h x₀ / 2 ≤ h x := (hr_sub hx).2
      exact mul_nonneg (by linarith) b.nonneg
    · have hx' : x ∉ tsupport b := by rwa [b.tsupport_eq]
      simp [image_eq_zero_of_notMem_tsupport hx']
  have hball_sub : Metric.ball x₀ (r / 2) ⊆ U :=
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))).trans
      (hr_sub.trans inter_subset_left)
  have hle1 : ∫ x in Metric.ball x₀ (r / 2), (h x₀ / 2) ≤
      ∫ x in Metric.ball x₀ (r / 2), h x * b x := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
      (hint_hb.mono_set hball_sub) measurableSet_ball ?_
    intro x hx
    have hx_cb : x ∈ Metric.closedBall x₀ (r / 2) := Metric.ball_subset_closedBall hx
    have hx_r : x ∈ Metric.closedBall x₀ r :=
      Metric.closedBall_subset_closedBall (by linarith) hx_cb
    rw [b.one_of_mem_closedBall hx_cb, mul_one]
    exact (hr_sub hx_r).2
  have hle2 : ∫ x in Metric.ball x₀ (r / 2), h x * b x ≤ ∫ x in U, h x * b x :=
    setIntegral_mono_set hint_hb
      (ae_restrict_of_forall_mem hU.measurableSet hnonneg)
      (Filter.Eventually.of_forall fun _ hx => hball_sub hx)
  have hvol_pos : 0 < (volume (Metric.ball x₀ (r / 2))).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ (by linarith)).ne'
      measure_ball_lt_top.ne
  have hconst_pos : 0 < ∫ _x in Metric.ball x₀ (r / 2), (h x₀ / 2) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def]
    exact mul_pos hvol_pos (by linarith)
  linarith

/-- **Fundamental Lemma of the Calculus of Variations**: a continuous function on an open set
`U ⊆ ℝⁿ` orthogonal to all smooth compactly supported test functions on `U` vanishes on `U`. -/
theorem eq_zero_of_integral_mul_testFun_eq_zero {n : ℕ} {U : Set (Fin n → ℝ)}
    {h : (Fin n → ℝ) → ℝ} (hU : IsOpen U) (hh : ContinuousOn h U)
    (hint : ∀ φ, IsTestFun U φ → ∫ x in U, h x * φ x = 0) :
    ∀ x ∈ U, h x = 0 := by
  intro x hx
  rcases lt_trichotomy (h x) 0 with hlt | heq | hgt
  · exfalso
    have hneg_int : ∀ φ, IsTestFun U φ → ∫ y in U, (-h y) * φ y = 0 := by
      intro φ hφ
      have : (fun y => (-h y) * φ y) = fun y => -(h y * φ y) := by ext y; ring
      rw [this, integral_neg, hint φ hφ, neg_zero]
    exact not_pos_of_integral_mul_testFun_eq_zero hU hh.neg hneg_int hx (neg_pos.mpr hlt)
  · exact heq
  · exact absurd hgt (not_pos_of_integral_mul_testFun_eq_zero hU hh hint hx)

/-- **Classical divergence expansion on `{∇u ≠ 0}`**: if `u` is `C²` on open `Ω`, `f` is
continuous on `Ω`, and `u` is a weak solution of `-div(|∇u|^{p-2} ∇u) = f` on `Ω`, then at every
point `x ∈ Ω` with `∇u(x) ≠ 0`,
`-(G(u)(x) Δu(x) + (p - 2) q(u)(x)) = f(x) (G(u)(x))^{(4 - p) / 2}`. -/
theorem weakPPoisson_pointwise_eq {n : ℕ} {p : ℝ} {Ω : Set (Fin n → ℝ)}
    {f u : (Fin n → ℝ) → ℝ}
    (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 2 u Ω)
    (hf : ContinuousOn f Ω)
    (hweak : IsWeakPPoisson p Ω f u)
    {x : Fin n → ℝ} (hx : x ∈ Ω) (hgrad : gradVec u x ≠ 0) :
    -(gradSqFun u x * laplacianFun u x + (p - 2) * infLapFun u x) =
      f x * (gradSqFun u x) ^ ((4 - p) / 2) := by
  -- Work on the open non-critical set U = {y ∈ Ω | gradVec u y ≠ 0}.
  have hgrad_c1 : ContDiffOn ℝ 1 (gradVec u) Ω := by
    refine contDiffOn_pi.mpr fun i => ?_
    have hfu : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := by
      intro y hy
      exact ((hu.contDiffAt (hΩ.mem_nhds hy)).fderiv_right (by norm_num)).contDiffWithinAt
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.comp_contDiffOn hfu
  let U : Set (Fin n → ℝ) := {y ∈ Ω | gradVec u y ≠ 0}
  have hU_open : IsOpen U := hgrad_c1.continuousOn.isOpen_inter_preimage hΩ isOpen_ne
  have hU_sub : U ⊆ Ω := fun _ hy => hy.1
  have hxU : x ∈ U := ⟨hx, hgrad⟩
  let F : (Fin n → ℝ) → (Fin n → ℝ) := fun y => pFlux p (gradVec u y)
  have hG_c1 : ContDiffOn ℝ 1 (gradSqFun u) U := by
    unfold gradSqFun vecNormSq
    refine ContDiffOn.sum fun i _ => ?_
    exact ((contDiffOn_pi.mp (hgrad_c1.mono hU_sub) i).pow 2)
  have hGpow_c1 : ContDiffOn ℝ 1 (fun y => (gradSqFun u y) ^ ((p - 2) / 2)) U := by
    intro y hy
    have hGy : gradSqFun u y ≠ 0 := (vecNormSq_pos hy.2).ne'
    exact ((hG_c1.contDiffAt (hU_open.mem_nhds hy)).rpow_const_of_ne hGy).contDiffWithinAt
  have hF_c1 : ContDiffOn ℝ 1 F U := by
    refine (hGpow_c1.smul (hgrad_c1.mono hU_sub)).congr fun y hy => ?_
    simp [F, pFlux, gradSqFun, hy.2]
  have hdivF_cont : ContinuousOn
      (fun y => ∑ i : Fin n, fderiv ℝ (fun z => F z i) y (Pi.single i 1)) U := by
    refine continuousOn_finsetSum Finset.univ fun i _ => ?_
    have hFi_c1 : ContDiffOn ℝ 1 (fun z => F z i) U :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).contDiff.comp_contDiffOn hF_c1
    intro y hy
    exact (((hFi_c1.contDiffAt (hU_open.mem_nhds hy)).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).continuousWithinAt
  have hdiv_cont : ContinuousOn
      (fun y => -(∑ i : Fin n, fderiv ℝ (fun z => F z i) y (Pi.single i 1)) - f y) U :=
    hdivF_cont.neg.sub (hf.mono hU_sub)
  have hweakU : IsWeakPPoisson p U f u := hweak.mono hU_sub
  have horth : ∀ φ, IsTestFun U φ →
      ∫ y in U, (-(∑ i : Fin n, fderiv ℝ (fun z => F z i) y (Pi.single i 1)) - f y) * φ y = 0 := by
    intro φ hφ
    have h1 := hweakU φ hφ
    have hibp := integral_vecDot_gradVec_eq_neg_integral_div hU_open hF_c1 hφ
    have hdiv_eq : - ∫ y in U, (∑ i : Fin n, fderiv ℝ (fun z => F z i) y (Pi.single i 1)) * φ y =
        ∫ y in U, f y * φ y := by
      rw [← hibp]; exact h1
    have hint1 : IntegrableOn
        (fun y => -(∑ i : Fin n, fderiv ℝ (fun z => F z i) y (Pi.single i 1)) * φ y) U :=
      ((continuous_mul_testFun hU_open hdivF_cont.neg hφ).integrable_of_hasCompactSupport
        (hasCompactSupport_mul_testFun hφ)).integrableOn
    have hint2 : IntegrableOn (fun y => f y * φ y) U :=
      ((continuous_mul_testFun hU_open (hf.mono hU_sub) hφ).integrable_of_hasCompactSupport
        (hasCompactSupport_mul_testFun hφ)).integrableOn
    have hsub : (fun y => (-(∑ i : Fin n, fderiv ℝ (fun z => F z i) y (Pi.single i 1)) - f y) * φ y) =
        fun y => (-(∑ i : Fin n, fderiv ℝ (fun z => F z i) y (Pi.single i 1)) * φ y) - f y * φ y := by
      ext y; ring
    rw [hsub, integral_sub hint1 hint2]
    have hneg_pull : ∫ y in U, -(∑ i : Fin n, fderiv ℝ (fun z => F z i) y (Pi.single i 1)) * φ y =
        - ∫ y in U, (∑ i : Fin n, fderiv ℝ (fun z => F z i) y (Pi.single i 1)) * φ y := by
      simp_rw [neg_mul, integral_neg]
    rw [hneg_pull, hdiv_eq, sub_self]
  have hpt : -(∑ i : Fin n, fderiv ℝ (fun z => F z i) x (Pi.single i 1)) - f x = 0 :=
    eq_zero_of_integral_mul_testFun_eq_zero hU_open hdiv_cont horth x hxU
  -- Explicitly compute `div F(x)` at `x ∈ U`.
  have hGx_pos : 0 < gradSqFun u x := vecNormSq_pos hgrad
  have hg_diff : ∀ j : Fin n, DifferentiableAt ℝ (fun y => gradVec u y j) x := fun j =>
    ((contDiffOn_pi.mp hgrad_c1 j).contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
  have hG_hasDeriv : HasFDerivAt (gradSqFun u)
      (∑ j : Fin n, (2 * gradVec u x j) • fderiv ℝ (fun y => gradVec u y j) x) x := by
    unfold gradSqFun vecNormSq
    have hterm : ∀ j : Fin n, HasFDerivAt (fun y => (gradVec u y j) ^ 2)
        ((2 * gradVec u x j) • fderiv ℝ (fun y => gradVec u y j) x) x := by
      intro j
      have hd := (hg_diff j).hasFDerivAt.pow 2
      simpa [Nat.cast_ofNat, mul_comm, mul_smul] using hd
    exact HasFDerivAt.fun_sum fun j _ => hterm j
  have hGpow_hasDeriv : HasFDerivAt (fun y => (gradSqFun u y) ^ ((p - 2) / 2))
      ((((p - 2) / 2) * (gradSqFun u x) ^ ((p - 2) / 2 - 1)) •
        (∑ j : Fin n, (2 * gradVec u x j) • fderiv ℝ (fun y => gradVec u y j) x)) x := by
    have hrpow : HasDerivAt (fun t : ℝ => t ^ ((p - 2) / 2))
        (((p - 2) / 2) * (gradSqFun u x) ^ ((p - 2) / 2 - 1)) (gradSqFun u x) :=
      Real.hasDerivAt_rpow_const (Or.inl hGx_pos.ne')
    exact hrpow.comp_hasFDerivAt x hG_hasDeriv
  have hFi_deriv : ∀ i : Fin n,
      fderiv ℝ (fun z => F z i) x (Pi.single i 1) =
        (gradSqFun u x) ^ ((p - 2) / 2) * hessEntry u x i i +
        ((p - 2) / 2) * (gradSqFun u x) ^ ((p - 4) / 2) *
          (∑ j : Fin n, 2 * gradVec u x j * hessEntry u x i j) * gradVec u x i := by
    intro i
    have hev : (fun z => F z i) =ᶠ[𝓝 x]
        fun z => (gradSqFun u z) ^ ((p - 2) / 2) * gradVec u z i := by
      filter_upwards [hU_open.mem_nhds hxU] with z hz
      simp [F, pFlux, gradSqFun, hz.2]
    have hmul := (hGpow_hasDeriv.mul (hg_diff i).hasFDerivAt).congr_of_eventuallyEq hev
    rw [hmul.fderiv]
    have hexp : (p - 2) / 2 - 1 = (p - 4) / 2 := by ring
    simp only [add_apply, smul_apply, sum_apply, smul_eq_mul, hexp, hessEntry]
    ring
  have hdiv_val : (∑ i : Fin n, fderiv ℝ (fun z => F z i) x (Pi.single i 1)) =
      (gradSqFun u x) ^ ((p - 4) / 2) *
        (gradSqFun u x * laplacianFun u x + (p - 2) * infLapFun u x) := by
    simp_rw [hFi_deriv, Finset.sum_add_distrib]
    have h1 : (∑ i : Fin n, (gradSqFun u x) ^ ((p - 2) / 2) * hessEntry u x i i) =
        (gradSqFun u x) ^ ((p - 4) / 2) * (gradSqFun u x * laplacianFun u x) := by
      rw [← Finset.mul_sum]
      have hpow : (gradSqFun u x) ^ ((p - 4) / 2) * gradSqFun u x =
          (gradSqFun u x) ^ ((p - 2) / 2) := by
        calc
          (gradSqFun u x) ^ ((p - 4) / 2) * gradSqFun u x
              = (gradSqFun u x) ^ ((p - 4) / 2) * (gradSqFun u x) ^ (1 : ℝ) := by
                rw [Real.rpow_one]
          _ = (gradSqFun u x) ^ ((p - 4) / 2 + 1) := (Real.rpow_add hGx_pos _ _).symm
          _ = (gradSqFun u x) ^ ((p - 2) / 2) := by congr 1; ring
      rw [← mul_assoc, hpow]; rfl
    have h2 : (∑ i : Fin n, ((p - 2) / 2) * (gradSqFun u x) ^ ((p - 4) / 2) *
          (∑ j : Fin n, 2 * gradVec u x j * hessEntry u x i j) * gradVec u x i) =
        (gradSqFun u x) ^ ((p - 4) / 2) * ((p - 2) * infLapFun u x) := by
      unfold infLapFun
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2, ← mul_add]
  have hcancel : (gradSqFun u x) ^ ((4 - p) / 2) * (gradSqFun u x) ^ ((p - 4) / 2) = 1 := by
    rw [← Real.rpow_add hGx_pos]
    have : (4 - p) / 2 + (p - 4) / 2 = 0 := by ring
    rw [this, Real.rpow_zero]
  have hneg_eq : -((gradSqFun u x) ^ ((p - 4) / 2) *
      (gradSqFun u x * laplacianFun u x + (p - 2) * infLapFun u x)) = f x := by
    rw [← hdiv_val]; linarith
  calc
    -(gradSqFun u x * laplacianFun u x + (p - 2) * infLapFun u x)
        = (gradSqFun u x) ^ ((4 - p) / 2) *
            (-((gradSqFun u x) ^ ((p - 4) / 2) *
              (gradSqFun u x * laplacianFun u x + (p - 2) * infLapFun u x))) := by
          have : -(gradSqFun u x * laplacianFun u x + (p - 2) * infLapFun u x) =
              -((gradSqFun u x) ^ ((4 - p) / 2) * (gradSqFun u x) ^ ((p - 4) / 2)) *
                (gradSqFun u x * laplacianFun u x + (p - 2) * infLapFun u x) := by
            rw [hcancel]; ring
          rw [this]; ring
    _ = (gradSqFun u x) ^ ((4 - p) / 2) * f x := by rw [hneg_eq]
    _ = f x * (gradSqFun u x) ^ ((4 - p) / 2) := mul_comm _ _

end WeakToClassical

/-! ### Section 4: Corollary 1.7 (`cor:p` — Full Weak-Solution Version) -/

section CorollaryP

/-- **Corollary 1.7 (`cor:p`, full weak-solution version)**: Let `n ≥ 2`, `1 < p < ∞`, `p ≠ 2`,
and let `Ω ⊆ ℝⁿ` be a nonempty open set. Every real polynomial `u ∈ ℝ[x₁,…,xₙ]` that is weakly
`p`-harmonic on `Ω` is affine (`u.totalDegree ≤ 1`). -/
theorem corollary_p_weak {n : ℕ} {p : ℝ} {Ω : Set (Fin n → ℝ)}
    (_hn : 2 ≤ n) (hp : 1 < p) (hp2 : p ≠ 2)
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    (u : MvPolynomial (Fin n) ℝ)
    (hweak : IsWeakPHarmonic p Ω (fun x => MvPolynomial.eval x u)) :
    u.totalDegree ≤ 1 := by
  have hp_sol : LewisContact.pLapPoly p u = 0 := by
    by_cases hall : ∀ x ∈ Ω, gradVec (fun y => MvPolynomial.eval y u) x = 0
    · have hpderiv_zero : ∀ i : Fin n, MvPolynomial.pderiv i u = 0 := by
        intro i
        refine mvPoly_eq_zero_of_eval_eq_zero_on_open hΩ_open hΩ_ne _ fun x hx => ?_
        rw [← gradVec_mvPoly, hall x hx, Pi.zero_apply]
      simp [LewisContact.pLapPoly, LewisContact.gradSq, LewisContact.infLap, hpderiv_zero]
    · push Not at hall
      obtain ⟨x₀, hx₀, hgrad₀⟩ := hall
      let U : Set (Fin n → ℝ) := {x ∈ Ω | gradVec (fun y => MvPolynomial.eval y u) x ≠ 0}
      have hgrad_cont : Continuous (gradVec (fun y => MvPolynomial.eval y u)) :=
        continuous_gradVec_of_contDiff (contDiff_mvPoly u)
      have hU_open : IsOpen U := hgrad_cont.continuousOn.isOpen_inter_preimage hΩ_open isOpen_ne
      have hU_ne : U.Nonempty := ⟨x₀, hx₀, hgrad₀⟩
      refine mvPoly_eq_zero_of_eval_eq_zero_on_open hU_open hU_ne _ fun x hx => ?_
      have hpt : -(gradSqFun (fun y => MvPolynomial.eval y u) x *
            laplacianFun (fun y => MvPolynomial.eval y u) x +
            (p - 2) * infLapFun (fun y => MvPolynomial.eval y u) x) =
          (0 : ℝ) * (gradSqFun (fun y => MvPolynomial.eval y u) x) ^ ((4 - p) / 2) :=
        weakPPoisson_pointwise_eq hΩ_open (contDiff_mvPoly u).contDiffOn
          (continuousOn_const (c := (0 : ℝ))) hweak hx.1 hx.2
      rw [zero_mul, neg_eq_zero] at hpt
      rw [pLapPoly_eval]
      exact hpt
  exact LewisContact.p_harmonic_polynomial_affine hp hp2 u hp_sol

/-- **Corollary 1.7 (`cor:p`, homogeneous consequence)**: Every homogeneous weakly `p`-harmonic
polynomial of degree `m ≥ 2` on a nonempty open subset of `ℝⁿ` (`n ≥ 2`, `1 < p`, `p ≠ 2`)
vanishes identically. -/
theorem corollary_p_homogeneous {n m : ℕ} {p : ℝ} {Ω : Set (Fin n → ℝ)}
    (hn : 2 ≤ n) (hp : 1 < p) (hp2 : p ≠ 2) (hm : 2 ≤ m)
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    (u : MvPolynomial (Fin n) ℝ) (hu_hom : u.IsHomogeneous m)
    (hweak : IsWeakPHarmonic p Ω (fun x => MvPolynomial.eval x u)) :
    u = 0 := by
  by_contra hu0
  have hdeg_le : u.totalDegree ≤ 1 := corollary_p_weak hn hp hp2 hΩ_open hΩ_ne u hweak
  have hdeg_eq : u.totalDegree = m := hu_hom.totalDegree hu0
  omega

end CorollaryP

/-! ### Section 5: Higher-Order Symmetry, Taylor Polynomials, and Blow-up Rescaling -/

section TaylorAndRescaling

/-- Higher-order Schwarz symmetry for `C^m` functions: `iteratedFDeriv ℝ m f x` is invariant
under any permutation of its `m` arguments. -/
private theorem iteratedFDeriv_comp_perm_of_contDiffAt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∀ (m : ℕ) {f : E → F} {x : E},
      ContDiffAt ℝ (m : ℕ) f x →
      ∀ (σ : Equiv.Perm (Fin m)) (v : Fin m → E),
        iteratedFDeriv ℝ m f x (v ∘ σ) = iteratedFDeriv ℝ m f x v
  | 0, _, _, _, _, _ => by
    congr 1; ext i; exact Fin.elim0 i
  | 1, _, _, _, σ, _ => by
    congr 1; ext i; fin_cases i; simp [Subsingleton.elim (σ 0) 0]
  | m + 2, f, x, hf, σ, v => by
    -- Obtain an open neighborhood `V` of `x` on which `f` is `C^{m+2}`.
    obtain ⟨U, hU_nhds, hU_cd⟩ :=
      hf.contDiffOn (m := ((m + 2 : ℕ) : WithTop ℕ∞)) le_rfl
        (fun h => absurd (WithTop.coe_inj.mp h) (ENat.natCast_ne_top (m + 2)))
    obtain ⟨V, hVU, hV_open, hxV⟩ := mem_nhds_iff.mp hU_nhds
    have hV_cd : ∀ y ∈ V, ContDiffAt ℝ ((m + 2 : ℕ) : WithTop ℕ∞) f y := fun y hy =>
      (hU_cd.mono hVU).contDiffAt (hV_open.mem_nhds hy)
    -- Step 1: invariance under any permutation fixing `0`.
    have hfix0 : ∀ (τ : Equiv.Perm (Fin (m + 2))), τ 0 = 0 →
        ∀ w : Fin (m + 2) → E,
          iteratedFDeriv ℝ (m + 2) f x (w ∘ τ) = iteratedFDeriv ℝ (m + 2) f x w := by
      intro τ hτ0 w
      have hτ_succ : ∀ i : Fin (m + 1), τ i.succ ≠ 0 := fun i h =>
        Fin.succ_ne_zero i (τ.injective (h.trans hτ0.symm))
      have hτ_symm0 : τ.symm 0 = 0 := by
        simpa using congrArg τ.symm hτ0.symm
      have hτ_symm_succ : ∀ i : Fin (m + 1), τ.symm i.succ ≠ 0 := fun i h =>
        Fin.succ_ne_zero i (τ.symm.injective (h.trans hτ_symm0.symm))
      let τ' : Equiv.Perm (Fin (m + 1)) :=
        { toFun := fun i => (τ i.succ).pred (hτ_succ i)
          invFun := fun i => (τ.symm i.succ).pred (hτ_symm_succ i)
          left_inv := fun i => by apply Fin.succ_injective; simp [Fin.succ_pred]
          right_inv := fun i => by apply Fin.succ_injective; simp [Fin.succ_pred] }
      have htail : Fin.tail (w ∘ τ) = Fin.tail w ∘ τ' := by
        ext i; simp [Fin.tail, τ', Fin.succ_pred]
      have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ (m + 1) f) x := by
        have h1 : ContDiffAt ℝ 1 (iteratedFDeriv ℝ (m + 1) f) x :=
          hf.iteratedFDeriv_right (by norm_cast; omega)
        exact h1.differentiableAt one_ne_zero
      rw [hdiff.iteratedFDeriv_succ_apply_left', hdiff.iteratedFDeriv_succ_apply_left',
        Function.comp_apply, hτ0, htail]
      have hev : (fun y => iteratedFDeriv ℝ (m + 1) f y (Fin.tail w ∘ τ')) =ᶠ[𝓝 x]
          fun y => iteratedFDeriv ℝ (m + 1) f y (Fin.tail w) := by
        filter_upwards [hV_open.mem_nhds hxV] with y hy
        exact iteratedFDeriv_comp_perm_of_contDiffAt (m + 1)
          ((hV_cd y hy).of_le (by norm_cast; omega)) τ' (Fin.tail w)
      rw [hev.fderiv_eq]
    -- Step 2: invariance under `Equiv.swap 0 1`.
    have hswap01 : ∀ w : Fin (m + 2) → E,
        iteratedFDeriv ℝ (m + 2) f x (w ∘ Equiv.swap (0 : Fin (m + 2)) 1) =
          iteratedFDeriv ℝ (m + 2) f x w := by
      intro w
      let u : Fin m → E := fun i => w i.succ.succ
      let gu : E → F := fun y => iteratedFDeriv ℝ m f y u
      have hgu_c2 : ContDiffAt ℝ 2 gu x := by
        have hm2 : ContDiffAt ℝ 2 (iteratedFDeriv ℝ m f) x :=
          hf.iteratedFDeriv_right (by norm_cast; omega)
        exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => E) F u).contDiff.contDiffAt.comp
          x hm2
      have hsymm : IsSymmSndFDerivAt ℝ gu x := hgu_c2.isSymmSndFDerivAt (by simp)
      have hdiff1 : DifferentiableAt ℝ (iteratedFDeriv ℝ (m + 1) f) x :=
        (hf.iteratedFDeriv_right (m := 1) (by norm_cast; omega)).differentiableAt one_ne_zero
      have hdiff_gu_fderiv : DifferentiableAt ℝ (fderiv ℝ gu) x :=
        (hgu_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      have hstep : ∀ a b : E,
          iteratedFDeriv ℝ (m + 2) f x (Fin.cons a (Fin.cons b u)) =
            fderiv ℝ (fderiv ℝ gu) x a b := by
        intro a b
        rw [hdiff1.iteratedFDeriv_succ_apply_left']
        simp only [Fin.cons_zero, Fin.tail_cons]
        have hev : (fun y => iteratedFDeriv ℝ (m + 1) f y (Fin.cons b u)) =ᶠ[𝓝 x]
            fun y => fderiv ℝ gu y b := by
          filter_upwards [hV_open.mem_nhds hxV] with y hy
          have hdy : DifferentiableAt ℝ (iteratedFDeriv ℝ m f) y :=
            ((hV_cd y hy).iteratedFDeriv_right (m := 1) (by norm_cast; omega)).differentiableAt
              one_ne_zero
          rw [hdy.iteratedFDeriv_succ_apply_left']
          simp [gu]
        have hclm : HasFDerivAt (fun y => fderiv ℝ gu y b)
            ((ContinuousLinearMap.apply ℝ F b).comp (fderiv ℝ (fderiv ℝ gu) x)) x :=
          (ContinuousLinearMap.apply ℝ F b).hasFDerivAt.comp x hdiff_gu_fderiv.hasFDerivAt
        rw [hev.fderiv_eq, hclm.fderiv]
        rfl
      have hcons_w : w = Fin.cons (w 0) (Fin.cons (w 1) u) := by
        ext i
        refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
        · simp
        · simp
        · simp [u]
      have hcons_sw : w ∘ Equiv.swap (0 : Fin (m + 2)) 1 = Fin.cons (w 1) (Fin.cons (w 0) u) := by
        ext i
        refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
        · simp
        · simp
        · have hk0 : k.succ.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero _
          have hk1 : k.succ.succ ≠ (1 : Fin (m + 2)) := by
            intro h
            have hval := congrArg Fin.val h
            simp at hval
          simp [u, Equiv.swap_apply_of_ne_of_ne hk0 hk1]
      rw [hcons_sw, hcons_w, hstep, hstep]
      exact hsymm (w 1) (w 0)
    -- Step 3: decompose any permutation `σ` into perms fixing `0` and `swap 0 1`.
    by_cases hσ0 : σ 0 = 0
    · exact hfix0 σ hσ0 v
    · let j : Fin (m + 2) := σ 0
      let τ₁ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 1 j
      let s : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 1
      let τ₂ : Equiv.Perm (Fin (m + 2)) := (τ₁ * s)⁻¹ * σ
      have h10 : (1 : Fin (m + 2)) ≠ 0 := by
        intro h
        have hval := congrArg Fin.val h
        simp at hval
      have hτ₁0 : τ₁ 0 = 0 := Equiv.swap_apply_of_ne_of_ne h10.symm (Ne.symm hσ0)
      have hτ₂0 : τ₂ 0 = 0 := by
        simp only [τ₂, mul_inv_rev, Equiv.Perm.coe_mul, Function.comp_apply, s, τ₁,
          Equiv.swap_inv]
        change Equiv.swap (0 : Fin (m + 2)) 1 (Equiv.swap 1 j j) = 0
        rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
      have hdecomp : v ∘ σ = ((v ∘ τ₁) ∘ s) ∘ τ₂ := by
        ext i
        simp only [Function.comp_apply, τ₂, Equiv.Perm.coe_mul]
        change v (σ i) = v ((τ₁ * s) ((τ₁ * s)⁻¹ (σ i)))
        simp
      rw [hdecomp, hfix0 τ₂ hτ₂0, hswap01, hfix0 τ₁ hτ₁0]

/-- Multivariate polynomial `∑ f : Fin m → Fin n, A(e_{f(0)}, …, e_{f(m-1)}) ∏ j, X_{f(j)}`
representing the diagonal evaluation `x ↦ A(x, …, x)` of a multilinear map `A`. -/
def multilinearToMvPoly {n m : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin m => Fin n → ℝ) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ f : Fin m → Fin n, MvPolynomial.C (A fun j => Pi.single (f j) 1) *
    ∏ j : Fin m, MvPolynomial.X (f j)

lemma multilinearToMvPoly_isHomogeneous {n m : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin m => Fin n → ℝ) ℝ) :
    (multilinearToMvPoly A).IsHomogeneous m := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun f _ => ?_
  have hprod : (∏ j : Fin m, (MvPolynomial.X (f j) : MvPolynomial (Fin n) ℝ)).IsHomogeneous m := by
    have h1 : (∏ j : Fin m, (MvPolynomial.X (f j) : MvPolynomial (Fin n) ℝ)).IsHomogeneous
        (∑ _j : Fin m, 1) :=
      MvPolynomial.IsHomogeneous.prod _ _ _ fun j _ => MvPolynomial.isHomogeneous_X ℝ (f j)
    simpa using h1
  simpa using (MvPolynomial.isHomogeneous_C (Fin n) (A fun j => Pi.single (f j) 1)).mul hprod

lemma eval_multilinearToMvPoly {n m : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin m => Fin n → ℝ) ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval x (multilinearToMvPoly A) = A (fun _ => x) := by
  have hx_expand : x = ∑ i : Fin n, (x i) • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    MvPolynomial.eval x (multilinearToMvPoly A)
        = ∑ f : Fin m → Fin n, A (fun j => Pi.single (f j) 1) * ∏ j : Fin m, x (f j) := by
          simp [multilinearToMvPoly, map_sum, map_mul, map_prod]
    _ = ∑ f : Fin m → Fin n, A (fun j => (x (f j)) • Pi.single (f j) 1) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [A.map_smul_univ, smul_eq_mul, mul_comm]
    _ = A (fun _ : Fin m => ∑ i : Fin n, (x i) • Pi.single i (1 : ℝ)) := by
          exact (A.toMultilinearMap.map_sum (fun _ i => (x i) • Pi.single i (1 : ℝ))).symm
    _ = A (fun _ => x) := by rw [← hx_expand]

/-- Normalized degree-`m` Taylor homogeneous polynomial of `u` at `x₀`. -/
def taylorHomPoly {n : ℕ} (u : (Fin n → ℝ) → ℝ) (x₀ : Fin n → ℝ) (m : ℕ) :
    MvPolynomial (Fin n) ℝ :=
  MvPolynomial.C ((Nat.factorial m : ℝ)⁻¹) * multilinearToMvPoly (iteratedFDeriv ℝ m u x₀)

lemma taylorHomPoly_isHomogeneous {n : ℕ} (u : (Fin n → ℝ) → ℝ) (x₀ : Fin n → ℝ) (m : ℕ) :
    (taylorHomPoly u x₀ m).IsHomogeneous m := by
  unfold taylorHomPoly
  simpa using (MvPolynomial.isHomogeneous_C (Fin n) ((Nat.factorial m : ℝ)⁻¹)).mul
    (multilinearToMvPoly_isHomogeneous (iteratedFDeriv ℝ m u x₀))

lemma eval_taylorHomPoly {n : ℕ} (u : (Fin n → ℝ) → ℝ) (x₀ : Fin n → ℝ) (m : ℕ)
    (x : Fin n → ℝ) :
    MvPolynomial.eval x (taylorHomPoly u x₀ m) =
      (Nat.factorial m : ℝ)⁻¹ * iteratedFDeriv ℝ m u x₀ (fun _ => x) := by
  simp [taylorHomPoly, eval_multilinearToMvPoly]

lemma taylorHomPoly_ne_zero {n m : ℕ} {u : (Fin n → ℝ) → ℝ} {x₀ : Fin n → ℝ}
    (hu : ContDiffAt ℝ (m : ℕ) u x₀) (hne : iteratedFDeriv ℝ m u x₀ ≠ 0) :
    taylorHomPoly u x₀ m ≠ 0 := by
  intro hzero
  have hdiag : (fun x : Fin n → ℝ => iteratedFDeriv ℝ m u x₀ (fun _ => x)) = 0 := by
    ext x
    have hev := congrArg (MvPolynomial.eval x) hzero
    rw [eval_taylorHomPoly, map_zero] at hev
    have hfac : ((Nat.factorial m : ℝ)⁻¹) ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
    exact (mul_eq_zero.mp hev).resolve_left hfac
  apply hne
  ext v
  have hderiv := (iteratedFDeriv ℝ m u x₀).iteratedFDeriv_comp_diagonal (0 : Fin n → ℝ) v
  rw [hdiag, iteratedFDeriv_zero] at hderiv
  simp only [Pi.zero_apply, zero_apply] at hderiv
  have hsum : ∑ σ : Equiv.Perm (Fin m), iteratedFDeriv ℝ m u x₀ (fun i => v (σ i)) =
      (Nat.factorial m : ℝ) * iteratedFDeriv ℝ m u x₀ v := by
    have hconst : ∀ σ : Equiv.Perm (Fin m),
        iteratedFDeriv ℝ m u x₀ (fun i => v (σ i)) = iteratedFDeriv ℝ m u x₀ v := fun σ =>
      iteratedFDeriv_comp_perm_of_contDiffAt m hu σ v
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hsum] at hderiv
  have hfac : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  exact (mul_eq_zero.mp hderiv.symm).resolve_left hfac

lemma gradVec_taylorHomPoly {n k : ℕ} {u : (Fin n → ℝ) → ℝ} {x₀ : Fin n → ℝ}
    (hu : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) u x₀) (x : Fin n → ℝ) (i : Fin n) :
    gradVec (fun y => MvPolynomial.eval y (taylorHomPoly u x₀ (k + 1))) x i =
      ((Nat.factorial k : ℝ)⁻¹) *
        iteratedFDeriv ℝ (k + 1) u x₀
          (Fin.snoc (α := fun _ => Fin n → ℝ) (fun _ : Fin k => x) (Pi.single i 1)) := by
  let A := iteratedFDeriv ℝ (k + 1) u x₀
  have hfun : (fun y : Fin n → ℝ => MvPolynomial.eval y (taylorHomPoly u x₀ (k + 1))) =
      fun y => (Nat.factorial (k + 1) : ℝ)⁻¹ * A (fun _ : Fin (k + 1) => y) := by
    ext y; exact eval_taylorHomPoly u x₀ (k + 1) y
  let diag : (Fin n → ℝ) →L[ℝ] (Fin (k + 1) → Fin n → ℝ) :=
    ContinuousLinearMap.pi fun _ : Fin (k + 1) => ContinuousLinearMap.id ℝ (Fin n → ℝ)
  have hA_deriv : HasFDerivAt (fun y : Fin n → ℝ => A (fun _ : Fin (k + 1) => y))
      ((A.linearDeriv (fun _ : Fin (k + 1) => x)).comp diag) x :=
    (A.hasFDerivAt (fun _ : Fin (k + 1) => x)).comp x diag.hasFDerivAt
  have hP_deriv : HasFDerivAt
      (fun y : Fin n → ℝ => MvPolynomial.eval y (taylorHomPoly u x₀ (k + 1)))
      ((Nat.factorial (k + 1) : ℝ)⁻¹ • ((A.linearDeriv (fun _ : Fin (k + 1) => x)).comp diag)) x := by
    rw [hfun]
    exact hA_deriv.const_mul ((Nat.factorial (k + 1) : ℝ)⁻¹)
  rw [gradVec, hP_deriv.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousMultilinearMap.linearDeriv_apply, diag, ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul]
  -- By symmetry of `A`, every term `A (update (const x) j e_i)` equals `A (snoc (const x) e_i)`.
  have hterm : ∀ j : Fin (k + 1),
      A (Function.update (fun _ : Fin (k + 1) => x) j (Pi.single i 1)) =
        A (Fin.snoc (α := fun _ => Fin n → ℝ) (fun _ : Fin k => x) (Pi.single i 1)) := by
    intro j
    let σ : Equiv.Perm (Fin (k + 1)) := Equiv.swap j (Fin.last k)
    have hcomp : Function.update (fun _ : Fin (k + 1) => x) j (Pi.single i 1) =
        (Fin.snoc (α := fun _ => Fin n → ℝ) (fun _ : Fin k => x) (Pi.single i 1)) ∘ σ := by
      ext l
      by_cases hlj : l = j
      · subst hlj
        simp [σ, Equiv.swap_apply_left, Fin.snoc_last]
      · simp only [Function.update_of_ne hlj, Function.comp_apply]
        have hσl : σ l ≠ Fin.last k := by
          intro h
          exact hlj (σ.injective (h.trans (Equiv.swap_apply_left j (Fin.last k)).symm))
        have hlt : (σ l).val < k :=
          lt_of_le_of_ne (Nat.lt_succ_iff.mp (σ l).isLt) fun h => hσl (Fin.ext h)
        have hcast : σ l = Fin.castSucc ⟨(σ l).val, hlt⟩ := by ext; rfl
        rw [hcast, Fin.snoc_castSucc]
    rw [hcomp]
    exact iteratedFDeriv_comp_perm_of_contDiffAt (k + 1) hu σ _
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [Nat.factorial_succ, Nat.cast_mul, mul_inv]
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  field_simp [hk1]
  rfl

/-- Step 1 of blow-up rescaling: for a test function `φ` supported in `B(0, R)` and a closed ball
`closedBall x₀ δ ⊆ Ω`, rescaling `φ` gives the weak equation for `(t^m₀)⁻¹ • ∇u(x₀ + t x)` for
every `0 < t < δ / R`. -/
private lemma rescaled_weakPHarmonic_integral_zero {n m₀ : ℕ} {p R δ t : ℝ}
    {Ω : Set (Fin n → ℝ)} {u φ : (Fin n → ℝ) → ℝ} {x₀ : Fin n → ℝ}
    (hR_pos : 0 < R) (ht_pos : 0 < t) (ht_lt : t < δ / R)
    (hδ_sub : Metric.closedBall x₀ δ ⊆ Ω)
    (hφ : IsTestFun Set.univ φ) (hK_ball : tsupport φ ⊆ Metric.ball (0 : Fin n → ℝ) R)
    (hweak : IsWeakPHarmonic p Ω u) :
    ∫ x, vecDot (pFlux p ((t ^ m₀)⁻¹ • gradVec u (x₀ + t • x))) (gradVec φ x) = 0 := by
  let ψ : (Fin n → ℝ) → ℝ := fun y => φ (t⁻¹ • (y - x₀))
  let e : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) :=
    (Homeomorph.subRight x₀).trans (Homeomorph.smulOfNeZero t⁻¹ (inv_ne_zero ht_pos.ne'))
  have hψ_eq : ψ = φ ∘ e := rfl
  have htsupp_ψ : tsupport ψ = e ⁻¹' tsupport φ := by
    rw [hψ_eq, tsupport, Function.support_comp_eq_preimage, ← e.preimage_closure]
    rfl
  have hψ_test : IsTestFun Ω ψ := by
    refine ⟨?_, ?_, ?_⟩
    · have hsub : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin n → ℝ => y - x₀) :=
        contDiff_id.sub contDiff_const
      exact hφ.1.comp (hsub.const_smul t⁻¹)
    · rw [HasCompactSupport, htsupp_ψ]
      exact e.isClosedEmbedding.isCompact_preimage hφ.2.1
    · rw [htsupp_ψ]
      intro y hy
      have hyK : t⁻¹ • (y - x₀) ∈ tsupport φ := hy
      have hlt : ‖t⁻¹ • (y - x₀)‖ < R := mem_ball_zero_iff.mp (hK_ball hyK)
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht_pos] at hlt
      have hdist : ‖y - x₀‖ < δ := by
        have h1 : ‖y - x₀‖ < t * R := by rwa [inv_mul_lt_iff₀ ht_pos] at hlt
        have h2 : t * R < δ := (lt_div_iff₀ hR_pos).mp ht_lt
        linarith
      exact hδ_sub (mem_closedBall_iff_norm.mpr hdist.le)
  have hweak_ψ : ∫ y, vecDot (pFlux p (gradVec u y)) (gradVec ψ y) = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)]
    · exact IsWeakPHarmonic_iff.mp hweak ψ hψ_test
    · intro y hy
      have hy' : y ∉ tsupport ψ := fun hmem => hy (hψ_test.2.2 hmem)
      simp [gradVec_eq_zero_of_notMem_tsupport hy']
  -- Compute `gradVec ψ (x₀ + t • x) = t⁻¹ • gradVec φ x`.
  have hφ_c1 : ContDiff ℝ 1 φ := hφ.1.of_le (by simp)
  have hgrad_ψ : ∀ x : Fin n → ℝ, gradVec ψ (x₀ + t • x) = t⁻¹ • gradVec φ x := by
    intro x
    have haff : HasFDerivAt (fun y : Fin n → ℝ => t⁻¹ • (y - x₀))
        (t⁻¹ • ContinuousLinearMap.id ℝ (Fin n → ℝ)) (x₀ + t • x) :=
      ((hasFDerivAt_id (x₀ + t • x)).sub_const x₀).const_smul t⁻¹
    have hφ_at : HasFDerivAt φ (fderiv ℝ φ x) (t⁻¹ • (x₀ + t • x - x₀)) := by
      have hsimp : t⁻¹ • (x₀ + t • x - x₀) = x := by
        rw [add_sub_cancel_left, inv_smul_smul₀ ht_pos.ne']
      rw [hsimp]
      exact (hφ_c1.differentiable one_ne_zero x).hasFDerivAt
    have hcomp := hφ_at.comp (x₀ + t • x) haff
    ext i
    change fderiv ℝ (φ ∘ fun y : Fin n → ℝ => t⁻¹ • (y - x₀)) (x₀ + t • x) (Pi.single i 1) = _
    rw [hcomp.fderiv]
    simp [gradVec]
  -- Change variables `y = x₀ + t • x`.
  have hchg : ∫ x, vecDot (pFlux p (gradVec u (x₀ + t • x))) (gradVec ψ (x₀ + t • x)) = 0 := by
    have h1 : ∫ y, vecDot (pFlux p (gradVec u (x₀ + y))) (gradVec ψ (x₀ + y)) = 0 := by
      rw [integral_add_left_eq_self
        (fun y => vecDot (pFlux p (gradVec u y)) (gradVec ψ y)) x₀]
      exact hweak_ψ
    have h2 := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Fin n → ℝ)))
      (fun y => vecDot (pFlux p (gradVec u (x₀ + y))) (gradVec ψ (x₀ + y))) t (hR := ht_pos.le)
    rw [h1, smul_zero] at h2
    exact h2
  -- Factor out `(t ^ m₀) ^ (p - 1) * t⁻¹ > 0`.
  have hfactor : ∀ x : Fin n → ℝ,
      vecDot (pFlux p (gradVec u (x₀ + t • x))) (gradVec ψ (x₀ + t • x)) =
        ((t ^ m₀) ^ (p - 1) * t⁻¹) *
          vecDot (pFlux p ((t ^ m₀)⁻¹ • gradVec u (x₀ + t • x))) (gradVec φ x) := by
    intro x
    rw [hgrad_ψ x, vecDot_smul_right]
    have htpow_pos : 0 < t ^ m₀ := pow_pos ht_pos m₀
    have hrewrite : gradVec u (x₀ + t • x) =
        (t ^ m₀) • ((t ^ m₀)⁻¹ • gradVec u (x₀ + t • x)) := by
      rw [smul_inv_smul₀ htpow_pos.ne']
    conv_lhs => rw [hrewrite, pFlux_smul_pos htpow_pos, vecDot_smul_left]
    ring
  simp_rw [hfactor] at hchg
  rw [integral_const_mul] at hchg
  have hcoeff_pos : 0 < (t ^ m₀) ^ (p - 1) * t⁻¹ :=
    mul_pos (Real.rpow_pos_of_pos (pow_pos ht_pos m₀) _) (inv_pos.mpr ht_pos)
  exact (mul_eq_zero.mp hchg).resolve_left hcoeff_pos.ne'

/-- Step 2 of blow-up rescaling: uniform Taylor error bound for the rescaled gradient
`(t^m₀)⁻¹ • ∇u(x₀ + t x)` against `∇(taylorHomPoly u x₀ (m₀ + 1))(x)` on `B(0, R)`. -/
private lemma taylor_grad_remainder_bound {n m₀ : ℕ} {R δ : ℝ}
    {Ω : Set (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ} {x₀ : Fin n → ℝ}
    (hR_pos : 0 < R) (hΩ_open : IsOpen Ω) (hx₀ : x₀ ∈ Ω)
    (hδ_sub : Metric.closedBall x₀ δ ⊆ Ω)
    (hu_smooth : ContDiffOn ℝ (⊤ : ℕ∞) u Ω)
    (hvanish : ∀ k, 1 ≤ k → k < m₀ + 1 → iteratedFDeriv ℝ k u x₀ = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 < t → t < δ / R → ∀ x ∈ Metric.ball (0 : Fin n → ℝ) R,
      ‖(t ^ m₀)⁻¹ • gradVec u (x₀ + t • x) -
          gradVec (fun y => MvPolynomial.eval y (taylorHomPoly u x₀ (m₀ + 1))) x‖ ≤
        t * (((Nat.factorial m₀ : ℝ)⁻¹) * M * R ^ (m₀ + 1)) := by
  have hu_at_x₀ : ContDiffAt ℝ ((m₀ + 1 : ℕ) : WithTop ℕ∞) u x₀ :=
    (hu_smooth.contDiffAt (hΩ_open.mem_nhds hx₀)).of_le (by exact_mod_cast le_top)
  let w : Fin n → (Fin n → ℝ) → ℝ := fun i y => gradVec u y i
  have hw_smooth : ∀ i : Fin n, ContDiffOn ℝ (⊤ : ℕ∞) (w i) Ω := by
    intro i
    have hfu : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ u) Ω := by
      intro y hy
      exact ((hu_smooth.contDiffAt (hΩ_open.mem_nhds hy)).fderiv_right (by simp)).contDiffWithinAt
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.comp_contDiffOn hfu
  have hw_iter : ∀ (i : Fin n) (k : ℕ) (v : Fin k → Fin n → ℝ),
      iteratedFDeriv ℝ k (w i) x₀ v =
        iteratedFDeriv ℝ (k + 1) u x₀ (Fin.snoc v (Pi.single i 1)) := by
    intro i k v
    have hfu_at : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ u) x₀ :=
      (hu_smooth.contDiffAt (hΩ_open.mem_nhds hx₀)).fderiv_right (by simp)
    have hw_comp : w i = (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))) ∘ (fderiv ℝ u) :=
      rfl
    rw [hw_comp, (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).iteratedFDeriv_comp_left
      hfu_at (by exact_mod_cast le_top)]
    simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      ContinuousLinearMap.apply_apply]
    rw [iteratedFDeriv_succ_apply_right]
    simp [Fin.init_snoc, Fin.snoc_last]
  -- Bound `‖iteratedFDeriv ℝ (m₀ + 1) (w i) z‖` on the compact ball `closedBall x₀ δ ⊆ Ω`.
  have hbd_i : ∀ i : Fin n, ∃ Mi : ℝ, ∀ z ∈ Metric.closedBall x₀ δ,
      ‖iteratedFDeriv ℝ (m₀ + 1) (w i) z‖ ≤ Mi := fun i =>
    (isCompact_closedBall x₀ δ).exists_bound_of_continuousOn fun z hz =>
      (((hw_smooth i).contDiffAt (hΩ_open.mem_nhds (hδ_sub hz))).iteratedFDeriv_right
        (m := 0) (by simp)).continuousAt.continuousWithinAt
  choose Mi hMi using hbd_i
  let M : ℝ := ∑ j : Fin n, |Mi j|
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hM_bound : ∀ (i : Fin n), ∀ z ∈ Metric.closedBall x₀ δ,
      ‖iteratedFDeriv ℝ (m₀ + 1) (w i) z‖ ≤ M := fun i z hz =>
    (hMi i z hz).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |Mi j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)))
  refine ⟨M, hM_nonneg, fun t ht_pos ht_lt x hx_ball => ?_⟩
  have hx_norm : ‖x‖ ≤ R := (mem_ball_zero_iff.mp hx_ball).le
  have hC_nonneg : 0 ≤ t * (((Nat.factorial m₀ : ℝ)⁻¹) * M * R ^ (m₀ + 1)) := by positivity
  rw [pi_norm_le_iff_of_nonneg hC_nonneg]
  intro i
  have hseg_mem : ∀ s ∈ Icc (0 : ℝ) 1, x₀ + s • (t • x) ∈ Metric.closedBall x₀ δ := by
    intro s hs
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs.1, abs_of_pos ht_pos]
    have hst : s * (t * ‖x‖) ≤ 1 * (t * R) :=
      mul_le_mul hs.2 (mul_le_mul_of_nonneg_left hx_norm ht_pos.le) (by positivity) zero_le_one
    have htR : t * R ≤ δ := ((lt_div_iff₀ hR_pos).mp ht_lt).le
    linarith
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (m₀ + 1) (w i) (x₀ + s • (t • x)) := fun s hs =>
    ((hw_smooth i).contDiffAt (hΩ_open.mem_nhds (hδ_sub (hseg_mem s hs)))).of_le
      (by exact_mod_cast le_top)
  have htaylor := map_add_eq_sum_add_integral_iteratedFDeriv hseg
  have hsum_single :
      (∑ k ∈ Finset.range (m₀ + 1),
          (Nat.factorial k : ℝ)⁻¹ • iteratedFDeriv ℝ k (w i) x₀ (fun _ => t • x)) =
        ((Nat.factorial m₀ : ℝ)⁻¹) * (t ^ m₀ *
          iteratedFDeriv ℝ (m₀ + 1) u x₀
            (Fin.snoc (α := fun _ => Fin n → ℝ) (fun _ : Fin m₀ => x) (Pi.single i 1))) := by
    rw [Finset.sum_eq_single m₀]
    · rw [smul_eq_mul, ContinuousMultilinearMap.map_smul_univ]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [hw_iter i m₀]
    · intro k hk hkne
      have hkm : k < m₀ := by
        have := Finset.mem_range.mp hk
        omega
      rw [hw_iter i k, hvanish (k + 1) (by omega) (by omega)]
      simp
    · intro hnot
      exact absurd (Finset.mem_range.mpr (lt_add_one m₀)) hnot
  rw [hsum_single] at htaylor
  have hint_rewrite :
      (∫ s in (0 : ℝ)..1, (1 - s) ^ m₀ •
          iteratedFDeriv ℝ (m₀ + 1) (w i) (x₀ + s • (t • x)) (fun _ => t • x)) =
        t ^ (m₀ + 1) * ∫ s in (0 : ℝ)..1, (1 - s) ^ m₀ *
          iteratedFDeriv ℝ (m₀ + 1) (w i) (x₀ + s • (t • x)) (fun _ => x) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [ContinuousMultilinearMap.map_smul_univ]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  rw [hint_rewrite, smul_eq_mul] at htaylor
  have htpow_ne : t ^ m₀ ≠ 0 := (pow_pos ht_pos m₀).ne'
  have hgrad_P : gradVec (fun y => MvPolynomial.eval y (taylorHomPoly u x₀ (m₀ + 1))) x i =
      ((Nat.factorial m₀ : ℝ)⁻¹) *
        iteratedFDeriv ℝ (m₀ + 1) u x₀
          (Fin.snoc (α := fun _ => Fin n → ℝ) (fun _ : Fin m₀ => x) (Pi.single i 1)) :=
    gradVec_taylorHomPoly hu_at_x₀ x i
  have hdiff_eq :
      ((t ^ m₀)⁻¹ • gradVec u (x₀ + t • x) -
        gradVec (fun y => MvPolynomial.eval y (taylorHomPoly u x₀ (m₀ + 1))) x) i =
      t * (((Nat.factorial m₀ : ℝ)⁻¹) *
        ∫ s in (0 : ℝ)..1, (1 - s) ^ m₀ *
          iteratedFDeriv ℝ (m₀ + 1) (w i) (x₀ + s • (t • x)) (fun _ => x)) := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    change (t ^ m₀)⁻¹ * w i (x₀ + t • x) -
      gradVec (fun y => MvPolynomial.eval y (taylorHomPoly u x₀ (m₀ + 1))) x i = _
    rw [htaylor, hgrad_P, pow_succ]
    field_simp [htpow_ne]
    ring
  rw [hdiff_eq, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos ht_pos,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hint_le : |∫ s in (0 : ℝ)..1, (1 - s) ^ m₀ *
        iteratedFDeriv ℝ (m₀ + 1) (w i) (x₀ + s • (t • x)) (fun _ => x)| ≤
      M * R ^ (m₀ + 1) := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := M * R ^ (m₀ + 1)) (f := fun s => (1 - s) ^ m₀ *
        iteratedFDeriv ℝ (m₀ + 1) (w i) (x₀ + s • (t • x)) (fun _ => x)) fun s hs => by
      rw [Set.uIoc_of_le zero_le_one] at hs
      have hmem : x₀ + s • (t • x) ∈ Metric.closedBall x₀ δ := hseg_mem s ⟨hs.1.le, hs.2⟩
      rw [Real.norm_eq_abs, abs_mul]
      have h1s : |(1 - s) ^ m₀| ≤ 1 := by
        rw [abs_pow, abs_of_nonneg (by linarith [hs.2])]
        exact pow_le_one₀ (by linarith [hs.2]) (by linarith [hs.1])
      have hD : |iteratedFDeriv ℝ (m₀ + 1) (w i) (x₀ + s • (t • x)) (fun _ => x)| ≤
          M * R ^ (m₀ + 1) := by
        have hle_op := (iteratedFDeriv ℝ (m₀ + 1) (w i) (x₀ + s • (t • x))).le_opNorm
          (fun _ => x)
        simp only [Real.norm_eq_abs, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle_op
        exact hle_op.trans (mul_le_mul (hM_bound i _ hmem)
          (pow_le_pow_left₀ (norm_nonneg x) hx_norm (m₀ + 1))
          (pow_nonneg (norm_nonneg x) _) hM_nonneg)
      calc
        |(1 - s) ^ m₀| *
            |iteratedFDeriv ℝ (m₀ + 1) (w i) (x₀ + s • (t • x)) (fun _ => x)|
            ≤ 1 * (M * R ^ (m₀ + 1)) := mul_le_mul h1s hD (abs_nonneg _) zero_le_one
        _ = M * R ^ (m₀ + 1) := one_mul _
    simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hnorm
  calc
    t * (((Nat.factorial m₀ : ℝ)⁻¹) * |∫ s in (0 : ℝ)..1, (1 - s) ^ m₀ *
        iteratedFDeriv ℝ (m₀ + 1) (w i) (x₀ + s • (t • x)) (fun _ => x)|)
        ≤ t * (((Nat.factorial m₀ : ℝ)⁻¹) * (M * R ^ (m₀ + 1))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (Nat.cast_nonneg _))) ht_pos.le
    _ = t * (((Nat.factorial m₀ : ℝ)⁻¹) * M * R ^ (m₀ + 1)) := by ring

/-- **Blow-up / Rescaling Lemma (`\eqref{eq:rescale}`)**:
If `u` is smooth and weakly `p`-harmonic (`1 < p`) on an open set `Ω ⊆ ℝⁿ`, `x₀ ∈ Ω`, and
`iteratedFDeriv ℝ k u x₀ = 0` for all `1 ≤ k < m` (with `2 ≤ m`), then its degree-`m` Taylor
homogeneous polynomial `taylorHomPoly u x₀ m` is weakly `p`-harmonic on all of `ℝⁿ`. -/
theorem weakPHarmonic_taylorHomPoly {n m : ℕ} {p : ℝ} {Ω : Set (Fin n → ℝ)}
    {u : (Fin n → ℝ) → ℝ} {x₀ : Fin n → ℝ}
    (hp : 1 < p) (hm : 2 ≤ m)
    (hΩ_open : IsOpen Ω) (hx₀ : x₀ ∈ Ω)
    (hu_smooth : ContDiffOn ℝ (⊤ : ℕ∞) u Ω)
    (hweak : IsWeakPHarmonic p Ω u)
    (hvanish : ∀ k, 1 ≤ k → k < m → iteratedFDeriv ℝ k u x₀ = 0) :
    IsWeakPHarmonic p Set.univ (fun x => MvPolynomial.eval x (taylorHomPoly u x₀ m)) := by
  obtain ⟨m₀, rfl⟩ : ∃ m₀, m = m₀ + 1 := ⟨m - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  rw [IsWeakPHarmonic_iff]
  intro φ hφ
  rw [Measure.restrict_univ]
  let K : Set (Fin n → ℝ) := tsupport φ
  obtain ⟨R₀, hR₀⟩ := hφ.2.1.isBounded.subset_ball (0 : Fin n → ℝ)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hK_ball : K ⊆ Metric.ball (0 : Fin n → ℝ) R :=
    hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ 1))
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ_open.mem_nhds hx₀)
  let t₀ : ℝ := δ / R
  have ht₀_pos : 0 < t₀ := div_pos hδ_pos hR_pos
  obtain ⟨M, hM_nonneg, htaylor_est⟩ :=
    taylor_grad_remainder_bound hR_pos hΩ_open hx₀ hδ_sub hu_smooth hvanish
  let P_m := taylorHomPoly u x₀ (m₀ + 1)
  let seq : ℕ → ℝ := fun k => t₀ / ((k : ℝ) + 2)
  have hseq_pos : ∀ k : ℕ, 0 < seq k := fun k => div_pos ht₀_pos (by positivity)
  have hseq_lt : ∀ k : ℕ, seq k < t₀ := fun k => by
    have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact div_lt_self ht₀_pos hk
  have hseq_tendsto : Tendsto seq atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [seq, div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h1)
  let Fseq : ℕ → (Fin n → ℝ) → ℝ := fun k x =>
    vecDot (pFlux p (((seq k) ^ m₀)⁻¹ • gradVec u (x₀ + (seq k) • x))) (gradVec φ x)
  let Flim : (Fin n → ℝ) → ℝ := fun x =>
    vecDot (pFlux p (gradVec (fun y => MvPolynomial.eval y P_m) x)) (gradVec φ x)
  have hgrad_u_contOn : ContinuousOn (gradVec u) Ω := by
    refine continuousOn_pi.mpr fun i => ?_
    have hfu : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := fun y hy =>
      ((hu_smooth.contDiffAt (hΩ_open.mem_nhds hy)).fderiv_right (by simp)).contDiffWithinAt
    exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.comp_contDiffOn
      hfu).continuousOn
  have hφ_grad_cont : Continuous (gradVec φ) :=
    continuous_gradVec_of_contDiff (hφ.1.of_le (by simp))
  obtain ⟨CP, hCP⟩ := hφ.2.1.exists_bound_of_continuousOn
    (continuous_gradVec_of_contDiff (contDiff_mvPoly P_m)).continuousOn
  obtain ⟨Cφ, hCφ⟩ := hφ.2.1.exists_bound_of_continuousOn hφ_grad_cont.continuousOn
  let Gmax : ℝ := max 0 CP + t₀ * (((Nat.factorial m₀ : ℝ)⁻¹) * M * R ^ (m₀ + 1))
  let B : ℝ := (n : ℝ) * ((n : ℝ) * Gmax ^ 2) ^ ((p - 1) / 2) * max 0 Cφ
  let bound : (Fin n → ℝ) → ℝ := K.indicator (fun _ => B)
  have hbound_int : Integrable bound :=
    (integrableOn_const (hs := hφ.2.1.measure_lt_top.ne)).integrable_indicator
      (isClosed_tsupport φ).measurableSet
  have hFseq_meas : ∀ k : ℕ, AEStronglyMeasurable (Fseq k) volume := by
    intro k
    have hcont : Continuous (Fseq k) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ Metric.ball (0 : Fin n → ℝ) R
      · have hx_in_Ω : x₀ + (seq k) • x ∈ Ω := by
          apply hδ_sub
          rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul,
            Real.norm_eq_abs, abs_of_pos (hseq_pos k)]
          have h1 : ‖x‖ < R := mem_ball_zero_iff.mp hx
          have h2 : (seq k) * R < δ := (lt_div_iff₀ hR_pos).mp (hseq_lt k)
          have h3 : (seq k) * ‖x‖ ≤ (seq k) * R := mul_le_mul_of_nonneg_left h1.le (hseq_pos k).le
          linarith
        have hgrad_at : ContinuousAt (gradVec u) (x₀ + (seq k) • x) :=
          hgrad_u_contOn.continuousAt (hΩ_open.mem_nhds hx_in_Ω)
        have haff_cont : Continuous (fun y : Fin n → ℝ => x₀ + (seq k) • y) :=
          (Homeomorph.addLeft x₀).continuous.comp
            (((seq k) • ContinuousLinearMap.id ℝ (Fin n → ℝ)).continuous)
        have hcomp_at : ContinuousAt (fun y : Fin n → ℝ => gradVec u (x₀ + (seq k) • y)) x :=
          ContinuousAt.comp (g := gradVec u) (f := fun y : Fin n → ℝ => x₀ + (seq k) • y)
            hgrad_at haff_cont.continuousAt
        have hsmul_cont : Continuous (fun v : Fin n → ℝ => ((seq k) ^ m₀)⁻¹ • v) :=
          ((((seq k) ^ m₀)⁻¹) • ContinuousLinearMap.id ℝ (Fin n → ℝ)).continuous
        have hg_at : ContinuousAt
            (fun y : Fin n → ℝ => pFlux p (((seq k) ^ m₀)⁻¹ • gradVec u (x₀ + (seq k) • y))) x :=
          ContinuousAt.comp (g := pFlux p) (continuous_pFlux hp).continuousAt
            (hsmul_cont.continuousAt.comp hcomp_at)
        unfold Fseq vecDot
        exact tendsto_finsetSum Finset.univ fun i _ =>
          ((continuous_apply i).continuousAt.comp hg_at).mul
            ((continuous_apply i).continuousAt.comp hφ_grad_cont.continuousAt)
      · have hx' : x ∉ K := fun hmem => hx (hK_ball hmem)
        have hev : Fseq k =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx'] with y hy
          simp [Fseq, gradVec_eq_zero_of_notMem_tsupport hy]
        exact continuousAt_const.congr hev.symm
    exact hcont.aestronglyMeasurable
  have hFseq_bound : ∀ k : ℕ, ∀ᵐ x, ‖Fseq k x‖ ≤ bound x := by
    intro k
    refine Filter.Eventually.of_forall fun x => ?_
    by_cases hxK : x ∈ K
    · simp only [bound, indicator_of_mem hxK, Fseq, Real.norm_eq_abs]
      set ξ := ((seq k) ^ m₀)⁻¹ • gradVec u (x₀ + (seq k) • x)
      have hξ_norm : ‖ξ‖ ≤ Gmax := by
        have hdiff := htaylor_est (seq k) (hseq_pos k) (hseq_lt k) x (hK_ball hxK)
        have hP_le : ‖gradVec (fun y => MvPolynomial.eval y P_m) x‖ ≤ max 0 CP :=
          (hCP x hxK).trans (le_max_right 0 CP)
        have ht_le : seq k * (((Nat.factorial m₀ : ℝ)⁻¹) * M * R ^ (m₀ + 1)) ≤
            t₀ * (((Nat.factorial m₀ : ℝ)⁻¹) * M * R ^ (m₀ + 1)) :=
          mul_le_mul_of_nonneg_right (hseq_lt k).le (by positivity)
        have htri : ‖ξ‖ ≤ ‖ξ - gradVec (fun y => MvPolynomial.eval y P_m) x‖ +
            ‖gradVec (fun y => MvPolynomial.eval y P_m) x‖ := by
          simpa [sub_add_cancel] using
            norm_add_le (ξ - gradVec (fun y => MvPolynomial.eval y P_m) x)
              (gradVec (fun y => MvPolynomial.eval y P_m) x)
        dsimp only [Gmax]
        linarith
      have hns_le : vecNormSq ξ ≤ (n : ℝ) * Gmax ^ 2 := by
        calc
          vecNormSq ξ = ∑ i : Fin n, (ξ i) ^ 2 := rfl
          _ ≤ ∑ _i : Fin n, Gmax ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hi : |ξ i| ≤ Gmax := (norm_le_pi_norm ξ i).trans hξ_norm
            nlinarith [sq_abs (ξ i), abs_nonneg (ξ i)]
          _ = (n : ℝ) * Gmax ^ 2 := by simp
      have hflux_le : ‖pFlux p ξ‖ ≤ ((n : ℝ) * Gmax ^ 2) ^ ((p - 1) / 2) :=
        (norm_pFlux_le hp ξ).trans (Real.rpow_le_rpow (vecNormSq_nonneg ξ) hns_le (by linarith))
      have hφ_le : ‖gradVec φ x‖ ≤ max 0 Cφ := (hCφ x hxK).trans (le_max_right 0 Cφ)
      calc
        |vecDot (pFlux p ξ) (gradVec φ x)|
            ≤ (n : ℝ) * ‖pFlux p ξ‖ * ‖gradVec φ x‖ := abs_vecDot_le _ _
        _ ≤ (n : ℝ) * ((n : ℝ) * Gmax ^ 2) ^ ((p - 1) / 2) * max 0 Cφ := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left hflux_le (Nat.cast_nonneg n))
            hφ_le (norm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg (by positivity) _))
    · simp [bound, indicator_of_notMem hxK, Fseq, gradVec_eq_zero_of_notMem_tsupport hxK]
  have hFseq_lim : ∀ᵐ x, Tendsto (fun k => Fseq k x) atTop (𝓝 (Flim x)) := by
    refine Filter.Eventually.of_forall fun x => ?_
    by_cases hxK : x ∈ K
    · have hgt : Tendsto (fun k => ((seq k) ^ m₀)⁻¹ • gradVec u (x₀ + (seq k) • x)) atTop
          (𝓝 (gradVec (fun y => MvPolynomial.eval y P_m) x)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ => norm_nonneg _)
          (fun k => htaylor_est (seq k) (hseq_pos k) (hseq_lt k) x (hK_ball hxK)) ?_
        simpa using hseq_tendsto.mul_const (((Nat.factorial m₀ : ℝ)⁻¹) * M * R ^ (m₀ + 1))
      have hflux_lim := ((continuous_pFlux hp).tendsto _).comp hgt
      unfold Fseq Flim vecDot
      exact tendsto_finsetSum Finset.univ fun i _ =>
        (((continuous_apply i).tendsto _).comp hflux_lim).mul tendsto_const_nhds
    · have hzero_seq : (fun k => Fseq k x) = fun _ => 0 := by
        ext k; simp [Fseq, gradVec_eq_zero_of_notMem_tsupport hxK]
      have hzero_lim : Flim x = 0 := by
        simp [Flim, gradVec_eq_zero_of_notMem_tsupport hxK]
      rw [hzero_seq, hzero_lim]
      exact tendsto_const_nhds
  have hlim_int := tendsto_integral_of_dominated_convergence bound hFseq_meas hbound_int
    hFseq_bound hFseq_lim
  have hconst_zero : (fun k => ∫ x, Fseq k x) = fun _ => 0 := by
    ext k
    exact rescaled_weakPHarmonic_integral_zero hR_pos (hseq_pos k) (hseq_lt k) hδ_sub hφ
      hK_ball hweak
  rw [hconst_zero] at hlim_int
  exact tendsto_nhds_unique hlim_int tendsto_const_nhds

end TaylorAndRescaling

/-! ### Section 6: Corollary 1.8 (`cor:analytic`) and Conjecture 1.1 (Lewis's Conjecture) -/

section CorollaryAnalytic

/-- **Corollary 1.8 (`cor:analytic`, smooth infinite-order vanishing)**:
Let `n ≥ 2`, `1 < p < ∞`, `p ≠ 2`, and let `Ω ⊆ ℝⁿ` be open. If `u ∈ C^∞(Ω)` is weakly
`p`-harmonic on `Ω` and `∇u(x₀) = 0` at some `x₀ ∈ Ω`, then `u - u(x₀)` vanishes to infinite
order at `x₀`: `iteratedFDeriv ℝ k u x₀ = 0` for every `k ≥ 1`. -/
theorem corollary_smooth_infinite_order {n : ℕ} {p : ℝ} {Ω : Set (Fin n → ℝ)}
    {u : (Fin n → ℝ) → ℝ} {x₀ : Fin n → ℝ}
    (hn : 2 ≤ n) (hp : 1 < p) (hp2 : p ≠ 2)
    (hΩ_open : IsOpen Ω)
    (hu_smooth : ContDiffOn ℝ (⊤ : ℕ∞) u Ω)
    (hweak : IsWeakPHarmonic p Ω u)
    (hx₀ : x₀ ∈ Ω) (hgrad : gradVec u x₀ = 0) :
    ∀ k : ℕ, 1 ≤ k → iteratedFDeriv ℝ k u x₀ = 0 := by
  classical
  -- First note that `iteratedFDeriv ℝ 1 u x₀ = 0` from `gradVec u x₀ = 0`.
  have hfirst_zero : iteratedFDeriv ℝ 1 u x₀ = 0 := by
    ext v
    rw [iteratedFDeriv_one_apply, zero_apply]
    have hv : v 0 = ∑ i : Fin n, (v 0 i) • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    have hi : fderiv ℝ u x₀ (Pi.single i 1) = 0 := congrFun hgrad i
    rw [hi, mul_zero]
  by_contra hnot
  push Not at hnot
  let P : ℕ → Prop := fun k => 1 ≤ k ∧ iteratedFDeriv ℝ k u x₀ ≠ 0
  have hex : ∃ k, P k := hnot
  let m : ℕ := Nat.find hex
  have hm_spec : 1 ≤ m ∧ iteratedFDeriv ℝ m u x₀ ≠ 0 := Nat.find_spec hex
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 1 := by omega
    rw [hm1] at hm_spec
    exact hm_spec.2 hfirst_zero
  have hvanish : ∀ k, 1 ≤ k → k < m → iteratedFDeriv ℝ k u x₀ = 0 := by
    intro k hk1 hkm
    by_contra hne
    exact Nat.find_min hex hkm ⟨hk1, hne⟩
  have hweak_Pm : IsWeakPHarmonic p Set.univ
      (fun x => MvPolynomial.eval x (taylorHomPoly u x₀ m)) :=
    weakPHarmonic_taylorHomPoly hp hm_ge2 hΩ_open hx₀ hu_smooth hweak hvanish
  have hPm_zero : taylorHomPoly u x₀ m = 0 :=
    corollary_p_homogeneous hn hp hp2 hm_ge2 isOpen_univ Set.univ_nonempty
      (taylorHomPoly u x₀ m) (taylorHomPoly_isHomogeneous u x₀ m) hweak_Pm
  have hPm_ne : taylorHomPoly u x₀ m ≠ 0 :=
    taylorHomPoly_ne_zero
      ((hu_smooth.contDiffAt (hΩ_open.mem_nhds hx₀)).of_le (by exact_mod_cast le_top))
      hm_spec.2
  exact hPm_ne hPm_zero

/-- **Corollary 1.8 (`cor:analytic`) & Conjecture 1.1 (Lewis's Conjecture)**:
Let `Ω ⊆ ℝⁿ` (`n ≥ 2`) be a connected open set (a domain), and let `1 < p < ∞`, `p ≠ 2`.
If `u` is a nonconstant real analytic weakly `p`-harmonic function in `Ω`, then
`∇u(x) ≠ 0` for every `x ∈ Ω`. -/
theorem corollary_analytic_no_critical_points {n : ℕ} {p : ℝ} {Ω : Set (Fin n → ℝ)}
    {u : (Fin n → ℝ) → ℝ}
    (hn : 2 ≤ n) (hp : 1 < p) (hp2 : p ≠ 2)
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    (hu_an : AnalyticOnNhd ℝ u Ω)
    (hweak : IsWeakPHarmonic p Ω u)
    (hnc : ¬ ∃ c : ℝ, ∀ x ∈ Ω, u x = c) :
    ∀ x ∈ Ω, gradVec u x ≠ 0 := by
  intro x₀ hx₀ hgrad
  have hu_smooth : ContDiffOn ℝ (⊤ : ℕ∞) u Ω :=
    hu_an.contDiffOn hΩ_open.uniqueDiffOn
  have hall_zero : ∀ k : ℕ, 1 ≤ k → iteratedFDeriv ℝ k u x₀ = 0 :=
    corollary_smooth_infinite_order hn hp hp2 hΩ_open hu_smooth hweak hx₀ hgrad
  obtain ⟨ps, r, hps⟩ := hu_an x₀ hx₀
  have hps_zero : ∀ k : ℕ, 1 ≤ k → ∀ y : Fin n → ℝ, ps k (fun _ => y) = 0 := by
    intro k hk y
    have hsum := hps.iteratedFDeriv_eq_sum_of_completeSpace (n := k) (fun _ => y)
    rw [hall_zero k hk, zero_apply] at hsum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    exact (mul_eq_zero.mp hsum.symm).resolve_left hfac
  have hev : u =ᶠ[𝓝 x₀] fun _ => u x₀ := by
    filter_upwards [Metric.isOpen_eball.mem_nhds (Metric.mem_eball_self hps.r_pos)] with z hz
    have hhas : HasSum (fun k : ℕ => ps k (fun _ => z - x₀)) (u z) := hps.hasSum_sub hz
    have hhas0 : HasSum (fun k : ℕ => ps k (fun _ => z - x₀)) (ps 0 (fun _ => z - x₀)) := by
      refine hasSum_single 0 fun k hk => ?_
      exact hps_zero k (Nat.pos_of_ne_zero hk) (z - x₀)
    have heq : u z = ps 0 (fun _ => z - x₀) := HasSum.unique hhas hhas0
    rw [heq, hps.coeff_zero]
  have hconst : EqOn u (fun _ => u x₀) Ω :=
    hu_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hΩ_conn hx₀ hev
  exact hnc ⟨u x₀, fun x hx => hconst hx⟩

end CorollaryAnalytic

end PHarmonicPoly.WeakPHarmonic

