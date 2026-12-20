import LewisContact.Exhaustion
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Lewis Conjecture — Section 3: Equal-Dimensional Sard Theorem and Curved-Graph Centers

This file formalizes Section 3 (`lem:graph`) of `lewis_complex_contact.tex`:
* Equal-dimensional Sard theorem (`sard_equal_dim_det_eq_zero`, `sard_equal_dim_eq_zero`,
  `sard_equal_dim_of_nonSurjective`, `sard_equal_dim_equiv_eq_zero`, `sard_equal_dim_contDiffOn`);
* Holomorphic graph parametrization `graphMap f z = (z, f z)`, normal-tangent vector
  `etaGraph f z c = (normalVec f z c, c)`, and center map `centerMap f z c t`;
* Taylor departure order `k ≥ 2` and contact equations (`eq:pure`, `eq:mixed`);
* Holomorphic functions `graphContactPoly f k` (`B_k`) and their derivatives (`eq:derivatives`);
* **Lemma 3.1 (`curvedGraph_centers_measure_zero`, `curvedGraph_centers_perm_measure_zero`)**:
  the set of centers associated to curved holomorphic graphs satisfying the contact condition
  has Lebesgue measure zero in `ℂⁿ`.
-/

noncomputable section

open scoped BigOperators Topology ContDiff
open Filter MeasureTheory Metric Set

namespace LewisContact

private lemma omega_ne_zero : (ω : ℕ∞ω) ≠ 0 := by simp

section Sard

/-- Equal-dimensional Sard theorem: if `Φ : E → E` is `ℝ`-differentiable on `s` and
`(fderiv ℝ Φ x).det = 0` for all `x ∈ s`, then `μ (Φ '' s) = 0`. -/
theorem sard_equal_dim_det_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {Φ : E → E} {s : Set E}
    (hdiff : ∀ x ∈ s, DifferentiableAt ℝ Φ x)
    (hdet : ∀ x ∈ s, (fderiv ℝ Φ x).det = 0) :
    μ (Φ '' s) = 0 :=
  MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
    (fun x hx => (hdiff x hx).hasFDerivAt.hasFDerivWithinAt) hdet

/-- Equal-dimensional Sard theorem in terms of non-injectivity (`∃ w ≠ 0, fderiv ℝ Φ x w = 0`). -/
theorem sard_equal_dim_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {Φ : E → E} {s : Set E}
    (hdiff : ∀ x ∈ s, DifferentiableAt ℝ Φ x)
    (hcrit : ∀ x ∈ s, ∃ w : E, w ≠ 0 ∧ fderiv ℝ Φ x w = 0) :
    μ (Φ '' s) = 0 := by
  refine sard_equal_dim_det_eq_zero μ hdiff fun x hx => ?_
  obtain ⟨w, hw0, hw⟩ := hcrit x hx
  by_contra hdet0
  let e := (fderiv ℝ Φ x).toContinuousLinearEquivOfDetNeZero hdet0
  have he : e w = 0 := by simpa [e] using hw
  exact hw0 (e.injective (by simpa using he))

/-- Equal-dimensional Sard theorem for `Φ : (Fin n → ℂ) → (Fin n → ℂ)` on an open set `Ω`
at points where `fderiv ℝ Φ x` is not surjective. -/
theorem sard_equal_dim_of_nonSurjective {n : ℕ} {Φ : (Fin n → ℂ) → (Fin n → ℂ)}
    {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω)
    (hdiff : DifferentiableOn ℝ Φ Ω) :
    volume (Φ '' {x ∈ Ω | ¬ Function.Surjective (fderiv ℝ Φ x)}) = 0 := by
  refine sard_equal_dim_det_eq_zero volume
    (fun x hx => (hdiff x hx.1).differentiableAt (hΩ.mem_nhds hx.1))
    fun x hx => ?_
  by_contra hdet0
  let e := (fderiv ℝ Φ x).toContinuousLinearEquivOfDetNeZero hdet0
  exact hx.2 (fun y => ⟨e.symm y, by
    rw [← ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero_apply (fderiv ℝ Φ x) hdet0]
    exact e.apply_symm_apply y⟩)

/-- `C¹` equal-dimensional Sard theorem for `Φ : (Fin n → ℂ) → (Fin n → ℂ)` on an open set `Ω`. -/
theorem sard_equal_dim_contDiffOn {n : ℕ} {Φ : (Fin n → ℂ) → (Fin n → ℂ)}
    {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω)
    (hC1 : ContDiffOn ℝ 1 Φ Ω) :
    volume (Φ '' {x ∈ Ω | ¬ Function.Surjective (fderiv ℝ Φ x)}) = 0 :=
  sard_equal_dim_of_nonSurjective hΩ (hC1.differentiableOn one_ne_zero)

/-- Equal-dimensional Sard theorem across an `ℝ`-linear equivalence `e : E ≃L[ℝ] F`. -/
theorem sard_equal_dim_equiv_eq_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (μ : Measure F) [μ.IsAddHaarMeasure]
    (e : E ≃L[ℝ] F) {Φ : E → F} {s : Set E}
    (hdiff : ∀ x ∈ s, DifferentiableAt ℝ Φ x)
    (hcrit : ∀ x ∈ s, ∃ w : E, w ≠ 0 ∧ fderiv ℝ Φ x w = 0) :
    μ (Φ '' s) = 0 := by
  have himg : Φ '' s = (Φ ∘ e.symm) '' (e '' s) := by
    ext y
    simp only [Set.mem_image, Function.comp_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e x, ⟨x, hx, rfl⟩, by simp⟩
    · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by simp⟩
  rw [himg]
  refine sard_equal_dim_eq_zero μ ?_ ?_
  · rintro y ⟨x, hx, rfl⟩
    have h1 : HasFDerivAt Φ (fderiv ℝ Φ x) (e.symm (e x)) := by
      simpa using (hdiff x hx).hasFDerivAt
    have h2 : HasFDerivAt (e.symm : F → E) (e.symm : F →L[ℝ] E) (e x) :=
      (e.symm : F →L[ℝ] E).hasFDerivAt
    exact (h1.comp (e x) h2).differentiableAt
  · rintro y ⟨x, hx, rfl⟩
    obtain ⟨w, hw0, hw⟩ := hcrit x hx
    refine ⟨e w, fun h => hw0 (e.injective (by simpa using h)), ?_⟩
    have h1 : HasFDerivAt Φ (fderiv ℝ Φ x) (e.symm (e x)) := by
      simpa using (hdiff x hx).hasFDerivAt
    have h2 : HasFDerivAt (e.symm : F → E) (e.symm : F →L[ℝ] E) (e x) :=
      (e.symm : F →L[ℝ] E).hasFDerivAt
    have hc : HasFDerivAt (Φ ∘ e.symm) ((fderiv ℝ Φ x).comp (e.symm : F →L[ℝ] E)) (e x) :=
      h1.comp (e x) h2
    rw [hc.fderiv]
    simp [hw]

end Sard

section GraphDefs

/-- Continuous `ℂ`-linear equivalence splitting `ℂ^(m+2)` into `ℂ^m × ℂ^2`. -/
def joinCLE (m : ℕ) : ((Fin m → ℂ) × (Fin 2 → ℂ)) ≃L[ℂ] (Fin (m + 2) → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => Fin.append p.1 p.2
      invFun := fun x => (fun i => x (Fin.castAdd 2 i), fun j => x (Fin.natAdd m j))
      left_inv := fun ⟨z, c⟩ => by
        ext i <;> simp
      right_inv := fun x => by
        ext i
        induction i using Fin.addCases <;> simp
      map_add' := fun ⟨z₁, c₁⟩ ⟨z₂, c₂⟩ => by
        ext i
        induction i using Fin.addCases <;> simp
      map_smul' := fun r ⟨z, c⟩ => by
        ext i
        induction i using Fin.addCases <;> simp }

@[simp]
lemma joinCLE_apply {m : ℕ} (z : Fin m → ℂ) (c : Fin 2 → ℂ) :
    joinCLE m (z, c) = Fin.append z c := rfl

/-- Continuous `ℝ`-linear equivalence between `(Fin m → ℂ) × ℂ × ℂ` and `Fin (m + 2) → ℂ`. -/
def joinRealCLE (m : ℕ) : ((Fin m → ℂ) × ℂ × ℂ) ≃L[ℝ] (Fin (m + 2) → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => Fin.append p.1 (fun j : Fin 2 => if j = 0 then p.2.1 else p.2.2)
      invFun := fun x => (fun i => x (Fin.castAdd 2 i), x (Fin.natAdd m 0), x (Fin.natAdd m 1))
      left_inv := fun ⟨z, a, b⟩ => by
        ext i <;> simp
      right_inv := fun x => by
        ext i
        induction i using Fin.addCases with
        | left j => simp
        | right j => fin_cases j <;> simp
      map_add' := fun ⟨z₁, a₁, b₁⟩ ⟨z₂, a₂, b₂⟩ => by
        ext i
        induction i using Fin.addCases with
        | left j => simp
        | right j => fin_cases j <;> simp
      map_smul' := fun r ⟨z, a, b⟩ => by
        ext i
        induction i using Fin.addCases with
        | left j => simp
        | right j => fin_cases j <;> simp }

/-- Continuous `ℂ`-linear equivalence splitting `Fin 2 → ℂ` around coordinate `a₀ : Fin 2`. -/
def split2CLE (a₀ : Fin 2) : (ℂ × ℂ) ≃L[ℂ] (Fin 2 → ℂ) :=
  let a₁ : Fin 2 := if a₀ = 0 then 1 else 0
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p a => if a = a₀ then p.2 else p.1
      invFun := fun c => (c a₁, c a₀)
      left_inv := fun ⟨ζ, w⟩ => by
        fin_cases a₀ <;> simp [a₁]
      right_inv := fun c => by
        ext a
        fin_cases a₀ <;> fin_cases a <;> simp [a₁]
      map_add' := fun ⟨ζ₁, w₁⟩ ⟨ζ₂, w₂⟩ => by
        ext a
        by_cases h : a = a₀ <;> simp [h]
      map_smul' := fun r ⟨ζ, w⟩ => by
        ext a
        by_cases h : a = a₀ <;> simp [h] }

@[simp]
lemma split2CLE_zero_one (a₀ : Fin 2) :
    split2CLE a₀ (0, 1) = Pi.single a₀ (1 : ℂ) := by
  ext a
  simp [split2CLE, Pi.single_apply, eq_comm]

@[simp]
lemma split2CLE_apply_self (a₀ : Fin 2) (ζ w : ℂ) :
    split2CLE a₀ (ζ, w) a₀ = w := by
  simp [split2CLE]

@[simp]
lemma split2CLE_symm_apply (a₀ : Fin 2) (c : Fin 2 → ℂ) :
    (split2CLE a₀).symm c = (c (if a₀ = 0 then 1 else 0), c a₀) := rfl

/-- Continuous `ℂ`-linear form `y ↦ cdotC c y` on `Fin 2 → ℂ`. -/
def cdot2CLM (c : Fin 2 → ℂ) : (Fin 2 → ℂ) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => cdotC c y
      map_add' := fun x y => cdotC_add_right c x y
      map_smul' := fun r x => cdotC_smul_right r c x }

@[simp]
lemma cdot2CLM_apply (c y : Fin 2 → ℂ) : cdot2CLM c y = cdotC c y := rfl

lemma cdotC_append {m : ℕ} (z₁ z₂ : Fin m → ℂ) (c₁ c₂ : Fin 2 → ℂ) :
    cdotC (Fin.append z₁ c₁) (Fin.append z₂ c₂) = cdotC z₁ z₂ + cdotC c₁ c₂ := by
  simp only [cdotC, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

lemma normSqC_append {m : ℕ} (z : Fin m → ℂ) (c : Fin 2 → ℂ) :
    normSqC (Fin.append z c) = normSqC z + normSqC c := by
  simp only [normSqC, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

lemma normSqC_le_of_norm_le {n : ℕ} {x : Fin n → ℂ} {C : ℝ} (hx : ‖x‖ ≤ C) :
    normSqC x ≤ (n : ℝ) * C ^ 2 := by
  calc
    normSqC x = ∑ i : Fin n, ‖x i‖ ^ 2 := by
      simp only [normSqC, Complex.normSq_eq_norm_sq]
    _ ≤ ∑ _i : Fin n, C ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi : ‖x i‖ ≤ ‖x‖ := norm_le_pi_norm x i
      exact pow_le_pow_left₀ (norm_nonneg _) (hi.trans hx) 2
    _ = (n : ℝ) * C ^ 2 := by simp

/-- Holomorphic graph parametrization `Y(z) = (z, f z)`. -/
def graphMap {m : ℕ} (f : (Fin m → ℂ) → (Fin 2 → ℂ)) (z : Fin m → ℂ) : Fin (m + 2) → ℂ :=
  Fin.append z (f z)

/-- Covector-to-vector normal component `v(z, c) = -Df(z)ᵀ c`. -/
def normalVec {m : ℕ} (f : (Fin m → ℂ) → (Fin 2 → ℂ)) (z : Fin m → ℂ) (c : Fin 2 → ℂ) :
    Fin m → ℂ :=
  fun j => - cdotC c (fderiv ℂ f z (Pi.single j 1))

/-- Vector `η(z, c) = (v(z, c), c)` orthogonal to the graph at `Y(z)`. -/
def etaGraph {m : ℕ} (f : (Fin m → ℂ) → (Fin 2 → ℂ)) (z : Fin m → ℂ) (c : Fin 2 → ℂ) :
    Fin (m + 2) → ℂ :=
  Fin.append (normalVec f z c) c

/-- Center map `Ψ(z, c, t) = Y(z) - \bar{η}(z, c)/2 - t η(z, c)`. -/
def centerMap {m : ℕ} (f : (Fin m → ℂ) → (Fin 2 → ℂ)) (z : Fin m → ℂ) (c : Fin 2 → ℂ) (t : ℂ) :
    Fin (m + 2) → ℂ :=
  graphMap f z - (fun i => star (etaGraph f z c i) / 2) - t • etaGraph f z c

lemma cdotC_normalVec {m : ℕ} (f : (Fin m → ℂ) → (Fin 2 → ℂ)) (z : Fin m → ℂ)
    (c : Fin 2 → ℂ) (b : Fin m → ℂ) :
    cdotC (normalVec f z c) b = - cdotC c (fderiv ℂ f z b) := by
  have hb : b = ∑ j : Fin m, b j • Pi.single j (1 : ℂ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hb, map_sum]
  simp only [map_smul, cdotC, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    normalVec, neg_mul, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

lemma cdotC_etaGraph_tangent {m : ℕ} (f : (Fin m → ℂ) → (Fin 2 → ℂ)) (z : Fin m → ℂ)
    (c : Fin 2 → ℂ) (b : Fin m → ℂ) :
    cdotC (etaGraph f z c) (Fin.append b (fderiv ℂ f z b)) = 0 := by
  rw [etaGraph, cdotC_append, cdotC_normalVec, neg_add_cancel]

/-- Any vector `η : Fin (m + 2) → ℂ` orthogonal to the tangent space `{(b, Df(z) b)}` of
the graph at `z` has the form `etaGraph f z c` with `c a = η (Fin.natAdd m a)`. -/
lemma eq_etaGraph_of_orthog {m : ℕ} (f : (Fin m → ℂ) → (Fin 2 → ℂ)) (z : Fin m → ℂ)
    (η : Fin (m + 2) → ℂ)
    (horth : ∀ b : Fin m → ℂ, cdotC η (Fin.append b (fderiv ℂ f z b)) = 0) :
    η = etaGraph f z (fun a => η (Fin.natAdd m a)) := by
  ext i
  induction i using Fin.addCases with
  | left j =>
    have h0 := horth (Pi.single j (1 : ℂ))
    have heq : η = Fin.append (fun k => η (Fin.castAdd 2 k)) (fun a => η (Fin.natAdd m a)) := by
      ext l
      induction l using Fin.addCases <;> simp
    conv_lhs at h0 => rw [heq]
    rw [cdotC_append] at h0
    have h1 : cdotC (fun k => η (Fin.castAdd 2 k)) (Pi.single j (1 : ℂ)) =
        η (Fin.castAdd 2 j) := by
      simp [cdotC, Pi.single_apply]
    rw [h1] at h0
    simp only [etaGraph, Fin.append_left, normalVec]
    exact eq_neg_of_add_eq_zero_left h0
  | right a =>
    simp [etaGraph]

lemma normalVec_ne_zero_of_tangent {m : ℕ} {f : (Fin m → ℂ) → (Fin 2 → ℂ)} {z : Fin m → ℂ}
    {c : Fin 2 → ℂ} (hη : etaGraph f z c ≠ 0) (htan : fderiv ℂ f z (normalVec f z c) = c) :
    normalVec f z c ≠ 0 := by
  intro hv0
  apply hη
  have hc0 : c = 0 := by
    rw [← htan, hv0, map_zero]
  ext i
  induction i using Fin.addCases with
  | left j => simp [etaGraph, hv0]
  | right a => simp [etaGraph, hc0]

end GraphDefs

section OrderAndContact

/-- If an analytic function `R : ℂ → E` satisfies `‖R s‖ ≤ C * ‖s‖ ^ N` near `0`, then
`N ≤ analyticOrderAt R 0`. -/
lemma analyticOrderAt_ge_of_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {R : ℂ → E} (hR : AnalyticAt ℂ R 0) {C : ℝ} (hC : 0 ≤ C) {N : ℕ}
    (hbd : ∀ᶠ s in 𝓝 (0 : ℂ), ‖R s‖ ≤ C * ‖s‖ ^ N) :
    (N : ℕ∞) ≤ analyticOrderAt R 0 := by
  by_contra hlt
  push Not at hlt
  have hne : analyticOrderAt R 0 ≠ ⊤ := ne_of_lt (lt_of_lt_of_le hlt le_top)
  obtain ⟨k, hk_eq⟩ := ENat.ne_top_iff_exists.mp hne
  rw [← hk_eq] at hlt
  have hk_lt : k < N := by exact_mod_cast hlt
  obtain ⟨g, hg_an, hg0, hg_fac⟩ := hR.analyticOrderAt_eq_natCast.mp hk_eq.symm
  have hg_norm_pos : 0 < ‖g 0‖ := norm_pos_iff.mpr hg0
  have hg_near : ∀ᶠ s in 𝓝 (0 : ℂ), ‖g 0‖ / 2 ≤ ‖g s‖ := by
    have hmet := Metric.tendsto_nhds.mp hg_an.continuousAt.tendsto (‖g 0‖ / 2) (by positivity)
    filter_upwards [hmet] with s hs
    have h1 : ‖g 0‖ - ‖g s‖ ≤ ‖g 0 - g s‖ := norm_sub_norm_le _ _
    have h2 : ‖g 0 - g s‖ < ‖g 0‖ / 2 := by simpa [dist_eq_norm, norm_sub_rev] using hs
    linarith
  have hcomb := hbd.and (hg_fac.and hg_near)
  rw [Metric.eventually_nhds_iff] at hcomb
  obtain ⟨r, hr_pos, hr⟩ := hcomb
  let ε : ℝ := min (r / 2) (min (1 / 2) ((‖g 0‖ / 2) / (C + 1)))
  have hε_pos : 0 < ε :=
    lt_min (by linarith) (lt_min (by norm_num) (div_pos (by positivity) (by positivity)))
  have hε_lt_r : ε < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_le_1 : ε ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le_C : ε ≤ (‖g 0‖ / 2) / (C + 1) := (min_le_right _ _).trans (min_le_right _ _)
  let s : ℂ := (ε : ℂ)
  have hs_norm : ‖s‖ = ε := Complex.norm_of_nonneg (le_of_lt hε_pos)
  have hs_dist : dist s 0 < r := by simpa [dist_zero_right, hs_norm] using hε_lt_r
  obtain ⟨hs_bd, hs_fac, hs_g⟩ := hr hs_dist
  simp only [sub_zero] at hs_fac
  have hlow : ε ^ k * (‖g 0‖ / 2) ≤ ‖R s‖ := by
    rw [hs_fac, norm_smul, norm_pow, hs_norm]
    exact mul_le_mul_of_nonneg_left hs_g (pow_nonneg (le_of_lt hε_pos) k)
  have hup : C * ‖s‖ ^ N < ε ^ k * (‖g 0‖ / 2) := by
    rw [hs_norm]
    have hpow : ε ^ N ≤ ε ^ (k + 1) :=
      pow_le_pow_of_le_one (le_of_lt hε_pos) (by linarith) hk_lt
    have hCε : C * ε < ‖g 0‖ / 2 := by
      calc
        C * ε ≤ C * ((‖g 0‖ / 2) / (C + 1)) := mul_le_mul_of_nonneg_left hε_le_C hC
        _ < (C + 1) * ((‖g 0‖ / 2) / (C + 1)) := by gcongr; linarith
        _ = ‖g 0‖ / 2 := mul_div_cancel₀ _ (by positivity)
    calc
      C * ε ^ N ≤ C * ε ^ (k + 1) := mul_le_mul_of_nonneg_left hpow hC
      _ = ε ^ k * (C * ε) := by rw [pow_succ]; ring
      _ < ε ^ k * (‖g 0‖ / 2) := mul_lt_mul_of_pos_left hCε (pow_pos hε_pos k)
  linarith

lemma contDiffAt_eventually {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {g : E → F} {z : E} (hg : ContDiffAt ℂ ω g z) :
    ∀ᶠ w in 𝓝 z, ContDiffAt ℂ ω g w := by
  obtain ⟨u, hu_open, hzu, hu⟩ := hg.contDiffOn' le_rfl (by simp)
  rw [insert_eq_of_mem (mem_univ z), univ_inter] at hu
  filter_upwards [hu_open.mem_nhds hzu] with w hw
  exact hu.contDiffAt (hu_open.mem_nhds hw)

lemma iteratedDeriv_comp_add_smul_nhds {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {g : E → F} {z v : E} (hg : ContDiffAt ℂ ω g z) :
    ∀ j : ℕ, ∀ᶠ s in 𝓝 (0 : ℂ),
      iteratedDeriv j (fun t : ℂ => g (z + t • v)) s =
        iteratedFDeriv ℂ j g (z + s • v) (fun _ => v)
  | 0 => Eventually.of_forall fun s => by simp
  | j + 1 => by
    have ih := iteratedDeriv_comp_add_smul_nhds (v := v) hg j
    have hcont : Continuous (fun t : ℂ => z + t • v) := by fun_prop
    have hev_cd : ∀ᶠ s in 𝓝 (0 : ℂ), ContDiffAt ℂ ω g (z + s • v) :=
      (hcont.tendsto 0).eventually (by simpa using contDiffAt_eventually hg)
    filter_upwards [ih.eventually_nhds, hev_cd] with s hs_ih hs_cd
    rw [iteratedDeriv_succ, EventuallyEq.deriv_eq hs_ih]
    have hd_line : HasDerivAt (fun t : ℂ => z + t • v) v s := by
      simpa using ((hasDerivAt_id s).smul_const v).const_add z
    have hd_it : DifferentiableAt ℂ (iteratedFDeriv ℂ j g) (z + s • v) :=
      hs_cd.differentiableAt_iteratedFDeriv (by simp)
    have hcomp := (hd_it.hasFDerivAt.continuousMultilinear_apply_const (fun _ : Fin j => v)).comp_hasDerivAt
      s hd_line
    have hd : deriv (fun x : ℂ => iteratedFDeriv ℂ j g (z + x • v) (fun _ : Fin j => v)) s =
        ((fderiv ℂ (iteratedFDeriv ℂ j g) (z + s • v)).flipMultilinear (fun _ : Fin j => v)) v :=
      hcomp.deriv
    rw [hd]
    have hsucc : ((fderiv ℂ (iteratedFDeriv ℂ j g) (z + s • v)).flipMultilinear (fun _ : Fin j => v)) v =
        iteratedFDeriv ℂ (j + 1) g (z + s • v) (Fin.cons v (fun _ : Fin j => v)) := by
      change fderiv ℂ (iteratedFDeriv ℂ j g) (z + s • v) v (fun _ : Fin j => v) = _
      rw [iteratedFDeriv_succ_apply_left]
      simp
    rw [hsucc]
    congr 1
    ext i
    cases i using Fin.cases with
    | zero => rfl
    | succ k => rfl

lemma iteratedDeriv_comp_add_smul {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {g : E → F} {z v : E} (hg : ContDiffAt ℂ ω g z) (j : ℕ) :
    iteratedDeriv j (fun t : ℂ => g (z + t • v)) 0 = iteratedFDeriv ℂ j g z (fun _ => v) := by
  simpa using (iteratedDeriv_comp_add_smul_nhds (v := v) hg j).self_of_nhds

lemma continuousLinearMap_iteratedFDeriv_comp_left {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (L : F →L[ℂ] G) {h : E → F} :
    ∀ (j : ℕ) {z : E}, ContDiffAt ℂ ω h z → ∀ u : Fin j → E,
      L (iteratedFDeriv ℂ j h z u) = iteratedFDeriv ℂ j (fun w => L (h w)) z u
  | 0, z, _, u => by simp
  | j + 1, z, hz, u => by
    have hcd_ev : ∀ᶠ w in 𝓝 z, ContDiffAt ℂ ω h w := contDiffAt_eventually hz
    have hev : (fun w => L (iteratedFDeriv ℂ j h w (Fin.tail u))) =ᶠ[𝓝 z]
        (fun w => iteratedFDeriv ℂ j (fun y => L (h y)) w (Fin.tail u)) := by
      filter_upwards [hcd_ev] with w hw
      exact continuousLinearMap_iteratedFDeriv_comp_left L j hw (Fin.tail u)
    have hdiff_h : DifferentiableAt ℂ (iteratedFDeriv ℂ j h) z :=
      hz.differentiableAt_iteratedFDeriv (by simp)
    have hdiff_Lh : DifferentiableAt ℂ (iteratedFDeriv ℂ j (fun y => L (h y))) z :=
      (L.contDiff.contDiffAt.comp z hz).differentiableAt_iteratedFDeriv (by simp)
    rw [hdiff_h.iteratedFDeriv_succ_apply_left', hdiff_Lh.iteratedFDeriv_succ_apply_left']
    have hcomp := (L.hasFDerivAt.comp z
      (hdiff_h.hasFDerivAt.continuousMultilinear_apply_const (Fin.tail u))).fderiv
    have hcomp_eq : fderiv ℂ (fun w => L (iteratedFDeriv ℂ j h w (Fin.tail u))) z (u 0) =
        L (fderiv ℂ (fun w => iteratedFDeriv ℂ j h w (Fin.tail u)) z (u 0)) := by
      change fderiv ℂ (L ∘ fun w => iteratedFDeriv ℂ j h w (Fin.tail u)) z (u 0) = _
      rw [hcomp]
      simp only [ContinuousLinearMap.comp_apply]
      rw [fderiv_continuousMultilinear_apply_const hdiff_h]
    rw [← hcomp_eq, hev.fderiv_eq]

lemma continuousLinearMap_iteratedDeriv_comp_left {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (L : F →L[ℂ] G) {h : ℂ → F} (hh : AnalyticAt ℂ h 0) (j : ℕ) :
    L (iteratedDeriv j h 0) = iteratedDeriv j (fun s => L (h s)) 0 := by
  have hh_cd : ContDiffAt ℂ ω h 0 := hh.contDiffAt
  have h1 := iteratedDeriv_comp_add_smul (z := (0 : ℂ)) (v := (1 : ℂ)) hh_cd j
  have h2 := iteratedDeriv_comp_add_smul (z := (0 : ℂ)) (v := (1 : ℂ))
    (L.contDiff.contDiffAt.comp 0 hh_cd) j
  simp only [zero_add, smul_eq_mul, mul_one] at h1 h2
  rw [h1]
  change L (iteratedFDeriv ℂ j h 0 fun _ => 1) = iteratedDeriv j (L ∘ h) 0
  rw [h2]
  exact continuousLinearMap_iteratedFDeriv_comp_left L j hh_cd (fun _ => 1)

lemma iteratedDeriv_fderiv_comp_add_smul {m : ℕ} {f : (Fin m → ℂ) → (Fin 2 → ℂ)}
    {z v b : Fin m → ℂ} (hf : ContDiffAt ℂ ω f z) (j : ℕ) :
    iteratedDeriv j (fun s : ℂ => fderiv ℂ f (z + s • v) b) 0 =
      iteratedFDeriv ℂ (j + 1) f z (Fin.snoc (fun _ => v) b) := by
  let L : ((Fin m → ℂ) →L[ℂ] (Fin 2 → ℂ)) →L[ℂ] (Fin 2 → ℂ) :=
    ContinuousLinearMap.apply ℂ (Fin 2 → ℂ) b
  have hfderiv : ContDiffAt ℂ ω (fderiv ℂ f) z := hf.fderiv_right (by simp)
  have hL : ContDiffAt ℂ ω (fun w => fderiv ℂ f w b) z :=
    L.contDiff.contDiffAt.comp z hfderiv
  rw [iteratedDeriv_comp_add_smul hL j]
  change iteratedFDeriv ℂ j (fun w => L (fderiv ℂ f w)) z (fun _ => v) = _
  rw [← continuousLinearMap_iteratedFDeriv_comp_left L j hfderiv (fun _ => v)]
  rw [iteratedFDeriv_succ_apply_right]
  simp [L, Fin.init_snoc, Fin.snoc_last]

lemma iteratedDeriv_affine_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a b : E) {j : ℕ} (hj : 2 ≤ j) :
    iteratedDeriv j (fun s : ℂ => a + s • b) 0 = 0 := by
  rw [iteratedDeriv_eq_iteratedFDeriv]
  rcases Nat.exists_eq_add_of_le' hj with ⟨r, rfl⟩
  rw [show r + 2 = (r + 1) + 1 from by ring, iteratedFDeriv_succ_eq_comp_right]
  have h1_fn : (fun y : ℂ => fderiv ℂ (fun s : ℂ => a + s • b) y) =
      fun _ : ℂ => (ContinuousLinearMap.id ℂ ℂ).smulRight b := by
    ext y
    have hd : HasFDerivAt (fun s : ℂ => a + s • b)
        ((ContinuousLinearMap.id ℂ ℂ).smulRight b) y := by
      simpa using ((hasFDerivAt_id y).smul_const b).const_add a
    rw [hd.fderiv]
  rw [h1_fn]
  simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r)]

/-- Contact-order condition (`eq:contact`) at `(z, c)` on the graph `Y = graphMap f`:
for every `k ≥ 1`, every holomorphic parameter arc `zArc` through `z`, and every
holomorphic `lam` with `lam 0 = 0`, if `Y(zArc s) - Y(z) = lam s • η + O(s^k)`, then
`η · (Y(zArc s) - Y(z)) = O(s^(2k))`. -/
def GraphContactAt {m : ℕ} (f : (Fin m → ℂ) → (Fin 2 → ℂ)) (z : Fin m → ℂ)
    (c : Fin 2 → ℂ) : Prop :=
  ∀ (k : ℕ) (_hk : 1 ≤ k) (zArc : ℂ → (Fin m → ℂ)) (lam : ℂ → ℂ) (M_δ : ℝ),
    AnalyticAt ℂ zArc 0 → zArc 0 = z →
    AnalyticAt ℂ lam 0 → lam 0 = 0 →
    (∀ᶠ s in 𝓝 (0 : ℂ),
      normSqC (fun i => graphMap f (zArc s) i - graphMap f z i -
        lam s * etaGraph f z c i) ≤ M_δ * ‖s‖ ^ (2 * k)) →
    (2 * k : ℕ∞) ≤
      analyticOrderAt (fun s => cdotC (etaGraph f z c)
        (fun i => graphMap f (zArc s) i - graphMap f z i)) 0

/-- A minimum of `rho (· - a)` on `X` off `IsRealRay`, when the graph near `z` lies in `X`
and `eta_fn (graphMap f z - a) = etaGraph f z c`, satisfies `GraphContactAt f z c`. -/
lemma contact_of_disc_min_graph {m : ℕ} {X : Set (Fin (m + 2) → ℂ)}
    {f : (Fin m → ℂ) → (Fin 2 → ℂ)} {U : Set (Fin m → ℂ)} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) {z : Fin m → ℂ} (hz : z ∈ U) {a : Fin (m + 2) → ℂ}
    (hmin : ∀ y ∈ X, rho (graphMap f z - a) ≤ rho (y - a))
    (hw : ¬ IsRealRay (graphMap f z - a))
    (hsub : ∀ z' ∈ U, graphMap f z' ∈ X)
    {c : Fin 2 → ℂ} (hc : eta_fn (graphMap f z - a) = etaGraph f z c) :
    GraphContactAt f z c := by
  intro k hk zArc lam M_δ hzArc hzArc0 hlam hlam0 happrox
  have harc_U : ∀ᶠ s in 𝓝 (0 : ℂ), zArc s ∈ U := by
    have hcont : ContinuousAt zArc 0 := hzArc.continuousAt
    exact hcont.tendsto.eventually (by rw [hzArc0]; exact hU.mem_nhds hz)
  have harc_X : ∀ᶠ s in 𝓝 (0 : ℂ), graphMap f (zArc s) ∈ X :=
    harc_U.mono fun s hs => hsub (zArc s) hs
  have harc0 : graphMap f (zArc 0) = graphMap f z := by rw [hzArc0]
  have hfz : AnalyticAt ℂ f z := hf z hz
  have hfz0 : AnalyticAt ℂ f (zArc 0) := by rwa [hzArc0]
  have hY_an : AnalyticAt ℂ (fun s => graphMap f (zArc s)) 0 := by
    have hcomp : AnalyticAt ℂ (fun s => f (zArc s)) 0 := hfz0.comp hzArc
    have hjoin : AnalyticAt ℂ (fun s => joinCLE m (zArc s, f (zArc s))) 0 :=
      ((joinCLE m).analyticAt (zArc 0, f (zArc 0))).comp (f := fun s => (zArc s, f (zArc s)))
        (hzArc.prod hcomp)
    simpa [graphMap, joinCLE] using hjoin
  have h_hol : AnalyticAt ℂ (fun s => cdotC (etaGraph f z c)
      (fun i => graphMap f (zArc s) i - graphMap f z i)) 0 := by
    have hdiff : AnalyticAt ℂ (fun s => graphMap f (zArc s) - graphMap f z) 0 :=
      hY_an.sub analyticAt_const
    let hlin : (Fin (m + 2) → ℂ) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
      { toFun := fun w => cdotC (etaGraph f z c) w
        map_add' := fun x y => cdotC_add_right _ x y
        map_smul' := fun r x => cdotC_smul_right r _ x }
    exact (hlin.analyticAt _).comp hdiff
  rw [← hc] at happrox h_hol ⊢
  exact contact_order_of_disc_min hmin hw hk harc_X harc0 hlam.continuousAt hlam0 happrox h_hol

/-- If `f` is analytic at `z` with `Df(z) v = c` and `f (z + s • v)` does not agree with
`f z + s • c` near `0`, there exists a least `k ≥ 2` with `D^k f(z)[v^k] ≠ 0`. -/
lemma exists_least_order_departure {m : ℕ} {f : (Fin m → ℂ) → (Fin 2 → ℂ)}
    {U : Set (Fin m → ℂ)} (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
    {z : Fin m → ℂ} (hz : z ∈ U) {c : Fin 2 → ℂ}
    (htan : fderiv ℂ f z (normalVec f z c) = c)
    (hnoline : ¬ ∀ᶠ s in 𝓝 (0 : ℂ), graphMap f z + s • etaGraph f z c ∈ graphMap f '' U) :
    ∃ k : ℕ, 2 ≤ k ∧
      (∀ j : ℕ, 2 ≤ j → j < k →
        iteratedFDeriv ℂ j f z (fun _ => normalVec f z c) = 0) ∧
      iteratedFDeriv ℂ k f z (fun _ => normalVec f z c) ≠ 0 := by
  let v := normalVec f z c
  let h_line : ℂ → (Fin 2 → ℂ) := fun s => f (z + s • v) - f z - s • c
  have hfz_an : AnalyticAt ℂ f z := hf z hz
  have hfz_cd : ContDiffAt ℂ ω f z := hfz_an.contDiffAt
  have hfz_an0 : AnalyticAt ℂ f (z + (0 : ℂ) • v) := by simpa using hfz_an
  have hfz_cd0 : ContDiffAt ℂ ω f (z + (0 : ℂ) • v) := by simpa using hfz_cd
  have hline_an : AnalyticAt ℂ h_line 0 := by
    have h1 : AnalyticAt ℂ (fun s : ℂ => z + s • v) 0 :=
      analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have h2 : AnalyticAt ℂ (fun s : ℂ => f (z + s • v)) 0 :=
      hfz_an0.comp (f := fun s : ℂ => z + s • v) h1
    exact (h2.sub analyticAt_const).sub (analyticAt_id.smul analyticAt_const)
  have h0 : h_line 0 = 0 := by simp [h_line]
  have h1 : iteratedDeriv 1 h_line 0 = 0 := by
    rw [iteratedDeriv_one]
    have hd_line : HasDerivAt (fun s : ℂ => z + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add z
    have hfz_fd0 : HasFDerivAt f (fderiv ℂ f z) (z + (0 : ℂ) • v) := by
      simpa using hfz_an.differentiableAt.hasFDerivAt
    have hd_f : HasDerivAt (fun s : ℂ => f (z + s • v)) (fderiv ℂ f z v) 0 :=
      hfz_fd0.comp_hasDerivAt 0 hd_line
    have hd_aff : HasDerivAt (fun s : ℂ => f z + s • c) c 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const c).const_add (f z)
    have hd_h : HasDerivAt h_line (fderiv ℂ f z v - c) 0 := by
      convert hd_f.sub hd_aff using 1
      ext s
      simp [h_line, sub_sub]
    rw [hd_h.deriv, htan, sub_self]
  have hord_ge2 : (2 : ℕ∞) ≤ analyticOrderAt h_line 0 := by
    rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl,
      natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hline_an]
    intro i hi
    interval_cases i
    · simpa using h0
    · exact h1
  have hord_ne_top : analyticOrderAt h_line 0 ≠ ⊤ := by
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    apply hnoline
    have hz_ev : ∀ᶠ s in 𝓝 (0 : ℂ), z + s • v ∈ U := by
      have hcont : Continuous (fun s : ℂ => z + s • v) := by fun_prop
      exact (hcont.tendsto 0).eventually (by simpa using hU.mem_nhds hz)
    filter_upwards [htop, hz_ev] with s hs hsU
    refine ⟨z + s • v, hsU, ?_⟩
    have hf_eq : f (z + s • v) = f z + s • c := sub_eq_zero.mp (by simpa [h_line, sub_sub] using hs)
    ext i
    induction i using Fin.addCases with
    | left j => simp [graphMap, etaGraph, v, hf_eq]
    | right a => simp [graphMap, etaGraph, hf_eq]
  obtain ⟨k, hk_eq⟩ := ENat.ne_top_iff_exists.mp hord_ne_top
  have hk_ge2 : 2 ≤ k := by
    rw [← hk_eq] at hord_ge2
    exact_mod_cast hord_ge2
  obtain ⟨hzeros, hnz⟩ := analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hline_an |>.mp hk_eq.symm
  have h_it_eq : ∀ j : ℕ, 2 ≤ j →
      iteratedDeriv j h_line 0 = iteratedFDeriv ℂ j f z (fun _ => v) := by
    intro j hj
    have hcd1 : ContDiffAt ℂ ω (fun s : ℂ => f (z + s • v)) 0 := by
      have h1 : ContDiffAt ℂ ω (fun s : ℂ => z + s • v) 0 := by fun_prop
      exact hfz_cd0.comp 0 h1
    have hcd2 : ContDiffAt ℂ ω (fun s : ℂ => f z + s • c) 0 := by fun_prop
    have hsub : h_line = fun s : ℂ => f (z + s • v) - (f z + s • c) := by
      ext s; simp [h_line, sub_sub]
    change iteratedDeriv j h_line 0 = _
    rw [hsub, iteratedDeriv_fun_sub (hcd1.of_le le_top) (hcd2.of_le le_top),
      iteratedDeriv_affine_eq_zero (f z) c hj, sub_zero]
    exact iteratedDeriv_comp_add_smul hfz_cd j
  refine ⟨k, hk_ge2, ?_, ?_⟩
  · intro j hj2 hjk
    rw [← h_it_eq j hj2]
    exact hzeros j hjk
  · rw [← h_it_eq k hk_ge2]
    exact hnz

lemma contact_eta_null {m : ℕ} {f : (Fin m → ℂ) → (Fin 2 → ℂ)} {U : Set (Fin m → ℂ)}
    (hf : AnalyticOnNhd ℂ f U) {z : Fin m → ℂ} (hz : z ∈ U) {c : Fin 2 → ℂ}
    (htan : fderiv ℂ f z (normalVec f z c) = c) (hcont : GraphContactAt f z c) :
    cdotC (etaGraph f z c) (etaGraph f z c) = 0 := by
  let v := normalVec f z c
  let η := etaGraph f z c
  have hfz : AnalyticAt ℂ f z := hf z hz
  have hfz0 : AnalyticAt ℂ f (z + (0 : ℂ) • v) := by simpa using hfz
  have hzArc : AnalyticAt ℂ (fun s : ℂ => z + s • v) 0 :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  let R : ℂ → (Fin 2 → ℂ) := fun s => f (z + s • v) - f z - s • c
  have hR_an : AnalyticAt ℂ R 0 := by
    have h2 : AnalyticAt ℂ (fun s : ℂ => f (z + s • v)) 0 :=
      hfz0.comp (f := fun s : ℂ => z + s • v) hzArc
    exact (h2.sub analyticAt_const).sub (analyticAt_id.smul analyticAt_const)
  have hR0 : R 0 = 0 := by simp [R]
  have hR1 : deriv R 0 = 0 := by
    have hd_line : HasDerivAt (fun s : ℂ => z + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add z
    have hfz_fd0 : HasFDerivAt f (fderiv ℂ f z) (z + (0 : ℂ) • v) := by
      simpa using hfz.differentiableAt.hasFDerivAt
    have hd_f : HasDerivAt (fun s : ℂ => f (z + s • v)) (fderiv ℂ f z v) 0 :=
      hfz_fd0.comp_hasDerivAt 0 hd_line
    have hd_aff : HasDerivAt (fun s : ℂ => f z + s • c) c 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const c).const_add (f z)
    have hd_R : HasDerivAt R (fderiv ℂ f z v - c) 0 := by
      convert hd_f.sub hd_aff using 1
      ext s; simp [R, sub_sub]
    rw [hd_R.deriv, htan, sub_self]
  have hord2 : (2 : ℕ∞) ≤ analyticOrderAt R 0 := by
    rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl,
      natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hR_an]
    intro i hi
    interval_cases i
    · simpa using hR0
    · simpa [iteratedDeriv_one] using hR1
  obtain ⟨g, hg_an, hg_eq⟩ := (natCast_le_analyticOrderAt hR_an).mp hord2
  have hg_bd : ∀ᶠ s in 𝓝 (0 : ℂ), ‖g s‖ ≤ ‖g 0‖ + 1 := by
    have hmet := Metric.tendsto_nhds.mp hg_an.continuousAt.tendsto 1 zero_lt_one
    filter_upwards [hmet] with s hs
    have h1 : ‖g s‖ - ‖g 0‖ ≤ ‖g s - g 0‖ := norm_sub_norm_le _ _
    have h2 : ‖g s - g 0‖ < 1 := by simpa [dist_eq_norm] using hs
    linarith
  have happrox : ∀ᶠ s in 𝓝 (0 : ℂ),
      normSqC (fun i => graphMap f (z + s • v) i - graphMap f z i - s * η i) ≤
        (2 : ℝ) * (‖g 0‖ + 1) ^ 2 * ‖s‖ ^ (2 * 1) := by
    have hsmall : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ ≤ 1 :=
      (Metric.tendsto_nhds.mp continuous_id.continuousAt 1 zero_lt_one).mono fun s hs => by
        simpa [dist_zero_right] using le_of_lt hs
    filter_upwards [hg_eq, hg_bd, hsmall] with s hs_eq hs_bd hs1
    simp only [sub_zero] at hs_eq
    have hvec : (fun i => graphMap f (z + s • v) i - graphMap f z i - s * η i) =
        Fin.append (0 : Fin m → ℂ) (R s) := by
      ext i
      induction i using Fin.addCases with
      | left j => simp [graphMap, η, etaGraph, v, sub_self]
      | right a => simp [graphMap, η, etaGraph, R, sub_sub]
    rw [hvec, normSqC_append, show normSqC (0 : Fin m → ℂ) = 0 from by simp [normSqC], zero_add]
    have hnorm : ‖R s‖ ≤ (‖g 0‖ + 1) * ‖s‖ := by
      rw [hs_eq, norm_smul, norm_pow]
      have hs_sq : ‖s‖ ^ 2 ≤ ‖s‖ := by
        simpa using pow_le_pow_of_le_one (norm_nonneg s) hs1 (by norm_num : 1 ≤ 2)
      calc
        ‖s‖ ^ 2 * ‖g s‖ ≤ ‖s‖ ^ 2 * (‖g 0‖ + 1) :=
          mul_le_mul_of_nonneg_left hs_bd (sq_nonneg _)
        _ ≤ ‖s‖ * (‖g 0‖ + 1) :=
          mul_le_mul_of_nonneg_right hs_sq (by positivity)
        _ = (‖g 0‖ + 1) * ‖s‖ := mul_comm _ _
    have hsq := normSqC_le_of_norm_le hnorm
    simpa [mul_pow, pow_one, mul_assoc] using hsq
  have hord := hcont 1 le_rfl (fun s => z + s • v) id ((2 : ℝ) * (‖g 0‖ + 1) ^ 2)
    hzArc (by simp) analyticAt_id rfl happrox
  let hlin : (Fin (m + 2) → ℂ) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun w => cdotC η w
      map_add' := fun x y => cdotC_add_right η x y
      map_smul' := fun r x => cdotC_smul_right r η x }
  have hderiv : deriv (fun s : ℂ => cdotC η (fun i => graphMap f (z + s • v) i - graphMap f z i)) 0 =
      cdotC η η := by
    have hd_line : HasDerivAt (fun s : ℂ => z + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add z
    have hfz_fd0 : HasFDerivAt f (fderiv ℂ f z) (z + (0 : ℂ) • v) := by
      simpa using hfz.differentiableAt.hasFDerivAt
    have hd_f : HasDerivAt (fun s : ℂ => f (z + s • v)) c 0 := by
      simpa [Function.comp_def, v, htan] using hfz_fd0.comp_hasDerivAt 0 hd_line
    have hd_Y : HasDerivAt (fun s : ℂ => graphMap f (z + s • v) - graphMap f z) η 0 := by
      have h1 : HasDerivAt (fun s : ℂ => s • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).smul_const v
      have h2 : HasDerivAt (fun s : ℂ => f (z + s • v) - f z) c 0 := hd_f.sub_const (f z)
      have hprod : HasDerivAt (fun s : ℂ => (s • v, f (z + s • v) - f z)) (v, c) 0 :=
        h1.prodMk h2
      have hcomp := (joinCLE m).hasFDerivAt.comp_hasDerivAt 0 hprod
      have heq_fn : (⇑(joinCLE m) ∘ fun s : ℂ => (s • v, f (z + s • v) - f z)) =
          fun s => graphMap f (z + s • v) - graphMap f z := by
        ext s i
        induction i using Fin.addCases <;> simp [graphMap]
      rwa [heq_fn] at hcomp
    exact (hlin.hasFDerivAt.comp_hasDerivAt 0 hd_Y).deriv
  have h_an : AnalyticAt ℂ (fun s : ℂ => cdotC η (fun i => graphMap f (z + s • v) i - graphMap f z i)) 0 := by
    have hY_an : AnalyticAt ℂ (fun s : ℂ => graphMap f (z + s • v) - graphMap f z) 0 := by
      have hcomp : AnalyticAt ℂ (fun s : ℂ => f (z + s • v)) 0 :=
        hfz0.comp (f := fun s : ℂ => z + s • v) hzArc
      have hjoin : AnalyticAt ℂ (fun s : ℂ => joinCLE m (z + s • v, f (z + s • v))) 0 :=
        ((joinCLE m).analyticAt (z + (0 : ℂ) • v, f (z + (0 : ℂ) • v))).comp
          (f := fun s : ℂ => (z + s • v, f (z + s • v))) (hzArc.prod hcomp)
      exact hjoin.sub analyticAt_const
    exact (hlin.analyticAt _).comp hY_an
  have h1 := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero h_an).mp hord 1 (by norm_num)
  rw [iteratedDeriv_one, hderiv] at h1
  exact h1

/-- Pure contact terms (`eq:pure`): `c · E_k = 0` and `c · D^{k+1} f(z)[v^{k+1}] = 0`. -/
lemma contact_pure_terms {m : ℕ} {f : (Fin m → ℂ) → (Fin 2 → ℂ)} {U : Set (Fin m → ℂ)}
    (hf : AnalyticOnNhd ℂ f U) {z : Fin m → ℂ} (hz : z ∈ U) {c : Fin 2 → ℂ}
    (htan : fderiv ℂ f z (normalVec f z c) = c) (hcont : GraphContactAt f z c)
    {k : ℕ} (hk : 2 ≤ k)
    (hzeros : ∀ j : ℕ, 2 ≤ j → j < k →
      iteratedFDeriv ℂ j f z (fun _ => normalVec f z c) = 0) :
    cdotC c (iteratedFDeriv ℂ k f z (fun _ => normalVec f z c)) = 0 ∧
      cdotC c (iteratedFDeriv ℂ (k + 1) f z (fun _ => normalVec f z c)) = 0 := by
  let v := normalVec f z c
  let η := etaGraph f z c
  have hfz_an : AnalyticAt ℂ f z := hf z hz
  have hfz_cd : ContDiffAt ℂ ω f z := hfz_an.contDiffAt
  have hfz_an0 : AnalyticAt ℂ f (z + (0 : ℂ) • v) := by simpa using hfz_an
  have hfz_cd0 : ContDiffAt ℂ ω f (z + (0 : ℂ) • v) := by simpa using hfz_cd
  have hzArc : AnalyticAt ℂ (fun s : ℂ => z + s • v) 0 :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  let R : ℂ → (Fin 2 → ℂ) := fun s => f (z + s • v) - f z - s • c
  have hR_an : AnalyticAt ℂ R 0 := by
    have h2 : AnalyticAt ℂ (fun s : ℂ => f (z + s • v)) 0 :=
      hfz_an0.comp (f := fun s : ℂ => z + s • v) hzArc
    exact (h2.sub analyticAt_const).sub (analyticAt_id.smul analyticAt_const)
  have hR_ord : (k : ℕ∞) ≤ analyticOrderAt R 0 := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hR_an]
    intro j hj
    rcases lt_trichotomy j 2 with hj2 | rfl | hj2
    · interval_cases j
      · simp [R]
      · rw [iteratedDeriv_one]
        have hd_line : HasDerivAt (fun s : ℂ => z + s • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add z
        have hfz_fd0 : HasFDerivAt f (fderiv ℂ f z) (z + (0 : ℂ) • v) := by
          simpa using hfz_an.differentiableAt.hasFDerivAt
        have hd_f : HasDerivAt (fun s : ℂ => f (z + s • v)) (fderiv ℂ f z v) 0 :=
          hfz_fd0.comp_hasDerivAt 0 hd_line
        have hd_aff : HasDerivAt (fun s : ℂ => f z + s • c) c 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).smul_const c).const_add (f z)
        have hd_R : HasDerivAt R (fderiv ℂ f z v - c) 0 := by
          convert hd_f.sub hd_aff using 1
          ext s; simp [R, sub_sub]
        rw [hd_R.deriv, htan, sub_self]
    · have hsub : R = fun s : ℂ => f (z + s • v) - (f z + s • c) := by
        ext s; simp [R, sub_sub]
      have hcd1 : ContDiffAt ℂ ω (fun s : ℂ => f (z + s • v)) 0 :=
        hfz_cd0.comp 0 (by fun_prop : ContDiffAt ℂ ω (fun s : ℂ => z + s • v) 0)
      have hcd2 : ContDiffAt ℂ ω (fun s : ℂ => f z + s • c) 0 := by fun_prop
      change iteratedDeriv 2 R 0 = 0
      rw [hsub,
        iteratedDeriv_fun_sub (hcd1.of_le le_top) (hcd2.of_le le_top),
        iteratedDeriv_affine_eq_zero (f z) c le_rfl, sub_zero,
        iteratedDeriv_comp_add_smul hfz_cd 2]
      exact hzeros 2 le_rfl hj
    · have hsub : R = fun s : ℂ => f (z + s • v) - (f z + s • c) := by
        ext s; simp [R, sub_sub]
      have hcd1 : ContDiffAt ℂ ω (fun s : ℂ => f (z + s • v)) 0 :=
        hfz_cd0.comp 0 (by fun_prop : ContDiffAt ℂ ω (fun s : ℂ => z + s • v) 0)
      have hcd2 : ContDiffAt ℂ ω (fun s : ℂ => f z + s • c) 0 := by fun_prop
      change iteratedDeriv j R 0 = 0
      rw [hsub,
        iteratedDeriv_fun_sub (hcd1.of_le le_top) (hcd2.of_le le_top),
        iteratedDeriv_affine_eq_zero (f z) c (le_of_lt hj2), sub_zero,
        iteratedDeriv_comp_add_smul hfz_cd j]
      exact hzeros j (le_of_lt hj2) hj
  obtain ⟨g, hg_an, hg_eq⟩ := (natCast_le_analyticOrderAt hR_an).mp hR_ord
  have hg_bd : ∀ᶠ s in 𝓝 (0 : ℂ), ‖g s‖ ≤ ‖g 0‖ + 1 := by
    have hmet := Metric.tendsto_nhds.mp hg_an.continuousAt.tendsto 1 zero_lt_one
    filter_upwards [hmet] with s hs
    have h1 : ‖g s‖ - ‖g 0‖ ≤ ‖g s - g 0‖ := norm_sub_norm_le _ _
    have h2 : ‖g s - g 0‖ < 1 := by simpa [dist_eq_norm] using hs
    linarith
  have happrox : ∀ᶠ s in 𝓝 (0 : ℂ),
      normSqC (fun i => graphMap f (z + s • v) i - graphMap f z i - s * η i) ≤
        (2 : ℝ) * (‖g 0‖ + 1) ^ 2 * ‖s‖ ^ (2 * k) := by
    filter_upwards [hg_eq, hg_bd] with s hs_eq hs_bd
    simp only [sub_zero] at hs_eq
    have hvec : (fun i => graphMap f (z + s • v) i - graphMap f z i - s * η i) =
        Fin.append (0 : Fin m → ℂ) (R s) := by
      ext i
      induction i using Fin.addCases with
      | left j => simp [graphMap, η, etaGraph, v, sub_self]
      | right a => simp [graphMap, η, etaGraph, R, sub_sub]
    rw [hvec, normSqC_append, show normSqC (0 : Fin m → ℂ) = 0 from by simp [normSqC], zero_add]
    have hnorm : ‖R s‖ ≤ (‖g 0‖ + 1) * ‖s‖ ^ k := by
      rw [hs_eq, norm_smul, norm_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right hs_bd (pow_nonneg (norm_nonneg _) k)
    have hsq := normSqC_le_of_norm_le hnorm
    simpa [mul_pow, ← pow_mul, Nat.mul_comm k 2, mul_assoc] using hsq
  have hord := hcont k (by omega) (fun s => z + s • v) id ((2 : ℝ) * (‖g 0‖ + 1) ^ 2)
    hzArc (by simp) analyticAt_id rfl happrox
  have hnull : cdotC η η = 0 := contact_eta_null hf hz htan hcont
  have hdot_eq : (fun s : ℂ => cdotC η (fun i => graphMap f (z + s • v) i - graphMap f z i)) =
      fun s : ℂ => cdotC c (R s) := by
    ext s
    have hvec : (fun i => graphMap f (z + s • v) i - graphMap f z i) =
        s • η + Fin.append (0 : Fin m → ℂ) (R s) := by
      ext i
      induction i using Fin.addCases with
      | left j => simp [graphMap, η, etaGraph, v]
      | right a => simp [graphMap, η, etaGraph, R]
    rw [hvec, cdotC_add_right, cdotC_smul_right, hnull, mul_zero, zero_add]
    have hη_split : η = Fin.append v c := rfl
    rw [hη_split, cdotC_append]
    simp [cdotC]
  rw [hdot_eq] at hord
  have hcR_an : AnalyticAt ℂ (fun s => cdotC c (R s)) 0 := ((cdot2CLM c).analyticAt _).comp hR_an
  have hit := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hcR_an).mp hord
  have hterm : ∀ j : ℕ, 2 ≤ j → j < 2 * k →
      cdotC c (iteratedFDeriv ℂ j f z (fun _ => v)) = 0 := by
    intro j hj hjk
    have hj0 := hit j hjk
    change iteratedDeriv j (fun s => (cdot2CLM c) (R s)) 0 = 0 at hj0
    rw [← continuousLinearMap_iteratedDeriv_comp_left (cdot2CLM c) hR_an j] at hj0
    have hsub : R = fun s : ℂ => f (z + s • v) - (f z + s • c) := by
      ext s; simp [R, sub_sub]
    have hcd1 : ContDiffAt ℂ ω (fun s : ℂ => f (z + s • v)) 0 :=
      hfz_cd0.comp 0 (by fun_prop : ContDiffAt ℂ ω (fun s : ℂ => z + s • v) 0)
    have hcd2 : ContDiffAt ℂ ω (fun s : ℂ => f z + s • c) 0 := by fun_prop
    rw [hsub,
      iteratedDeriv_fun_sub (hcd1.of_le le_top) (hcd2.of_le le_top),
      iteratedDeriv_affine_eq_zero (f z) c hj, sub_zero,
      iteratedDeriv_comp_add_smul hfz_cd j] at hj0
    exact hj0
  exact ⟨hterm k hk (by omega), hterm (k + 1) (by omega) (by omega)⟩

private lemma norm_restrict_le {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [NormedSpace ℝ E'] [IsScalarTower ℝ ℂ E']
    [NormedAddCommGroup F'] [NormedSpace ℂ F'] [NormedSpace ℝ F'] [IsScalarTower ℝ ℂ F']
    (T : E' →L[ℂ] F') : ‖T.restrictScalars ℝ‖ ≤ ‖T‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x => T.le_opNorm x

/-- Mixed contact terms (`eq:mixed`): for all `2 ≤ j ≤ k`, `i : Fin j`, and `b : Fin m → ℂ`,
`c · D^j f(z)[v, ..., b, ..., v] = 0`. -/
lemma contact_mixed_terms {m : ℕ} {f : (Fin m → ℂ) → (Fin 2 → ℂ)} {U : Set (Fin m → ℂ)}
    (hf : AnalyticOnNhd ℂ f U) {z : Fin m → ℂ} (hz : z ∈ U) {c : Fin 2 → ℂ}
    (htan : fderiv ℂ f z (normalVec f z c) = c) (hcont : GraphContactAt f z c)
    {k : ℕ} (hk : 2 ≤ k)
    (hzeros : ∀ j : ℕ, 2 ≤ j → j < k →
      iteratedFDeriv ℂ j f z (fun _ => normalVec f z c) = 0)
    (b : Fin m → ℂ) :
    ∀ j : ℕ, 2 ≤ j → j ≤ k → ∀ i : Fin j,
      cdotC c (iteratedFDeriv ℂ j f z (Function.update (fun _ => normalVec f z c) i b)) = 0 := by
  let v := normalVec f z c
  let η := etaGraph f z c
  have hfz_an : AnalyticAt ℂ f z := hf z hz
  have hfz_cd : ContDiffAt ℂ ω f z := hfz_an.contDiffAt
  have hfz_an0 : AnalyticAt ℂ f (z + (0 : ℂ) • v) := by simpa using hfz_an
  have hfz_cd0 : ContDiffAt ℂ ω f (z + (0 : ℂ) • v) := by simpa using hfz_cd
  have hfz_an0_b : AnalyticAt ℂ f (z + (0 : ℂ) • v + (0 : ℂ) ^ k • b) := by
    simpa [zero_pow (by omega : k ≠ 0)] using hfz_an
  have hzArc1 : AnalyticAt ℂ (fun s : ℂ => z + s • v) 0 :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hzArc2 : AnalyticAt ℂ (fun s : ℂ => z + s • v + s ^ k • b) 0 :=
    hzArc1.add ((analyticAt_id.pow k).smul analyticAt_const)
  have hfderiv_cd : ContDiffAt ℂ ω (fderiv ℂ f) z := hfz_cd.fderiv_right (by simp)
  have hball : ∃ r > 0, ∃ L : ℝ, 0 ≤ L ∧
      (∀ w ∈ ball z r, DifferentiableAt ℂ f w) ∧
      (∀ w ∈ ball z r, DifferentiableAt ℂ (fderiv ℂ f) w ∧ ‖fderiv ℂ (fderiv ℂ f) w‖ ≤ L) := by
    have hcd_f : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w :=
      (contDiffAt_eventually hfz_cd).mono fun w hw => hw.differentiableAt omega_ne_zero
    have hcd_df : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (fderiv ℂ f) w :=
      (contDiffAt_eventually hfderiv_cd).mono fun w hw => hw.differentiableAt omega_ne_zero
    have hcomp_bd : ∀ i j : Fin m, ∀ᶠ w in 𝓝 z,
        ‖fderiv ℂ (fderiv ℂ f) w (Pi.single i 1) (Pi.single j 1)‖ ≤
          ‖fderiv ℂ (fderiv ℂ f) z (Pi.single i 1) (Pi.single j 1)‖ + 1 := by
      intro i j
      let app1 : ((Fin m → ℂ) →L[ℂ] (Fin m → ℂ) →L[ℂ] (Fin 2 → ℂ)) →L[ℂ]
          ((Fin m → ℂ) →L[ℂ] (Fin 2 → ℂ)) :=
        ContinuousLinearMap.apply ℂ ((Fin m → ℂ) →L[ℂ] (Fin 2 → ℂ)) (Pi.single i 1)
      let app2 : ((Fin m → ℂ) →L[ℂ] (Fin 2 → ℂ)) →L[ℂ] (Fin 2 → ℂ) :=
        ContinuousLinearMap.apply ℂ (Fin 2 → ℂ) (Pi.single j 1)
      have hcd1 : ContDiffAt ℂ ω (fun w => fderiv ℂ (fderiv ℂ f) w (Pi.single i 1)) z :=
        app1.contDiff.contDiffAt.comp z (hfderiv_cd.fderiv_right (by simp))
      have hcd2 : ContDiffAt ℂ ω (fun w => fderiv ℂ (fderiv ℂ f) w (Pi.single i 1) (Pi.single j 1)) z :=
        app2.contDiff.contDiffAt.comp z hcd1
      filter_upwards [Metric.tendsto_nhds.mp hcd2.continuousAt.norm.tendsto 1 zero_lt_one] with w hw
      rw [Real.dist_eq, abs_lt] at hw
      linarith
    have hcomp_all : ∀ᶠ w in 𝓝 z, ∀ i j : Fin m,
        ‖fderiv ℂ (fderiv ℂ f) w (Pi.single i 1) (Pi.single j 1)‖ ≤
          ‖fderiv ℂ (fderiv ℂ f) z (Pi.single i 1) (Pi.single j 1)‖ + 1 :=
      eventually_all.mpr fun i => eventually_all.mpr fun j => hcomp_bd i j
    let L₀ : ℝ := ∑ i : Fin m, ∑ j : Fin m,
      (‖fderiv ℂ (fderiv ℂ f) z (Pi.single i 1) (Pi.single j 1)‖ + 1)
    have hL₀_nn : 0 ≤ L₀ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    have hbd_d2 : ∀ᶠ w in 𝓝 z, ‖fderiv ℂ (fderiv ℂ f) w‖ ≤ L₀ := by
      filter_upwards [hcomp_all] with w hw
      refine ContinuousLinearMap.opNorm_le_bound _ hL₀_nn fun u => ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hL₀_nn (norm_nonneg u)) fun v' => ?_
      have hu : u = ∑ i : Fin m, u i • Pi.single i (1 : ℂ) := by
        ext a
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single a]
        · simp
        · intro x _ hx; simp [Ne.symm hx]
        · simp
      have hv' : v' = ∑ j : Fin m, v' j • Pi.single j (1 : ℂ) := by
        ext a
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single a]
        · simp
        · intro x _ hx; simp [Ne.symm hx]
        · simp
      have hexp : fderiv ℂ (fderiv ℂ f) w u v' =
          ∑ i : Fin m, ∑ j : Fin m,
            (u i * v' j) • fderiv ℂ (fderiv ℂ f) w (Pi.single i 1) (Pi.single j 1) := by
        conv_lhs => rw [hu, hv']
        simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply,
          Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        simp only [mul_comm]
      rw [hexp]
      calc
        ‖∑ i : Fin m, ∑ j : Fin m,
            (u i * v' j) • fderiv ℂ (fderiv ℂ f) w (Pi.single i 1) (Pi.single j 1)‖
            ≤ ∑ i : Fin m, ‖∑ j : Fin m,
                (u i * v' j) • fderiv ℂ (fderiv ℂ f) w (Pi.single i 1) (Pi.single j 1)‖ :=
              norm_sum_le _ _
        _ ≤ ∑ i : Fin m, ∑ j : Fin m,
              ‖(u i * v' j) • fderiv ℂ (fderiv ℂ f) w (Pi.single i 1) (Pi.single j 1)‖ :=
            Finset.sum_le_sum fun i _ => norm_sum_le _ _
        _ ≤ ∑ i : Fin m, ∑ j : Fin m,
              (‖u‖ * ‖v'‖) * (‖fderiv ℂ (fderiv ℂ f) z (Pi.single i 1) (Pi.single j 1)‖ + 1) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [norm_smul, norm_mul]
            refine mul_le_mul (mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v' j)
              (norm_nonneg _) (norm_nonneg _)) (hw i j) (norm_nonneg _)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = L₀ * ‖u‖ * ‖v'‖ := by
            simp only [← Finset.mul_sum]
            dsimp only [L₀]
            ring
    have hcomb := hcd_f.and (hcd_df.and hbd_d2)
    rw [Metric.eventually_nhds_iff] at hcomb
    obtain ⟨r, hr_pos, hr⟩ := hcomb
    refine ⟨r, hr_pos, L₀, hL₀_nn, fun w hw => (hr hw).1, fun w hw => (hr hw).2⟩
  obtain ⟨r, hr_pos, L, hL_nn, hf_ball, hdf_ball⟩ := hball
  have hlip_df : ∀ w₁ ∈ ball z r, ∀ w₂ ∈ ball z r,
      ‖fderiv ℂ f w₂ - fderiv ℂ f w₁‖ ≤ L * ‖w₂ - w₁‖ := fun w₁ hw₁ w₂ hw₂ =>
    (convex_ball z r).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => (hdf_ball w hw).1.restrictScalars ℝ)
      (fun w hw => by
        have hres : fderiv ℝ (fderiv ℂ f) w = (fderiv ℂ (fderiv ℂ f) w).restrictScalars ℝ :=
          (hdf_ball w hw).1.fderiv_restrictScalars ℝ
        rw [hres]
        exact le_trans (norm_restrict_le _) (hdf_ball w hw).2)
      hw₁ hw₂
  have hquad_f : ∀ w₁ ∈ ball z r, ∀ w₂ ∈ ball z r,
      ‖f w₂ - f w₁ - fderiv ℂ f w₁ (w₂ - w₁)‖ ≤ L * ‖w₂ - w₁‖ ^ 2 := by
    intro w₁ hw₁ w₂ hw₂
    let S_w := ball z r ∩ closedBall w₁ ‖w₂ - w₁‖
    have hS_conv : Convex ℝ S_w := (convex_ball z r).inter (convex_closedBall w₁ _)
    have hw₁_S : w₁ ∈ S_w := ⟨hw₁, mem_closedBall_self (norm_nonneg _)⟩
    have hw₂_S : w₂ ∈ S_w := ⟨hw₂, mem_closedBall_iff_norm.mpr le_rfl⟩
    let g_w : (Fin m → ℂ) → (Fin 2 → ℂ) := fun w => f w - fderiv ℂ f w₁ w
    have hg_diff : ∀ w ∈ S_w, DifferentiableAt ℝ g_w w := fun w hw =>
      ((hf_ball w hw.1).sub (fderiv ℂ f w₁).differentiableAt).restrictScalars ℝ
    have hg_bd : ∀ w ∈ S_w, ‖fderiv ℝ g_w w‖ ≤ L * ‖w₂ - w₁‖ := by
      intro w hw
      have hfd : fderiv ℝ g_w w = (fderiv ℂ f w - fderiv ℂ f w₁).restrictScalars ℝ := by
        have hc : HasFDerivAt g_w (fderiv ℂ f w - fderiv ℂ f w₁) w :=
          (hf_ball w hw.1).hasFDerivAt.sub (fderiv ℂ f w₁).hasFDerivAt
        exact (hc.restrictScalars ℝ).fderiv
      rw [hfd]
      calc
        ‖(fderiv ℂ f w - fderiv ℂ f w₁).restrictScalars ℝ‖
            ≤ ‖fderiv ℂ f w - fderiv ℂ f w₁‖ := norm_restrict_le _
        _ ≤ L * ‖w - w₁‖ := hlip_df w₁ hw₁ w hw.1
        _ ≤ L * ‖w₂ - w₁‖ := mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hw.2) hL_nn
    have hmvt := hS_conv.norm_image_sub_le_of_norm_fderiv_le hg_diff hg_bd hw₁_S hw₂_S
    have hdiff_eq : g_w w₂ - g_w w₁ = f w₂ - f w₁ - fderiv ℂ f w₁ (w₂ - w₁) := by
      simp only [g_w, map_sub]
      abel
    rw [hdiff_eq] at hmvt
    calc
      ‖f w₂ - f w₁ - fderiv ℂ f w₁ (w₂ - w₁)‖ ≤ L * ‖w₂ - w₁‖ * ‖w₂ - w₁‖ := hmvt
      _ = L * ‖w₂ - w₁‖ ^ 2 := by ring
  have hlip_f : ∀ w₁ ∈ ball z r, ∀ w₂ ∈ ball z r,
      ‖f w₂ - f w₁‖ ≤ (‖fderiv ℂ f z‖ + L * r) * ‖w₂ - w₁‖ := fun w₁ hw₁ w₂ hw₂ =>
    (convex_ball z r).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => (hf_ball w hw).restrictScalars ℝ)
      (fun w hw => by
        have hres : fderiv ℝ f w = (fderiv ℂ f w).restrictScalars ℝ :=
          (hf_ball w hw).fderiv_restrictScalars ℝ
        rw [hres]
        have hsub : ‖fderiv ℂ f w‖ - ‖fderiv ℂ f z‖ ≤ ‖fderiv ℂ f w - fderiv ℂ f z‖ :=
          norm_sub_norm_le _ _
        have hlip := hlip_df z (mem_ball_self hr_pos) w hw
        have hdist : ‖w - z‖ ≤ r := le_of_lt (mem_ball_iff_norm.mp hw)
        have hbn : ‖fderiv ℂ f w‖ ≤ ‖fderiv ℂ f z‖ + L * r := by nlinarith
        exact le_trans (norm_restrict_le _) hbn)
      hw₁ hw₂
  have hw1_nhds : ∀ᶠ s in 𝓝 (0 : ℂ), z + s • v ∈ ball z r := by
    have hmem : ball z r ∈ 𝓝 (z + (0 : ℂ) • v) := by simpa using ball_mem_nhds z hr_pos
    exact hzArc1.continuousAt.tendsto.eventually hmem
  have hw2_nhds : ∀ᶠ s in 𝓝 (0 : ℂ), z + s • v + s ^ k • b ∈ ball z r := by
    have hmem : ball z r ∈ 𝓝 (z + (0 : ℂ) • v + (0 : ℂ) ^ k • b) := by
      simpa [zero_pow (by omega : k ≠ 0)] using ball_mem_nhds z hr_pos
    exact hzArc2.continuousAt.tendsto.eventually hmem
  let R1 : ℂ → (Fin 2 → ℂ) := fun s => f (z + s • v) - f z - s • c
  have hR1_an : AnalyticAt ℂ R1 0 := by
    have h2 : AnalyticAt ℂ (fun s : ℂ => f (z + s • v)) 0 :=
      hfz_an0.comp (f := fun s : ℂ => z + s • v) hzArc1
    exact (h2.sub analyticAt_const).sub (analyticAt_id.smul analyticAt_const)
  have hR1_ord : (k : ℕ∞) ≤ analyticOrderAt R1 0 := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hR1_an]
    intro j hj
    rcases lt_trichotomy j 2 with hj2 | rfl | hj2
    · interval_cases j
      · simp [R1]
      · rw [iteratedDeriv_one]
        have hd_line : HasDerivAt (fun s : ℂ => z + s • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add z
        have hfz_fd0 : HasFDerivAt f (fderiv ℂ f z) (z + (0 : ℂ) • v) := by
          simpa using hfz_an.differentiableAt.hasFDerivAt
        have hd_f : HasDerivAt (fun s : ℂ => f (z + s • v)) (fderiv ℂ f z v) 0 :=
          hfz_fd0.comp_hasDerivAt 0 hd_line
        have hd_aff : HasDerivAt (fun s : ℂ => f z + s • c) c 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).smul_const c).const_add (f z)
        have hd_R : HasDerivAt R1 (fderiv ℂ f z v - c) 0 := by
          convert hd_f.sub hd_aff using 1; ext s; simp [R1, sub_sub]
        rw [hd_R.deriv, htan, sub_self]
    · have hsub : R1 = fun s : ℂ => f (z + s • v) - (f z + s • c) := by
        ext s; simp [R1, sub_sub]
      have hcd1 : ContDiffAt ℂ ω (fun s : ℂ => f (z + s • v)) 0 :=
        hfz_cd0.comp 0 (by fun_prop : ContDiffAt ℂ ω (fun s : ℂ => z + s • v) 0)
      have hcd2 : ContDiffAt ℂ ω (fun s : ℂ => f z + s • c) 0 := by fun_prop
      change iteratedDeriv 2 R1 0 = 0
      rw [hsub,
        iteratedDeriv_fun_sub (hcd1.of_le le_top) (hcd2.of_le le_top),
        iteratedDeriv_affine_eq_zero (f z) c le_rfl, sub_zero,
        iteratedDeriv_comp_add_smul hfz_cd 2]
      exact hzeros 2 le_rfl hj
    · have hsub : R1 = fun s : ℂ => f (z + s • v) - (f z + s • c) := by
        ext s; simp [R1, sub_sub]
      have hcd1 : ContDiffAt ℂ ω (fun s : ℂ => f (z + s • v)) 0 :=
        hfz_cd0.comp 0 (by fun_prop : ContDiffAt ℂ ω (fun s : ℂ => z + s • v) 0)
      have hcd2 : ContDiffAt ℂ ω (fun s : ℂ => f z + s • c) 0 := by fun_prop
      change iteratedDeriv j R1 0 = 0
      rw [hsub,
        iteratedDeriv_fun_sub (hcd1.of_le le_top) (hcd2.of_le le_top),
        iteratedDeriv_affine_eq_zero (f z) c (le_of_lt hj2), sub_zero,
        iteratedDeriv_comp_add_smul hfz_cd j]
      exact hzeros j (le_of_lt hj2) hj
  obtain ⟨g1, hg1_an, hg1_eq⟩ := (natCast_le_analyticOrderAt hR1_an).mp hR1_ord
  have hg1_bd : ∀ᶠ s in 𝓝 (0 : ℂ), ‖g1 s‖ ≤ ‖g1 0‖ + 1 := by
    have hmet := Metric.tendsto_nhds.mp hg1_an.continuousAt.tendsto 1 zero_lt_one
    filter_upwards [hmet] with s hs
    have h1 : ‖g1 s‖ - ‖g1 0‖ ≤ ‖g1 s - g1 0‖ := norm_sub_norm_le _ _
    have h2 : ‖g1 s - g1 0‖ < 1 := by simpa [dist_eq_norm] using hs
    linarith
  let M1 : ℝ := 2 * (‖g1 0‖ + 1) ^ 2
  let C2_f : ℝ := (‖g1 0‖ + 1) + (‖fderiv ℂ f z‖ + L * r) * ‖b‖
  let M2 : ℝ := (m : ℝ) * ‖b‖ ^ 2 + 2 * C2_f ^ 2
  have happrox1 : ∀ᶠ s in 𝓝 (0 : ℂ),
      normSqC (fun i => graphMap f (z + s • v) i - graphMap f z i - s * η i) ≤
        M1 * ‖s‖ ^ (2 * k) := by
    filter_upwards [hg1_eq, hg1_bd] with s hs_eq hs_bd
    simp only [sub_zero] at hs_eq
    have hvec : (fun i => graphMap f (z + s • v) i - graphMap f z i - s * η i) =
        Fin.append (0 : Fin m → ℂ) (R1 s) := by
      ext i
      induction i using Fin.addCases with
      | left j => simp [graphMap, η, etaGraph, v, sub_self]
      | right a => simp [graphMap, η, etaGraph, R1, sub_sub]
    rw [hvec, normSqC_append, show normSqC (0 : Fin m → ℂ) = 0 from by simp [normSqC], zero_add]
    have hnorm : ‖R1 s‖ ≤ (‖g1 0‖ + 1) * ‖s‖ ^ k := by
      rw [hs_eq, norm_smul, norm_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right hs_bd (pow_nonneg (norm_nonneg _) k)
    have hsq := normSqC_le_of_norm_le hnorm
    simpa [M1, mul_pow, ← pow_mul, Nat.mul_comm k 2, mul_assoc] using hsq
  have happrox2 : ∀ᶠ s in 𝓝 (0 : ℂ),
      normSqC (fun i => graphMap f (z + s • v + s ^ k • b) i - graphMap f z i - s * η i) ≤
        M2 * ‖s‖ ^ (2 * k) := by
    filter_upwards [hg1_eq, hg1_bd, hw1_nhds, hw2_nhds] with s hs_eq hs_bd hw1 hw2
    simp only [sub_zero] at hs_eq
    have hvec : (fun i => graphMap f (z + s • v + s ^ k • b) i - graphMap f z i - s * η i) =
        Fin.append (s ^ k • b) (R1 s + (f (z + s • v + s ^ k • b) - f (z + s • v))) := by
      ext i
      induction i using Fin.addCases with
      | left j => simp [graphMap, η, etaGraph, v]; ring
      | right a => simp [graphMap, η, etaGraph, R1]; ring
    rw [hvec, normSqC_append]
    have hnorm1 : ‖s ^ k • b‖ ≤ ‖b‖ * ‖s‖ ^ k := by
      rw [norm_smul, norm_pow, mul_comm]
    have hsq1 := normSqC_le_of_norm_le hnorm1
    have hnormR1 : ‖R1 s‖ ≤ (‖g1 0‖ + 1) * ‖s‖ ^ k := by
      rw [hs_eq, norm_smul, norm_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right hs_bd (pow_nonneg (norm_nonneg _) k)
    have hnorm_lip : ‖f (z + s • v + s ^ k • b) - f (z + s • v)‖ ≤
        (‖fderiv ℂ f z‖ + L * r) * ‖b‖ * ‖s‖ ^ k := by
      have h1 := hlip_f (z + s • v) hw1 (z + s • v + s ^ k • b) hw2
      have hsub_w : (z + s • v + s ^ k • b) - (z + s • v) = s ^ k • b := by abel
      rw [hsub_w, norm_smul, norm_pow] at h1
      linarith
    have hnorm2 : ‖R1 s + (f (z + s • v + s ^ k • b) - f (z + s • v))‖ ≤ C2_f * ‖s‖ ^ k := by
      calc
        ‖R1 s + (f (z + s • v + s ^ k • b) - f (z + s • v))‖
            ≤ ‖R1 s‖ + ‖f (z + s • v + s ^ k • b) - f (z + s • v)‖ := norm_add_le _ _
        _ ≤ (‖g1 0‖ + 1) * ‖s‖ ^ k + (‖fderiv ℂ f z‖ + L * r) * ‖b‖ * ‖s‖ ^ k :=
            add_le_add hnormR1 hnorm_lip
        _ = C2_f * ‖s‖ ^ k := by dsimp [C2_f]; ring
    have hsq2 := normSqC_le_of_norm_le hnorm2
    have hpow2k : (‖s‖ ^ k) ^ 2 = ‖s‖ ^ (2 * k) := by rw [← pow_mul, Nat.mul_comm k 2]
    calc
      normSqC (s ^ k • b) + normSqC (R1 s + (f (z + s • v + s ^ k • b) - f (z + s • v)))
          ≤ (m : ℝ) * (‖b‖ * ‖s‖ ^ k) ^ 2 + (2 : ℝ) * (C2_f * ‖s‖ ^ k) ^ 2 :=
            add_le_add hsq1 hsq2
      _ = M2 * ‖s‖ ^ (2 * k) := by dsimp [M2]; rw [mul_pow, mul_pow, hpow2k]; ring
  have hord1 := hcont k (by omega) (fun s => z + s • v) id M1 hzArc1 (by simp) analyticAt_id rfl happrox1
  have hord2 := hcont k (by omega) (fun s => z + s • v + s ^ k • b) id M2 hzArc2
    (by simp [zero_pow (by omega : k ≠ 0)]) analyticAt_id rfl happrox2
  have hord_diff : (2 * k : ℕ∞) ≤ analyticOrderAt (fun s : ℂ =>
      cdotC η (fun i => graphMap f (z + s • v + s ^ k • b) i - graphMap f (z + s • v) i)) 0 := by
    have heq_sub : (fun s : ℂ => cdotC η (fun i =>
          graphMap f (z + s • v + s ^ k • b) i - graphMap f (z + s • v) i)) =
        (fun s : ℂ => cdotC η (fun i => graphMap f (z + s • v + s ^ k • b) i - graphMap f z i)) -
        (fun s : ℂ => cdotC η (fun i => graphMap f (z + s • v) i - graphMap f z i)) := by
      ext s
      simp only [Pi.sub_apply]
      have hvec : (fun i => graphMap f (z + s • v + s ^ k • b) i - graphMap f (z + s • v) i) =
          (fun i => graphMap f (z + s • v + s ^ k • b) i - graphMap f z i) -
          (fun i => graphMap f (z + s • v) i - graphMap f z i) := by
        ext i; simp only [Pi.sub_apply]; ring
      rw [hvec]
      simp only [cdotC, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [heq_sub]
    exact le_trans (le_min hord2 hord1) le_analyticOrderAt_sub
  let R_rem : ℂ → (Fin 2 → ℂ) := fun s =>
    f (z + s • v + s ^ k • b) - f (z + s • v) - s ^ k • fderiv ℂ f (z + s • v) b
  have hfderiv_cd0 : ContDiffAt ℂ ω (fderiv ℂ f) (z + (0 : ℂ) • v) := by simpa using hfderiv_cd
  have hR_rem_an : AnalyticAt ℂ R_rem 0 := by
    have h2 : AnalyticAt ℂ (fun s : ℂ => f (z + s • v + s ^ k • b)) 0 :=
      hfz_an0_b.comp (f := fun s : ℂ => z + s • v + s ^ k • b) hzArc2
    have h1 : AnalyticAt ℂ (fun s : ℂ => f (z + s • v)) 0 :=
      hfz_an0.comp (f := fun s : ℂ => z + s • v) hzArc1
    have hdf : AnalyticAt ℂ (fun s : ℂ => fderiv ℂ f (z + s • v)) 0 :=
      hfderiv_cd0.analyticAt.comp (f := fun s : ℂ => z + s • v) hzArc1
    have hL : AnalyticAt ℂ (fun s : ℂ => fderiv ℂ f (z + s • v) b) 0 :=
      ((ContinuousLinearMap.apply ℂ (Fin 2 → ℂ) b).analyticAt _).comp hdf
    exact (h2.sub h1).sub ((analyticAt_id.pow k).smul hL)
  have hcR_rem_an : AnalyticAt ℂ (fun s => cdotC c (R_rem s)) 0 :=
    ((cdot2CLM c).analyticAt _).comp hR_rem_an
  have hcR_rem_ord : (2 * k : ℕ∞) ≤ analyticOrderAt (fun s => cdotC c (R_rem s)) 0 := by
    refine analyticOrderAt_ge_of_norm_le hcR_rem_an
      (mul_nonneg (ContinuousLinearMap.opNorm_nonneg (cdot2CLM c)) (mul_nonneg hL_nn (sq_nonneg ‖b‖))) ?_
    filter_upwards [hw1_nhds, hw2_nhds] with s hw1 hw2
    have hq := hquad_f (z + s • v) hw1 (z + s • v + s ^ k • b) hw2
    have hsub_w : (z + s • v + s ^ k • b) - (z + s • v) = s ^ k • b := by abel
    rw [hsub_w, map_smul, norm_smul, norm_pow] at hq
    have hpow2k : (‖s‖ ^ k * ‖b‖) ^ 2 = ‖b‖ ^ 2 * ‖s‖ ^ (2 * k) := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm k 2]; ring
    have hbd_R : ‖R_rem s‖ ≤ (L * ‖b‖ ^ 2) * ‖s‖ ^ (2 * k) := by
      calc
        ‖R_rem s‖ ≤ L * (‖s‖ ^ k * ‖b‖) ^ 2 := hq
        _ = (L * ‖b‖ ^ 2) * ‖s‖ ^ (2 * k) := by rw [hpow2k]; ring
    calc
      ‖cdotC c (R_rem s)‖ = ‖cdot2CLM c (R_rem s)‖ := rfl
      _ ≤ ‖cdot2CLM c‖ * ‖R_rem s‖ := (cdot2CLM c).le_opNorm _
      _ ≤ ‖cdot2CLM c‖ * ((L * ‖b‖ ^ 2) * ‖s‖ ^ (2 * k)) :=
          mul_le_mul_of_nonneg_left hbd_R (ContinuousLinearMap.opNorm_nonneg _)
      _ = ‖cdot2CLM c‖ * (L * ‖b‖ ^ 2) * ‖s‖ ^ (2 * k) := by ring
  let g_b : ℂ → ℂ := fun s => cdotC v b + cdotC c (fderiv ℂ f (z + s • v) b)
  have hg_b_an : AnalyticAt ℂ g_b 0 := by
    have hdf : AnalyticAt ℂ (fun s : ℂ => fderiv ℂ f (z + s • v)) 0 :=
      hfderiv_cd0.analyticAt.comp (f := fun s : ℂ => z + s • v) hzArc1
    have hL : AnalyticAt ℂ (fun s : ℂ => fderiv ℂ f (z + s • v) b) 0 :=
      ((ContinuousLinearMap.apply ℂ (Fin 2 → ℂ) b).analyticAt _).comp hdf
    exact analyticAt_const.add (((cdot2CLM c).analyticAt _).comp hL)
  have hprod_eq : (fun s => s ^ k * g_b s) =
      (fun s => cdotC η (fun i => graphMap f (z + s • v + s ^ k • b) i - graphMap f (z + s • v) i)) -
      (fun s => cdotC c (R_rem s)) := by
    ext s
    have hvec : (fun i => graphMap f (z + s • v + s ^ k • b) i - graphMap f (z + s • v) i) =
        Fin.append (s ^ k • b) (f (z + s • v + s ^ k • b) - f (z + s • v)) := by
      ext i
      induction i using Fin.addCases with
      | left j => simp [graphMap]
      | right a => simp [graphMap]
    simp only [Pi.sub_apply]
    rw [hvec, show η = Fin.append v c from rfl, cdotC_append, cdotC_smul_right]
    have hsub_c : cdotC c (f (z + s • v + s ^ k • b) - f (z + s • v)) -
        cdotC c (R_rem s) =
        s ^ k * cdotC c (fderiv ℂ f (z + s • v) b) := by
      have h1 : (f (z + s • v + s ^ k • b) - f (z + s • v)) - R_rem s =
          s ^ k • fderiv ℂ f (z + s • v) b := by
        simp only [R_rem]; abel
      calc
        cdotC c (f (z + s • v + s ^ k • b) - f (z + s • v)) - cdotC c (R_rem s)
            = cdot2CLM c (f (z + s • v + s ^ k • b) - f (z + s • v)) -
              cdot2CLM c (R_rem s) := rfl
        _ = cdot2CLM c ((f (z + s • v + s ^ k • b) - f (z + s • v)) - R_rem s) := by
            rw [← map_sub]
        _ = cdot2CLM c (s ^ k • fderiv ℂ f (z + s • v) b) := by rw [h1]
        _ = s ^ k * cdotC c (fderiv ℂ f (z + s • v) b) := by simp
    dsimp only [g_b]
    rw [add_sub_assoc, hsub_c, mul_add]
  have hord_prod : (2 * k : ℕ∞) ≤ analyticOrderAt (fun s => s ^ k * g_b s) 0 := by
    rw [hprod_eq]
    exact le_trans (le_min hord_diff hcR_rem_ord) le_analyticOrderAt_sub
  have hsk_ord : analyticOrderAt (fun s : ℂ => s ^ k) 0 = (k : ℕ∞) := by
    convert analyticOrderAt_centeredMonomial (𝕜 := ℂ) (z₀ := (0 : ℂ)) (n := k) using 2
    ext s; simp
  rw [analyticOrderAt_fun_mul ((analyticAt_id.pow k).congr (Eventually.of_forall fun s => by simp)) hg_b_an,
    hsk_ord] at hord_prod
  have hgb_ord : (k : ℕ∞) ≤ analyticOrderAt g_b 0 := by
    cases hord : analyticOrderAt g_b 0 with
    | top => simp
    | coe a =>
      rw [hord] at hord_prod
      norm_cast at hord_prod ⊢
      omega
  have hgb_zero := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hg_b_an).mp hgb_ord
  intro j hj2 hjk i
  obtain ⟨r_idx, hr_eq⟩ : ∃ r_idx : ℕ, r_idx + 1 = j := ⟨j - 1, by omega⟩
  subst hr_eq
  have hr_lt : r_idx < k := by omega
  have hit := hgb_zero r_idx hr_lt
  have hconst_zero : iteratedDeriv r_idx (fun _ : ℂ => cdotC v b) 0 = 0 := by
    obtain ⟨q, hq⟩ : ∃ q : ℕ, q + 1 = r_idx := ⟨r_idx - 1, by omega⟩
    subst hq
    rw [iteratedDeriv_succ]
    have hconst_deriv : ∀ y : ℂ, iteratedDeriv q (fun _ : ℂ => cdotC v b) y =
        iteratedDeriv q (fun _ : ℂ => cdotC v b) 0 := by
      intro y
      cases q with
      | zero => simp
      | succ q' => simp [iteratedDeriv_const]
    have hfn : iteratedDeriv q (fun _ : ℂ => cdotC v b) = fun _ => iteratedDeriv q (fun _ : ℂ => cdotC v b) 0 :=
      funext hconst_deriv
    rw [hfn, deriv_const]
  have hdf_an : AnalyticAt ℂ (fun s : ℂ => fderiv ℂ f (z + s • v) b) 0 :=
    ((ContinuousLinearMap.apply ℂ (Fin 2 → ℂ) b).analyticAt _).comp
      (hfderiv_cd0.analyticAt.comp (f := fun s : ℂ => z + s • v) hzArc1)
  have hadd : g_b = fun s : ℂ => cdotC v b + cdotC c (fderiv ℂ f (z + s • v) b) := rfl
  have hcd_const : ContDiffAt ℂ ω (fun _ : ℂ => cdotC v b) 0 := contDiffAt_const
  have hcd_df : ContDiffAt ℂ ω (fun s : ℂ => cdotC c (fderiv ℂ f (z + s • v) b)) 0 :=
    (((cdot2CLM c).analyticAt _).comp hdf_an).contDiffAt
  rw [hadd, iteratedDeriv_fun_add (hcd_const.of_le le_top) (hcd_df.of_le le_top),
    hconst_zero, zero_add] at hit
  change iteratedDeriv r_idx (fun s : ℂ => (cdot2CLM c) (fderiv ℂ f (z + s • v) b)) 0 = 0 at hit
  rw [← continuousLinearMap_iteratedDeriv_comp_left (cdot2CLM c) hdf_an r_idx,
    iteratedDeriv_fderiv_comp_add_smul hfz_cd r_idx] at hit
  have hperm : Function.update (fun _ : Fin (r_idx + 1) => v) i b =
      (Fin.snoc (fun _ : Fin r_idx => v) b) ∘ Equiv.swap i (Fin.last r_idx) := by
    ext l
    simp only [Function.comp_apply]
    by_cases hli : l = i
    · subst hli; simp
    · by_cases hll : l = Fin.last r_idx
      · subst hll
        have hil : Fin.last r_idx ≠ i := hli
        simp only [Function.update_of_ne hil, Equiv.swap_apply_right]
        have hcast : (i : ℕ) < r_idx := lt_of_le_of_ne (Fin.is_le i) (by
          intro heq
          apply hli
          ext
          exact heq.symm)
        simp [Fin.snoc, hcast]
      · have hsw : Equiv.swap i (Fin.last r_idx) l = l :=
          Equiv.swap_apply_of_ne_of_ne hli hll
        rw [hsw, Function.update_of_ne hli]
        have hcast : (l : ℕ) < r_idx := lt_of_le_of_ne (Fin.is_le l) (by
          intro heq
          apply hll
          ext
          exact heq)
        simp [Fin.snoc, hcast]
  rw [hperm, hfz_cd.iteratedFDeriv_comp_perm]
  exact hit

end OrderAndContact

section GraphContactPoly

private lemma contDiffAt_finset_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} (s : Finset ι) (g : ι → E → ℂ) {x : E}
    (hg : ∀ i ∈ s, ContDiffAt ℂ ω (g i) x) :
    ContDiffAt ℂ ω (fun y => ∏ i ∈ s, g i y) x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using contDiffAt_const
  | @insert i s hi ih =>
    have hg_i : ContDiffAt ℂ ω (g i) x := hg i (Finset.mem_insert_self i s)
    have hg_s : ContDiffAt ℂ ω (fun y => ∏ j ∈ s, g j y) x :=
      ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
    simpa [Finset.prod_insert hi] using hg_i.mul hg_s

/-- The holomorphic function `B_k(z, c) = c · D^k f(z)[v(z, c)^k]` on `(Fin m → ℂ) × (Fin 2 → ℂ)`. -/
def graphContactPoly {m : ℕ} (f : (Fin m → ℂ) → (Fin 2 → ℂ)) (k : ℕ)
    (p : (Fin m → ℂ) × (Fin 2 → ℂ)) : ℂ :=
  cdotC p.2 (iteratedFDeriv ℂ k f p.1 (fun _ : Fin k => normalVec f p.1 p.2))

lemma contDiffAt_normalVec {m : ℕ} {f : (Fin m → ℂ) → (Fin 2 → ℂ)}
    {z : Fin m → ℂ} (hf : ContDiffAt ℂ ω f z) (c : Fin 2 → ℂ) :
    ContDiffAt ℂ ω (fun p : (Fin m → ℂ) × (Fin 2 → ℂ) => normalVec f p.1 p.2) (z, c) := by
  rw [contDiffAt_pi]
  intro j
  have hfderiv : ContDiffAt ℂ ω (fderiv ℂ f) z := hf.fderiv_right (by simp)
  have h1 : ContDiffAt ℂ ω (fun p : (Fin m → ℂ) × (Fin 2 → ℂ) =>
      fderiv ℂ f p.1 (Pi.single j (1 : ℂ))) (z, c) :=
    ((ContinuousLinearMap.apply ℂ (Fin 2 → ℂ) (Pi.single j (1 : ℂ))).contDiff.contDiffAt.comp z hfderiv).comp
      (z, c) contDiffAt_fst
  have hsum : ContDiffAt ℂ ω (fun p : (Fin m → ℂ) × (Fin 2 → ℂ) =>
      ∑ a : Fin 2, p.2 a * fderiv ℂ f p.1 (Pi.single j (1 : ℂ)) a) (z, c) := by
    refine ContDiffAt.sum fun a _ => ?_
    have hc_a : ContDiffAt ℂ ω (fun p : (Fin m → ℂ) × (Fin 2 → ℂ) => p.2 a) (z, c) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) a).contDiff.contDiffAt.comp
        (z, c) contDiffAt_snd
    have hf_a : ContDiffAt ℂ ω (fun p : (Fin m → ℂ) × (Fin 2 → ℂ) =>
        fderiv ℂ f p.1 (Pi.single j (1 : ℂ)) a) (z, c) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) a).contDiff.contDiffAt.comp
        _ h1
    exact hc_a.mul hf_a
  simpa [normalVec, cdotC] using hsum.neg

lemma contDiffAt_etaGraph {m : ℕ} {f : (Fin m → ℂ) → (Fin 2 → ℂ)}
    {z : Fin m → ℂ} (hf : ContDiffAt ℂ ω f z) (c : Fin 2 → ℂ) :
    ContDiffAt ℂ ω (fun p : (Fin m → ℂ) × (Fin 2 → ℂ) => etaGraph f p.1 p.2) (z, c) := by
  have h1 := (contDiffAt_normalVec hf c).prodMk contDiffAt_snd
  convert (joinCLE m).contDiff.contDiffAt.comp (z, c) h1
  ext x; rfl

lemma contDiffAt_graphContactPoly {m : ℕ} {f : (Fin m → ℂ) → (Fin 2 → ℂ)}
    {z : Fin m → ℂ} (hf : ContDiffAt ℂ ω f z) (k : ℕ) (c : Fin 2 → ℂ) :
    ContDiffAt ℂ ω (graphContactPoly f k) (z, c) := by
  have hit : ContDiffAt ℂ ω (fun p : (Fin m → ℂ) × (Fin 2 → ℂ) =>
      iteratedFDeriv ℂ k f p.1) (z, c) :=
    (hf.iteratedFDeriv_right (by simp)).comp (z, c) contDiffAt_fst
  have hv : ContDiffAt ℂ ω (fun p : (Fin m → ℂ) × (Fin 2 → ℂ) =>
      normalVec f p.1 p.2) (z, c) := contDiffAt_normalVec hf c
  have hexp : ∀ (M : ContinuousMultilinearMap ℂ (fun _ : Fin k => Fin m → ℂ) (Fin 2 → ℂ))
      (w : Fin m → ℂ),
      M (fun _ => w) =
        ∑ σ : Fin k → Fin m, (∏ i : Fin k, w (σ i)) • M (fun i => Pi.single (σ i) 1) := by
    intro M w
    have hw : w = ∑ j : Fin m, w j • Pi.single j (1 : ℂ) := by
      ext l; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hw]
    change M.toMultilinearMap (fun _ => ∑ j : Fin m, w j • Pi.single j (1 : ℂ)) = _
    rw [MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    exact M.toMultilinearMap.map_smul_univ (fun i => w (σ i)) (fun i => Pi.single (σ i) (1 : ℂ))
  have hval : ContDiffAt ℂ ω (fun p : (Fin m → ℂ) × (Fin 2 → ℂ) =>
      iteratedFDeriv ℂ k f p.1 (fun _ : Fin k => normalVec f p.1 p.2)) (z, c) := by
    have heq : (fun p : (Fin m → ℂ) × (Fin 2 → ℂ) =>
        iteratedFDeriv ℂ k f p.1 (fun _ : Fin k => normalVec f p.1 p.2)) =
        fun p => ∑ σ : Fin k → Fin m,
          (∏ i : Fin k, normalVec f p.1 p.2 (σ i)) •
            ContinuousMultilinearMap.apply ℂ (fun _ : Fin k => Fin m → ℂ) (Fin 2 → ℂ)
              (fun i => Pi.single (σ i) 1) (iteratedFDeriv ℂ k f p.1) := by
      ext1 p
      exact hexp (iteratedFDeriv ℂ k f p.1) (normalVec f p.1 p.2)
    rw [heq]
    refine ContDiffAt.sum fun σ _ => ?_
    have hprod : ContDiffAt ℂ ω (fun p : (Fin m → ℂ) × (Fin 2 → ℂ) =>
        ∏ i : Fin k, normalVec f p.1 p.2 (σ i)) (z, c) := by
      refine contDiffAt_finset_prod Finset.univ _ fun i _ => ?_
      exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) (σ i)).contDiff.contDiffAt.comp
        _ hv
    have hM : ContDiffAt ℂ ω (fun p : (Fin m → ℂ) × (Fin 2 → ℂ) =>
        ContinuousMultilinearMap.apply ℂ (fun _ : Fin k => Fin m → ℂ) (Fin 2 → ℂ)
          (fun i => Pi.single (σ i) 1) (iteratedFDeriv ℂ k f p.1)) (z, c) :=
      (ContinuousMultilinearMap.apply ℂ (fun _ : Fin k => Fin m → ℂ) (Fin 2 → ℂ)
        (fun i => Pi.single (σ i) 1)).contDiff.contDiffAt.comp _ hit
    exact hprod.smul hM
  have hsum : ContDiffAt ℂ ω (fun p : (Fin m → ℂ) × (Fin 2 → ℂ) =>
      ∑ a : Fin 2, p.2 a * iteratedFDeriv ℂ k f p.1 (fun _ : Fin k => normalVec f p.1 p.2) a) (z, c) := by
    refine ContDiffAt.sum fun a _ => ?_
    have hc_a : ContDiffAt ℂ ω (fun p : (Fin m → ℂ) × (Fin 2 → ℂ) => p.2 a) (z, c) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) a).contDiff.contDiffAt.comp
        (z, c) contDiffAt_snd
    have hv_a : ContDiffAt ℂ ω (fun p : (Fin m → ℂ) × (Fin 2 → ℂ) =>
        iteratedFDeriv ℂ k f p.1 (fun _ : Fin k => normalVec f p.1 p.2) a) (z, c) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) a).contDiff.contDiffAt.comp
        _ hval
    exact hc_a.mul hv_a
  exact hsum

lemma fderiv_normalVec_v {m : ℕ} {f : (Fin m → ℂ) → (Fin 2 → ℂ)} {U : Set (Fin m → ℂ)}
    (hf : AnalyticOnNhd ℂ f U) {z : Fin m → ℂ} (hz : z ∈ U) {c : Fin 2 → ℂ}
    (htan : fderiv ℂ f z (normalVec f z c) = c) (hcont : GraphContactAt f z c)
    {k : ℕ} (hk : 2 ≤ k)
    (hzeros : ∀ j : ℕ, 2 ≤ j → j < k →
      iteratedFDeriv ℂ j f z (fun _ => normalVec f z c) = 0) :
    fderiv ℂ (fun p : (Fin m → ℂ) × (Fin 2 → ℂ) => normalVec f p.1 p.2) (z, c)
      (normalVec f z c, 0) = 0 := by
  let v := normalVec f z c
  have hfz_cd : ContDiffAt ℂ ω f z := (hf z hz).contDiffAt
  have hfderiv : DifferentiableAt ℂ (fderiv ℂ f) z :=
    (hfz_cd.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hv_diff : DifferentiableAt ℂ (fun p : (Fin m → ℂ) × (Fin 2 → ℂ) => normalVec f p.1 p.2) (z, c) :=
    (contDiffAt_normalVec hfz_cd c).differentiableAt omega_ne_zero
  ext j
  have hcomp_deriv : fderiv ℂ (fun p : (Fin m → ℂ) × (Fin 2 → ℂ) => normalVec f p.1 p.2) (z, c)
      (v, 0) j =
      fderiv ℂ (fun p : (Fin m → ℂ) × (Fin 2 → ℂ) => normalVec f p.1 p.2 j) (z, c) (v, 0) := by
    let proj : (Fin m → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j
    have hc := (proj.hasFDerivAt.comp (z, c) hv_diff.hasFDerivAt).fderiv
    exact (congr_arg (fun L : ((Fin m → ℂ) × (Fin 2 → ℂ)) →L[ℂ] ℂ => L (v, 0)) hc).symm
  rw [hcomp_deriv]
  have hj_deriv : HasFDerivAt (fun p : (Fin m → ℂ) × (Fin 2 → ℂ) => normalVec f p.1 p.2 j)
      (- ∑ a : Fin 2,
        ((fderiv ℂ f z (Pi.single j 1) a) •
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) a).comp
            (ContinuousLinearMap.snd ℂ (Fin m → ℂ) (Fin 2 → ℂ))) +
         (c a) •
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) a).comp
            ((ContinuousLinearMap.apply ℂ (Fin 2 → ℂ) (Pi.single j 1)).comp
              ((fderiv ℂ (fderiv ℂ f) z).comp (ContinuousLinearMap.fst ℂ (Fin m → ℂ) (Fin 2 → ℂ)))))))
      (z, c) := by
    have hsum : (fun p : (Fin m → ℂ) × (Fin 2 → ℂ) => normalVec f p.1 p.2 j) =
        fun p => - ∑ a : Fin 2, p.2 a * fderiv ℂ f p.1 (Pi.single j 1) a := by
      ext p; simp [normalVec, cdotC]
    rw [hsum]
    refine HasFDerivAt.neg (HasFDerivAt.fun_sum fun a _ => ?_)
    have hc_a : HasFDerivAt (fun p : (Fin m → ℂ) × (Fin 2 → ℂ) => p.2 a)
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) a).comp
          (ContinuousLinearMap.snd ℂ (Fin m → ℂ) (Fin 2 → ℂ))) (z, c) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) a).hasFDerivAt.comp (z, c)
        hasFDerivAt_snd
    have hfst : HasFDerivAt (Prod.fst : (Fin m → ℂ) × (Fin 2 → ℂ) → Fin m → ℂ)
        (ContinuousLinearMap.fst ℂ (Fin m → ℂ) (Fin 2 → ℂ)) (z, c) := hasFDerivAt_fst
    have hdf_fst : HasFDerivAt (fun p : (Fin m → ℂ) × (Fin 2 → ℂ) => fderiv ℂ f p.1)
        ((fderiv ℂ (fderiv ℂ f) z).comp (ContinuousLinearMap.fst ℂ (Fin m → ℂ) (Fin 2 → ℂ))) (z, c) :=
      hfderiv.hasFDerivAt.comp (z, c) hfst
    let app : ((Fin m → ℂ) →L[ℂ] (Fin 2 → ℂ)) →L[ℂ] (Fin 2 → ℂ) :=
      ContinuousLinearMap.apply ℂ (Fin 2 → ℂ) (Pi.single j 1)
    have happ : HasFDerivAt (fun p : (Fin m → ℂ) × (Fin 2 → ℂ) => fderiv ℂ f p.1 (Pi.single j 1))
        (app.comp ((fderiv ℂ (fderiv ℂ f) z).comp (ContinuousLinearMap.fst ℂ (Fin m → ℂ) (Fin 2 → ℂ)))) (z, c) :=
      app.hasFDerivAt.comp (z, c) hdf_fst
    have hf_a : HasFDerivAt (fun p : (Fin m → ℂ) × (Fin 2 → ℂ) =>
        fderiv ℂ f p.1 (Pi.single j 1) a)
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) a).comp
          ((ContinuousLinearMap.apply ℂ (Fin 2 → ℂ) (Pi.single j 1)).comp
            ((fderiv ℂ (fderiv ℂ f) z).comp (ContinuousLinearMap.fst ℂ (Fin m → ℂ) (Fin 2 → ℂ)))))
        (z, c) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) a).hasFDerivAt.comp (z, c) happ
    rw [add_comm]
    exact hc_a.mul hf_a
  rw [hj_deriv.fderiv]
  simp only [neg_apply, FunLike.coe_sum, Finset.sum_apply,
    add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul, Pi.zero_apply, mul_zero, zero_add]
  have hit2 : fderiv ℂ (fderiv ℂ f) z v (Pi.single j 1) =
      iteratedFDeriv ℂ 2 f z (Function.update (fun _ : Fin 2 => v) 1 (Pi.single j 1)) := by
    rw [iteratedFDeriv_two_apply]
    simp
  have hmix := contact_mixed_terms hf hz htan hcont hk hzeros (Pi.single j 1) 2 le_rfl hk 1
  change - ∑ a : Fin 2, c a * fderiv ℂ (fderiv ℂ f) z v (Pi.single j 1) a = 0
  rw [hit2]
  have hsum_zero : ∑ a : Fin 2, c a *
      iteratedFDeriv ℂ 2 f z (Function.update (fun _ : Fin 2 => v) 1 (Pi.single j 1)) a = 0 := hmix
  simp [hsum_zero]

lemma fderiv_etaGraph_v {m : ℕ} {f : (Fin m → ℂ) → (Fin 2 → ℂ)} {U : Set (Fin m → ℂ)}
    (hf : AnalyticOnNhd ℂ f U) {z : Fin m → ℂ} (hz : z ∈ U) {c : Fin 2 → ℂ}
    (htan : fderiv ℂ f z (normalVec f z c) = c) (hcont : GraphContactAt f z c)
    {k : ℕ} (hk : 2 ≤ k)
    (hzeros : ∀ j : ℕ, 2 ≤ j → j < k →
      iteratedFDeriv ℂ j f z (fun _ => normalVec f z c) = 0) :
    fderiv ℂ (fun p : (Fin m → ℂ) × (Fin 2 → ℂ) => etaGraph f p.1 p.2) (z, c)
      (normalVec f z c, 0) = 0 := by
  have hfz_cd : ContDiffAt ℂ ω f z := (hf z hz).contDiffAt
  have hv_diff : DifferentiableAt ℂ (fun p : (Fin m → ℂ) × (Fin 2 → ℂ) => normalVec f p.1 p.2) (z, c) :=
    (contDiffAt_normalVec hfz_cd c).differentiableAt omega_ne_zero
  have hd : HasFDerivAt (fun p : (Fin m → ℂ) × (Fin 2 → ℂ) => etaGraph f p.1 p.2)
      ((joinCLE m).toContinuousLinearMap.comp
        ((fderiv ℂ (fun p : (Fin m → ℂ) × (Fin 2 → ℂ) => normalVec f p.1 p.2) (z, c)).prod
          (ContinuousLinearMap.snd ℂ (Fin m → ℂ) (Fin 2 → ℂ))))
      (z, c) := by
    have hd0 := (joinCLE m).hasFDerivAt.comp (z, c) (hv_diff.hasFDerivAt.prodMk hasFDerivAt_snd)
    exact hd0
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearEquiv.coe_coe, joinCLE_apply]
  rw [fderiv_normalVec_v hf hz htan hcont hk hzeros]
  ext i
  induction i using Fin.addCases <;> simp

lemma fderiv_graphContactPoly_c_and_v {m : ℕ} {f : (Fin m → ℂ) → (Fin 2 → ℂ)}
    {U : Set (Fin m → ℂ)} (hf : AnalyticOnNhd ℂ f U) {z : Fin m → ℂ} (hz : z ∈ U)
    {c : Fin 2 → ℂ} (htan : fderiv ℂ f z (normalVec f z c) = c) (hcont : GraphContactAt f z c)
    {k : ℕ} (hk : 2 ≤ k)
    (hzeros : ∀ j : ℕ, 2 ≤ j → j < k →
      iteratedFDeriv ℂ j f z (fun _ => normalVec f z c) = 0) :
    (∀ h : Fin 2 → ℂ, fderiv ℂ (graphContactPoly f k) (z, c) (0, h) =
      cdotC h (iteratedFDeriv ℂ k f z (fun _ => normalVec f z c))) ∧
    fderiv ℂ (graphContactPoly f k) (z, c) (normalVec f z c, 0) = 0 := by
  let v := normalVec f z c
  have hfz_cd : ContDiffAt ℂ ω f z := (hf z hz).contDiffAt
  have hit_diff : DifferentiableAt ℂ (iteratedFDeriv ℂ k f) z :=
    hfz_cd.differentiableAt_iteratedFDeriv (by simp)
  have hv_diff : DifferentiableAt ℂ (fun p : (Fin m → ℂ) × (Fin 2 → ℂ) => normalVec f p.1 p.2) (z, c) :=
    (contDiffAt_normalVec hfz_cd c).differentiableAt omega_ne_zero
  let M_fun : ((Fin m → ℂ) × (Fin 2 → ℂ)) →
      ContinuousMultilinearMap ℂ (fun _ : Fin k => Fin m → ℂ) (Fin 2 → ℂ) :=
    fun p => iteratedFDeriv ℂ k f p.1
  let v_fun : ((Fin m → ℂ) × (Fin 2 → ℂ)) → (Fin m → ℂ) := fun p => normalVec f p.1 p.2
  have hM_fd : HasFDerivAt M_fun
      ((fderiv ℂ (iteratedFDeriv ℂ k f) z).comp (ContinuousLinearMap.fst ℂ (Fin m → ℂ) (Fin 2 → ℂ)))
      (z, c) :=
    hit_diff.hasFDerivAt.comp (z, c) (hasFDerivAt_fst (𝕜 := ℂ) (E := Fin m → ℂ) (F := Fin 2 → ℂ))
  have hv_fd : ∀ _i : Fin k, HasFDerivAt v_fun
      (fderiv ℂ v_fun (z, c)) (z, c) := fun _ => hv_diff.hasFDerivAt
  have hval_fd := hM_fd.continuousMultilinearMap_apply hv_fd
  let val_fun : ((Fin m → ℂ) × (Fin 2 → ℂ)) → (Fin 2 → ℂ) :=
    fun p => M_fun p (fun _ => v_fun p)
  have hB_fd : HasFDerivAt (graphContactPoly f k)
      (∑ a : Fin 2,
        ((val_fun (z, c) a) •
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) a).comp
            (ContinuousLinearMap.snd ℂ (Fin m → ℂ) (Fin 2 → ℂ))) +
         (c a) •
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) a).comp
            (fderiv ℂ val_fun (z, c)))))
      (z, c) := by
    have hsum : graphContactPoly f k =
        fun p : (Fin m → ℂ) × (Fin 2 → ℂ) => ∑ a : Fin 2, p.2 a * val_fun p a := by
      ext p; simp [graphContactPoly, cdotC, val_fun, M_fun, v_fun]
    rw [hsum]
    refine HasFDerivAt.fun_sum fun a _ => ?_
    have hc_a : HasFDerivAt (fun p : (Fin m → ℂ) × (Fin 2 → ℂ) => p.2 a)
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) a).comp
          (ContinuousLinearMap.snd ℂ (Fin m → ℂ) (Fin 2 → ℂ))) (z, c) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) a).hasFDerivAt.comp (z, c)
        (hasFDerivAt_snd (𝕜 := ℂ) (E := Fin m → ℂ) (F := Fin 2 → ℂ))
    have hval_a : HasFDerivAt (fun p => val_fun p a)
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) a).comp
          (fderiv ℂ val_fun (z, c))) (z, c) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) a).hasFDerivAt.comp (z, c)
        hval_fd.differentiableAt.hasFDerivAt
    rw [add_comm]
    exact hc_a.mul hval_a
  have hval_fderiv := hval_fd.fderiv
  constructor
  · intro h
    rw [hB_fd.fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply,
      smul_eq_mul]
    rw [hval_fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      FunLike.coe_sum, Finset.sum_apply, map_zero, zero_add, Finset.sum_add_distrib]
    have h1 : (∑ a : Fin 2, val_fun (z, c) a * h a) =
        cdotC h (iteratedFDeriv ℂ k f z (fun _ => v)) := by
      simp [cdotC, val_fun, M_fun, v_fun, v, mul_comm]
    have h2 : (∑ a : Fin 2, c a *
        ∑ i : Fin k, (M_fun (z, c)).toContinuousLinearMap (fun _ => v_fun (z, c)) i
          (fderiv ℂ v_fun (z, c) (0, h)) a) = 0 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hterm := contact_mixed_terms hf hz htan hcont hk hzeros
        (fderiv ℂ v_fun (z, c) (0, h)) k hk le_rfl i
      simpa [M_fun, v_fun, v, cdotC, ContinuousMultilinearMap.toContinuousLinearMap_apply] using hterm
    rw [h1, h2, add_zero]
  · rw [hB_fd.fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply,
      Pi.zero_apply, smul_eq_mul, mul_zero, zero_add]
    rw [hval_fderiv]
    simp only [add_apply, Pi.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousMultilinearMap.apply_apply, FunLike.coe_sum, Finset.sum_apply]
    have hpure := (contact_pure_terms hf hz htan hcont hk hzeros).2
    have h1 : (∑ a : Fin 2, c a *
        ((fderiv ℂ (iteratedFDeriv ℂ k f) z v) (fun _ => v_fun (z, c)) a)) = 0 := by
      have hid : fderiv ℂ (iteratedFDeriv ℂ k f) z v (fun _ => v_fun (z, c)) =
          iteratedFDeriv ℂ (k + 1) f z (fun _ => v) := by
        rw [iteratedFDeriv_succ_apply_left]
        congr 1
      rw [hid]
      exact hpure
    have h2 : (∑ a : Fin 2, c a *
        ∑ i : Fin k, (M_fun (z, c)).toContinuousLinearMap (fun _ => v_fun (z, c)) i
          (fderiv ℂ v_fun (z, c) (v, 0)) a) = 0 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hterm := contact_mixed_terms hf hz htan hcont hk hzeros
        (fderiv ℂ v_fun (z, c) (v, 0)) k hk le_rfl i
      simpa [M_fun, v_fun, v, cdotC, ContinuousMultilinearMap.toContinuousLinearMap_apply] using hterm
    simp only [mul_add, Finset.sum_add_distrib]
    rw [h1, h2, add_zero]

end GraphContactPoly

section LemmaGraph

/-- The set of pairs `(z, c) ∈ U × ℂ²` satisfying the hypotheses of Lemma 3.1 (`lem:graph`):
nonvanishing `η(z, c) ≠ 0`, tangency `Df(z) v(z, c) = c`, the contact order condition
`GraphContactAt f z c`, and no germ of the complex line `Y(z) + ℂ η(z, c)` in the graph. -/
def CurvedGraphValidSet {m : ℕ} (U : Set (Fin m → ℂ))
    (f : (Fin m → ℂ) → (Fin 2 → ℂ)) : Set ((Fin m → ℂ) × (Fin 2 → ℂ)) :=
  {p | p.1 ∈ U ∧ etaGraph f p.1 p.2 ≠ 0 ∧
    fderiv ℂ f p.1 (normalVec f p.1 p.2) = p.2 ∧
    GraphContactAt f p.1 p.2 ∧
    ¬ ∀ᶠ s in 𝓝 (0 : ℂ), graphMap f p.1 + s • etaGraph f p.1 p.2 ∈ graphMap f '' U}

private def sliceSet {m : ℕ} (U : Set (Fin m → ℂ)) (f : (Fin m → ℂ) → (Fin 2 → ℂ))
    (k : ℕ) (a₀ : Fin 2) : Set ((Fin m → ℂ) × (Fin 2 → ℂ)) :=
  {p | p ∈ CurvedGraphValidSet U f ∧ 2 ≤ k ∧
    (∀ j : ℕ, 2 ≤ j → j < k →
      iteratedFDeriv ℂ j f p.1 (fun _ => normalVec f p.1 p.2) = 0) ∧
    iteratedFDeriv ℂ k f p.1 (fun _ => normalVec f p.1 p.2) a₀ ≠ 0}

private lemma curvedGraphValidSet_subset_iUnion {m : ℕ} {U : Set (Fin m → ℂ)}
    (hU : IsOpen U) {f : (Fin m → ℂ) → (Fin 2 → ℂ)} (hf : AnalyticOnNhd ℂ f U) :
    CurvedGraphValidSet U f ⊆ ⋃ (k : ℕ) (a₀ : Fin 2), sliceSet U f k a₀ := by
  rintro ⟨z, c⟩ ⟨hz, hη, htan, hcont, hnoline⟩
  obtain ⟨k, hk2, hzeros, hEk⟩ := exists_least_order_departure hU hf hz htan hnoline
  have ha₀ : ∃ a₀ : Fin 2, iteratedFDeriv ℂ k f z (fun _ => normalVec f z c) a₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hEk
    ext a
    exact hall a
  obtain ⟨a₀, ha₀_ne⟩ := ha₀
  exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨a₀, ⟨hz, hη, htan, hcont, hnoline⟩, hk2, hzeros, ha₀_ne⟩⟩

private lemma sliceSet_local_cover {m : ℕ} {U : Set (Fin m → ℂ)}
    (hU : IsOpen U) {f : (Fin m → ℂ) → (Fin 2 → ℂ)} (hf : AnalyticOnNhd ℂ f U)
    {k : ℕ} {a₀ : Fin 2} {p₀ : (Fin m → ℂ) × (Fin 2 → ℂ)}
    (hp₀ : p₀ ∈ sliceSet U f k a₀) :
    ∃ W : Set ((Fin m → ℂ) × (Fin 2 → ℂ)), IsOpen W ∧ p₀ ∈ W ∧
      volume ((fun q : ((Fin m → ℂ) × (Fin 2 → ℂ)) × ℂ =>
        centerMap f q.1.1 q.1.2 q.2) '' ((sliceSet U f k a₀ ∩ W) ×ˢ univ)) = 0 := by
  rcases hp₀ with ⟨⟨hz₀, _hη₀, htan₀, hcont₀, _hnoline₀⟩, hk2, hzeros₀, hEk₀⟩
  let z₀ := p₀.1
  let c₀ := p₀.2
  let a₁ : Fin 2 := if a₀ = 0 then 1 else 0
  let G : ((Fin m → ℂ) × ℂ) × ℂ → ℂ := fun q =>
    graphContactPoly f k (q.1.1, split2CLE a₀ (q.1.2, q.2))
  let u₀ : ((Fin m → ℂ) × ℂ) × ℂ := ((z₀, c₀ a₁), c₀ a₀)
  have heq_split : ∀ (z' : Fin m → ℂ) (c' : Fin 2 → ℂ),
      (z', split2CLE a₀ (c' a₁, c' a₀)) = (z', c') := fun z' c' =>
    Prod.ext rfl (by ext a; fin_cases a₀ <;> fin_cases a <;> simp [a₁, split2CLE])
  have heq_p₀ : (z₀, split2CLE a₀ (c₀ a₁, c₀ a₀)) = (z₀, c₀) := heq_split z₀ c₀
  have hG_cd : ContDiffAt ℂ ω G u₀ := by
    have hB := contDiffAt_graphContactPoly (hf z₀ hz₀).contDiffAt k c₀
    let mapG : (((Fin m → ℂ) × ℂ) × ℂ) → ((Fin m → ℂ) × (Fin 2 → ℂ)) :=
      fun q => (q.1.1, split2CLE a₀ (q.1.2, q.2))
    have hmap_cd : ContDiffAt ℂ ω mapG u₀ := by
      have h1 : ContDiffAt ℂ ω (fun q : ((Fin m → ℂ) × ℂ) × ℂ => q.1.1) u₀ :=
        contDiffAt_fst.comp u₀ contDiffAt_fst
      have h2 : ContDiffAt ℂ ω (fun q : ((Fin m → ℂ) × ℂ) × ℂ => (q.1.2, q.2)) u₀ :=
        (contDiffAt_snd.comp u₀ contDiffAt_fst).prodMk contDiffAt_snd
      exact h1.prodMk ((split2CLE a₀).contDiff.contDiffAt.comp u₀ h2)
    have hmap_u₀ : mapG u₀ = (z₀, c₀) := heq_p₀
    rw [← hmap_u₀] at hB
    exact hB.comp u₀ hmap_cd
  have hderiv_pack := fderiv_graphContactPoly_c_and_v hf hz₀ htan₀ hcont₀ hk2 hzeros₀
  have hG_deriv_w : fderiv ℂ G u₀ (0, 1) =
      iteratedFDeriv ℂ k f z₀ (fun _ => normalVec f z₀ c₀) a₀ := by
    let mapG_CLM : (((Fin m → ℂ) × ℂ) × ℂ) →L[ℂ] ((Fin m → ℂ) × (Fin 2 → ℂ)) :=
      ContinuousLinearMap.prod
        ((ContinuousLinearMap.fst ℂ (Fin m → ℂ) ℂ).comp (ContinuousLinearMap.fst ℂ _ _))
        ((split2CLE a₀ : (ℂ × ℂ) →L[ℂ] (Fin 2 → ℂ)).comp
          (ContinuousLinearMap.prod
            ((ContinuousLinearMap.snd ℂ (Fin m → ℂ) ℂ).comp (ContinuousLinearMap.fst ℂ _ _))
            (ContinuousLinearMap.snd ℂ ((Fin m → ℂ) × ℂ) ℂ)))
    have hB_diff : DifferentiableAt ℂ (graphContactPoly f k) (z₀, c₀) :=
      (contDiffAt_graphContactPoly (hf z₀ hz₀).contDiffAt k c₀).differentiableAt omega_ne_zero
    have hB_fd : HasFDerivAt (graphContactPoly f k)
        (fderiv ℂ (graphContactPoly f k) (z₀, c₀)) (mapG_CLM u₀) := by
      simpa [mapG_CLM, u₀, heq_p₀] using hB_diff.hasFDerivAt
    have hG_fd : HasFDerivAt G ((fderiv ℂ (graphContactPoly f k) (z₀, c₀)).comp mapG_CLM) u₀ :=
      hB_fd.comp u₀ mapG_CLM.hasFDerivAt
    rw [hG_fd.fderiv]
    have hmap01 : mapG_CLM (0, 1) = (0, Pi.single a₀ (1 : ℂ)) := by
      simp [mapG_CLM]
    change fderiv ℂ (graphContactPoly f k) (z₀, c₀) (mapG_CLM (0, 1)) = _
    dsimp [z₀, c₀]
    rw [hmap01, hderiv_pack.1 (Pi.single a₀ 1)]
    simp [cdotC, Pi.single_apply]
  have hinv_inr : (fderiv ℂ G u₀ ∘L ContinuousLinearMap.inr ℂ ((Fin m → ℂ) × ℂ) ℂ).IsInvertible := by
    let α := fderiv ℂ G u₀ (0, 1)
    have hα : α ≠ 0 := by dsimp [α]; rw [hG_deriv_w]; exact hEk₀
    let e : ℂ ≃L[ℂ] ℂ := LinearEquiv.toContinuousLinearEquiv
      { toFun := fun w => w * α
        invFun := fun y => y / α
        left_inv := fun w => mul_div_cancel_right₀ w hα
        right_inv := fun y => div_mul_cancel₀ y hα
        map_add' := fun w₁ w₂ => add_mul w₁ w₂ α
        map_smul' := fun r w => by simp [smul_eq_mul, mul_assoc] }
    refine ⟨e, ?_⟩
    ext
    simp [e, α]
  let φ : (Fin m → ℂ) × ℂ → ℂ := hG_cd.implicitFunction omega_ne_zero hinv_inr
  have hφ_cd : ContDiffAt ℂ ω φ (z₀, c₀ a₁) :=
    hG_cd.contDiffAt_implicitFunction omega_ne_zero hinv_inr
  have hφ_zero : ∀ᶠ x in 𝓝 (z₀, c₀ a₁), G (x, φ x) = G u₀ :=
    hG_cd.eventually_apply_implicitFunction omega_ne_zero hinv_inr
  have hGu₀_zero : G u₀ = 0 := by
    change graphContactPoly f k (z₀, split2CLE a₀ (c₀ a₁, c₀ a₀)) = 0
    rw [heq_p₀]
    exact (contact_pure_terms hf hz₀ htan₀ hcont₀ hk2 hzeros₀).1
  rw [hGu₀_zero] at hφ_zero
  have hφ_iff : ∀ᶠ v in 𝓝 u₀, G v = 0 ↔ φ v.1 = v.2 := by
    simpa [hGu₀_zero] using hG_cd.eventually_apply_eq_iff_implicitFunction omega_ne_zero hinv_inr
  have hφ_cd_ev : ∀ᶠ x in 𝓝 (z₀, c₀ a₁), ContDiffAt ℂ ω φ x := contDiffAt_eventually hφ_cd
  have hφ_zero_ev : ∀ᶠ x in 𝓝 (z₀, c₀ a₁), ∀ᶠ y in 𝓝 x, G (y, φ y) = 0 :=
    hφ_zero.eventually_nhds
  let proj1 : ((Fin m → ℂ) × (Fin 2 → ℂ)) → ((Fin m → ℂ) × ℂ) := fun p => (p.1, p.2 a₁)
  let projU : ((Fin m → ℂ) × (Fin 2 → ℂ)) → (((Fin m → ℂ) × ℂ) × ℂ) :=
    fun p => ((p.1, p.2 a₁), p.2 a₀)
  have hproj1_cont : Continuous proj1 := by fun_prop
  have hprojU_cont : Continuous projU := by fun_prop
  have hev_p : ∀ᶠ p in 𝓝 p₀,
      p.1 ∈ U ∧ ContDiffAt ℂ ω φ (proj1 p) ∧ (∀ᶠ y in 𝓝 (proj1 p), G (y, φ y) = 0) ∧
        (G (projU p) = 0 ↔ φ (proj1 p) = p.2 a₀) := by
    have h1 : ∀ᶠ p in 𝓝 p₀, p.1 ∈ U :=
      continuous_fst.continuousAt.tendsto.eventually (hU.mem_nhds hz₀)
    have h2 : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℂ ω φ (proj1 p) :=
      hproj1_cont.continuousAt.tendsto.eventually (by simpa [proj1] using hφ_cd_ev)
    have h3 : ∀ᶠ p in 𝓝 p₀, ∀ᶠ y in 𝓝 (proj1 p), G (y, φ y) = 0 :=
      hproj1_cont.continuousAt.tendsto.eventually hφ_zero_ev
    have h4 : ∀ᶠ p in 𝓝 p₀, (G (projU p) = 0 ↔ φ (proj1 p) = p.2 a₀) :=
      hprojU_cont.continuousAt.tendsto.eventually (by simpa [projU, proj1, u₀] using hφ_iff)
    exact h1.and (h2.and (h3.and h4))
  obtain ⟨W, hW_sub, hW_open, hp₀_W⟩ := _root_.eventually_nhds_iff.mp hev_p
  refine ⟨W, hW_open, hp₀_W, ?_⟩
  let Φ : ((Fin m → ℂ) × ℂ × ℂ) → (Fin (m + 2) → ℂ) := fun q =>
    centerMap f q.1 (split2CLE a₀ (q.2.1, φ (q.1, q.2.1))) q.2.2
  let C_set : Set ((Fin m → ℂ) × ℂ × ℂ) :=
    {q | ∃ p ∈ sliceSet U f k a₀ ∩ W, q = (p.1, p.2 a₁, q.2.2)}
  have himg_sub : (fun q : ((Fin m → ℂ) × (Fin 2 → ℂ)) × ℂ => centerMap f q.1.1 q.1.2 q.2) ''
      ((sliceSet U f k a₀ ∩ W) ×ˢ univ) ⊆ Φ '' C_set := by
    rintro y ⟨⟨⟨z, c⟩, t⟩, ⟨hp_mem, _⟩, rfl⟩
    refine ⟨(z, c a₁, t), ⟨(z, c), hp_mem, rfl⟩, ?_⟩
    have hpW := hW_sub (z, c) hp_mem.2
    have hB0 : G (projU (z, c)) = 0 := by
      rcases hp_mem.1 with ⟨⟨hz, _, htan, hcont, _⟩, hk2', hzeros', _⟩
      change graphContactPoly f k (z, split2CLE a₀ (c a₁, c a₀)) = 0
      rw [heq_split z c]
      exact (contact_pure_terms hf hz htan hcont hk2' hzeros').1
    have hφ_eq : φ (z, c a₁) = c a₀ := hpW.2.2.2.mp hB0
    have hsplit : split2CLE a₀ (c a₁, φ (z, c a₁)) = c := by
      rw [hφ_eq]
      ext a
      fin_cases a₀ <;> fin_cases a <;> simp [a₁, split2CLE]
    simp only [Φ, hsplit]
  refine measure_mono_null himg_sub ?_
  refine sard_equal_dim_equiv_eq_zero volume (joinRealCLE m) ?_ ?_
  · rintro ⟨z, _ζ, t⟩ ⟨⟨_z', c'⟩, ⟨⟨⟨hz, _hη, htan, hcont, _hnoline⟩, hk2', hzeros', _hEk'⟩, hpW_mem⟩, hq_eq⟩
    simp only [Prod.mk.injEq] at hq_eq
    rcases hq_eq with ⟨rfl, rfl, _⟩
    have hpW := hW_sub (z, c') hpW_mem
    have hfz_cd : ContDiffAt ℂ ω f z := (hf z hz).contDiffAt
    have hφ_diff : DifferentiableAt ℝ φ (z, c' a₁) :=
      (hpW.2.1.differentiableAt omega_ne_zero).restrictScalars ℝ
    have hf_diff : DifferentiableAt ℝ f z :=
      (hfz_cd.differentiableAt omega_ne_zero).restrictScalars ℝ
    have hB0 : G (projU (z, c')) = 0 := by
      change graphContactPoly f k (z, split2CLE a₀ (c' a₁, c' a₀)) = 0
      rw [heq_split z c']
      exact (contact_pure_terms hf hz htan hcont hk2' hzeros').1
    have hφ_eq : φ (z, c' a₁) = c' a₀ := hpW.2.2.2.mp hB0
    have hsplit : split2CLE a₀ (c' a₁, φ (z, c' a₁)) = c' := by
      rw [hφ_eq]; ext a; fin_cases a₀ <;> fin_cases a <;> simp [a₁, split2CLE]
    have hη_diff : DifferentiableAt ℝ (fun p : (Fin m → ℂ) × (Fin 2 → ℂ) => etaGraph f p.1 p.2) (z, c') :=
      ((contDiffAt_etaGraph hfz_cd c').differentiableAt omega_ne_zero).restrictScalars ℝ
    let ι : ((Fin m → ℂ) × ℂ) → ((Fin m → ℂ) × (Fin 2 → ℂ)) :=
      fun x => (x.1, split2CLE a₀ (x.2, φ x))
    have hι_diff : DifferentiableAt ℝ ι (z, c' a₁) := by
      have h1 : DifferentiableAt ℝ (fun x : (Fin m → ℂ) × ℂ => x.1) (z, c' a₁) := differentiableAt_fst
      have h2 : DifferentiableAt ℝ (fun x : (Fin m → ℂ) × ℂ => (x.2, φ x)) (z, c' a₁) :=
        differentiableAt_snd.prodMk hφ_diff
      exact h1.prodMk (((split2CLE a₀).toContinuousLinearMap.restrictScalars ℝ).differentiableAt.comp _ h2)
    have hι_val : ι (z, c' a₁) = (z, c') := by simp [ι, hsplit]
    have hηι_diff : DifferentiableAt ℝ (fun q : (Fin m → ℂ) × ℂ × ℂ =>
        etaGraph f (ι (q.1, q.2.1)).1 (ι (q.1, q.2.1)).2) (z, c' a₁, t) := by
      have hη_at : DifferentiableAt ℝ (fun p : (Fin m → ℂ) × (Fin 2 → ℂ) => etaGraph f p.1 p.2)
          (ι (z, c' a₁)) := by rw [hι_val]; exact hη_diff
      have hη_ι : DifferentiableAt ℝ (fun x : (Fin m → ℂ) × ℂ =>
          etaGraph f (ι x).1 (ι x).2) (z, c' a₁) :=
        hη_at.comp (z, c' a₁) hι_diff
      have hproj : DifferentiableAt ℝ (fun q : (Fin m → ℂ) × ℂ × ℂ => (q.1, q.2.1)) (z, c' a₁, t) :=
        differentiableAt_fst.prodMk (differentiableAt_fst.comp (z, c' a₁, t) differentiableAt_snd)
      exact hη_ι.comp (z, c' a₁, t) hproj
    have hY_diff : DifferentiableAt ℝ (fun q : (Fin m → ℂ) × ℂ × ℂ => graphMap f q.1) (z, c' a₁, t) := by
      have h1 : DifferentiableAt ℝ (fun q : (Fin m → ℂ) × ℂ × ℂ => (q.1, f q.1)) (z, c' a₁, t) :=
        differentiableAt_fst.prodMk (hf_diff.comp _ differentiableAt_fst)
      exact ((joinCLE m).toContinuousLinearMap.restrictScalars ℝ).differentiableAt.comp _ h1
    have hstar_diff : DifferentiableAt ℝ (fun q : (Fin m → ℂ) × ℂ × ℂ =>
        fun i => star (etaGraph f (ι (q.1, q.2.1)).1 (ι (q.1, q.2.1)).2 i) / 2) (z, c' a₁, t) := by
      have heq : (fun q : (Fin m → ℂ) × ℂ × ℂ =>
          fun i => star (etaGraph f (ι (q.1, q.2.1)).1 (ι (q.1, q.2.1)).2 i) / 2) =
          fun q => (2⁻¹ : ℝ) • star (etaGraph f (ι (q.1, q.2.1)).1 (ι (q.1, q.2.1)).2) := by
        ext q i
        simp [div_eq_mul_inv, Complex.real_smul, mul_comm]
      rw [heq]
      exact (((starL' ℝ : (Fin (m + 2) → ℂ) ≃L[ℝ] (Fin (m + 2) → ℂ)).toContinuousLinearMap).differentiableAt.comp
        _ hηι_diff).const_smul (2⁻¹ : ℝ)
    have hsmul_diff : DifferentiableAt ℝ (fun q : (Fin m → ℂ) × ℂ × ℂ =>
        q.2.2 • etaGraph f (ι (q.1, q.2.1)).1 (ι (q.1, q.2.1)).2) (z, c' a₁, t) := by
      have ht_diff : DifferentiableAt ℝ (fun q : (Fin m → ℂ) × ℂ × ℂ => q.2.2) (z, c' a₁, t) :=
        differentiableAt_snd.comp _ differentiableAt_snd
      exact ht_diff.smul hηι_diff
    have hΦ_eq : Φ = fun q =>
        graphMap f q.1 - (fun i => star (etaGraph f (ι (q.1, q.2.1)).1 (ι (q.1, q.2.1)).2 i) / 2) -
          q.2.2 • etaGraph f (ι (q.1, q.2.1)).1 (ι (q.1, q.2.1)).2 := rfl
    rw [hΦ_eq]
    exact (hY_diff.sub hstar_diff).sub hsmul_diff
  · rintro ⟨z, _ζ, t⟩ ⟨⟨_z', c'⟩, ⟨⟨⟨hz, _hη, htan, hcont, _hnoline⟩, hk2', hzeros', hEk'⟩, hpW_mem⟩, hq_eq⟩
    simp only [Prod.mk.injEq] at hq_eq
    rcases hq_eq with ⟨rfl, rfl, _⟩
    let v := normalVec f z c'
    refine ⟨(v, 0, 1), by simp, ?_⟩
    have hpW := hW_sub (z, c') hpW_mem
    have hfz_cd : ContDiffAt ℂ ω f z := (hf z hz).contDiffAt
    have hB0 : G (projU (z, c')) = 0 := by
      change graphContactPoly f k (z, split2CLE a₀ (c' a₁, c' a₀)) = 0
      rw [heq_split z c']
      exact (contact_pure_terms hf hz htan hcont hk2' hzeros').1
    have hφ_eq : φ (z, c' a₁) = c' a₀ := hpW.2.2.2.mp hB0
    have hsplit : split2CLE a₀ (c' a₁, φ (z, c' a₁)) = c' := by
      rw [hφ_eq]; ext a; fin_cases a₀ <;> fin_cases a <;> simp [a₁, split2CLE]
    let ι : ((Fin m → ℂ) × ℂ) → ((Fin m → ℂ) × (Fin 2 → ℂ)) :=
      fun x => (x.1, split2CLE a₀ (x.2, φ x))
    have hι_val : ι (z, c' a₁) = (z, c') := by simp [ι, hsplit]
    have hφ_diffC : DifferentiableAt ℂ φ (z, c' a₁) := hpW.2.1.differentiableAt omega_ne_zero
    have hι_fdC : HasFDerivAt ι
        (ContinuousLinearMap.prod
          (ContinuousLinearMap.fst ℂ (Fin m → ℂ) ℂ)
          ((split2CLE a₀ : (ℂ × ℂ) →L[ℂ] (Fin 2 → ℂ)).comp
            (ContinuousLinearMap.prod
              (ContinuousLinearMap.snd ℂ (Fin m → ℂ) ℂ)
              (fderiv ℂ φ (z, c' a₁)))))
        (z, c' a₁) :=
      hasFDerivAt_fst.prodMk ((split2CLE a₀).hasFDerivAt.comp _ (hasFDerivAt_snd.prodMk hφ_diffC.hasFDerivAt))
    have hB_diffC : DifferentiableAt ℂ (graphContactPoly f k) (z, c') :=
      (contDiffAt_graphContactPoly hfz_cd k c').differentiableAt omega_ne_zero
    have hBι_zero : (fun x : (Fin m → ℂ) × ℂ => graphContactPoly f k (ι x)) =ᶠ[𝓝 (z, c' a₁)] 0 :=
      hpW.2.2.1
    have hBι_deriv : fderiv ℂ (fun x : (Fin m → ℂ) × ℂ => graphContactPoly f k (ι x)) (z, c' a₁) (v, 0) = 0 := by
      have hfd_zero : HasFDerivAt (fun _ : (Fin m → ℂ) × ℂ => (0 : ℂ)) 0 (z, c' a₁) :=
        hasFDerivAt_const (𝕜 := ℂ) (0 : ℂ) (z, c' a₁)
      have hfd := hfd_zero.congr_of_eventuallyEq hBι_zero
      rw [hfd.fderiv]
      simp
    have hB_fd_ι : HasFDerivAt (graphContactPoly f k)
        (fderiv ℂ (graphContactPoly f k) (z, c')) (ι (z, c' a₁)) := by
      rw [hι_val]; exact hB_diffC.hasFDerivAt
    have hcomp_Bι : HasFDerivAt (fun x : (Fin m → ℂ) × ℂ => graphContactPoly f k (ι x))
        ((fderiv ℂ (graphContactPoly f k) (z, c')).comp (fderiv ℂ ι (z, c' a₁))) (z, c' a₁) :=
      hB_fd_ι.comp (z, c' a₁) hι_fdC.differentiableAt.hasFDerivAt
    have hderiv_pack' := fderiv_graphContactPoly_c_and_v hf hz htan hcont hk2' hzeros'
    have hφ_v0 : fderiv ℂ φ (z, c' a₁) (v, 0) = 0 := by
      rw [hcomp_Bι.fderiv] at hBι_deriv
      rw [hι_fdC.fderiv] at hBι_deriv
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearEquiv.coe_coe] at hBι_deriv
      have hsplit_v : split2CLE a₀ (0, fderiv ℂ φ (z, c' a₁) (v, 0)) =
          fderiv ℂ φ (z, c' a₁) (v, 0) • Pi.single a₀ (1 : ℂ) := by
        rw [← split2CLE_zero_one a₀, ← ContinuousLinearEquiv.map_smul]
        congr 1
        simp
      have hpair_eq : (v, split2CLE a₀ (0, fderiv ℂ φ (z, c' a₁) (v, 0))) =
          (v, (0 : Fin 2 → ℂ)) + (0, fderiv ℂ φ (z, c' a₁) (v, 0) • Pi.single a₀ (1 : ℂ)) := by
        ext <;> simp [hsplit_v]
      rw [hpair_eq, map_add, hderiv_pack'.2, zero_add] at hBι_deriv
      have h0_smul : ((0 : Fin m → ℂ), fderiv ℂ φ (z, c' a₁) (v, 0) • Pi.single a₀ (1 : ℂ)) =
          fderiv ℂ φ (z, c' a₁) (v, 0) • ((0 : Fin m → ℂ), Pi.single a₀ (1 : ℂ)) := by
        ext <;> simp
      rw [h0_smul, map_smul, smul_eq_mul, hderiv_pack'.1 (Pi.single a₀ 1)] at hBι_deriv
      have hdot_a0 : cdotC (Pi.single a₀ (1 : ℂ)) (iteratedFDeriv ℂ k f z (fun _ => v)) =
          iteratedFDeriv ℂ k f z (fun _ => v) a₀ := by
        simp [cdotC, Pi.single_apply]
      rw [hdot_a0] at hBι_deriv
      exact (mul_eq_zero.mp hBι_deriv).resolve_right hEk'
    have hι_v0_C : fderiv ℂ ι (z, c' a₁) (v, 0) = (v, 0) := by
      rw [hι_fdC.fderiv]
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, hφ_v0]
      ext <;> simp [split2CLE]
    have hι_v0_R : fderiv ℝ ι (z, c' a₁) (v, 0) = (v, 0) := by
      rw [hι_fdC.differentiableAt.fderiv_restrictScalars ℝ]
      exact hι_v0_C
    have hη_diffC : DifferentiableAt ℂ (fun p : (Fin m → ℂ) × (Fin 2 → ℂ) => etaGraph f p.1 p.2) (z, c') :=
      (contDiffAt_etaGraph hfz_cd c').differentiableAt omega_ne_zero
    have hη_v0_R : fderiv ℝ (fun p : (Fin m → ℂ) × (Fin 2 → ℂ) => etaGraph f p.1 p.2) (z, c') (v, 0) = 0 := by
      rw [hη_diffC.fderiv_restrictScalars ℝ]
      exact fderiv_etaGraph_v hf hz htan hcont hk2' hzeros'
    let η_ι : ((Fin m → ℂ) × ℂ × ℂ) → (Fin (m + 2) → ℂ) :=
      fun q => etaGraph f (ι (q.1, q.2.1)).1 (ι (q.1, q.2.1)).2
    let proj12 : ((Fin m → ℂ) × ℂ × ℂ) →L[ℝ] ((Fin m → ℂ) × ℂ) :=
      ContinuousLinearMap.prod
        (ContinuousLinearMap.fst ℝ (Fin m → ℂ) (ℂ × ℂ))
        ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ (Fin m → ℂ) (ℂ × ℂ)))
    have hηι_fd : HasFDerivAt η_ι
        ((fderiv ℝ (fun p : (Fin m → ℂ) × (Fin 2 → ℂ) => etaGraph f p.1 p.2) (z, c')).comp
          ((fderiv ℝ ι (z, c' a₁)).comp proj12))
        (z, c' a₁, t) := by
      have h1 : HasFDerivAt (fun p : (Fin m → ℂ) × (Fin 2 → ℂ) => etaGraph f p.1 p.2)
          (fderiv ℝ (fun p => etaGraph f p.1 p.2) (z, c')) (ι (z, c' a₁)) := by
        rw [hι_val]; exact (hη_diffC.restrictScalars ℝ).hasFDerivAt
      have h2 : HasFDerivAt ι (fderiv ℝ ι (z, c' a₁)) (proj12 (z, c' a₁, t)) :=
        (hι_fdC.differentiableAt.restrictScalars ℝ).hasFDerivAt
      exact (h1.comp (z, c' a₁) h2).comp (z, c' a₁, t) proj12.hasFDerivAt
    have hηι_val : η_ι (z, c' a₁, t) = etaGraph f z c' := by
      simp [η_ι, hι_val]
    have hηι_deriv_v : fderiv ℝ η_ι (z, c' a₁, t) (v, 0, 1) = 0 := by
      rw [hηι_fd.fderiv]
      simp only [ContinuousLinearMap.comp_apply, proj12, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
      rw [hι_v0_R, hη_v0_R]
    have hf_diffC : DifferentiableAt ℂ f z := hfz_cd.differentiableAt omega_ne_zero
    have hY_fd : HasFDerivAt (fun q : (Fin m → ℂ) × ℂ × ℂ => graphMap f q.1)
        (((joinCLE m).toContinuousLinearMap.restrictScalars ℝ).comp
          (ContinuousLinearMap.prod
            (ContinuousLinearMap.fst ℝ (Fin m → ℂ) (ℂ × ℂ))
            ((fderiv ℝ f z).comp (ContinuousLinearMap.fst ℝ (Fin m → ℂ) (ℂ × ℂ)))))
        (z, c' a₁, t) := by
      have h1 : HasFDerivAt (fun q : (Fin m → ℂ) × ℂ × ℂ => (q.1, f q.1))
          (ContinuousLinearMap.prod
            (ContinuousLinearMap.fst ℝ (Fin m → ℂ) (ℂ × ℂ))
            ((fderiv ℝ f z).comp (ContinuousLinearMap.fst ℝ (Fin m → ℂ) (ℂ × ℂ))))
          (z, c' a₁, t) :=
        hasFDerivAt_fst.prodMk ((hf_diffC.restrictScalars ℝ).hasFDerivAt.comp _ hasFDerivAt_fst)
      exact ((joinCLE m).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp _ h1
    have hstar_fd : HasFDerivAt (fun q : (Fin m → ℂ) × ℂ × ℂ =>
        fun i => star (η_ι q i) / 2)
        ((2⁻¹ : ℝ) • (((starL' ℝ : (Fin (m + 2) → ℂ) ≃L[ℝ] (Fin (m + 2) → ℂ)).toContinuousLinearMap).comp
          (fderiv ℝ η_ι (z, c' a₁, t))))
        (z, c' a₁, t) := by
      have heq : (fun q : (Fin m → ℂ) × ℂ × ℂ => fun i => star (η_ι q i) / 2) =
          fun q => (2⁻¹ : ℝ) • star (η_ι q) := by
        ext q i; simp [div_eq_mul_inv, Complex.real_smul, mul_comm]
      rw [heq]
      exact (((starL' ℝ : (Fin (m + 2) → ℂ) ≃L[ℝ] (Fin (m + 2) → ℂ)).toContinuousLinearMap).hasFDerivAt.comp
        _ hηι_fd.differentiableAt.hasFDerivAt).const_smul (2⁻¹ : ℝ)
    have ht_fd : HasFDerivAt (fun q : (Fin m → ℂ) × ℂ × ℂ => q.2.2)
        ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ (Fin m → ℂ) (ℂ × ℂ)))
        (z, c' a₁, t) :=
      hasFDerivAt_snd.comp _ hasFDerivAt_snd
    have hsmul_fd : HasFDerivAt (fun q : (Fin m → ℂ) × ℂ × ℂ => q.2.2 • η_ι q)
        (t • fderiv ℝ η_ι (z, c' a₁, t) +
          (((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ (Fin m → ℂ) (ℂ × ℂ))).smulRight
            (η_ι (z, c' a₁, t))))
        (z, c' a₁, t) :=
      ht_fd.smul hηι_fd.differentiableAt.hasFDerivAt
    have hΦ_fd : HasFDerivAt Φ _ (z, c' a₁, t) :=
      (hY_fd.sub hstar_fd).sub hsmul_fd
    rw [hΦ_fd.fderiv]
    simp only [sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_apply, add_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.coe_restrictScalars', joinCLE_apply]
    rw [hf_diffC.fderiv_restrictScalars ℝ]
    change Fin.append v (fderiv ℂ f z v) -
        (2⁻¹ : ℝ) • starL' ℝ (fderiv ℝ η_ι (z, c' a₁, t) (v, 0, 1)) -
        (t • fderiv ℝ η_ι (z, c' a₁, t) (v, 0, 1) + (1 : ℂ) • η_ι (z, c' a₁, t)) = 0
    rw [htan, hηι_deriv_v, map_zero, smul_zero, smul_zero, zero_add, one_smul, hηι_val]
    change etaGraph f z c' - 0 - etaGraph f z c' = 0
    simp

/-- **Lemma 3.1 (`lem:graph`)**: For a holomorphic graph `Y(z) = (z, f z)` over an open set
`U ⊂ ℂᵐ`, the set of centers `Ψ(z, c, t)` coming from pairs `(z, c) ∈ CurvedGraphValidSet U f`
and `t ∈ ℂ` has Lebesgue measure zero in `ℂ^(m+2)`. -/
theorem curvedGraph_centers_measure_zero {m : ℕ} {U : Set (Fin m → ℂ)} (hU : IsOpen U)
    {f : (Fin m → ℂ) → (Fin 2 → ℂ)} (hf : AnalyticOnNhd ℂ f U) :
    volume {a : Fin (m + 2) → ℂ | ∃ z ∈ U, ∃ c : Fin 2 → ℂ,
      (z, c) ∈ CurvedGraphValidSet U f ∧ ∃ t : ℂ, centerMap f z c t = a} = 0 := by
  let Ψ : ((Fin m → ℂ) × (Fin 2 → ℂ)) × ℂ → (Fin (m + 2) → ℂ) :=
    fun q => centerMap f q.1.1 q.1.2 q.2
  have hsub : {a : Fin (m + 2) → ℂ | ∃ z ∈ U, ∃ c : Fin 2 → ℂ,
      (z, c) ∈ CurvedGraphValidSet U f ∧ ∃ t : ℂ, centerMap f z c t = a} ⊆
      ⋃ (k : ℕ) (a₀ : Fin 2), Ψ '' (sliceSet U f k a₀ ×ˢ univ) := by
    rintro a ⟨z, _, c, hzc, t, rfl⟩
    have hmem := curvedGraphValidSet_subset_iUnion hU hf hzc
    rw [mem_iUnion] at hmem
    obtain ⟨k, hmem⟩ := hmem
    rw [mem_iUnion] at hmem
    obtain ⟨a₀, ha₀⟩ := hmem
    refine mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨a₀, ⟨((z, c), t), ⟨ha₀, mem_univ _⟩, rfl⟩⟩⟩
  refine measure_mono_null hsub ?_
  refine measure_iUnion_null fun k => measure_iUnion_null fun a₀ => ?_
  rcases eq_empty_or_nonempty (sliceSet U f k a₀) with hempty | _hne
  · simp [hempty]
  · choose W hW_open hpW hW_null using
      fun p : sliceSet U f k a₀ => sliceSet_local_cover hU hf p.2
    obtain ⟨T, hT_count, hT_eq⟩ :=
      TopologicalSpace.isOpen_iUnion_countable (fun p : sliceSet U f k a₀ => W p) hW_open
    have hcov : sliceSet U f k a₀ ⊆ ⋃ p ∈ T, sliceSet U f k a₀ ∩ W p := by
      intro p hp
      have hpU : p ∈ ⋃ q : sliceSet U f k a₀, W q := mem_iUnion.mpr ⟨⟨p, hp⟩, hpW ⟨p, hp⟩⟩
      rw [← hT_eq, mem_iUnion₂] at hpU
      obtain ⟨q, hqT, hqW⟩ := hpU
      exact mem_iUnion₂.mpr ⟨q, hqT, ⟨hp, hqW⟩⟩
    have himg : Ψ '' (sliceSet U f k a₀ ×ˢ univ) ⊆
        ⋃ p ∈ T, Ψ '' ((sliceSet U f k a₀ ∩ W p) ×ˢ univ) := by
      rintro a ⟨⟨p, t⟩, ⟨hp, ht⟩, rfl⟩
      have hp_cov := hcov hp
      rw [mem_iUnion₂] at hp_cov
      obtain ⟨q, hqT, hqmem⟩ := hp_cov
      exact mem_iUnion₂.mpr ⟨q, hqT, ⟨(p, t), ⟨hqmem, ht⟩, rfl⟩⟩
    refine measure_mono_null himg ?_
    exact (measure_biUnion_null_iff hT_count).2 fun p _ => hW_null p

/-- Permutation-covariant form of Lemma 3.1 (`lem:graph`) in dimension `n ≥ 2`:
given `σ : Equiv.Perm (Fin n)` and `hm : n - 2 + 2 = n`, if `fun i => a (e i)`
takes values `centerMap f z c t` for `(z, c) ∈ CurvedGraphValidSet U f`, then the
original centers in `Fin n → ℂ` have Lebesgue measure zero. -/
theorem curvedGraph_centers_perm_measure_zero {n : ℕ} (hn : 2 ≤ n)
    (σ : Equiv.Perm (Fin n)) {U : Set (Fin (n - 2) → ℂ)} (hU : IsOpen U)
    {f : (Fin (n - 2) → ℂ) → (Fin 2 → ℂ)} (hf : AnalyticOnNhd ℂ f U) :
    let hm : n - 2 + 2 = n := by omega
    let e : Fin (n - 2 + 2) ≃ Fin n := (finCongr hm).trans σ
    volume {a : Fin n → ℂ | ∃ z ∈ U, ∃ c : Fin 2 → ℂ,
      (z, c) ∈ CurvedGraphValidSet U f ∧ ∃ t : ℂ,
        centerMap f z c t = fun i : Fin (n - 2 + 2) => a (e i)} = 0 := by
  intro hm e
  let S₀ : Set (Fin (n - 2 + 2) → ℂ) :=
    {b | ∃ z ∈ U, ∃ c : Fin 2 → ℂ,
      (z, c) ∈ CurvedGraphValidSet U f ∧ ∃ t : ℂ, centerMap f z c t = b}
  have hS₀ : volume S₀ = 0 := curvedGraph_centers_measure_zero hU hf
  let π : (Fin n → ℂ) ≃ᵐ (Fin (n - 2 + 2) → ℂ) :=
    MeasurableEquiv.piCongrLeft (fun _ => ℂ) e.symm
  have hmp : MeasurePreserving π volume volume :=
    MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ => ℂ) e.symm
  have hpre : {a : Fin n → ℂ | ∃ z ∈ U, ∃ c : Fin 2 → ℂ,
      (z, c) ∈ CurvedGraphValidSet U f ∧ ∃ t : ℂ,
        centerMap f z c t = fun i : Fin (n - 2 + 2) => a (e i)} = π ⁻¹' S₀ := by
    ext a
    change (∃ z ∈ U, ∃ c : Fin 2 → ℂ,
        (z, c) ∈ CurvedGraphValidSet U f ∧ ∃ t : ℂ,
          centerMap f z c t = fun i : Fin (n - 2 + 2) => a (e i)) ↔
      (∃ z ∈ U, ∃ c : Fin 2 → ℂ,
        (z, c) ∈ CurvedGraphValidSet U f ∧ ∃ t : ℂ,
          centerMap f z c t = π a)
    have heq : π a = fun i : Fin (n - 2 + 2) => a (e i) := by
      ext i
      dsimp only [π]
      conv_lhs => rw [← e.symm_apply_apply i]
      rw [MeasurableEquiv.piCongrLeft_apply_apply]
    rw [heq]
  rw [hpre, hmp.measure_preimage (NullMeasurableSet.of_null hS₀)]
  exact hS₀

end LemmaGraph

end LewisContact
