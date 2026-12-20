import LewisContact.Exhaustion
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.ParametricCircleIntegral
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Lewis Conjecture — Section 4: Root Averaging, Puiseux Lifting, and Lemma 4.1 (`lem:roots`)

This file formalizes Section 4 of `lewis_complex_contact.tex`:
* Multivariable complex differentiability implies analyticity on `Fin m → ℂ`;
* The argument principle and holomorphic power sums `S_j(z)` via `circleIntegral`;
* Root mean `R(z) = (1 / d) S_1(z)` and monic root polynomial via Newton's identities;
* Puiseux lifting `s = τ^N` of the `d` root branches along any holomorphic arc `z(s)`;
* **Lemma 4.1 (`lemma_roots_contact_order`, `lemma_roots_line_germ`)**:
  transfer of the contact-order bound (`eq:contact`) and line-germ membership from `X`
  to the root-averaged graph `Y(z) = A(z, R(z))`.
-/

noncomputable section

open scoped BigOperators Topology Interval ENNReal NNReal Real
open Filter Metric Set MeasureTheory Complex

namespace LewisContact

section MultivarCauchy

private lemma isFiniteMeasure_Ioc_two_pi :
    IsFiniteMeasure (volume.restrict (Ι 0 (2 * π))) :=
  ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_uIoc, sub_zero, abs_of_pos Real.two_pi_pos]
    exact ENNReal.ofReal_lt_top⟩

attribute [local instance] isFiniteMeasure_Ioc_two_pi

private def torusMeasure (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ => volume.restrict (Ι 0 (2 * π))

private instance torusMeasure_isFinite (m : ℕ) : IsFiniteMeasure (torusMeasure m) := by
  dsimp [torusMeasure]
  infer_instance

private lemma torusMeasure_univ (m : ℕ) :
    (torusMeasure m Set.univ).toReal = (2 * π) ^ m := by
  dsimp [torusMeasure]
  rw [Measure.pi_univ]
  simp only [Finset.prod_const, Finset.card_fin, ENNReal.toReal_pow]
  have h0 : (volume.restrict (Ι 0 (2 * π)) Set.univ).toReal = 2 * π := by
    rw [Measure.restrict_apply_univ, Real.volume_uIoc, sub_zero, abs_of_pos Real.two_pi_pos,
      ENNReal.toReal_ofReal Real.two_pi_pos.le]
  rw [h0]

private lemma norm_circleMap_sub (c : ℂ) (R : ℝ) (θ : ℝ) :
    ‖circleMap c R θ - c‖ = |R| := by
  have hsub : circleMap c R θ - c = circleMap 0 R θ := by simp [circleMap]
  rw [hsub, _root_.norm_circleMap_zero]

private lemma continuous_circleKernel (c : ℂ) (R : ℝ) (w : ℂ) (hR : 0 < R) (hw : w ∈ ball c R) :
    Continuous fun θ : ℝ => deriv (circleMap c R) θ / (circleMap c R θ - w) := by
  simp_rw [deriv_circleMap]
  rw [continuous_iff_continuousAt]
  intro θ
  have h1 : ContinuousAt (fun θ : ℝ => circleMap 0 R θ * I) θ :=
    (continuous_circleMap 0 R).continuousAt.mul continuousAt_const
  have h2 : ContinuousAt (fun θ : ℝ => circleMap c R θ - w) θ :=
    (continuous_circleMap c R).continuousAt.sub continuousAt_const
  refine h1.div h2 ?_
  intro heq
  have hd1 : dist (circleMap c R θ) c = R := by
    rw [dist_eq_norm, norm_circleMap_sub, abs_of_pos hR]
  have hd2 : dist w c < R := hw
  rw [sub_eq_zero.mp heq] at hd1
  linarith

private lemma continuous_circleInvSub (c : ℂ) (R : ℝ) (a : ℂ) (hR : 0 < R) :
    Continuous fun θ : ℝ => a / (circleMap c R θ - c) := by
  rw [continuous_iff_continuousAt]
  intro θ
  have h1 : ContinuousAt (fun _ : ℝ => a) θ := continuousAt_const
  have h2 : ContinuousAt (fun θ : ℝ => circleMap c R θ - c) θ :=
    (continuous_circleMap c R).continuousAt.sub continuousAt_const
  refine h1.div h2 ?_
  rw [← norm_ne_zero_iff, norm_circleMap_sub, abs_of_pos hR]
  exact hR.ne'

private lemma continuous_fin_sum {α : Type*} [TopologicalSpace α] :
    ∀ {n : ℕ} {f : Fin n → α → ℂ}, (∀ i, Continuous (f i)) →
      Continuous fun a => ∑ i : Fin n, f i a
  | 0, _, _ => by simpa using continuous_const
  | _ + 1, f, hf => by
      simp_rw [Fin.sum_univ_succ]
      exact (hf 0).add (continuous_fin_sum fun i => hf i.succ)

private lemma continuous_fintype_sum {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    {f : ι → α → ℂ} (hf : ∀ i, Continuous (f i)) :
    Continuous fun a => ∑ i : ι, f i a := by
  let e := (Fintype.equivFin ι).symm
  have h1 : (fun a => ∑ i : ι, f i a) = fun a => ∑ k : Fin (Fintype.card ι), f (e k) a := by
    ext a
    exact (Fintype.sum_equiv e (fun k => f (e k) a) (fun i => f i a) (fun _ => rfl)).symm
  rw [h1]
  exact continuous_fin_sum fun k => hf (e k)

private lemma continuous_fin_prod {α : Type*} [TopologicalSpace α] :
    ∀ {n : ℕ} {f : Fin n → α → ℂ}, (∀ i, Continuous (f i)) →
      Continuous fun a => ∏ i : Fin n, f i a
  | 0, _, _ => by simpa using continuous_const
  | _ + 1, f, hf => by
      simp_rw [Fin.prod_univ_succ]
      exact (hf 0).mul (continuous_fin_prod fun i => hf i.succ)

private lemma fin_prod_le_prod_nonneg :
    ∀ {n : ℕ} {f g : Fin n → ℝ}, (∀ i, 0 ≤ f i) → (∀ i, f i ≤ g i) →
      ∏ i : Fin n, f i ≤ ∏ i : Fin n, g i
  | 0, _, _, _, _ => by simp
  | _ + 1, f, g, hf, hfg => by
      simp_rw [Fin.prod_univ_succ]
      exact mul_le_mul (hfg 0) (fin_prod_le_prod_nonneg (fun i => hf i.succ) (fun i => hfg i.succ))
        (Finset.prod_nonneg fun i _ => hf i.succ) (le_trans (hf 0) (hfg 0))

private lemma integrable_torus_of_continuous_bounded {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : (Fin m → ℝ) → E} (hg : Continuous g) {C : ℝ}
    (hC : ∀ θ, ‖g θ‖ ≤ C) :
    Integrable g (torusMeasure m) :=
  Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ hC)

private lemma circleIntegral_eq_integral_Ioc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (c : ℂ) (R : ℝ) :
    (∮ z in C(c, R), f z) =
      ∫ θ : ℝ, deriv (circleMap c R) θ • f (circleMap c R θ) ∂(volume.restrict (Ι 0 (2 * π))) := by
  rw [circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  simp only [Set.uIoc_of_le Real.two_pi_pos.le]

private lemma cauchy_polydisc_formula :
    ∀ (m : ℕ) (U : Set (Fin m → ℂ)) (z₀ : Fin m → ℂ) (R : ℝ) (_hR : 0 < R)
      (_hU : IsOpen U) (_hcl : closedBall z₀ R ⊆ U)
      (f : (Fin m → ℂ) → ℂ) (_hf : DifferentiableOn ℂ f U)
      (w : Fin m → ℂ) (_hw : w ∈ ball z₀ R),
      f w = (2 * π * I : ℂ)⁻¹ ^ m *
        ∫ θ : Fin m → ℝ,
          f (fun i => circleMap (z₀ i) R (θ i)) *
            (∏ i : Fin m, deriv (circleMap (z₀ i) R) (θ i) / (circleMap (z₀ i) R (θ i) - w i))
          ∂(torusMeasure m)
  | 0, _, z₀, R, _, _, _, f, _, w, _ => by
      have hconst : (fun θ : Fin 0 → ℝ => f (fun i => circleMap (z₀ i) R (θ i))) =
          fun _ => f w := by
        ext θ
        congr 1
        ext i
        exact Fin.elim0 i
      simp only [pow_zero, one_mul, Finset.univ_eq_empty, Finset.prod_empty, mul_one, hconst]
      rw [integral_const]
      have huniv : (torusMeasure 0).real Set.univ = 1 := by
        rw [Measure.real_def, torusMeasure_univ 0, pow_zero]
      rw [huniv, one_smul]
  | m + 1, U, z₀, R, hR, hU, hcl, f, hf, w, hw => by
      let μ₀ : Measure ℝ := volume.restrict (Ι 0 (2 * π))
      have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ₀) 0).symm
      have hw_coord : ∀ i : Fin (m + 1), w i ∈ ball (z₀ i) R := by
        intro i
        rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
        exact (norm_le_pi_norm (w - z₀) i).trans_lt hw
      have hζ_mem : ∀ θ : Fin (m + 1) → ℝ, (fun i => circleMap (z₀ i) R (θ i)) ∈ closedBall z₀ R := by
        intro θ
        rw [Metric.mem_closedBall, dist_pi_le_iff hR.le]
        intro i
        rw [dist_eq_norm, norm_circleMap_sub, abs_of_pos hR]
      have hcont_f : Continuous (fun θ : Fin (m + 1) → ℝ => f (fun i => circleMap (z₀ i) R (θ i))) :=
        (hf.continuousOn.mono hcl).comp_continuous
          (continuous_pi fun i => (continuous_circleMap (z₀ i) R).comp (continuous_apply i)) hζ_mem
      have hcont_prod : Continuous (fun θ : Fin (m + 1) → ℝ =>
          ∏ i : Fin (m + 1), deriv (circleMap (z₀ i) R) (θ i) / (circleMap (z₀ i) R (θ i) - w i)) :=
        continuous_fin_prod fun i =>
          (continuous_circleKernel (z₀ i) R (w i) hR (hw_coord i)).comp (continuous_apply i)
      obtain ⟨Cf, hCf⟩ := (isCompact_closedBall z₀ R).exists_bound_of_continuousOn
        (hf.continuousOn.mono hcl)
      have hint_full : Integrable (fun θ : Fin (m + 1) → ℝ =>
          f (fun i => circleMap (z₀ i) R (θ i)) *
            (∏ i : Fin (m + 1), deriv (circleMap (z₀ i) R) (θ i) / (circleMap (z₀ i) R (θ i) - w i)))
          (torusMeasure (m + 1)) := by
        refine integrable_torus_of_continuous_bounded (hcont_f.mul hcont_prod)
          (C := Cf * (∏ i : Fin (m + 1), R / (R - dist (w i) (z₀ i)))) fun θ => ?_
        rw [norm_mul]
        refine mul_le_mul (hCf _ (hζ_mem θ)) ?_ (norm_nonneg _)
          (le_trans (norm_nonneg _) (hCf _ (hζ_mem (fun _ => 0))))
        rw [norm_prod]
        refine fin_prod_le_prod_nonneg (fun _ => norm_nonneg _) fun i => ?_
        rw [norm_div, deriv_circleMap, norm_mul, _root_.norm_circleMap_zero,
          Complex.norm_I, mul_one, abs_of_pos hR]
        have hden : R - dist (w i) (z₀ i) ≤ ‖circleMap (z₀ i) R (θ i) - w i‖ := by
          have h1 : ‖circleMap (z₀ i) R (θ i) - z₀ i‖ = R := by
            rw [norm_circleMap_sub, abs_of_pos hR]
          have h2 : ‖circleMap (z₀ i) R (θ i) - z₀ i‖ ≤
              ‖circleMap (z₀ i) R (θ i) - w i‖ + ‖w i - z₀ i‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (circleMap (z₀ i) R (θ i) - w i) (w i - z₀ i)
          rw [h1, ← dist_eq_norm (w i) (z₀ i)] at h2
          linarith
        have hpos_den : 0 < R - dist (w i) (z₀ i) := sub_pos.mpr (hw_coord i)
        exact div_le_div₀ hR.le le_rfl hpos_den hden
      have hint_prod : Integrable (fun p : ℝ × (Fin m → ℝ) =>
          f (Fin.cons (circleMap (z₀ 0) R p.1) (fun i => circleMap (z₀ i.succ) R (p.2 i))) *
            ((deriv (circleMap (z₀ 0) R) p.1 / (circleMap (z₀ 0) R p.1 - w 0)) *
              ∏ i : Fin m, deriv (circleMap (z₀ i.succ) R) (p.2 i) /
                (circleMap (z₀ i.succ) R (p.2 i) - w i.succ)))
          (μ₀.prod (torusMeasure m)) := by
        have h1 : Integrable (fun θ : Fin (m + 1) → ℝ =>
            f (fun i => circleMap (z₀ i) R (θ i)) *
              (∏ i : Fin (m + 1), deriv (circleMap (z₀ i) R) (θ i) / (circleMap (z₀ i) R (θ i) - w i)))
            (Measure.pi fun _ => μ₀) := hint_full
        have h2 := (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr h1
        refine h2.congr (.of_forall fun p => ?_)
        simp only [Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Equiv.coe_fn_mk, Fin.insertNth_zero, Fin.prod_univ_succ]
        congr 2
        ext i
        refine Fin.cases ?_ ?_ i <;> simp
      have hsplit :
          (∫ θ : Fin (m + 1) → ℝ,
            f (fun i => circleMap (z₀ i) R (θ i)) *
              (∏ i : Fin (m + 1), deriv (circleMap (z₀ i) R) (θ i) / (circleMap (z₀ i) R (θ i) - w i))
            ∂(torusMeasure (m + 1))) =
          ∫ θ₀ : ℝ,
            (deriv (circleMap (z₀ 0) R) θ₀ / (circleMap (z₀ 0) R θ₀ - w 0)) *
            (∫ θ' : Fin m → ℝ,
              f (Fin.cons (circleMap (z₀ 0) R θ₀) (fun i => circleMap (z₀ i.succ) R (θ' i))) *
                (∏ i : Fin m, deriv (circleMap (z₀ i.succ) R) (θ' i) /
                  (circleMap (z₀ i.succ) R (θ' i) - w i.succ))
              ∂(torusMeasure m)) ∂μ₀ := by
        calc
          (∫ θ : Fin (m + 1) → ℝ,
            f (fun i => circleMap (z₀ i) R (θ i)) *
              (∏ i : Fin (m + 1), deriv (circleMap (z₀ i) R) (θ i) / (circleMap (z₀ i) R (θ i) - w i))
            ∂(torusMeasure (m + 1)))
              = ∫ p : ℝ × (Fin m → ℝ),
                  f (Fin.cons (circleMap (z₀ 0) R p.1) (fun i => circleMap (z₀ i.succ) R (p.2 i))) *
                    ((deriv (circleMap (z₀ 0) R) p.1 / (circleMap (z₀ 0) R p.1 - w 0)) *
                      ∏ i : Fin m, deriv (circleMap (z₀ i.succ) R) (p.2 i) /
                        (circleMap (z₀ i.succ) R (p.2 i) - w i.succ))
                  ∂(μ₀.prod (torusMeasure m)) := by
                dsimp only [torusMeasure]
                rw [← hmp.integral_comp']
                refine integral_congr_ae (.of_forall fun p => ?_)
                simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
                  Equiv.coe_fn_mk, Fin.insertNth_zero, Fin.prod_univ_succ]
                congr 2
                ext i
                refine Fin.cases ?_ ?_ i <;> simp
          _ = ∫ θ₀ : ℝ, ∫ θ' : Fin m → ℝ,
                f (Fin.cons (circleMap (z₀ 0) R θ₀) (fun i => circleMap (z₀ i.succ) R (θ' i))) *
                  ((deriv (circleMap (z₀ 0) R) θ₀ / (circleMap (z₀ 0) R θ₀ - w 0)) *
                    ∏ i : Fin m, deriv (circleMap (z₀ i.succ) R) (θ' i) /
                      (circleMap (z₀ i.succ) R (θ' i) - w i.succ))
                ∂(torusMeasure m) ∂μ₀ := integral_prod _ hint_prod
          _ = ∫ θ₀ : ℝ,
                (deriv (circleMap (z₀ 0) R) θ₀ / (circleMap (z₀ 0) R θ₀ - w 0)) *
                (∫ θ' : Fin m → ℝ,
                  f (Fin.cons (circleMap (z₀ 0) R θ₀) (fun i => circleMap (z₀ i.succ) R (θ' i))) *
                    (∏ i : Fin m, deriv (circleMap (z₀ i.succ) R) (θ' i) /
                      (circleMap (z₀ i.succ) R (θ' i) - w i.succ))
                  ∂(torusMeasure m)) ∂μ₀ := by
                have hpull : ∀ θ₀ : ℝ,
                    (∫ θ' : Fin m → ℝ,
                      f (Fin.cons (circleMap (z₀ 0) R θ₀) (fun i => circleMap (z₀ i.succ) R (θ' i))) *
                        ((deriv (circleMap (z₀ 0) R) θ₀ / (circleMap (z₀ 0) R θ₀ - w 0)) *
                          ∏ i : Fin m, deriv (circleMap (z₀ i.succ) R) (θ' i) /
                            (circleMap (z₀ i.succ) R (θ' i) - w i.succ))
                      ∂(torusMeasure m)) =
                    (deriv (circleMap (z₀ 0) R) θ₀ / (circleMap (z₀ 0) R θ₀ - w 0)) *
                      ∫ θ' : Fin m → ℝ,
                        f (Fin.cons (circleMap (z₀ 0) R θ₀) (fun i => circleMap (z₀ i.succ) R (θ' i))) *
                          ∏ i : Fin m, deriv (circleMap (z₀ i.succ) R) (θ' i) /
                            (circleMap (z₀ i.succ) R (θ' i) - w i.succ)
                        ∂(torusMeasure m) := by
                  intro θ₀
                  rw [← integral_const_mul]
                  refine integral_congr_ae (.of_forall fun θ' => ?_)
                  ring
                exact integral_congr_ae (.of_forall hpull)
      have hinner : ∀ θ₀ : ℝ,
          (2 * π * I : ℂ)⁻¹ ^ m *
            (∫ θ' : Fin m → ℝ,
              f (Fin.cons (circleMap (z₀ 0) R θ₀) (fun i => circleMap (z₀ i.succ) R (θ' i))) *
                (∏ i : Fin m, deriv (circleMap (z₀ i.succ) R) (θ' i) /
                  (circleMap (z₀ i.succ) R (θ' i) - w i.succ))
              ∂(torusMeasure m)) =
            f (Fin.cons (circleMap (z₀ 0) R θ₀) (Fin.tail w)) := by
        intro θ₀
        let ζ₀ := circleMap (z₀ 0) R θ₀
        let consζ : (Fin m → ℂ) → (Fin (m + 1) → ℂ) := fun z' => Fin.cons ζ₀ z'
        let U' : Set (Fin m → ℂ) := consζ ⁻¹' U
        have hcons_diff : Differentiable ℂ consζ := by
          rw [differentiable_pi]
          intro i
          refine Fin.cases ?_ ?_ i
          · exact differentiable_const ζ₀
          · intro j; exact differentiable_pi.mp differentiable_id j
        have hU' : IsOpen U' := hU.preimage hcons_diff.continuous
        have hcl' : closedBall (Fin.tail z₀) R ⊆ U' := by
          intro z' hz'
          apply hcl
          rw [Metric.mem_closedBall, dist_pi_le_iff hR.le]
          intro i
          refine Fin.cases ?_ ?_ i
          · simp [consζ, ζ₀, dist_eq_norm, abs_of_pos hR]
          · intro j
            rw [Metric.mem_closedBall, dist_pi_le_iff hR.le] at hz'
            simpa [consζ, Fin.tail] using hz' j
        have hf' : DifferentiableOn ℂ (fun z' => f (consζ z')) U' :=
          hf.comp hcons_diff.differentiableOn (fun _ hz' => hz')
        have hw' : Fin.tail w ∈ ball (Fin.tail z₀) R := by
          rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
          have hle : ‖Fin.tail w - Fin.tail z₀‖ ≤ ‖w - z₀‖ := by
            rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
            intro j
            exact norm_le_pi_norm (w - z₀) j.succ
          exact hle.trans_lt hw
        exact (cauchy_polydisc_formula m U' (Fin.tail z₀) R hR hU' hcl'
          (fun z' => f (consζ z')) hf' (Fin.tail w) hw').symm
      have houter_f : DifferentiableOn ℂ (fun ζ : ℂ => f (Fin.cons ζ (Fin.tail w)))
          (closedBall (z₀ 0) R) := by
        have hcons_diff' : Differentiable ℂ (fun ζ : ℂ => Fin.cons ζ (Fin.tail w)) := by
          rw [differentiable_pi]
          intro i
          refine Fin.cases ?_ ?_ i
          · exact differentiable_id
          · intro j; exact differentiable_const (w j.succ)
        refine hf.comp hcons_diff'.differentiableOn fun ζ hζ => ?_
        apply hcl
        rw [Metric.mem_closedBall, dist_pi_le_iff hR.le]
        intro i
        refine Fin.cases ?_ ?_ i
        · simpa using hζ
        · intro j; simpa [Fin.tail] using (hw_coord j.succ).le
      have hdiffCont : DiffContOnCl ℂ (fun ζ : ℂ => f (Fin.cons ζ (Fin.tail w))) (ball (z₀ 0) R) :=
        ⟨houter_f.mono ball_subset_closedBall,
          houter_f.continuousOn.mono (by rw [closure_ball (z₀ 0) hR.ne'])⟩
      have h1d := hdiffCont.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (hw_coord 0)
      have hfw_eq : f (Fin.cons (w 0) (Fin.tail w)) = f w := by
        congr 1
        ext i
        refine Fin.cases rfl (fun _ => rfl) i
      rw [hfw_eq] at h1d
      have hcongr1 :
          (fun θ₀ : ℝ =>
            (deriv (circleMap (z₀ 0) R) θ₀ / (circleMap (z₀ 0) R θ₀ - w 0)) *
              f (Fin.cons (circleMap (z₀ 0) R θ₀) (Fin.tail w))) =
          fun θ₀ : ℝ =>
            (2 * π * I : ℂ)⁻¹ ^ m *
              ((deriv (circleMap (z₀ 0) R) θ₀ / (circleMap (z₀ 0) R θ₀ - w 0)) *
                ∫ θ' : Fin m → ℝ,
                  f (Fin.cons (circleMap (z₀ 0) R θ₀) (fun i => circleMap (z₀ i.succ) R (θ' i))) *
                    (∏ i : Fin m, deriv (circleMap (z₀ i.succ) R) (θ' i) /
                      (circleMap (z₀ i.succ) R (θ' i) - w i.succ))
                  ∂(torusMeasure m)) := by
        ext θ₀
        rw [← hinner θ₀]
        ring
      calc
        f w = (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(z₀ 0, R), (ζ - w 0)⁻¹ • f (Fin.cons ζ (Fin.tail w)) :=
              h1d.symm
        _ = (2 * π * I : ℂ)⁻¹ * ∫ θ₀ : ℝ,
              (deriv (circleMap (z₀ 0) R) θ₀ / (circleMap (z₀ 0) R θ₀ - w 0)) *
                f (Fin.cons (circleMap (z₀ 0) R θ₀) (Fin.tail w)) ∂μ₀ := by
              rw [circleIntegral_eq_integral_Ioc, smul_eq_mul]
              congr 1
              refine integral_congr_ae (.of_forall fun θ₀ => ?_)
              simp only [smul_eq_mul]
              ring
        _ = (2 * π * I : ℂ)⁻¹ * ∫ θ₀ : ℝ,
              (2 * π * I : ℂ)⁻¹ ^ m *
                ((deriv (circleMap (z₀ 0) R) θ₀ / (circleMap (z₀ 0) R θ₀ - w 0)) *
                  ∫ θ' : Fin m → ℝ,
                    f (Fin.cons (circleMap (z₀ 0) R θ₀) (fun i => circleMap (z₀ i.succ) R (θ' i))) *
                      (∏ i : Fin m, deriv (circleMap (z₀ i.succ) R) (θ' i) /
                        (circleMap (z₀ i.succ) R (θ' i) - w i.succ))
                    ∂(torusMeasure m)) ∂μ₀ := by
              rw [hcongr1]
        _ = (2 * π * I : ℂ)⁻¹ ^ (m + 1) *
              ∫ θ : Fin (m + 1) → ℝ,
                f (fun i => circleMap (z₀ i) R (θ i)) *
                  (∏ i : Fin (m + 1), deriv (circleMap (z₀ i) R) (θ i) / (circleMap (z₀ i) R (θ i) - w i))
                ∂(torusMeasure (m + 1)) := by
              rw [integral_const_mul, hsplit, pow_succ']
              ring

private lemma summable_norm_fin_geom :
    ∀ {m : ℕ} (u : Fin m → ℂ), (∀ i, ‖u i‖ < 1) →
      Summable fun α : Fin m → ℕ => ‖∏ i : Fin m, u i ^ (α i)‖
  | 0, _, _ => (hasSum_fintype _).summable
  | m + 1, u, hu => by
      have hs0 : Summable fun d : ℕ => ‖u 0 ^ d‖ := by
        simpa [norm_pow] using summable_geometric_of_norm_lt_one (hu 0)
      have hs1 : Summable fun α : Fin m → ℕ => ‖∏ i : Fin m, u i.succ ^ (α i)‖ :=
        summable_norm_fin_geom (fun i => u i.succ) (fun i => hu i.succ)
      have hmul := summable_mul_of_summable_norm hs0.norm hs1.norm
      let e : ℕ × (Fin m → ℕ) ≃ (Fin (m + 1) → ℕ) :=
        ⟨fun p => Fin.cons p.1 p.2, fun α => (α 0, Fin.tail α),
          fun p => by ext; simp; simp [Fin.tail], fun α => by ext i; refine Fin.cases rfl (fun _ => rfl) i⟩
      rw [← e.summable_iff]
      refine hmul.congr fun p => ?_
      simp [e, Fin.prod_univ_succ]

private lemma fin_prod_tsum_geom :
    ∀ {m : ℕ} (u : Fin m → ℂ), (∀ i, ‖u i‖ < 1) →
      (∏ i : Fin m, (1 - u i)⁻¹) = ∑' α : Fin m → ℕ, ∏ i : Fin m, u i ^ (α i)
  | 0, _, _ => by
      simp [tsum_fintype]
  | m + 1, u, hu => by
      have ih := fin_prod_tsum_geom (fun i => u i.succ) (fun i => hu i.succ)
      have h1 : (1 - u 0)⁻¹ = ∑' d : ℕ, u 0 ^ d :=
        (tsum_geometric_of_norm_lt_one (hu 0)).symm
      have hs0 : Summable fun d : ℕ => ‖u 0 ^ d‖ := by
        simpa [norm_pow] using summable_geometric_of_norm_lt_one (hu 0)
      have hs1 : Summable fun α : Fin m → ℕ => ‖∏ i : Fin m, u i.succ ^ (α i)‖ :=
        summable_norm_fin_geom (fun i => u i.succ) (fun i => hu i.succ)
      rw [Fin.prod_univ_succ, h1, ih, tsum_mul_tsum_of_summable_norm hs0 hs1]
      let e : ℕ × (Fin m → ℕ) ≃ (Fin (m + 1) → ℕ) :=
        ⟨fun p => Fin.cons p.1 p.2, fun α => (α 0, Fin.tail α),
          fun p => by ext; simp; simp [Fin.tail], fun α => by ext i; refine Fin.cases rfl (fun _ => rfl) i⟩
      rw [← e.tsum_eq]
      refine tsum_congr fun p => ?_
      simp [e, Fin.prod_univ_succ]

private def degSlice (m n : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m => Finset.range (n + 1)).filter fun α => ∑ i : Fin m, α i = n

private lemma mem_degSlice {m n : ℕ} {α : Fin m → ℕ} :
    α ∈ degSlice m n ↔ ∑ i : Fin m, α i = n := by
  simp only [degSlice, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum i
  have hle : α i ≤ ∑ j : Fin m, α j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

private lemma card_degSlice_le (m n : ℕ) : (degSlice m n).card ≤ (n + 1) ^ m := by
  calc
    (degSlice m n).card ≤ (Fintype.piFinset fun _ : Fin m => Finset.range (n + 1)).card :=
      Finset.card_filter_le _ _
    _ = (n + 1) ^ m := by simp

private def idxMap {m n : ℕ} (α : Fin m → ℕ) (hα : ∑ i : Fin m, α i = n) : Fin n → Fin m :=
  fun k => ((@finSigmaFinEquiv m α).symm (finCongr hα.symm k)).1

private lemma prod_idxMap {m n : ℕ} (α : Fin m → ℕ) (hα : ∑ i : Fin m, α i = n) (v : Fin m → ℂ) :
    (∏ k : Fin n, v (idxMap α hα k)) = ∏ i : Fin m, v i ^ (α i) := by
  let e : Fin n ≃ Σ i : Fin m, Fin (α i) :=
    (finCongr hα.symm).trans (@finSigmaFinEquiv m α).symm
  calc
    (∏ k : Fin n, v (idxMap α hα k)) = ∏ k : Fin n, v (e k).1 := rfl
    _ = ∏ p : (Σ i : Fin m, Fin (α i)), v p.1 := Fintype.prod_equiv e _ (fun p => v p.1) (fun _ => rfl)
    _ = ∏ i : Fin m, ∏ _ : Fin (α i), v i := Fintype.prod_sigma (fun p : Σ i : Fin m, Fin (α i) => v p.1)
    _ = ∏ i : Fin m, v i ^ (α i) := by simp

private def coordMonomialMap {m n : ℕ} (α : Fin m → ℕ) (hα : ∑ i : Fin m, α i = n) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => Fin m → ℂ) ℂ :=
  MultilinearMap.mkContinuous
    { toFun := fun (v : Fin n → Fin m → ℂ) => ∏ k : Fin n, v k (idxMap α hα k)
      map_update_add' := fun (v : Fin n → Fin m → ℂ) k x y => by
        classical
        let g : (Fin n → Fin m → ℂ) → Fin n → ℂ := fun w j => w j (idxMap α hα j)
        rw [← Finset.mul_prod_erase Finset.univ (g (Function.update v k (x + y))) (Finset.mem_univ k),
          ← Finset.mul_prod_erase Finset.univ (g (Function.update v k x)) (Finset.mem_univ k),
          ← Finset.mul_prod_erase Finset.univ (g (Function.update v k y)) (Finset.mem_univ k)]
        have hrest : ∀ w : Fin m → ℂ,
            (∏ j ∈ Finset.univ.erase k, g (Function.update v k w) j) =
              ∏ j ∈ Finset.univ.erase k, g v j := by
          intro w
          refine Finset.prod_congr rfl fun j hj => ?_
          simp only [g, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hrest (x + y), hrest x, hrest y]
        simp only [g, Function.update_self, Pi.add_apply]
        ring
      map_update_smul' := fun (v : Fin n → Fin m → ℂ) k c x => by
        classical
        let g : (Fin n → Fin m → ℂ) → Fin n → ℂ := fun w j => w j (idxMap α hα j)
        rw [← Finset.mul_prod_erase Finset.univ (g (Function.update v k (c • x))) (Finset.mem_univ k),
          ← Finset.mul_prod_erase Finset.univ (g (Function.update v k x)) (Finset.mem_univ k)]
        have hrest : ∀ w : Fin m → ℂ,
            (∏ j ∈ Finset.univ.erase k, g (Function.update v k w) j) =
              ∏ j ∈ Finset.univ.erase k, g v j := by
          intro w
          refine Finset.prod_congr rfl fun j hj => ?_
          simp only [g, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hrest (c • x), hrest x]
        simp only [g, Function.update_self, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
    1 fun v => by
      change ‖∏ k : Fin n, v k (idxMap α hα k)‖ ≤ 1 * ∏ i : Fin n, ‖v i‖
      rw [one_mul, norm_prod]
      refine fin_prod_le_prod_nonneg (fun _ => norm_nonneg _) fun k => ?_
      exact norm_le_pi_norm (v k) (idxMap α hα k)

private lemma coordMonomialMap_norm_le {m n : ℕ} (α : Fin m → ℕ) (hα : ∑ i : Fin m, α i = n) :
    ‖coordMonomialMap α hα‖ ≤ 1 :=
  MultilinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma coordMonomialMap_diag {m n : ℕ} (α : Fin m → ℕ) (hα : ∑ i : Fin m, α i = n)
    (h : Fin m → ℂ) :
    coordMonomialMap α hα (fun _ => h) = ∏ i : Fin m, h i ^ (α i) :=
  prod_idxMap α hα h

private def polydiscCoeff {m : ℕ} (z₀ : Fin m → ℂ) (R : ℝ) (f : (Fin m → ℂ) → ℂ)
    (α : Fin m → ℕ) : ℂ :=
  (2 * π * I : ℂ)⁻¹ ^ m *
    ∫ θ : Fin m → ℝ,
      f (fun i => circleMap (z₀ i) R (θ i)) *
        (∏ i : Fin m, deriv (circleMap (z₀ i) R) (θ i) /
          ((circleMap (z₀ i) R (θ i) - z₀ i) ^ (α i + 1)))
      ∂(torusMeasure m)

private def polydiscSeries {m : ℕ} (z₀ : Fin m → ℂ) (R : ℝ) (f : (Fin m → ℂ) → ℂ) :
    FormalMultilinearSeries ℂ (Fin m → ℂ) ℂ := fun n =>
  ∑ α : degSlice m n, polydiscCoeff z₀ R f α.1 • coordMonomialMap α.1 (mem_degSlice.mp α.2)

private lemma polydiscCoeff_norm_le {m : ℕ} {z₀ : Fin m → ℂ} {R M : ℝ}
    (hR_pos : 0 < R) (_hM_nn : 0 ≤ M) {f : (Fin m → ℂ) → ℂ}
    (hf_bd : ∀ θ : Fin m → ℝ, ‖f (fun i => circleMap (z₀ i) R (θ i))‖ ≤ M)
    (α : Fin m → ℕ) :
    ‖polydiscCoeff z₀ R f α‖ ≤ M / R ^ (∑ i : Fin m, α i) := by
  dsimp [polydiscCoeff]
  rw [norm_mul, norm_pow, norm_inv, Complex.norm_mul, Complex.norm_mul, Complex.norm_ofNat,
    Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have hint_bd : ∀ θ : Fin m → ℝ,
      ‖f (fun i => circleMap (z₀ i) R (θ i)) *
        (∏ i : Fin m, deriv (circleMap (z₀ i) R) (θ i) /
          ((circleMap (z₀ i) R (θ i) - z₀ i) ^ (α i + 1)))‖ ≤
        M / R ^ (∑ i : Fin m, α i) := by
    intro θ
    rw [norm_mul, norm_prod]
    have hprod_norm :
        (∏ i : Fin m, ‖deriv (circleMap (z₀ i) R) (θ i) /
          ((circleMap (z₀ i) R (θ i) - z₀ i) ^ (α i + 1))‖) =
          (R ^ (∑ i : Fin m, α i))⁻¹ := by
      have hterm : ∀ i : Fin m,
          ‖deriv (circleMap (z₀ i) R) (θ i) /
            ((circleMap (z₀ i) R (θ i) - z₀ i) ^ (α i + 1))‖ = (R ^ α i)⁻¹ := by
        intro i
        rw [norm_div, deriv_circleMap, norm_mul, _root_.norm_circleMap_zero,
          Complex.norm_I, mul_one, abs_of_pos hR_pos, norm_pow,
          norm_circleMap_sub, abs_of_pos hR_pos, pow_succ', ← div_div,
          div_self hR_pos.ne', one_div]
      simp_rw [hterm, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
    rw [hprod_norm, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (hf_bd θ) (pow_nonneg hR_pos.le _)
  calc
    (2 * π)⁻¹ ^ m *
        ‖∫ θ : Fin m → ℝ, f (fun i => circleMap (z₀ i) R (θ i)) *
          (∏ i : Fin m, deriv (circleMap (z₀ i) R) (θ i) /
            ((circleMap (z₀ i) R (θ i) - z₀ i) ^ (α i + 1))) ∂(torusMeasure m)‖
        ≤ (2 * π)⁻¹ ^ m * ((M / R ^ (∑ i : Fin m, α i)) * (torusMeasure m).real Set.univ) := by
          gcongr
          refine (norm_integral_le_integral_norm _).trans ?_
          refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            (integrable_const _) (ae_of_all _ hint_bd)).trans ?_
          rw [integral_const, smul_eq_mul, mul_comm]
    _ = M / R ^ (∑ i : Fin m, α i) := by
          rw [Measure.real_def, torusMeasure_univ m]
          have h2pi : (2 * π) ^ m ≠ 0 := pow_ne_zero m Real.two_pi_pos.ne'
          rw [inv_pow]
          field_simp [h2pi]

private lemma polydiscSeries_radius_ge {m : ℕ} {z₀ : Fin m → ℂ} {R M : ℝ}
    (hR_pos : 0 < R) (hM_nn : 0 ≤ M) {f : (Fin m → ℂ) → ℂ}
    (hf_bd : ∀ θ : Fin m → ℝ, ‖f (fun i => circleMap (z₀ i) R (θ i))‖ ≤ M) :
    ENNReal.ofReal (R / 2) ≤ (polydiscSeries z₀ R f).radius := by
  let r : ℝ≥0 := ⟨R / 2, by positivity⟩
  have hr_eq : (r : ℝ≥0∞) = ENNReal.ofReal (R / 2) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]; rfl
  rw [← hr_eq]
  have hsum : Summable fun n : ℕ => ((n : ℝ) + 1) ^ m * (1 / 2 : ℝ) ^ n := by
    have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
    have h1 := summable_pow_mul_geometric_of_norm_lt_one m hq
    have hshift : Summable fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ m * (1 / 2 : ℝ) ^ (n + 1) :=
      (summable_nat_add_iff 1).mpr h1
    refine (hshift.mul_right 2).congr fun n => ?_
    push_cast
    rw [pow_succ]
    ring
  obtain ⟨C₀, hC₀⟩ := hsum.tendsto_atTop_zero.bddAbove_range
  refine FormalMultilinearSeries.le_radius_of_bound _ (M * max C₀ 0) fun n => ?_
  have hp_bd : ‖polydiscSeries z₀ R f n‖ ≤ M * (n + 1 : ℝ) ^ m / R ^ n := by
    dsimp [polydiscSeries]
    calc
      ‖∑ α : degSlice m n, polydiscCoeff z₀ R f α.1 • coordMonomialMap α.1 (mem_degSlice.mp α.2)‖
          ≤ ∑ α : degSlice m n, ‖polydiscCoeff z₀ R f α.1 • coordMonomialMap α.1 (mem_degSlice.mp α.2)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ α : degSlice m n, (M / R ^ n) * 1 := by
            refine Finset.sum_le_sum fun α _ => ?_
            rw [norm_smul]
            refine mul_le_mul ?_ (coordMonomialMap_norm_le _ _) (norm_nonneg _) (by positivity)
            simpa [mem_degSlice.mp α.2] using polydiscCoeff_norm_le hR_pos hM_nn hf_bd α.1
      _ = ((degSlice m n).card : ℝ) * (M / R ^ n) := by simp
      _ ≤ (n + 1 : ℝ) ^ m * (M / R ^ n) := by
            gcongr
            exact_mod_cast card_degSlice_le m n
      _ = M * (n + 1 : ℝ) ^ m / R ^ n := by ring
  have hterm_le : ((n : ℝ) + 1) ^ m * (1 / 2 : ℝ) ^ n ≤ max C₀ 0 :=
    (hC₀ (Set.mem_range_self n)).trans (le_max_left _ _)
  calc
    ‖polydiscSeries z₀ R f n‖ * (r : ℝ) ^ n
        ≤ (M * (n + 1 : ℝ) ^ m / R ^ n) * (R / 2) ^ n :=
          mul_le_mul_of_nonneg_right hp_bd (pow_nonneg r.2 n)
    _ = M * (((n : ℝ) + 1) ^ m * (1 / 2 : ℝ) ^ n) := by
          rw [div_pow, div_pow]
          have hRn : R ^ n ≠ 0 := pow_ne_zero n hR_pos.ne'
          field_simp [hRn]
          simp
    _ ≤ M * max C₀ 0 := mul_le_mul_of_nonneg_left hterm_le hM_nn

private lemma polydisc_hasSum {m : ℕ} {U : Set (Fin m → ℂ)} {z₀ : Fin m → ℂ} {R M : ℝ}
    (hR_pos : 0 < R) (hU : IsOpen U) (hcl : closedBall z₀ R ⊆ U)
    {f : (Fin m → ℂ) → ℂ} (hf : DifferentiableOn ℂ f U)
    (hf_bd : ∀ z ∈ closedBall z₀ R, ‖f z‖ ≤ M) (hM_nn : 0 ≤ M)
    {h : Fin m → ℂ} (hh : h ∈ Metric.eball (0 : Fin m → ℂ) (ENNReal.ofReal (R / 2))) :
    HasSum (fun n : ℕ => polydiscSeries z₀ R f n fun _ => h) (f (z₀ + h)) := by
  have hh_norm : ‖h‖ < R / 2 := by
    rw [Metric.mem_eball, edist_zero_right] at hh
    have h1 : ENNReal.ofReal ‖h‖ < ENNReal.ofReal (R / 2) := by
      simpa [ofReal_norm] using hh
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp h1
  have hh_lt_R : ‖h‖ < R := lt_trans hh_norm (by linarith)
  have hh_ball : z₀ + h ∈ ball z₀ R := by simpa [Metric.mem_ball, dist_eq_norm] using hh_lt_R
  rw [cauchy_polydisc_formula m U z₀ R hR_pos hU hcl f hf (z₀ + h) hh_ball]
  have hζ_mem : ∀ θ : Fin m → ℝ, (fun i => circleMap (z₀ i) R (θ i)) ∈ closedBall z₀ R := by
    intro θ
    rw [Metric.mem_closedBall, dist_pi_le_iff hR_pos.le]
    intro i
    rw [dist_eq_norm, norm_circleMap_sub, abs_of_pos hR_pos]
  have hcoord_lt : ∀ i : Fin m, ∀ θ : Fin m → ℝ,
      ‖h i / (circleMap (z₀ i) R (θ i) - z₀ i)‖ < 1 := by
    intro i θ
    rw [norm_div, norm_circleMap_sub, abs_of_pos hR_pos, div_lt_one hR_pos]
    exact (norm_le_pi_norm h i).trans_lt hh_lt_R
  let u : (Fin m → ℝ) → Fin m → ℂ := fun θ i => h i / (circleMap (z₀ i) R (θ i) - z₀ i)
  let Cθ : (Fin m → ℝ) → ℂ := fun θ =>
    (2 * π * I : ℂ)⁻¹ ^ m * f (fun i => circleMap (z₀ i) R (θ i)) *
      (∏ i : Fin m, deriv (circleMap (z₀ i) R) (θ i) / (circleMap (z₀ i) R (θ i) - z₀ i))
  have hcont_C : Continuous Cθ := by
    have hf_cont : Continuous fun θ : Fin m → ℝ => f (fun i => circleMap (z₀ i) R (θ i)) :=
      (hf.continuousOn.mono hcl).comp_continuous
        (continuous_pi fun i => (continuous_circleMap (z₀ i) R).comp (continuous_apply i)) hζ_mem
    have hprod_cont : Continuous fun θ : Fin m → ℝ =>
        ∏ i : Fin m, deriv (circleMap (z₀ i) R) (θ i) / (circleMap (z₀ i) R (θ i) - z₀ i) :=
      continuous_fin_prod fun i =>
        (continuous_circleKernel (z₀ i) R (z₀ i) hR_pos (mem_ball_self hR_pos)).comp
          (continuous_apply i)
    exact (continuous_const.mul hf_cont).mul hprod_cont
  have hC_bd : ∀ θ : Fin m → ℝ, ‖Cθ θ‖ ≤ (2 * π)⁻¹ ^ m * M := by
    intro θ
    dsimp [Cθ]
    rw [norm_mul, norm_mul, norm_pow, norm_inv, Complex.norm_mul, Complex.norm_mul,
      Complex.norm_ofNat, Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have hprod1 :
        (∏ i : Fin m, ‖deriv (circleMap (z₀ i) R) (θ i) / (circleMap (z₀ i) R (θ i) - z₀ i)‖) =
          1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      rw [norm_div, deriv_circleMap, norm_mul, _root_.norm_circleMap_zero,
        Complex.norm_I, mul_one, abs_of_pos hR_pos, norm_circleMap_sub,
        abs_of_pos hR_pos, div_self hR_pos.ne']
    rw [norm_prod, hprod1, mul_one]
    exact mul_le_mul_of_nonneg_left (hf_bd _ (hζ_mem θ)) (by positivity)
  let F : ℕ → (Fin m → ℝ) → ℂ := fun n θ =>
    ∑ α : degSlice m n, Cθ θ * ∏ i : Fin m, u θ i ^ α.1 i
  have hptwise : ∀ θ : Fin m → ℝ,
      (2 * π * I : ℂ)⁻¹ ^ m *
        (f (fun i => circleMap (z₀ i) R (θ i)) *
          (∏ i : Fin m, deriv (circleMap (z₀ i) R) (θ i) /
            (circleMap (z₀ i) R (θ i) - (z₀ i + h i)))) =
      ∑' n : ℕ, F n θ := by
    intro θ
    have hfactor :
        (∏ i : Fin m, deriv (circleMap (z₀ i) R) (θ i) /
          (circleMap (z₀ i) R (θ i) - (z₀ i + h i))) =
          (∏ i : Fin m, deriv (circleMap (z₀ i) R) (θ i) / (circleMap (z₀ i) R (θ i) - z₀ i)) *
            (∏ i : Fin m, (1 - u θ i)⁻¹) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hne : circleMap (z₀ i) R (θ i) - z₀ i ≠ 0 := by
        rw [sub_ne_zero]
        exact Metric.sphere_disjoint_ball.ne_of_mem
          (circleMap_mem_sphere (z₀ i) hR_pos.le (θ i)) (mem_ball_self hR_pos)
      dsimp [u]
      field_simp [hne]
      ring
    have hgeom := fin_prod_tsum_geom (u θ) (fun i => hcoord_lt i θ)
    have hsum_norm_α : Summable fun α : Fin m → ℕ => ‖∏ i : Fin m, u θ i ^ α i‖ :=
      summable_norm_fin_geom (u θ) (fun i => hcoord_lt i θ)
    have hsum_C : Summable fun α : Fin m → ℕ => Cθ θ * ∏ i : Fin m, u θ i ^ α i :=
      (hsum_norm_α.of_norm).mul_left (Cθ θ)
    let e : (Σ n : ℕ, degSlice m n) ≃ (Fin m → ℕ) :=
      ⟨fun p => p.2.1, fun α => ⟨∑ i, α i, ⟨α, mem_degSlice.mpr rfl⟩⟩,
        fun ⟨n, ⟨α, hα⟩⟩ => by
          have hn : (∑ i, α i) = n := mem_degSlice.mp hα
          subst hn; rfl,
        fun _ => rfl⟩
    have hsum_sig : Summable fun p : Σ n : ℕ, degSlice m n =>
        Cθ θ * ∏ i : Fin m, u θ i ^ p.2.1 i :=
      (e.summable_iff).mpr hsum_C
    have hsplit_deg :
        (∑' α : Fin m → ℕ, Cθ θ * ∏ i : Fin m, u θ i ^ α i) = ∑' n : ℕ, F n θ := by
      rw [← e.tsum_eq]
      simp only [e, Equiv.coe_fn_mk]
      rw [hsum_sig.tsum_sigma' (fun n => (hasSum_fintype _).summable)]
      refine tsum_congr fun n => ?_
      rw [tsum_fintype]
    rw [hfactor, hgeom]
    calc
      (2 * π * I : ℂ)⁻¹ ^ m *
          (f (fun i => circleMap (z₀ i) R (θ i)) *
            ((∏ i : Fin m, deriv (circleMap (z₀ i) R) (θ i) / (circleMap (z₀ i) R (θ i) - z₀ i)) *
              ∑' α : Fin m → ℕ, ∏ i : Fin m, u θ i ^ α i))
          = Cθ θ * ∑' α : Fin m → ℕ, ∏ i : Fin m, u θ i ^ α i := by
            dsimp [Cθ]; ring
      _ = ∑' α : Fin m → ℕ, Cθ θ * ∏ i : Fin m, u θ i ^ α i :=
            (hsum_norm_α.of_norm.tsum_mul_left (Cθ θ)).symm
      _ = ∑' n : ℕ, F n θ := hsplit_deg
  have hterm_cont : ∀ n : ℕ, ∀ α : degSlice m n,
      Continuous (fun θ : Fin m → ℝ => Cθ θ * ∏ i : Fin m, u θ i ^ α.1 i) := by
    intro n α
    refine hcont_C.mul (continuous_fin_prod fun i => Continuous.pow ?_ _)
    exact (continuous_circleInvSub (z₀ i) R (h i) hR_pos).comp (continuous_apply i)
  have hterm_bd : ∀ n : ℕ, ∀ α : degSlice m n, ∀ θ : Fin m → ℝ,
      ‖Cθ θ * ∏ i : Fin m, u θ i ^ α.1 i‖ ≤ ((2 * π)⁻¹ ^ m * M) * (‖h‖ / R) ^ n := by
    intro n α θ
    rw [norm_mul]
    refine mul_le_mul (hC_bd θ) ?_ (norm_nonneg _) (by positivity)
    rw [norm_prod]
    calc
      (∏ i : Fin m, ‖u θ i ^ α.1 i‖)
          = ∏ i : Fin m, (‖h i‖ / R) ^ α.1 i := by
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [norm_pow, norm_div, norm_circleMap_sub, abs_of_pos hR_pos]
      _ ≤ ∏ i : Fin m, (‖h‖ / R) ^ α.1 i := by
            refine fin_prod_le_prod_nonneg (fun _ => by positivity) fun i => ?_
            gcongr
            exact norm_le_pi_norm h i
      _ = (‖h‖ / R) ^ (∑ i : Fin m, α.1 i) :=
            (Finset.prod_pow_eq_pow_sum Finset.univ (fun i => α.1 i) (‖h‖ / R))
      _ = (‖h‖ / R) ^ n := by rw [mem_degSlice.mp α.2]
  let bound : ℕ → ℝ := fun n => (2 * π)⁻¹ ^ m * M * (n + 1 : ℝ) ^ m * (‖h‖ / R) ^ n
  have hF_bd : ∀ n : ℕ, ∀ θ : Fin m → ℝ, ‖F n θ‖ ≤ bound n := by
    intro n θ
    calc
      ‖F n θ‖ ≤ ∑ α : degSlice m n, ‖Cθ θ * ∏ i : Fin m, u θ i ^ α.1 i‖ := norm_sum_le _ _
      _ ≤ ∑ α : degSlice m n, ((2 * π)⁻¹ ^ m * M) * (‖h‖ / R) ^ n :=
            Finset.sum_le_sum fun α _ => hterm_bd n α θ
      _ = ((degSlice m n).card : ℝ) * (((2 * π)⁻¹ ^ m * M) * (‖h‖ / R) ^ n) := by simp
      _ ≤ (n + 1 : ℝ) ^ m * (((2 * π)⁻¹ ^ m * M) * (‖h‖ / R) ^ n) := by
            gcongr
            exact_mod_cast card_degSlice_le m n
      _ = bound n := by dsimp [bound]; ring
  have hF_meas : ∀ n : ℕ, Continuous (F n) := fun n =>
    continuous_fintype_sum fun α => hterm_cont n α
  have hF_int : ∀ n : ℕ, Integrable (F n) (torusMeasure m) := fun n =>
    integrable_torus_of_continuous_bounded (hF_meas n) (hF_bd n)
  have hbound_sum : Summable fun n : ℕ => ∫ _ : Fin m → ℝ, bound n ∂(torusMeasure m) := by
    have hq : ‖‖h‖ / R‖ < 1 := by
      rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hR_pos.le), div_lt_one hR_pos]
      exact hh_lt_R
    have hs := (summable_pow_mul_geometric_of_norm_lt_one m hq).mul_left
      ((2 * π)⁻¹ ^ m * M * (torusMeasure m).real Set.univ)
    have hshift : Summable fun n : ℕ =>
        ((2 * π)⁻¹ ^ m * M * (torusMeasure m).real Set.univ) *
          (((n + 1 : ℕ) : ℝ) ^ m * (‖h‖ / R) ^ (n + 1)) :=
      (summable_nat_add_iff 1).mpr hs
    by_cases h0 : ‖h‖ / R = 0
    · have hh0 : ‖h‖ = 0 := (div_eq_zero_iff.mp h0).resolve_right hR_pos.ne'
      refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
      simp only [Finset.mem_singleton] at hn
      simp [bound, hh0, zero_pow hn]
    · refine (hshift.mul_right ((‖h‖ / R)⁻¹)).congr fun n => ?_
      rw [integral_const, smul_eq_mul]
      dsimp [bound]
      push_cast
      calc
        (2 * π)⁻¹ ^ m * M * (torusMeasure m).real Set.univ *
            ((n + 1 : ℝ) ^ m * (‖h‖ / R) ^ (n + 1)) * (‖h‖ / R)⁻¹
            = ((2 * π)⁻¹ ^ m * M * (torusMeasure m).real Set.univ * (n + 1 : ℝ) ^ m * (‖h‖ / R) ^ n) *
                ((‖h‖ / R) * (‖h‖ / R)⁻¹) := by rw [pow_succ]; ring
        _ = (torusMeasure m).real Set.univ * ((2 * π)⁻¹ ^ m * M * (n + 1 : ℝ) ^ m * (‖h‖ / R) ^ n) := by
              rw [mul_inv_cancel₀ h0, mul_one]; ring
  have hnorm_sum : Summable fun n : ℕ => ∫ θ : Fin m → ℝ, ‖F n θ‖ ∂(torusMeasure m) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_) hbound_sum
    exact integral_mono (hF_int n).norm (integrable_const _) (hF_bd n)
  have hhas := hasSum_integral_of_summable_integral_norm hF_int hnorm_sum
  have hint_eq :
      ((2 * π * I : ℂ)⁻¹ ^ m *
        ∫ θ : Fin m → ℝ,
          f (fun i => circleMap (z₀ i) R (θ i)) *
            (∏ i : Fin m, deriv (circleMap (z₀ i) R) (θ i) /
              (circleMap (z₀ i) R (θ i) - (z₀ + h) i))
          ∂(torusMeasure m)) =
      ∫ θ : Fin m → ℝ, ∑' n : ℕ, F n θ ∂(torusMeasure m) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    simpa only [Pi.add_apply] using hptwise θ
  have hterm_eq : ∀ n : ℕ,
      (∫ θ : Fin m → ℝ, F n θ ∂(torusMeasure m)) = polydiscSeries z₀ R f n fun _ => h := by
    intro n
    have hterm_int : ∀ α : degSlice m n,
        Integrable (fun θ : Fin m → ℝ => Cθ θ * ∏ i : Fin m, u θ i ^ α.1 i) (torusMeasure m) :=
      fun α => integrable_torus_of_continuous_bounded (hterm_cont n α) (hterm_bd n α)
    dsimp [F, polydiscSeries]
    rw [integral_finsetSum _ (fun α _ => hterm_int α)]
    simp only [sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [coordMonomialMap_diag]
    have hprod_split :
        (fun θ : Fin m → ℝ => Cθ θ * ∏ i : Fin m, u θ i ^ α.1 i) =
          fun θ : Fin m → ℝ =>
            ((∏ i : Fin m, h i ^ α.1 i) * (2 * π * I : ℂ)⁻¹ ^ m) *
              (f (fun i => circleMap (z₀ i) R (θ i)) *
                (∏ i : Fin m, deriv (circleMap (z₀ i) R) (θ i) /
                  (circleMap (z₀ i) R (θ i) - z₀ i) ^ (α.1 i + 1))) := by
      ext θ
      dsimp [Cθ, u]
      simp only [div_pow]
      have hprod_eq :
          (∏ i : Fin m, deriv (circleMap (z₀ i) R) (θ i) / (circleMap (z₀ i) R (θ i) - z₀ i)) *
              (∏ i : Fin m, h i ^ α.1 i / (circleMap (z₀ i) R (θ i) - z₀ i) ^ α.1 i) =
            (∏ i : Fin m, h i ^ α.1 i) *
              ∏ i : Fin m, deriv (circleMap (z₀ i) R) (θ i) /
                (circleMap (z₀ i) R (θ i) - z₀ i) ^ (α.1 i + 1) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hne : circleMap (z₀ i) R (θ i) - z₀ i ≠ 0 := by
          rw [← norm_ne_zero_iff, norm_circleMap_sub, abs_of_pos hR_pos]
          exact hR_pos.ne'
        rw [pow_succ']
        field_simp [hne]
      rw [mul_assoc, mul_assoc, hprod_eq]
      ring
    rw [hprod_split, integral_const_mul]
    dsimp [polydiscCoeff]
    ring
  rw [hint_eq]
  simpa only [hterm_eq] using hhas

/-- Multivariable complex differentiability on an open subset of `Fin m → ℂ` implies analyticity. -/
theorem differentiableOn_analyticOnNhd_fin :
    ∀ {m : ℕ} {U : Set (Fin m → ℂ)} {f : (Fin m → ℂ) → ℂ},
      IsOpen U → DifferentiableOn ℂ f U → AnalyticOnNhd ℂ f U := by
  intro m U f hU hf z₀ hz₀
  rcases Metric.isOpen_iff.mp hU z₀ hz₀ with ⟨R₀, hR₀_pos, hR₀_sub⟩
  let R : ℝ := R₀ / 2
  have hR_pos : 0 < R := half_pos hR₀_pos
  have hcl : closedBall z₀ R ⊆ U := (closedBall_subset_ball (by dsimp [R]; linarith)).trans hR₀_sub
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall z₀ R).exists_bound_of_continuousOn (hf.continuousOn.mono hcl)
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hf_bd : ∀ z ∈ closedBall z₀ R, ‖f z‖ ≤ M := fun z hz => (hM₀ z hz).trans (le_max_left _ _)
  have hζ_mem : ∀ θ : Fin m → ℝ, (fun i => circleMap (z₀ i) R (θ i)) ∈ closedBall z₀ R := by
    intro θ
    rw [Metric.mem_closedBall, dist_pi_le_iff hR_pos.le]
    intro i
    rw [dist_eq_norm, norm_circleMap_sub, abs_of_pos hR_pos]
  refine ⟨polydiscSeries z₀ R f, ⟨ENNReal.ofReal (R / 2), ?_, ENNReal.ofReal_pos.mpr (by positivity), ?_⟩⟩
  · exact polydiscSeries_radius_ge hR_pos hM_nn fun θ => hf_bd _ (hζ_mem θ)
  · intro h hh
    exact polydisc_hasSum hR_pos hU hcl hf hf_bd hM_nn hh

/-- Variant for maps `(Fin m → ℂ) → ℂ → ℂ` on a product `U ×ˢ V`. -/
theorem differentiableOn_analyticOnNhd_fin_prod {m : ℕ} {U : Set (Fin m → ℂ)} {V : Set ℂ}
    {f : (Fin m → ℂ) → ℂ → ℂ} (hU : IsOpen U) (hV : IsOpen V)
    (hf : DifferentiableOn ℂ (Function.uncurry f) (U ×ˢ V)) :
    AnalyticOnNhd ℂ (Function.uncurry f) (U ×ˢ V) := by
  let e : (Fin (m + 1) → ℂ) ≃L[ℂ] (Fin m → ℂ) × ℂ :=
    { toFun := fun v => (Fin.init v, v (Fin.last m))
      invFun := fun p => Fin.snoc p.1 p.2
      left_inv := fun v => by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · exact Fin.snoc_last _ _
        · intro j; exact Fin.snoc_castSucc _ _ j
      right_inv := fun p => by
        ext <;> simp
      map_add' := fun x y => by
        ext i
        · simp [Fin.init]
        · simp
      map_smul' := fun c x => by
        ext i
        · simp [Fin.init]
        · simp
      continuous_toFun := by
        refine Continuous.prodMk ?_ ((continuous_apply (Fin.last m)).comp continuous_id)
        apply continuous_pi
        intro i
        exact continuous_apply i.castSucc
      continuous_invFun := by
        apply continuous_pi
        intro i
        refine Fin.lastCases ?_ ?_ i
        · simpa using continuous_snd
        · intro j; simp only [Fin.snoc_castSucc]; exact (continuous_apply j).comp continuous_fst }
  let U' : Set (Fin (m + 1) → ℂ) := e ⁻¹' (U ×ˢ V)
  have hU' : IsOpen U' := (hU.prod hV).preimage e.continuous
  have hf' : DifferentiableOn ℂ (Function.uncurry f ∘ e) U' :=
    hf.comp (e : (Fin (m + 1) → ℂ) →L[ℂ] (Fin m → ℂ) × ℂ).differentiableOn fun _ hx => hx
  have han' : AnalyticOnNhd ℂ (Function.uncurry f ∘ e) U' :=
    differentiableOn_analyticOnNhd_fin hU' hf'
  intro p hp
  have h1 : AnalyticAt ℂ (Function.uncurry f ∘ e) (e.symm p) :=
    han' (e.symm p) (by simpa [U'] using hp)
  have h2 : AnalyticAt ℂ ((Function.uncurry f ∘ e) ∘ e.symm) p :=
    h1.comp (e.symm.analyticAt p)
  refine h2.congr (.of_forall fun q => ?_)
  simp

end MultivarCauchy

section ArgumentPrinciple

private lemma analyticOrderAt_ne_top_on_closedBall {W : Set ℂ} {c : ℂ} {ε : ℝ}
    (_hW : IsOpen W) (hε : 0 < ε) (hcl : closedBall c ε ⊆ W)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f W) (hf_sph : ∀ z ∈ sphere c ε, f z ≠ 0) :
    ∀ u ∈ closedBall c ε, analyticOrderAt f u ≠ ⊤ := by
  intro u hu htop
  let z₁ : ℂ := c + (ε : ℂ)
  have hz₁_sph : z₁ ∈ sphere c ε := by
    simp [z₁, mem_sphere_iff_norm, abs_of_pos hε]
  have hz₁_ne : f z₁ ≠ 0 := hf_sph z₁ hz₁_sph
  let γ : ℝ → ℂ := fun t => (1 - t : ℝ) • u + t • z₁
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closedBall c ε := fun t ht =>
    (convex_closedBall c ε).add_smul_sub_mem hu (sphere_subset_closedBall hz₁_sph) ht
      |> fun h => by
        simpa [γ, smul_add, sub_smul, one_smul] using
          (convex_closedBall c ε) hu (sphere_subset_closedBall hz₁_sph)
            (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hγ_cont : Continuous γ := by
    dsimp [γ]
    fun_prop
  let S : Set W := {w : W | analyticOrderAt f w.1 = ⊤}
  have hS_clopen : IsClopen S := hf.isClopen_setOfPred_analyticOrderAt_eq_top
  let φ : Icc (0 : ℝ) 1 → W := fun t => ⟨γ t.1, hcl (hγ_mem t.1 t.2)⟩
  have hφ_cont : Continuous φ :=
    Continuous.subtype_mk (hγ_cont.comp continuous_subtype_val) _
  have hpre_clopen : IsClopen (φ ⁻¹' S) := hS_clopen.preimage hφ_cont
  have h0_mem : (⟨0, left_mem_Icc.mpr zero_le_one⟩ : Icc (0 : ℝ) 1) ∈ φ ⁻¹' S := by
    simpa [φ, γ, S] using htop
  have : ConnectedSpace (Icc (0 : ℝ) 1) := Subtype.connectedSpace (isConnected_Icc zero_le_one)
  have huniv : φ ⁻¹' S = Set.univ :=
    (isClopen_iff.mp hpre_clopen).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨_, h0_mem⟩)
  have h1_mem : (⟨1, right_mem_Icc.mpr zero_le_one⟩ : Icc (0 : ℝ) 1) ∈ φ ⁻¹' S := by
    rw [huniv]; exact Set.mem_univ _
  have h1_top : analyticOrderAt f z₁ = ⊤ := by
    simpa [φ, γ, S] using h1_mem
  have h1_zero : f z₁ = 0 :=
    (analyticOrderAt_eq_top.mp h1_top).self_of_nhds
  exact hz₁_ne h1_zero

private lemma zeros_closedBall_finite {W : Set ℂ} {c : ℂ} {ε : ℝ}
    (hW : IsOpen W) (hε : 0 < ε) (hcl : closedBall c ε ⊆ W)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f W) (hf_sph : ∀ z ∈ sphere c ε, f z ≠ 0) :
    {u ∈ closedBall c ε | f u = 0}.Finite := by
  let Z : Set ℂ := {u ∈ closedBall c ε | f u = 0}
  have hZ_closed : IsClosed Z :=
    (hf.continuousOn.mono hcl).preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton
  have hZ_comp : IsCompact Z := isCompact_closedBall c ε |>.of_isClosed_subset hZ_closed (fun _ hu => hu.1)
  have hord := analyticOrderAt_ne_top_on_closedBall hW hε hcl hf hf_sph
  have hZ_disc : ∀ u ∈ Z, ∃ V : Set ℂ, IsOpen V ∧ u ∈ V ∧ Z ∩ V = {u} := by
    intro u hu
    have hne : analyticOrderAt f u ≠ ⊤ := hord u hu.1
    have hloc : ∀ᶠ z in 𝓝[≠] u, f z ≠ 0 :=
      ((hf u (hcl hu.1)).eventually_eq_zero_or_eventually_ne_zero).resolve_left
        (mt analyticOrderAt_eq_top.mpr hne)
    rw [eventually_nhdsWithin_iff] at hloc
    obtain ⟨V, hV_sub, hV_open, huV⟩ := _root_.mem_nhds_iff.mp hloc
    refine ⟨V, hV_open, huV, ?_⟩
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Z]
    constructor
    · rintro ⟨⟨_, hfz⟩, hzV⟩
      by_contra hzu
      exact hV_sub hzV hzu hfz
    · rintro rfl
      exact ⟨hu, huV⟩
  choose V hV_open hV_mem hV_eq using hZ_disc
  have hcov : Z ⊆ ⋃ u : Z, V u.1 u.2 := fun u hu => Set.mem_iUnion.mpr ⟨⟨u, hu⟩, hV_mem u hu⟩
  obtain ⟨t, ht_cov⟩ := hZ_comp.elim_finite_subcover (fun u : Z => V u.1 u.2)
    (fun u => hV_open u.1 u.2) hcov
  refine Set.Finite.subset (t.image Subtype.val).finite_toSet fun z hz => ?_
  have hz' := ht_cov hz
  simp only [Set.mem_iUnion] at hz'
  obtain ⟨u, hu_t, hzu⟩ := hz'
  have hz_inter : z ∈ Z ∩ V u.1 u.2 := ⟨hz, hzu⟩
  rw [hV_eq u.1 u.2, Set.mem_singleton_iff] at hz_inter
  rw [Finset.coe_image, Set.mem_image]
  exact ⟨u, hu_t, hz_inter.symm⟩

private lemma exists_factor_prod_zeros {W : Set ℂ} (hW : IsOpen W) :
    ∀ (S : Finset ℂ) {f : ℂ → ℂ}, AnalyticOnNhd ℂ f W →
      (∀ u ∈ S, u ∈ W ∧ analyticOrderAt f u ≠ ⊤) →
      ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g W ∧
        (∀ z ∈ W, f z = (∏ u ∈ S, (z - u) ^ analyticOrderNatAt f u) * g z) ∧
        (∀ u ∈ S, g u ≠ 0) := by
  classical
  intro S
  induction S using Finset.induction with
  | empty =>
      intro f hf _
      exact ⟨f, hf, fun z _ => by simp, fun u hu => by simp at hu⟩
  | @insert a S ha ih =>
      intro f hf hS
      obtain ⟨g₁, hg₁_an, hg₁_eq, hg₁_ne⟩ := ih hf fun u hu => hS u (Finset.mem_insert_of_mem hu)
      have haW : a ∈ W := (hS a (Finset.mem_insert_self a S)).1
      have ha_top : analyticOrderAt f a ≠ ⊤ := (hS a (Finset.mem_insert_self a S)).2
      let pS : ℂ → ℂ := fun z => ∏ u ∈ S, (z - u) ^ analyticOrderNatAt f u
      have hpS_an : AnalyticOnNhd ℂ pS W := fun z _ => by
        dsimp [pS]
        fun_prop
      have hpS_ne : pS a ≠ 0 := by
        dsimp [pS]
        change (∏ u ∈ S, (a - u) ^ analyticOrderNatAt f u) ≠ 0
        rw [Finset.prod_ne_zero_iff]
        intro u hu
        exact pow_ne_zero _ (sub_ne_zero.mpr (ne_of_mem_of_not_mem hu ha).symm)
      have hord_g₁ : analyticOrderAt g₁ a = (analyticOrderNatAt f a : ℕ∞) := by
        have hloc : f =ᶠ[𝓝 a] fun z => pS z * g₁ z := by
          filter_upwards [hW.mem_nhds haW] with z hz
          exact hg₁_eq z hz
        have h1 : analyticOrderAt f a = analyticOrderAt pS a + analyticOrderAt g₁ a := by
          rw [analyticOrderAt_congr hloc]
          exact analyticOrderAt_mul (hpS_an a haW) (hg₁_an a haW)
        have hpS_ord : analyticOrderAt pS a = 0 := (hpS_an a haW).analyticOrderAt_eq_zero.mpr hpS_ne
        rw [hpS_ord, zero_add] at h1
        rw [← h1, Nat.cast_analyticOrderNatAt ha_top]
      let k : ℕ := analyticOrderNatAt f a
      obtain ⟨hloc, hhloc_an, hhloc_ne, hhloc_eq⟩ :=
        (hg₁_an a haW).analyticOrderAt_eq_natCast.mp hord_g₁
      let g : ℂ → ℂ := fun z => if z = a then hloc a else g₁ z / (z - a) ^ k
      have hg_diff : DifferentiableOn ℂ g W := by
        intro z hz
        by_cases hza : z = a
        · subst hza
          have hev : g =ᶠ[𝓝 z] hloc := by
            filter_upwards [hhloc_eq] with w hw
            by_cases hwz : w = z
            · simp [g, hwz]
            · simp only [g, hwz, ↓reduceIte, hw, smul_eq_mul, k]
              field_simp [pow_ne_zero (analyticOrderNatAt f z) (sub_ne_zero.mpr hwz)]
          exact (hhloc_an.differentiableAt.congr_of_eventuallyEq hev).differentiableWithinAt
        · have hev : g =ᶠ[𝓝 z] fun w => g₁ w / (w - a) ^ k := by
            filter_upwards [isOpen_ne.mem_nhds hza] with w hw
            simp [g, hw]
          have hd : DifferentiableAt ℂ (fun w => g₁ w / (w - a) ^ k) z :=
            (hg₁_an z hz).differentiableAt.div (((differentiableAt_id.sub_const a).pow k))
              (pow_ne_zero _ (sub_ne_zero.mpr hza))
          exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt
      refine ⟨g, hg_diff.analyticOnNhd hW, ?_, ?_⟩
      · intro z hz
        rw [Finset.prod_insert ha]
        have hg₁_factor : g₁ z = (z - a) ^ k * g z := by
          by_cases hza : z = a
          · subst hza
            have hg₁_self : g₁ z = (z - z) ^ k * hloc z := hhloc_eq.self_of_nhds
            simp [g, hg₁_self]
          · simp [g, hza]
            field_simp [pow_ne_zero k (sub_ne_zero.mpr hza)]
        calc
          f z = (∏ u ∈ S, (z - u) ^ analyticOrderNatAt f u) * g₁ z := hg₁_eq z hz
          _ = (∏ u ∈ S, (z - u) ^ analyticOrderNatAt f u) * ((z - a) ^ k * g z) := by rw [hg₁_factor]
          _ = (z - a) ^ analyticOrderNatAt f a * (∏ u ∈ S, (z - u) ^ analyticOrderNatAt f u) * g z := by
                dsimp [k]; ring
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | huS
        · simp [g, hhloc_ne]
        · have hua : u ≠ a := ne_of_mem_of_not_mem huS ha
          simp only [g, hua, ↓reduceIte]
          exact div_ne_zero (hg₁_ne u huS) (pow_ne_zero _ (sub_ne_zero.mpr hua))

private lemma circleIntegral_pow_mul_sub_inv {c u : ℂ} {ε : ℝ} (hε : 0 < ε) (hu : u ∈ ball c ε)
    (j : ℕ) :
    (2 * π * I : ℂ)⁻¹ * ∮ z in C(c, ε), z ^ j / (z - u) = u ^ j := by
  have hsplit : ∀ z ∈ sphere c ε,
      z ^ j / (z - u) = u ^ j * (z - u)⁻¹ + ∑ l ∈ Finset.range j, z ^ l * u ^ (j - 1 - l) := by
    intro z hz
    have hzu : z - u ≠ 0 := sub_ne_zero.mpr (Metric.sphere_disjoint_ball.ne_of_mem hz hu)
    have hgeom : (z - u) * ∑ l ∈ Finset.range j, z ^ l * u ^ (j - 1 - l) = z ^ j - u ^ j := by
      cases j with
      | zero => simp
      | succ j =>
          simpa [Nat.succ_sub_one, mul_comm] using geom_sum₂_mul z u (j + 1)
    field_simp [hzu]
    linear_combination -hgeom
  have hcongr :
      (∮ z in C(c, ε), z ^ j / (z - u)) =
        ∮ z in C(c, ε), (u ^ j * (z - u)⁻¹ + ∑ l ∈ Finset.range j, z ^ l * u ^ (j - 1 - l)) :=
    circleIntegral.integral_congr hε.le hsplit
  let f₁ : ℂ → ℂ := fun z => u ^ j * (z - u)⁻¹
  let f₂ : ℂ → ℂ := fun z => ∑ l ∈ Finset.range j, z ^ l * u ^ (j - 1 - l)
  have hf₁_int : CircleIntegrable f₁ c ε := by
    have hc : ContinuousOn f₁ (sphere c ε) := fun z hz => by
      have hzu : z - u ≠ 0 := sub_ne_zero.mpr (Metric.sphere_disjoint_ball.ne_of_mem hz hu)
      exact ((differentiableAt_const (𝕜 := ℂ) (u ^ j)).mul
        ((differentiableAt_id.sub_const u).inv hzu)).continuousAt.continuousWithinAt
    exact hc.circleIntegrable hε.le
  have hf₂_int : CircleIntegrable f₂ c ε := by
    have hd : Differentiable ℂ f₂ := by
      dsimp [f₂]; fun_prop
    exact hd.continuous.continuousOn.circleIntegrable hε.le
  have hf₂_zero : (∮ z in C(c, ε), f₂ z) = 0 := by
    have hd : Differentiable ℂ f₂ := by dsimp [f₂]; fun_prop
    exact hd.differentiableOn.diffContOnCl.circleIntegral_eq_zero hε.le
  have hf₁_val : (2 * π * I : ℂ)⁻¹ • ∮ z in C(c, ε), (z - u)⁻¹ • (u ^ j) = u ^ j :=
    (differentiable_const (u ^ j)).differentiableOn.diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hu
  have hf₁_eq : (∮ z in C(c, ε), f₁ z) = ∮ z in C(c, ε), (z - u)⁻¹ • (u ^ j) := by
    refine circleIntegral.integral_congr hε.le fun z _ => ?_
    simp [f₁, smul_eq_mul, mul_comm]
  rw [hcongr, circleIntegral.integral_add hf₁_int hf₂_int, hf₂_zero, add_zero, hf₁_eq]
  simpa [smul_eq_mul] using hf₁_val

private lemma hasDerivAt_finset_prod' {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {f : ι → ℂ → ℂ} {f' : ι → ℂ}
    {z : ℂ} (hf : ∀ u ∈ s, HasDerivAt (f u) (f' u) z) :
    HasDerivAt (fun w => ∏ u ∈ s, f u w)
      (∑ u ∈ s, f' u * ∏ v ∈ s.erase u, f v z) z := by
  induction s using Finset.induction with
  | empty => simp [hasDerivAt_const]
  | @insert a s ha ih =>
      have hfn : (fun w => ∏ u ∈ insert a s, f u w) = fun w => f a w * ∏ u ∈ s, f u w := by
        ext w; exact Finset.prod_insert ha
      rw [hfn, Finset.sum_insert ha]
      have hmul := (hf a (Finset.mem_insert_self a s)).mul
        (ih fun u hu => hf u (Finset.mem_insert_of_mem hu))
      refine hmul.congr_deriv ?_
      rw [Finset.erase_insert ha, Finset.mul_sum]
      have hterm :
          (∑ u ∈ s, f a z * (f' u * ∏ v ∈ s.erase u, f v z)) =
            ∑ u ∈ s, f' u * ∏ v ∈ (insert a s).erase u, f v z := by
        refine Finset.sum_congr rfl fun u hu => ?_
        have her : (insert a s).erase u = insert a (s.erase u) := by
          have hua : a ≠ u := (ne_of_mem_of_not_mem hu ha).symm
          ext v
          simp only [Finset.mem_erase, Finset.mem_insert]
          by_cases hva : v = a
          · simp [hva, hua]
          · simp [hva]
        rw [her, Finset.prod_insert (by simp [ha])]
        ring
      rw [← hterm]

/-- Argument principle for power sums: `(2πi)⁻¹ ∮ z^j (f'(z)/f(z)) dz = ∑ ord(u) u^j`. -/
theorem circleIntegral_pow_mul_logDeriv {W : Set ℂ} {c : ℂ} {ε : ℝ}
    (hW : IsOpen W) (hε : 0 < ε) (hcl : closedBall c ε ⊆ W)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f W) (hf_sph : ∀ z ∈ sphere c ε, f z ≠ 0) (j : ℕ) :
    ∃ Z : Finset ℂ,
      (↑Z = {u ∈ ball c ε | f u = 0}) ∧
      ((2 * π * I : ℂ)⁻¹ * ∮ z in C(c, ε), z ^ j * (deriv f z / f z)) =
        ∑ u ∈ Z, (analyticOrderNatAt f u : ℂ) * u ^ j := by
  classical
  have hZ_fin := zeros_closedBall_finite hW hε hcl hf hf_sph
  let Z : Finset ℂ := hZ_fin.toFinset
  have hZ_ball : (↑Z : Set ℂ) = {u ∈ ball c ε | f u = 0} := by
    ext u
    simp only [Z, Set.mem_ofPred_eq]
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hu_cl, hfu⟩
      rw [Metric.mem_closedBall] at hu_cl
      rw [Metric.mem_ball]
      refine ⟨lt_of_le_of_ne hu_cl ?_, hfu⟩
      intro heq
      exact hf_sph u heq hfu
    · rintro ⟨hu_b, hfu⟩
      exact ⟨ball_subset_closedBall hu_b, hfu⟩
  have hord := analyticOrderAt_ne_top_on_closedBall hW hε hcl hf hf_sph
  obtain ⟨g, hg_an, hg_eq, hg_neZ⟩ := exists_factor_prod_zeros hW Z hf fun u hu => by
    have hu_cl : u ∈ closedBall c ε := by
      have : u ∈ {v ∈ closedBall c ε | f v = 0} := hZ_fin.mem_toFinset.mp hu
      exact this.1
    exact ⟨hcl hu_cl, hord u hu_cl⟩
  have hg_ne_cl : ∀ z ∈ closedBall c ε, g z ≠ 0 := by
    intro z hz hgz
    have hfz : f z = 0 := by
      rw [hg_eq z (hcl hz), hgz, mul_zero]
    have hzZ : z ∈ Z := hZ_fin.mem_toFinset.mpr ⟨hz, hfz⟩
    exact hg_neZ z hzZ hgz
  have hlogDeriv : ∀ z ∈ sphere c ε,
      z ^ j * (deriv f z / f z) =
        (∑ u ∈ Z, (analyticOrderNatAt f u : ℂ) * (z ^ j / (z - u))) +
          z ^ j * (deriv g z / g z) := by
    intro z hz
    have hzW : z ∈ W := hcl (sphere_subset_closedBall hz)
    have hfz_ne : f z ≠ 0 := hf_sph z hz
    have hgz_ne : g z ≠ 0 := hg_ne_cl z (sphere_subset_closedBall hz)
    have hzu_ne : ∀ u ∈ Z, z - u ≠ 0 := by
      intro u hu
      have hu_ball : u ∈ ball c ε := by
        have : u ∈ (↑Z : Set ℂ) := hu
        rw [hZ_ball] at this
        exact this.1
      exact sub_ne_zero.mpr (Metric.sphere_disjoint_ball.ne_of_mem hz hu_ball)
    let p : ℂ → ℂ := fun w => ∏ u ∈ Z, (w - u) ^ analyticOrderNatAt f u
    have hp_ne : p z ≠ 0 := by
      dsimp [p]
      change (∏ u ∈ Z, (z - u) ^ analyticOrderNatAt f u) ≠ 0
      rw [Finset.prod_ne_zero_iff]
      intro u hu
      exact pow_ne_zero _ (hzu_ne u hu)
    have hderiv_p : HasDerivAt p (p z * ∑ u ∈ Z, (analyticOrderNatAt f u : ℂ) / (z - u)) z := by
      have hterm : ∀ u ∈ Z, HasDerivAt (fun w => (w - u) ^ analyticOrderNatAt f u)
          ((analyticOrderNatAt f u : ℂ) * (z - u) ^ (analyticOrderNatAt f u - 1)) z := by
        intro u _
        simpa using ((hasDerivAt_id z).sub_const u).fun_pow (analyticOrderNatAt f u)
      have hprod := hasDerivAt_finset_prod' Z hterm
      refine hprod.congr_deriv ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hsplit : p z = (z - u) ^ analyticOrderNatAt f u *
          ∏ v ∈ Z.erase u, (z - v) ^ analyticOrderNatAt f v :=
        (Finset.mul_prod_erase Z (fun v => (z - v) ^ analyticOrderNatAt f v) hu).symm
      rw [hsplit]
      have hzu := hzu_ne u hu
      cases hk : analyticOrderNatAt f u with
      | zero => simp
      | succ k =>
          rw [Nat.add_sub_cancel, pow_succ]
          field_simp [hzu]
    have hf_loc : f =ᶠ[𝓝 z] fun w => p w * g w := by
      filter_upwards [hW.mem_nhds hzW] with w hw
      exact hg_eq w hw
    have hderiv_f : deriv f z =
        (p z * ∑ u ∈ Z, (analyticOrderNatAt f u : ℂ) / (z - u)) * g z + p z * deriv g z := by
      rw [hf_loc.deriv_eq]
      exact (hderiv_p.mul (hg_an z hzW).differentiableAt.hasDerivAt).deriv
    have hf_val : f z = p z * g z := hg_eq z hzW
    rw [hderiv_f, hf_val]
    have h1 : ((p z * ∑ u ∈ Z, (analyticOrderNatAt f u : ℂ) / (z - u)) * g z + p z * deriv g z) /
          (p z * g z) =
        (∑ u ∈ Z, (analyticOrderNatAt f u : ℂ) / (z - u)) + deriv g z / g z := by
      field_simp [hp_ne, hgz_ne]
    rw [h1, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    ring
  have hcongr :
      (∮ z in C(c, ε), z ^ j * (deriv f z / f z)) =
        ∮ z in C(c, ε),
          ((∑ u ∈ Z, (analyticOrderNatAt f u : ℂ) * (z ^ j / (z - u))) +
            z ^ j * (deriv g z / g z)) :=
    circleIntegral.integral_congr hε.le hlogDeriv
  let G_fn : ℂ → ℂ := fun z => z ^ j * (deriv g z / g z)
  have hG_diff : DifferentiableOn ℂ G_fn (closedBall c ε) := by
    intro z hz
    have hzW : z ∈ W := hcl hz
    have hgz : g z ≠ 0 := hg_ne_cl z hz
    have hd : DifferentiableAt ℂ G_fn z :=
      (differentiableAt_id.pow j).mul ((hg_an.deriv z hzW).differentiableAt.div
        (hg_an z hzW).differentiableAt hgz)
    exact hd.differentiableWithinAt
  have hG_zero : (∮ z in C(c, ε), G_fn z) = 0 := by
    have hdc : DiffContOnCl ℂ G_fn (ball c ε) :=
      ⟨hG_diff.mono ball_subset_closedBall,
        hG_diff.continuousOn.mono (by rw [closure_ball c hε.ne'])⟩
    exact hdc.circleIntegral_eq_zero hε.le
  have hG_int : CircleIntegrable G_fn c ε :=
    hG_diff.continuousOn.mono sphere_subset_closedBall |>.circleIntegrable hε.le
  have hterm_int : ∀ u ∈ Z, CircleIntegrable (fun z => (analyticOrderNatAt f u : ℂ) * (z ^ j / (z - u))) c ε := by
    intro u hu
    have hu_ball : u ∈ ball c ε := by
      have : u ∈ (↑Z : Set ℂ) := hu
      rw [hZ_ball] at this
      exact this.1
    have hc : ContinuousOn (fun z => (analyticOrderNatAt f u : ℂ) * (z ^ j / (z - u))) (sphere c ε) :=
      fun z hz =>
        ((differentiableAt_const _).mul ((differentiableAt_id.pow j).div
          (differentiableAt_id.sub_const u)
          (sub_ne_zero.mpr (Metric.sphere_disjoint_ball.ne_of_mem hz hu_ball)))).continuousAt.continuousWithinAt
    exact hc.circleIntegrable hε.le
  have hsum_int : CircleIntegrable
      (fun z => ∑ u ∈ Z, (analyticOrderNatAt f u : ℂ) * (z ^ j / (z - u))) c ε := by
    have hsum_fun :
        (fun z => ∑ u ∈ Z, (analyticOrderNatAt f u : ℂ) * (z ^ j / (z - u))) =
          ∑ u ∈ Z, fun z => (analyticOrderNatAt f u : ℂ) * (z ^ j / (z - u)) := by
      ext z; simp
    rw [hsum_fun]
    exact CircleIntegrable.sum Z hterm_int
  rw [hcongr, circleIntegral.integral_add hsum_int hG_int, hG_zero, add_zero]
  have hsum_eq :
      (∮ z in C(c, ε), ∑ u ∈ Z, (analyticOrderNatAt f u : ℂ) * (z ^ j / (z - u))) =
        ∑ u ∈ Z, (analyticOrderNatAt f u : ℂ) * (∮ z in C(c, ε), z ^ j / (z - u)) := by
    rw [circleIntegral_eq_integral_Ioc]
    have h1 :
        (fun θ : ℝ => deriv (circleMap c ε) θ •
          ∑ u ∈ Z, (analyticOrderNatAt f u : ℂ) * (circleMap c ε θ ^ j / (circleMap c ε θ - u))) =
        fun θ : ℝ => ∑ u ∈ Z,
          (analyticOrderNatAt f u : ℂ) *
            (deriv (circleMap c ε) θ • (circleMap c ε θ ^ j / (circleMap c ε θ - u))) := by
      ext θ
      simp only [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      ring
    rw [h1, integral_finsetSum Z fun u hu => ?_]
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [integral_const_mul, circleIntegral_eq_integral_Ioc (fun z => z ^ j / (z - u)) c ε]
    · have hu_ball : u ∈ ball c ε := by
        have : u ∈ (↑Z : Set ℂ) := hu
        rw [hZ_ball] at this
        exact this.1
      have h2_cont : Continuous fun θ : ℝ =>
          deriv (circleMap c ε) θ • (circleMap c ε θ ^ j / (circleMap c ε θ - u)) := by
        simp only [deriv_circleMap, smul_eq_mul]
        rw [continuous_iff_continuousAt]
        intro θ
        have hzu : circleMap c ε θ - u ≠ 0 :=
          sub_ne_zero.mpr (Metric.sphere_disjoint_ball.ne_of_mem
            (circleMap_mem_sphere c hε.le θ) hu_ball)
        have h1 : ContinuousAt (fun t : ℝ => circleMap 0 ε t * I) θ :=
          (continuous_circleMap 0 ε).continuousAt.mul continuousAt_const
        have h2' : ContinuousAt (fun t : ℝ => circleMap c ε t ^ j / (circleMap c ε t - u)) θ :=
          ((continuous_circleMap c ε).continuousAt.pow j).div
            ((continuous_circleMap c ε).continuousAt.sub continuousAt_const) hzu
        exact h1.mul h2'
      have h2 : Integrable
          (fun θ => deriv (circleMap c ε) θ • (circleMap c ε θ ^ j / (circleMap c ε θ - u)))
          (volume.restrict (Ι 0 (2 * π))) := by
        rw [Set.uIoc_of_le Real.two_pi_pos.le]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
          (h2_cont.intervalIntegrable 0 (2 * π))
      exact h2.const_mul (analyticOrderNatAt f u : ℂ)
  refine ⟨Z, hZ_ball, ?_⟩
  rw [hsum_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu_ball : u ∈ ball c ε := by
    have : u ∈ (↑Z : Set ℂ) := hu
    rw [hZ_ball] at this
    exact this.1
  calc
    (2 * π * I : ℂ)⁻¹ * ((analyticOrderNatAt f u : ℂ) * ∮ z in C(c, ε), z ^ j / (z - u))
        = (analyticOrderNatAt f u : ℂ) * ((2 * π * I : ℂ)⁻¹ * ∮ z in C(c, ε), z ^ j / (z - u)) := by
          ring
    _ = (analyticOrderNatAt f u : ℂ) * u ^ j := by
          rw [circleIntegral_pow_mul_sub_inv hε hu_ball j]

end ArgumentPrinciple

section HolomorphicPowerSums

/-- Contour power sum `S_j(z) = (2πi)⁻¹ ∮_{C(c, ε)} r^j (∂_r P(z,r) / P(z,r)) dr`. -/
def rootPowerSum {m : ℕ} (P : (Fin m → ℂ) → ℂ → ℂ) (c : ℂ) (ε : ℝ) (j : ℕ)
    (z : Fin m → ℂ) : ℂ :=
  (2 * π * I : ℂ)⁻¹ * ∮ r in C(c, ε), r ^ j * (deriv (P z) r / P z r)

/-- Root-counting integral `S_0(z)` on `ball c ε`. -/
def rootCount {m : ℕ} (P : (Fin m → ℂ) → ℂ → ℂ) (c : ℂ) (ε : ℝ) (z : Fin m → ℂ) : ℂ :=
  rootPowerSum P c ε 0 z

/-- Root mean `R(z) = d⁻¹ S_1(z)` for a local `d`-sheeted branch. -/
def rootMean {m : ℕ} (P : (Fin m → ℂ) → ℂ → ℂ) (c : ℂ) (ε : ℝ) (d : ℕ)
    (z : Fin m → ℂ) : ℂ :=
  (d : ℂ)⁻¹ * rootPowerSum P c ε 1 z

theorem analyticOnNhd_rootPowerSum {m : ℕ} {U : Set (Fin m → ℂ)} {W : Set ℂ}
    {c : ℂ} {ε : ℝ} (hU : IsOpen U) (hW : IsOpen W) (hε : 0 < ε) (hcl : closedBall c ε ⊆ W)
    {P : (Fin m → ℂ) → ℂ → ℂ} (hP : AnalyticOnNhd ℂ (Function.uncurry P) (U ×ˢ W))
    (hP_sph : ∀ z ∈ U, ∀ r ∈ sphere c ε, P z r ≠ 0) (j : ℕ) :
    AnalyticOnNhd ℂ (rootPowerSum P c ε j) U := by
  refine differentiableOn_analyticOnNhd_fin hU fun z₀ hz₀ => ?_
  rcases Metric.isOpen_iff.mp hU z₀ hz₀ with ⟨δ₀, hδ₀_pos, hδ₀_sub⟩
  let δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀_pos
  have hcl_z : closedBall z₀ δ ⊆ U :=
    (closedBall_subset_ball (by dsimp [δ]; linarith)).trans hδ₀_sub
  let dP : (Fin m → ℂ) → ℂ → ℂ := fun z r =>
    fderiv ℂ (Function.uncurry P) (z, r) (0, 1)
  have hdP_an : AnalyticOnNhd ℂ (Function.uncurry dP) (U ×ˢ W) := by
    have hfd : AnalyticOnNhd ℂ (fderiv ℂ (Function.uncurry P)) (U ×ˢ W) :=
      hP.fderiv_of_isOpen (hU.prod hW)
    intro p hp
    exact ((ContinuousLinearMap.apply ℂ ℂ ((0 : Fin m → ℂ), (1 : ℂ))).analyticAt _).comp (hfd p hp)
  have hdP_eq : ∀ z ∈ U, ∀ r ∈ W, deriv (P z) r = dP z r := by
    intro z hz r hr
    have h1 := ((hP (z, r) ⟨hz, hr⟩).differentiableAt.hasFDerivAt).comp r
      ((hasFDerivAt_const z r).prodMk (hasFDerivAt_id r))
    have hcomp : HasDerivAt (fun t : ℂ => P z t) (dP z r) r := by
      rw [hasDerivAt_iff_hasFDerivAt]
      refine h1.congr_fderiv ?_
      ext
      simp [dP]
    exact hcomp.deriv
  let F : (Fin m → ℂ) → ℂ → ℂ := fun z r => r ^ j * (dP z r / P z r)
  let V_open : Set ((Fin m → ℂ) × ℂ) := (U ×ˢ W) ∩ Function.uncurry P ⁻¹' {0}ᶜ
  have hV_open : IsOpen V_open := by
    rw [isOpen_iff_mem_nhds]
    rintro p ⟨hp1, hp2⟩
    have hP_cont : ContinuousAt (Function.uncurry P) p := (hP p hp1).continuousAt
    exact inter_mem ((hU.prod hW).mem_nhds hp1) (hP_cont.preimage_mem_nhds (isOpen_ne.mem_nhds hp2))
  have hF_an : AnalyticOnNhd ℂ (Function.uncurry F) V_open := by
    intro p hp
    have hpUW : p ∈ U ×ˢ W := hp.1
    have hp_ne : P p.1 p.2 ≠ 0 := hp.2
    have h1 : AnalyticAt ℂ (fun q : (Fin m → ℂ) × ℂ => q.2 ^ j) p :=
      ((ContinuousLinearMap.snd ℂ (Fin m → ℂ) ℂ).analyticAt p).pow j
    have h2 : AnalyticAt ℂ (Function.uncurry dP) p := hdP_an p hpUW
    have h3 : AnalyticAt ℂ (Function.uncurry P) p := hP p hpUW
    exact h1.mul (h2.div h3 hp_ne)
  let F' : (Fin m → ℂ) → ℂ → (Fin m → ℂ) →L[ℂ] ℂ := fun z r =>
    (fderiv ℂ (Function.uncurry F) (z, r)).comp (ContinuousLinearMap.inl ℂ (Fin m → ℂ) ℂ)
  have hsub_V : closedBall z₀ δ ×ˢ sphere c ε ⊆ V_open := by
    rintro ⟨z, r⟩ ⟨hz, hr⟩
    exact ⟨⟨hcl_z hz, hcl (sphere_subset_closedBall hr)⟩, hP_sph z (hcl_z hz) r hr⟩
  have hF'_cont : ContinuousOn (fun p : (Fin m → ℂ) × ℂ => F' p.1 p.2)
      (closedBall z₀ δ ×ˢ sphere c ε) := by
    have hfd_F : AnalyticOnNhd ℂ (fderiv ℂ (Function.uncurry F)) V_open :=
      hF_an.fderiv_of_isOpen hV_open
    let compInl : (((Fin m → ℂ) × ℂ) →L[ℂ] ℂ) →L[ℂ] ((Fin m → ℂ) →L[ℂ] ℂ) :=
      (ContinuousLinearMap.compL ℂ (Fin m → ℂ) ((Fin m → ℂ) × ℂ) ℂ).flip
        (ContinuousLinearMap.inl ℂ (Fin m → ℂ) ℂ)
    have hcomp_an : AnalyticOnNhd ℂ (fun p : (Fin m → ℂ) × ℂ => F' p.1 p.2) V_open := by
      intro p hp
      exact (compInl.analyticAt _).comp (hfd_F p hp)
    exact hcomp_an.continuousOn.mono hsub_V
  have hcomp_prod : IsCompact (closedBall z₀ δ ×ˢ sphere c ε) :=
    (isCompact_closedBall z₀ δ).prod (isCompact_sphere c ε)
  obtain ⟨B₀, hB₀⟩ := hcomp_prod.exists_bound_of_continuousOn hF'_cont
  let B : ℝ := max B₀ 0
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (fun θ : ℝ => F z (circleMap c ε θ))
      (volume.restrict (Ι 0 (2 * π))) := by
    filter_upwards [ball_mem_nhds z₀ hδ_pos] with z hz
    have hcont : Continuous fun θ : ℝ => F z (circleMap c ε θ) := by
      rw [continuous_iff_continuousAt]
      intro θ
      have hzr : (z, circleMap c ε θ) ∈ V_open :=
        hsub_V ⟨ball_subset_closedBall hz, circleMap_mem_sphere c hε.le θ⟩
      exact (hF_an (z, circleMap c ε θ) hzr).continuousAt.comp
        (f := fun t : ℝ => (z, circleMap c ε t))
        (continuousAt_const.prodMk (continuous_circleMap c ε).continuousAt)
    exact hcont.aestronglyMeasurable
  have hF_int : CircleIntegrable (F z₀) c ε := by
    have hc : ContinuousOn (F z₀) (sphere c ε) := fun r hr =>
      ((hF_an (z₀, r) (hsub_V ⟨mem_closedBall_self hδ_pos.le, hr⟩)).continuousAt.comp
        (f := fun t : ℂ => (z₀, t))
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    exact hc.circleIntegrable hε.le
  have hF'_meas : AEStronglyMeasurable (fun θ : ℝ => F' z₀ (circleMap c ε θ))
      (volume.restrict (Ι 0 (2 * π))) := by
    have hcont : Continuous fun θ : ℝ => F' z₀ (circleMap c ε θ) := by
      rw [continuous_iff_continuousAt]
      intro θ
      have hzr : (z₀, circleMap c ε θ) ∈ V_open :=
        hsub_V ⟨mem_closedBall_self hδ_pos.le, circleMap_mem_sphere c hε.le θ⟩
      have hfd_F : AnalyticOnNhd ℂ (fderiv ℂ (Function.uncurry F)) V_open :=
        hF_an.fderiv_of_isOpen hV_open
      let compInl : (((Fin m → ℂ) × ℂ) →L[ℂ] ℂ) →L[ℂ] ((Fin m → ℂ) →L[ℂ] ℂ) :=
        (ContinuousLinearMap.compL ℂ (Fin m → ℂ) ((Fin m → ℂ) × ℂ) ℂ).flip
          (ContinuousLinearMap.inl ℂ (Fin m → ℂ) ℂ)
      have hF'_an : AnalyticAt ℂ (fun p : (Fin m → ℂ) × ℂ => F' p.1 p.2) (z₀, circleMap c ε θ) :=
        (compInl.analyticAt _).comp (hfd_F _ hzr)
      exact hF'_an.continuousAt.comp (f := fun t : ℝ => (z₀, circleMap c ε t))
        (continuousAt_const.prodMk (continuous_circleMap c ε).continuousAt)
    exact hcont.aestronglyMeasurable
  have hdiff_pt : ∀ r ∈ sphere c |ε|, ∀ z ∈ ball z₀ δ,
      HasFDerivAt (fun x => F x r) (F' z r) z := by
    intro r hr z hz
    rw [abs_of_pos hε] at hr
    have hzr_V : (z, r) ∈ V_open := hsub_V ⟨ball_subset_closedBall hz, hr⟩
    have hF_fd := (hF_an (z, r) hzr_V).differentiableAt.hasFDerivAt
    have hinl : HasFDerivAt (fun x : Fin m → ℂ => (x, r))
        (ContinuousLinearMap.inl ℂ (Fin m → ℂ) ℂ) z :=
      (hasFDerivAt_id z).prodMk (hasFDerivAt_const r z)
    exact hF_fd.comp z hinl
  have hderiv_int := hasFDerivAt_circleIntegral_of_dominated_of_fderiv_le
    (s := ball z₀ δ) (bound := fun _ => B) (ball_mem_nhds z₀ hδ_pos)
    hF_meas hF_int hF'_meas
    (fun r hr z hz => by
      rw [abs_of_pos hε] at hr
      exact (hB₀ (z, r) ⟨ball_subset_closedBall hz, hr⟩).trans (le_max_left _ _))
    (continuousOn_const.circleIntegrable hε.le)
    hdiff_pt
  have heq_nhds : rootPowerSum P c ε j =ᶠ[𝓝 z₀]
      fun z => (2 * π * I : ℂ)⁻¹ * ∮ r in C(c, ε), F z r := by
    filter_upwards [ball_mem_nhds z₀ hδ_pos] with z hz
    have hzU : z ∈ U := hcl_z (ball_subset_closedBall hz)
    dsimp [rootPowerSum]
    congr 1
    refine circleIntegral.integral_congr hε.le fun r hr => ?_
    have hrW : r ∈ W := hcl (sphere_subset_closedBall hr)
    dsimp [F]
    rw [hdP_eq z hzU r hrW]
  exact ((hderiv_int.differentiableAt.const_mul (2 * π * I : ℂ)⁻¹).congr_of_eventuallyEq
    heq_nhds).differentiableWithinAt

end HolomorphicPowerSums

section NewtonPowerSums

open Polynomial

private lemma analyticAt_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} (s : Finset ι) (f : ι → E → ℂ) (x : E)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    AnalyticAt ℂ (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [analyticAt_const]
  | @insert a s ha ih =>
      have hfn : (fun y => ∑ i ∈ insert a s, f i y) = fun y => f a y + ∑ i ∈ s, f i y := by
        ext y; exact Finset.sum_insert ha
      rw [hfn]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma mvPolynomial_eval_esymm {d : ℕ} (r : Fin d → ℂ) (k : ℕ) :
    MvPolynomial.eval r (MvPolynomial.esymm (Fin d) ℂ k) =
      (Finset.univ.val.map r).esymm k := by
  rw [MvPolynomial.esymm_eq_multiset_esymm (Fin d) ℂ]
  simp only [Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map, Function.comp_def]
  rw [map_multiset_sum, Multiset.map_map]
  congr 1
  rw [Multiset.map_congr rfl]
  intro t _
  simp only [Function.comp_def]
  rw [map_multiset_prod, Multiset.map_map]
  congr 1
  rw [Multiset.map_congr rfl]
  intro i _
  simp

private lemma mvPolynomial_eval_psum {d : ℕ} (r : Fin d → ℂ) (k : ℕ) :
    MvPolynomial.eval r (MvPolynomial.psum (Fin d) ℂ k) = ∑ i : Fin d, r i ^ k := by
  simp [MvPolynomial.psum]

/-- Elementary symmetric quantities reconstructed recursively from power sums `S 1, S 2, ...`.
When `S j = ∑ i, r i ^ j` for `1 ≤ j ≤ k`, `esymmFromPowerSums S k` equals the `k`-th
elementary symmetric polynomial evaluated at `r`. -/
def esymmFromPowerSums (S : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 =>
      ((n + 1 : ℕ) : ℂ)⁻¹ * (-1 : ℂ) ^ (n + 2) *
        ∑ i : Fin (n + 1), (-1 : ℂ) ^ (i : ℕ) * esymmFromPowerSums S (i : ℕ) * S (n + 1 - i)
termination_by k => k
decreasing_by exact i.isLt

lemma esymmFromPowerSums_zero (S : ℕ → ℂ) : esymmFromPowerSums S 0 = 1 := by
  rw [esymmFromPowerSums]

lemma esymmFromPowerSums_one (S : ℕ → ℂ) : esymmFromPowerSums S 1 = S 1 := by
  rw [esymmFromPowerSums]
  simp [esymmFromPowerSums_zero]

lemma esymmFromPowerSums_eq_mvPolynomial_eval {d : ℕ} (r : Fin d → ℂ) (S : ℕ → ℂ) :
    ∀ k : ℕ, (∀ j ∈ Finset.Icc 1 k, S j = ∑ t : Fin d, r t ^ j) →
      esymmFromPowerSums S k = MvPolynomial.eval r (MvPolynomial.esymm (Fin d) ℂ k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      cases k with
      | zero =>
          intro _
          rw [esymmFromPowerSums_zero, MvPolynomial.esymm_zero, map_one]
      | succ n =>
          intro hS
          rw [esymmFromPowerSums]
          have hnew := congr_arg (MvPolynomial.eval r)
            (MvPolynomial.mul_esymm_eq_sum (Fin d) ℂ (n + 1))
          simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum] at hnew
          have hsum_eq :
              (∑ i : Fin (n + 1),
                (-1 : ℂ) ^ (i : ℕ) * esymmFromPowerSums S (i : ℕ) * S (n + 1 - (i : ℕ))) =
              ∑ a ∈ Finset.antidiagonal (n + 1) with a.1 < n + 1,
                (-1 : ℂ) ^ a.1 * MvPolynomial.eval r (MvPolynomial.esymm (Fin d) ℂ a.1) *
                  MvPolynomial.eval r (MvPolynomial.psum (Fin d) ℂ a.2) := by
            refine Finset.sum_bij (fun i _ => ((i : ℕ), n + 1 - (i : ℕ))) ?_ ?_ ?_ ?_
            · intro i _
              rw [Finset.mem_filter, Finset.mem_antidiagonal]
              exact ⟨Nat.add_sub_cancel' i.isLt.le, i.isLt⟩
            · intro i₁ _ i₂ _ h
              ext
              exact congr_arg Prod.fst h
            · intro a ha
              rw [Finset.mem_filter, Finset.mem_antidiagonal] at ha
              refine ⟨⟨a.1, ha.2⟩, Finset.mem_univ _, ?_⟩
              ext
              · rfl
              · simp [← ha.1]
            · intro i _
              have hi_lt : (i : ℕ) < n + 1 := i.isLt
              have hS_ih : ∀ j ∈ Finset.Icc 1 (i : ℕ), S j = ∑ t : Fin d, r t ^ j := by
                intro j hj
                exact hS j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
                  (Finset.mem_Icc.mp hj).2.trans hi_lt.le⟩)
              have hS_sub : S (n + 1 - (i : ℕ)) = ∑ t : Fin d, r t ^ (n + 1 - (i : ℕ)) := by
                apply hS
                rw [Finset.mem_Icc]
                omega
              rw [ih (i : ℕ) hi_lt hS_ih, hS_sub, mvPolynomial_eval_psum]
          rw [hsum_eq, mul_assoc, show (n + 2 : ℕ) = n + 1 + 1 from rfl, ← hnew]
          have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
          field_simp [hne]

lemma analyticOnNhd_esymmFromPowerSums {m : ℕ} {U : Set (Fin m → ℂ)}
    (S : ℕ → (Fin m → ℂ) → ℂ) :
    ∀ k : ℕ, (∀ j ∈ Finset.Icc 1 k, AnalyticOnNhd ℂ (S j) U) →
      AnalyticOnNhd ℂ (fun z => esymmFromPowerSums (fun j => S j z) k) U := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      cases k with
      | zero =>
          intro _ z _
          simp only [esymmFromPowerSums_zero]
          exact analyticAt_const
      | succ n =>
          intro hS z hz
          have hfun :
              (fun w => esymmFromPowerSums (fun j => S j w) (n + 1)) =
              fun w => ((n + 1 : ℕ) : ℂ)⁻¹ * (-1 : ℂ) ^ (n + 2) *
                ∑ i : Fin (n + 1), (-1 : ℂ) ^ (i : ℕ) *
                  esymmFromPowerSums (fun j => S j w) (i : ℕ) * S (n + 1 - i) w := by
            ext w; rw [esymmFromPowerSums]
          rw [hfun]
          refine analyticAt_const.mul (analyticAt_finset_sum Finset.univ _ z fun i _ => ?_)
          have hi_lt : (i : ℕ) < n + 1 := i.isLt
          have h_ih := ih (i : ℕ) hi_lt (fun j hj => hS j (Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans hi_lt.le⟩)) z hz
          have h_S : AnalyticAt ℂ (S (n + 1 - i)) z := by
            apply hS _ _ z hz
            rw [Finset.mem_Icc]
            omega
          exact (analyticAt_const.mul h_ih).mul h_S

/-- Monic polynomial of degree `d` whose coefficients are given by Newton's identities
applied to the power sums `S 1, ..., S d`. -/
def monicPolyFromPowerSums (d : ℕ) (S : ℕ → ℂ) : ℂ[X] :=
  X ^ d + ∑ j ∈ Finset.Ico 1 (d + 1), C ((-1 : ℂ) ^ j * esymmFromPowerSums S j) * X ^ (d - j)

lemma monicPolyFromPowerSums_eq_sum (d : ℕ) (S : ℕ → ℂ) :
    monicPolyFromPowerSums d S =
      ∑ j ∈ Finset.range (d + 1), C ((-1 : ℂ) ^ j * esymmFromPowerSums S j) * X ^ (d - j) := by
  rw [monicPolyFromPowerSums, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos d)]
  simp [esymmFromPowerSums_zero]

private lemma monicPolyFromPowerSums_tail_degree_lt (d : ℕ) (S : ℕ → ℂ) :
    (∑ j ∈ Finset.Ico 1 (d + 1),
      C ((-1 : ℂ) ^ j * esymmFromPowerSums S j) * X ^ (d - j)).degree < (X ^ d : ℂ[X]).degree := by
  rw [degree_X_pow]
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (show (⊥ : WithBot ℕ) < d from WithBot.bot_lt_coe d)).2 ?_
  intro j hj
  rw [Finset.mem_Ico] at hj
  have hC : (C ((-1 : ℂ) ^ j * esymmFromPowerSums S j)).degree ≤ 0 := Polynomial.degree_C_le
  have hle : (C ((-1 : ℂ) ^ j * esymmFromPowerSums S j) * X ^ (d - j)).degree ≤
      (X ^ (d - j) : ℂ[X]).degree :=
    (Polynomial.degree_mul_le _ _).trans ((add_le_add hC le_rfl).trans_eq (zero_add _))
  rw [degree_X_pow] at hle
  refine hle.trans_lt ?_
  exact Nat.cast_lt.mpr (by omega)

lemma monicPolyFromPowerSums_monic (d : ℕ) (S : ℕ → ℂ) :
    (monicPolyFromPowerSums d S).Monic :=
  (monic_X_pow d).add_of_left (monicPolyFromPowerSums_tail_degree_lt d S)

lemma monicPolyFromPowerSums_natDegree (d : ℕ) (S : ℕ → ℂ) :
    (monicPolyFromPowerSums d S).natDegree = d := by
  rw [monicPolyFromPowerSums, natDegree_add_eq_left_of_degree_lt
    (monicPolyFromPowerSums_tail_degree_lt d S), natDegree_X_pow]

lemma monicPolyFromPowerSums_eq_prod {d : ℕ} (r : Fin d → ℂ) (S : ℕ → ℂ)
    (hS : ∀ j ∈ Finset.Icc 1 d, S j = ∑ t : Fin d, r t ^ j) :
    monicPolyFromPowerSums d S = ∏ t : Fin d, (X - C (r t)) := by
  let s : Multiset ℂ := Finset.univ.val.map r
  have hcard : Multiset.card s = d := by
    simp [s]
  have hprod : (∏ t : Fin d, (X - C (r t))) = (s.map fun a => X - C a).prod := by
    rw [Finset.prod_eq_multiset_prod]
    simp [s, Function.comp_def]
  rw [hprod, Multiset.prod_X_sub_X_eq_sum_esymm s, hcard, monicPolyFromPowerSums_eq_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hj
  have heq : esymmFromPowerSums S j = s.esymm j := by
    rw [← mvPolynomial_eval_esymm r j]
    apply esymmFromPowerSums_eq_mvPolynomial_eval r S j
    intro k hk
    exact hS k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
      (Finset.mem_Icc.mp hk).2.trans hj⟩)
  rw [heq, map_mul, map_pow, map_neg, map_one, mul_assoc]

lemma monicPolyFromPowerSums_coeff_le {d : ℕ} (S : ℕ → ℂ) {k : ℕ} (hk : k ≤ d) :
    (monicPolyFromPowerSums d S).coeff k =
      (-1 : ℂ) ^ (d - k) * esymmFromPowerSums S (d - k) := by
  rw [monicPolyFromPowerSums_eq_sum, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single (d - k)]
  · have hsub : d - (d - k) = k := Nat.sub_sub_self hk
    simp [hsub]
  · intro j hj hne
    rw [Finset.mem_range, Nat.lt_succ_iff] at hj
    simp [show k ≠ d - j by omega]
  · intro hnot
    exfalso
    apply hnot
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.sub_le d k

lemma monicPolyFromPowerSums_coeff_gt {d : ℕ} (S : ℕ → ℂ) {k : ℕ} (hk : d < k) :
    (monicPolyFromPowerSums d S).coeff k = 0 := by
  rw [← monicPolyFromPowerSums_natDegree d S] at hk
  exact coeff_eq_zero_of_natDegree_lt hk

lemma analyticOnNhd_coeff_monicPolyFromPowerSums {m : ℕ} {U : Set (Fin m → ℂ)}
    {W' : Set ℂ} {P : (Fin m → ℂ) → ℂ → ℂ} {c : ℂ} {ε : ℝ}
    (hU : IsOpen U) (hW : IsOpen W') (hP : AnalyticOnNhd ℂ (Function.uncurry P) (U ×ˢ W'))
    (hε : 0 < ε) (hcl : closedBall c ε ⊆ W')
    (hP_sph : ∀ z ∈ U, ∀ r ∈ sphere c ε, P z r ≠ 0) (d k : ℕ) :
    AnalyticOnNhd ℂ
      (fun z => (monicPolyFromPowerSums d (fun j => rootPowerSum P c ε j z)).coeff k) U := by
  by_cases hk : k ≤ d
  · have hfn :
        (fun z => (monicPolyFromPowerSums d (fun j => rootPowerSum P c ε j z)).coeff k) =
        fun z => (-1 : ℂ) ^ (d - k) *
          esymmFromPowerSums (fun j => rootPowerSum P c ε j z) (d - k) := by
      ext z
      exact monicPolyFromPowerSums_coeff_le _ hk
    rw [hfn]
    intro z hz
    refine analyticAt_const.mul ?_
    exact analyticOnNhd_esymmFromPowerSums (fun j w => rootPowerSum P c ε j w) (d - k)
      (fun j _ => analyticOnNhd_rootPowerSum hU hW hε hcl hP hP_sph j) z hz
  · have hgt : d < k := Nat.lt_of_not_ge hk
    have hfn :
        (fun z => (monicPolyFromPowerSums d (fun j => rootPowerSum P c ε j z)).coeff k) =
        fun _ => 0 := by
      ext z
      exact monicPolyFromPowerSums_coeff_gt _ hgt
    rw [hfn]
    exact analyticOnNhd_const

lemma rootCount_eq_nat_sum {m : ℕ} {W : Set ℂ} {P : (Fin m → ℂ) → ℂ → ℂ}
    {c : ℂ} {ε : ℝ} (hW : IsOpen W) (hε : 0 < ε) (hcl : closedBall c ε ⊆ W)
    {z : Fin m → ℂ} (hz : AnalyticOnNhd ℂ (P z) W) (h_sph : ∀ r ∈ sphere c ε, P z r ≠ 0) :
    ∃ Z : Finset ℂ,
      (↑Z = {u ∈ ball c ε | P z u = 0}) ∧
      rootCount P c ε z = ∑ u ∈ Z, (analyticOrderNatAt (P z) u : ℂ) := by
  obtain ⟨Z, hZ_ball, hZ_eq⟩ := circleIntegral_pow_mul_logDeriv hW hε hcl hz h_sph 0
  refine ⟨Z, hZ_ball, ?_⟩
  simpa [rootCount, rootPowerSum] using hZ_eq

private lemma analyticOnNhd_slice {m : ℕ} {U : Set (Fin m → ℂ)} {W : Set ℂ}
    {P : (Fin m → ℂ) → ℂ → ℂ} (hP : AnalyticOnNhd ℂ (Function.uncurry P) (U ×ˢ W))
    {z : Fin m → ℂ} (hz : z ∈ U) : AnalyticOnNhd ℂ (P z) W := by
  intro r hr
  have hline : (fun t : ℂ => (z, t)) = fun t => (z, 0) + ContinuousLinearMap.inr ℂ (Fin m → ℂ) ℂ t := by
    ext t <;> simp
  have hlin_an : AnalyticAt ℂ (fun t : ℂ => (z, t)) r := by
    rw [hline]
    exact analyticAt_const.add ((ContinuousLinearMap.inr ℂ (Fin m → ℂ) ℂ).analyticAt r)
  exact (hP (z, r) ⟨hz, hr⟩).comp hlin_an

/-- If `U` is open and preconnected and the zero count inside `ball c ε` equals `d` at one point
`z₁ ∈ U`, then `rootCount P c ε z = d` everywhere on `U`. -/
theorem rootCount_eq_const {m : ℕ} {U : Set (Fin m → ℂ)} {W : Set ℂ}
    {P : (Fin m → ℂ) → ℂ → ℂ} {c : ℂ} {ε : ℝ}
    (hU : IsOpen U) (hU_conn : IsPreconnected U) (hW : IsOpen W)
    (hP : AnalyticOnNhd ℂ (Function.uncurry P) (U ×ˢ W))
    (hε : 0 < ε) (hcl : closedBall c ε ⊆ W)
    (hP_sph : ∀ z ∈ U, ∀ r ∈ sphere c ε, P z r ≠ 0)
    {z₁ : Fin m → ℂ} (hz₁ : z₁ ∈ U) {d : ℕ}
    (hcnt : rootCount P c ε z₁ = (d : ℂ)) :
    ∀ z ∈ U, rootCount P c ε z = (d : ℂ) := by
  have hrc_an : AnalyticOnNhd ℂ (rootCount P c ε) U :=
    analyticOnNhd_rootPowerSum hU hW hε hcl hP hP_sph 0
  have hrc_nat : ∀ z ∈ U, ∃ n : ℕ, rootCount P c ε z = (n : ℂ) := by
    intro z hz
    obtain ⟨Z, _, hZ⟩ := rootCount_eq_nat_sum hW hε hcl
      (analyticOnNhd_slice hP hz) (hP_sph z hz)
    refine ⟨∑ u ∈ Z, analyticOrderNatAt (P z) u, ?_⟩
    rw [hZ, Nat.cast_sum]
  have hloc : ∀ z₀ ∈ U, ∃ δ > 0, ball z₀ δ ⊆ U ∧
      ∀ z ∈ ball z₀ δ, rootCount P c ε z = rootCount P c ε z₀ := by
    intro z₀ hz₀
    obtain ⟨n₀, hn₀⟩ := hrc_nat z₀ hz₀
    have hcont : ContinuousAt (rootCount P c ε) z₀ := (hrc_an z₀ hz₀).continuousAt
    have hnhds : ∀ᶠ z in 𝓝 z₀, ‖rootCount P c ε z - (n₀ : ℂ)‖ < (1 / 2 : ℝ) := by
      have hsub := hcont.tendsto.eventually
        (Metric.ball_mem_nhds (rootCount P c ε z₀) (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [hsub] with z hz
      rw [dist_eq_norm, hn₀] at hz
      exact hz
    rcases Metric.mem_nhds_iff.mp (Filter.inter_mem (hU.mem_nhds hz₀) hnhds)
      with ⟨δ, hδ_pos, hδ_sub⟩
    refine ⟨δ, hδ_pos, fun z hz => (hδ_sub hz).1, fun z hz => ?_⟩
    have hzU : z ∈ U := (hδ_sub hz).1
    have hnorm : ‖rootCount P c ε z - (n₀ : ℂ)‖ < (1 / 2 : ℝ) := (hδ_sub hz).2
    obtain ⟨n, hn⟩ := hrc_nat z hzU
    rw [hn, hn₀]
    rw [hn] at hnorm
    have hreal : |(n : ℝ) - (n₀ : ℝ)| < (1 / 2 : ℝ) := by
      have hcast : ((n : ℂ) - (n₀ : ℂ)) = (((n : ℝ) - (n₀ : ℝ) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_eq_abs] at hnorm
      exact hnorm
    have heq_nat : n = n₀ := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(n : ℝ) - (n₀ : ℝ)| := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : (n : ℝ) + 1 ≤ (n₀ : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]
          linarith
        · have hle : (n₀ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]
          linarith
      linarith
    rw [heq_nat]
  let A : Set (Fin m → ℂ) := {z ∈ U | rootCount P c ε z = (d : ℂ)}
  let B : Set (Fin m → ℂ) := {z ∈ U | rootCount P c ε z ≠ (d : ℂ)}
  have hA_open : IsOpen A := by
    rw [Metric.isOpen_iff]
    intro z₀ ⟨hz₀U, hz₀A⟩
    obtain ⟨δ, hδ_pos, hδU, hδ_eq⟩ := hloc z₀ hz₀U
    exact ⟨δ, hδ_pos, fun z hz => ⟨hδU hz, (hδ_eq z hz).trans hz₀A⟩⟩
  have hB_open : IsOpen B := by
    rw [Metric.isOpen_iff]
    intro z₀ ⟨hz₀U, hz₀B⟩
    obtain ⟨δ, hδ_pos, hδU, hδ_eq⟩ := hloc z₀ hz₀U
    exact ⟨δ, hδ_pos, fun z hz => ⟨hδU hz, by rw [hδ_eq z hz]; exact hz₀B⟩⟩
  have hU_sub : U ⊆ A ∪ B := by
    intro z hz
    by_cases h : rootCount P c ε z = (d : ℂ)
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr ⟨hz, h⟩
  intro z hz
  by_contra hne
  obtain ⟨w, _, ⟨_, hwA⟩, ⟨_, hwB⟩⟩ :=
    hU_conn A B hA_open hB_open hU_sub ⟨z₁, hz₁, hz₁, hcnt⟩ ⟨z, hz, hz, hne⟩
  exact hwB hwA

/-- At any `z ∈ U` where `rootCount P c ε z = d`, the roots of `P z` in `ball c ε` (repeated by
analytic multiplicity) form a `d`-tuple `r : Fin d → ℂ` generating all power sums, the monic
polynomial `monicPolyFromPowerSums`, and `rootMean`. -/
theorem exists_roots_tuple_of_rootCount {m : ℕ} {U : Set (Fin m → ℂ)} {W : Set ℂ}
    {P : (Fin m → ℂ) → ℂ → ℂ} {c : ℂ} {ε : ℝ}
    (hW : IsOpen W) (hP : AnalyticOnNhd ℂ (Function.uncurry P) (U ×ˢ W))
    (hε : 0 < ε) (hcl : closedBall c ε ⊆ W)
    (hP_sph : ∀ z ∈ U, ∀ r ∈ sphere c ε, P z r ≠ 0)
    {z : Fin m → ℂ} (hz : z ∈ U) {d : ℕ}
    (hcnt : rootCount P c ε z = (d : ℂ)) :
    ∃ r : Fin d → ℂ,
      (∀ i : Fin d, r i ∈ ball c ε ∧ P z (r i) = 0) ∧
      (∀ j : ℕ, rootPowerSum P c ε j z = ∑ i : Fin d, r i ^ j) ∧
      (monicPolyFromPowerSums d (fun j => rootPowerSum P c ε j z) =
        ∏ i : Fin d, (X - C (r i))) ∧
      (rootMean P c ε d z = (d : ℂ)⁻¹ * ∑ i : Fin d, r i) := by
  classical
  have hzW : AnalyticOnNhd ℂ (P z) W := analyticOnNhd_slice hP hz
  obtain ⟨Z, hZ_ball, hZ_cnt⟩ := rootCount_eq_nat_sum hW hε hcl hzW (hP_sph z hz)
  have hsum_nat : (∑ u ∈ Z, analyticOrderNatAt (P z) u) = d := by
    have : ((∑ u ∈ Z, analyticOrderNatAt (P z) u : ℕ) : ℂ) = (d : ℂ) := by
      rw [Nat.cast_sum, ← hZ_cnt, hcnt]
    exact Nat.cast_injective this
  let M : Multiset ℂ := Z.val.bind fun u => Multiset.replicate (analyticOrderNatAt (P z) u) u
  have hM_card : Multiset.card M = d := by
    dsimp [M]
    rw [Multiset.card_bind]
    simp only [Function.comp_def, Multiset.card_replicate]
    rw [← Finset.sum_eq_multiset_sum]
    exact hsum_nat
  have hM_len : M.toList.length = d := by
    rw [Multiset.length_toList, hM_card]
  let r : Fin d → ℂ := fun i => M.toList[i.1]'(by rw [hM_len]; exact i.2)
  have hM_eq_map : M = Finset.univ.val.map r := by
    have hL : (List.finRange d).map r = M.toList := by
      apply List.ext_getElem (by simp [hM_len])
      intro i hi₁ hi₂
      simp [r]
    calc
      M = (M.toList : Multiset ℂ) := (Multiset.coe_toList M).symm
      _ = ((List.finRange d).map r : Multiset ℂ) := congrArg Multiset.ofList hL.symm
      _ = Finset.univ.val.map r := by rw [Fin.univ_def]; simp
  have hr_pow : ∀ j : ℕ, rootPowerSum P c ε j z = ∑ i : Fin d, r i ^ j := by
    intro j
    obtain ⟨Zj, hZj_ball, hZj_eq⟩ :=
      circleIntegral_pow_mul_logDeriv hW hε hcl hzW (hP_sph z hz) j
    have hZ_eq : Zj = Z := Finset.coe_injective (hZj_ball.trans hZ_ball.symm)
    have hpow : rootPowerSum P c ε j z = ∑ u ∈ Z, (analyticOrderNatAt (P z) u : ℂ) * u ^ j := by
      dsimp [rootPowerSum]
      rw [hZj_eq, hZ_eq]
    rw [hpow]
    have hM_sum : (∑ i : Fin d, r i ^ j) = (M.map fun x => x ^ j).sum := by
      rw [hM_eq_map, Multiset.map_map, ← Finset.sum_eq_multiset_sum]
      rfl
    rw [hM_sum]
    dsimp [M]
    rw [Multiset.map_bind, Multiset.sum_bind, ← Finset.sum_eq_multiset_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]
  refine ⟨r, ?_, hr_pow, ?_, ?_⟩
  · intro i
    have hr_mem_list : r i ∈ M.toList := List.getElem_mem _
    have hr_mem : r i ∈ M := Multiset.mem_toList.mp hr_mem_list
    dsimp [M] at hr_mem
    rw [Multiset.mem_bind] at hr_mem
    rcases hr_mem with ⟨u, huZ, hu_rep⟩
    rw [Multiset.mem_replicate] at hu_rep
    rw [hu_rep.2]
    have hu_set : u ∈ {v ∈ ball c ε | P z v = 0} := by
      rw [← hZ_ball]
      exact huZ
    exact hu_set
  · exact monicPolyFromPowerSums_eq_prod r (fun j => rootPowerSum P c ε j z)
      fun j _ => hr_pow j
  · dsimp [rootMean]
    rw [hr_pow 1]
    simp only [pow_one]

/-- The root mean `rootMean P c ε d` is `AnalyticOnNhd ℂ` on `U`. -/
theorem analyticOnNhd_rootMean {m : ℕ} {U : Set (Fin m → ℂ)} {W : Set ℂ}
    {P : (Fin m → ℂ) → ℂ → ℂ} {c : ℂ} {ε : ℝ}
    (hU : IsOpen U) (hW : IsOpen W) (hP : AnalyticOnNhd ℂ (Function.uncurry P) (U ×ˢ W))
    (hε : 0 < ε) (hcl : closedBall c ε ⊆ W)
    (hP_sph : ∀ z ∈ U, ∀ r ∈ sphere c ε, P z r ≠ 0) (d : ℕ) :
    AnalyticOnNhd ℂ (rootMean P c ε d) U := by
  intro z hz
  exact analyticAt_const.mul (analyticOnNhd_rootPowerSum hU hW hε hcl hP hP_sph 1 z hz)

/-- Whenever `1 ≤ d` and `rootCount P c ε z = d`, the root mean `rootMean P c ε d z` lies inside
the open disc `ball c ε`. -/
theorem rootMean_mem_ball {m : ℕ} {U : Set (Fin m → ℂ)} {W : Set ℂ}
    {P : (Fin m → ℂ) → ℂ → ℂ} {c : ℂ} {ε : ℝ}
    (hW : IsOpen W) (hP : AnalyticOnNhd ℂ (Function.uncurry P) (U ×ˢ W))
    (hε : 0 < ε) (hcl : closedBall c ε ⊆ W)
    (hP_sph : ∀ z ∈ U, ∀ r ∈ sphere c ε, P z r ≠ 0)
    {z : Fin m → ℂ} (hz : z ∈ U) {d : ℕ} (hd : 1 ≤ d)
    (hcnt : rootCount P c ε z = (d : ℂ)) :
    rootMean P c ε d z ∈ ball c ε := by
  obtain ⟨r, hr_mem, _, _, hr_mean⟩ :=
    exists_roots_tuple_of_rootCount hW hP hε hcl hP_sph hz hcnt
  rw [Metric.mem_ball, dist_eq_norm, hr_mean]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hd)
  have hdiff : (d : ℂ)⁻¹ * (∑ i : Fin d, r i) - c = (d : ℂ)⁻¹ * ∑ i : Fin d, (r i - c) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_sub, ← mul_assoc, inv_mul_cancel₀ hd_ne, one_mul]
  rw [hdiff, norm_mul, norm_inv, Complex.norm_natCast]
  have hsum_lt : ‖∑ i : Fin d, (r i - c)‖ < (d : ℝ) * ε := by
    refine (norm_sum_le Finset.univ (fun i => r i - c)).trans_lt ?_
    have hi_lt : ∀ i ∈ (Finset.univ : Finset (Fin d)), ‖r i - c‖ < ε := by
      intro i _
      simpa [Metric.mem_ball, dist_eq_norm] using (hr_mem i).1
    have hfin_lt : (∑ i : Fin d, ‖r i - c‖) < ∑ _i : Fin d, ε :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hd⟩, Finset.mem_univ _⟩ hi_lt
    simpa [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using hfin_lt
  calc
    ((d : ℝ)⁻¹ * ‖∑ i : Fin d, (r i - c)‖) < (d : ℝ)⁻¹ * ((d : ℝ) * ε) :=
      mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hd_pos)
    _ = ε := by field_simp [hd_pos.ne']

/-- If `r₀` is the unique zero of `P z₀` inside `ball c ε` and `1 ≤ d`, then
`rootMean P c ε d z₀ = r₀` and `monicPolyFromPowerSums` at `z₀` equals `(X - C r₀) ^ d`. -/
theorem rootMean_eq_of_unique_zero {m : ℕ} {U : Set (Fin m → ℂ)} {W : Set ℂ}
    {P : (Fin m → ℂ) → ℂ → ℂ} {c : ℂ} {ε : ℝ}
    (hW : IsOpen W) (hP : AnalyticOnNhd ℂ (Function.uncurry P) (U ×ˢ W))
    (hε : 0 < ε) (hcl : closedBall c ε ⊆ W)
    (hP_sph : ∀ z ∈ U, ∀ r ∈ sphere c ε, P z r ≠ 0)
    {z₀ : Fin m → ℂ} (hz₀ : z₀ ∈ U) {r₀ : ℂ}
    (huniq : ∀ r ∈ ball c ε, P z₀ r = 0 → r = r₀)
    {d : ℕ} (hd : 1 ≤ d) (hcnt : rootCount P c ε z₀ = (d : ℂ)) :
    rootMean P c ε d z₀ = r₀ ∧
      monicPolyFromPowerSums d (fun j => rootPowerSum P c ε j z₀) = (X - C r₀) ^ d := by
  obtain ⟨r, hr_mem, _, hr_poly, hr_mean⟩ :=
    exists_roots_tuple_of_rootCount hW hP hε hcl hP_sph hz₀ hcnt
  have hr_eq : ∀ i : Fin d, r i = r₀ := fun i => huniq (r i) (hr_mem i).1 (hr_mem i).2
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hd)
  constructor
  · rw [hr_mean]
    simp only [hr_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hd_ne]
  · rw [hr_poly]
    simp [hr_eq]

end NewtonPowerSums

section PuiseuxLifting

open Polynomial

section MeroGermField

private def IsMeroAt0 (f : Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ) : Prop :=
  ∃ (n : ℤ) (g : ℂ → ℂ), AnalyticAt ℂ g 0 ∧
    f = (↑(fun z : ℂ => z ^ n * g z) : Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ)

private lemma isMeroAt0_zero : IsMeroAt0 (0 : Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ) :=
  ⟨0, 0, analyticAt_const, by
    change (0 : Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ) = ↑(fun z : ℂ => z ^ (0 : ℤ) * 0)
    exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun z => by simp)⟩

private lemma isMeroAt0_one : IsMeroAt0 (1 : Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ) :=
  ⟨0, fun _ => 1, analyticAt_const, by
    change (1 : Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ) = ↑(fun z : ℂ => z ^ (0 : ℤ) * 1)
    exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun z => by simp)⟩

private lemma isMeroAt0_neg {f : Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ} (hf : IsMeroAt0 f) :
    IsMeroAt0 (-f) := by
  rcases hf with ⟨n, g, hg, rfl⟩
  refine ⟨n, -g, hg.neg, ?_⟩
  exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun z => by simp [mul_neg])

private lemma isMeroAt0_add {f₁ f₂ : Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ}
    (hf₁ : IsMeroAt0 f₁) (hf₂ : IsMeroAt0 f₂) : IsMeroAt0 (f₁ + f₂) := by
  rcases hf₁ with ⟨n₁, g₁, hg₁, rfl⟩
  rcases hf₂ with ⟨n₂, g₂, hg₂, rfl⟩
  let n : ℤ := min n₁ n₂
  let k₁ : ℕ := (n₁ - n).toNat
  let k₂ : ℕ := (n₂ - n).toNat
  have hk₁ : n + (k₁ : ℤ) = n₁ := by
    have : 0 ≤ n₁ - n := sub_nonneg.mpr (min_le_left n₁ n₂)
    omega
  have hk₂ : n + (k₂ : ℤ) = n₂ := by
    have : 0 ≤ n₂ - n := sub_nonneg.mpr (min_le_right n₁ n₂)
    omega
  refine ⟨n, fun z => z ^ k₁ * g₁ z + z ^ k₂ * g₂ z,
    ((analyticAt_id.pow k₁).mul hg₁).add ((analyticAt_id.pow k₂).mul hg₂), ?_⟩
  refine Filter.Germ.coe_eq.mpr ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  calc
    z ^ n₁ * g₁ z + z ^ n₂ * g₂ z
        = z ^ (n + (k₁ : ℤ)) * g₁ z + z ^ (n + (k₂ : ℤ)) * g₂ z := by rw [hk₁, hk₂]
    _ = (z ^ n * z ^ (k₁ : ℤ)) * g₁ z + (z ^ n * z ^ (k₂ : ℤ)) * g₂ z := by
          rw [zpow_add₀ hz, zpow_add₀ hz]
    _ = z ^ n * (z ^ k₁ * g₁ z + z ^ k₂ * g₂ z) := by
          rw [zpow_natCast, zpow_natCast]
          ring

private lemma isMeroAt0_mul {f₁ f₂ : Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ}
    (hf₁ : IsMeroAt0 f₁) (hf₂ : IsMeroAt0 f₂) : IsMeroAt0 (f₁ * f₂) := by
  rcases hf₁ with ⟨n₁, g₁, hg₁, rfl⟩
  rcases hf₂ with ⟨n₂, g₂, hg₂, rfl⟩
  refine ⟨n₁ + n₂, g₁ * g₂, hg₁.mul hg₂, ?_⟩
  refine Filter.Germ.coe_eq.mpr ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  change (z ^ n₁ * g₁ z) * (z ^ n₂ * g₂ z) = z ^ (n₁ + n₂) * (g₁ z * g₂ z)
  rw [zpow_add₀ hz]
  ring

private def meroSubring : Subring (Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ) where
  carrier := {f | IsMeroAt0 f}
  zero_mem' := isMeroAt0_zero
  one_mem' := isMeroAt0_one
  neg_mem' := isMeroAt0_neg
  add_mem' := isMeroAt0_add
  mul_mem' := isMeroAt0_mul

private abbrev MeroGerm0 := meroSubring

private lemma meroGerm0_of_analyticAt {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    IsMeroAt0 (↑g : Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ) :=
  ⟨0, g, hg, Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => by simp)⟩

private def meroGerm0OfAnalyticAt {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) : MeroGerm0 :=
  ⟨(↑g : Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ), meroGerm0_of_analyticAt hg⟩

private lemma meroGerm0_nontrivial : Nontrivial MeroGerm0 := by
  refine ⟨⟨0, 1, ?_⟩⟩
  intro h
  have h1 : ((0 : MeroGerm0).1 = (1 : MeroGerm0).1) := congrArg Subtype.val h
  have hev : ∀ᶠ _z in 𝓝[≠] (0 : ℂ), (0 : ℂ) = 1 := Filter.Germ.coe_eq.mp h1
  obtain ⟨_, hz⟩ := hev.exists
  exact zero_ne_one hz

private noncomputable instance : Nontrivial MeroGerm0 := meroGerm0_nontrivial

private lemma meroGerm0_charZero : CharZero MeroGerm0 := by
  refine ⟨fun a b hab => ?_⟩
  have h1 : (((a : MeroGerm0) : MeroGerm0).1 = ((b : MeroGerm0) : MeroGerm0).1) :=
    congrArg Subtype.val hab
  have hev : ∀ᶠ _z in 𝓝[≠] (0 : ℂ), (a : ℂ) = (b : ℂ) := by
    change ((↑(fun _ : ℂ => (a : ℂ)) : Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ) =
      ↑(fun _ : ℂ => (b : ℂ))) at h1
    exact Filter.Germ.coe_eq.mp h1
  obtain ⟨_, hz⟩ := hev.exists
  exact Nat.cast_injective hz

private noncomputable instance : CharZero MeroGerm0 := meroGerm0_charZero

private lemma meroGerm0_exists_inv (x : MeroGerm0) (hx : x ≠ 0) :
    ∃ y : MeroGerm0, x * y = 1 := by
  rcases x.2 with ⟨n, g, hg_an, hxeq⟩
  have hord_ne : analyticOrderAt g 0 ≠ ⊤ := by
    intro htop
    have hg0 : g =ᶠ[𝓝 0] 0 := analyticOrderAt_eq_top.mp htop
    have hx0 : x.1 = (0 : Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ) := by
      rw [hxeq]
      change (↑(fun z : ℂ => z ^ n * g z) : Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ) =
        ↑(fun _ : ℂ => (0 : ℂ))
      refine Filter.Germ.coe_eq.mpr ?_
      filter_upwards [nhdsWithin_le_nhds hg0] with z hz
      have hz0 : g z = 0 := hz
      rw [hz0, mul_zero]
    exact hx (Subtype.ext hx0)
  obtain ⟨h, hh_an, hh0, hgeq⟩ := hg_an.analyticOrderAt_ne_top.1 hord_ne
  let k : ℕ := analyticOrderNatAt g 0
  let y : MeroGerm0 :=
    ⟨(↑(fun z : ℂ => z ^ (-(n + (k : ℤ))) * (h z)⁻¹) : Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ),
      -(n + (k : ℤ)), fun z => (h z)⁻¹, hh_an.inv hh0, rfl⟩
  refine ⟨y, ?_⟩
  have hh_ne : ∀ᶠ z in 𝓝 (0 : ℂ), h z ≠ 0 := hh_an.continuousAt.eventually_ne hh0
  apply Subtype.ext
  change x.1 * y.1 = ↑(fun _ : ℂ => (1 : ℂ))
  rw [hxeq]
  refine Filter.Germ.coe_eq.mpr ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hgeq,
    nhdsWithin_le_nhds hh_ne] with z (hz : z ≠ 0) hgz hhz
  have hpow : z ^ (n + (k : ℤ)) * z ^ (-(n + (k : ℤ))) = 1 := by
    rw [← zpow_add₀ hz, add_neg_cancel, zpow_zero]
  have hgz' : g z = z ^ k * h z := by
    simpa [sub_zero, smul_eq_mul] using hgz
  calc
    (z ^ n * g z) * (z ^ (-(n + (k : ℤ))) * (h z)⁻¹)
        = (z ^ n * (z ^ k * h z)) * (z ^ (-(n + (k : ℤ))) * (h z)⁻¹) := by rw [hgz']
    _ = ((z ^ n * z ^ (k : ℤ)) * z ^ (-(n + (k : ℤ)))) * (h z * (h z)⁻¹) := by
          rw [zpow_natCast]
          ring
    _ = (z ^ (n + (k : ℤ)) * z ^ (-(n + (k : ℤ)))) * (h z * (h z)⁻¹) := by
          rw [zpow_add₀ hz]
    _ = 1 * 1 := by rw [hpow, mul_inv_cancel₀ hhz]
    _ = 1 := mul_one 1

private noncomputable def meroGerm0Inv (x : MeroGerm0) : MeroGerm0 := by
  classical
  exact if hx : x = 0 then 0 else Classical.choose (meroGerm0_exists_inv x hx)

private lemma meroGerm0_inv_zero : meroGerm0Inv 0 = 0 := by
  classical
  simp [meroGerm0Inv]

private lemma meroGerm0_mul_inv_cancel (x : MeroGerm0) (hx : x ≠ 0) :
    x * meroGerm0Inv x = 1 := by
  classical
  simp only [meroGerm0Inv, hx, ↓reduceDIte]
  exact Classical.choose_spec (meroGerm0_exists_inv x hx)

private noncomputable instance : Field MeroGerm0 where
  toCommRing := inferInstance
  inv := meroGerm0Inv
  mul_inv_cancel := meroGerm0_mul_inv_cancel
  inv_zero := meroGerm0_inv_zero
  nnqsmul := _
  qsmul := _

end MeroGermField

section SquarefreeReduction

private lemma exists_irreducible_factor_poly {K : Type*} [Field K] (G : K[X])
    (hG_ne : G ≠ 0) (hG_nu : ¬ IsUnit G) :
    ∃ q : K[X], Irreducible q ∧ q ∣ G := by
  induction hn : G.natDegree using Nat.strong_induction_on generalizing G with
  | ind n ih =>
      by_cases hirr : Irreducible G
      · exact ⟨G, hirr, dvd_rfl⟩
      · have hpos : 1 ≤ G.natDegree := by
          by_contra hlt
          have hdeg0 : G.natDegree = 0 := by omega
          have hC : G = C (G.coeff 0) := eq_C_of_natDegree_eq_zero hdeg0
          have hc0 : G.coeff 0 ≠ 0 := by
            intro h0
            rw [hC, h0, map_zero] at hG_ne
            exact hG_ne rfl
          exact hG_nu (by rw [hC]; exact isUnit_C.mpr (Ne.isUnit hc0))
        rw [irreducible_iff] at hirr
        push Not at hirr
        rcases hirr hG_nu with ⟨a, b, rfl, ha_nu, hb_nu⟩
        have ha_ne : a ≠ 0 := left_ne_zero_of_mul hG_ne
        have hb_ne : b ≠ 0 := right_ne_zero_of_mul hG_ne
        have ha_pos : 1 ≤ a.natDegree := by
          by_contra hlt
          have h0 : a.natDegree = 0 := by omega
          have hC : a = C (a.coeff 0) := eq_C_of_natDegree_eq_zero h0
          have hc0 : a.coeff 0 ≠ 0 := by
            intro h; rw [hC, h, map_zero] at ha_ne; exact ha_ne rfl
          exact ha_nu (by rw [hC]; exact isUnit_C.mpr (Ne.isUnit hc0))
        have hb_pos : 1 ≤ b.natDegree := by
          by_contra hlt
          have h0 : b.natDegree = 0 := by omega
          have hC : b = C (b.coeff 0) := eq_C_of_natDegree_eq_zero h0
          have hc0 : b.coeff 0 ≠ 0 := by
            intro h; rw [hC, h, map_zero] at hb_ne; exact hb_ne rfl
          exact hb_nu (by rw [hC]; exact isUnit_C.mpr (Ne.isUnit hc0))
        have hdeg_mul : (a * b).natDegree = a.natDegree + b.natDegree := natDegree_mul ha_ne hb_ne
        have ha_lt : a.natDegree < n := by rw [← hn, hdeg_mul]; omega
        obtain ⟨q, hq_irr, hq_dvd⟩ := ih a.natDegree ha_lt a ha_ne ha_nu rfl
        exact ⟨q, hq_irr, hq_dvd.trans (dvd_mul_right a b)⟩

private lemma exists_separable_factor_of_charZero {K : Type*} [Field K] [CharZero K]
    (Q₀ : K[X]) (hQ₀ : Q₀ ≠ 0) :
    ∃ (P₁ : K[X]) (k : ℕ), P₁.Monic ∧ P₁.Separable ∧ P₁ ∣ Q₀ ∧ Q₀ ∣ P₁ ^ k ∧
      (1 ≤ Q₀.natDegree → 1 ≤ P₁.natDegree) := by
  classical
  induction hn : Q₀.natDegree using Nat.strong_induction_on generalizing Q₀ with
  | ind n ih =>
      by_cases hsep : Q₀.Separable
      · let P₁ : K[X] := Q₀ * C (Q₀.leadingCoeff)⁻¹
        have hlc_ne : Q₀.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQ₀
        have hP₁_monic : P₁.Monic := by
          dsimp [P₁, Monic]
          rw [leadingCoeff_mul, leadingCoeff_C, mul_inv_cancel₀ hlc_ne]
        have hP₁_dvd : P₁ ∣ Q₀ := ⟨C Q₀.leadingCoeff, by
          dsimp [P₁]
          rw [mul_assoc, ← C.map_mul, inv_mul_cancel₀ hlc_ne, map_one, mul_one]⟩
        have hQ₀_dvd : Q₀ ∣ P₁ ^ 1 := ⟨C (Q₀.leadingCoeff)⁻¹, by rw [pow_one]⟩
        have hP₁_sep : P₁.Separable := hsep.of_dvd hP₁_dvd
        have hdeg : P₁.natDegree = Q₀.natDegree := by
          dsimp [P₁]
          rw [mul_comm]
          exact natDegree_C_mul (inv_ne_zero hlc_ne)
        exact ⟨P₁, 1, hP₁_monic, hP₁_sep, hP₁_dvd, hQ₀_dvd, fun h => by rw [hdeg, hn]; exact h⟩
      · let G : K[X] := EuclideanDomain.gcd Q₀ (derivative Q₀)
        have hG_nu : ¬ IsUnit G := by
          intro hGu
          apply hsep
          rw [separable_def']
          rcases hGu with ⟨u, hu⟩
          have hbez : G = Q₀ * EuclideanDomain.gcdA Q₀ (derivative Q₀) +
              derivative Q₀ * EuclideanDomain.gcdB Q₀ (derivative Q₀) :=
            EuclideanDomain.gcd_eq_gcd_ab Q₀ (derivative Q₀)
          refine ⟨(↑u⁻¹ : K[X]) * EuclideanDomain.gcdA Q₀ (derivative Q₀),
            (↑u⁻¹ : K[X]) * EuclideanDomain.gcdB Q₀ (derivative Q₀), ?_⟩
          have hmul :
              ((↑u⁻¹ : K[X]) * EuclideanDomain.gcdA Q₀ (derivative Q₀)) * Q₀ +
                ((↑u⁻¹ : K[X]) * EuclideanDomain.gcdB Q₀ (derivative Q₀)) * derivative Q₀ =
              (↑u⁻¹ : K[X]) * (Q₀ * EuclideanDomain.gcdA Q₀ (derivative Q₀) +
                derivative Q₀ * EuclideanDomain.gcdB Q₀ (derivative Q₀)) := by
            rw [mul_add, mul_assoc (↑u⁻¹ : K[X]) _ Q₀, mul_comm (EuclideanDomain.gcdA _ _) Q₀,
              mul_assoc (↑u⁻¹ : K[X]) _ (derivative Q₀), mul_comm (EuclideanDomain.gcdB _ _) (derivative Q₀)]
          rw [hmul, ← hbez, ← hu]; exact Units.inv_mul u
        have hG_dvd_Q : G ∣ Q₀ := EuclideanDomain.gcd_dvd_left Q₀ (derivative Q₀)
        have hG_dvd_dQ : G ∣ derivative Q₀ := EuclideanDomain.gcd_dvd_right Q₀ (derivative Q₀)
        have hG_ne : G ≠ 0 := by
          intro h0
          rw [h0, zero_dvd_iff] at hG_dvd_Q
          exact hQ₀ hG_dvd_Q
        obtain ⟨q, hq_irr, hq_dvd_G⟩ := exists_irreducible_factor_poly G hG_ne hG_nu
        have hq_dvd_Q : q ∣ Q₀ := hq_dvd_G.trans hG_dvd_Q
        have hq_dvd_dQ : q ∣ derivative Q₀ := hq_dvd_G.trans hG_dvd_dQ
        rcases hq_dvd_Q with ⟨B, rfl⟩
        have hq_ne : q ≠ 0 := hq_irr.ne_zero
        have hB_ne : B ≠ 0 := right_ne_zero_of_mul hQ₀
        have hq_deg_pos : 1 ≤ q.natDegree := by
          by_contra hlt
          have h0 : q.natDegree = 0 := by omega
          have hC : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero h0
          have hc0 : q.coeff 0 ≠ 0 := by
            intro h; rw [hC, h, map_zero] at hq_ne; exact hq_ne rfl
          exact hq_irr.not_isUnit (by rw [hC]; exact isUnit_C.mpr (Ne.isUnit hc0))
        have hB_lt : B.natDegree < n := by
          rw [← hn, natDegree_mul hq_ne hB_ne]
          omega
        have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
        have hdq_ne : derivative q ≠ 0 := by
          intro hd0
          have hcoeff : (derivative q).coeff (q.natDegree - 1) = 0 := by rw [hd0, coeff_zero]
          rw [coeff_derivative, Nat.sub_add_cancel hq_deg_pos, ← leadingCoeff] at hcoeff
          have hdeg_cast : ((q.natDegree - 1 : ℕ) : K) + 1 = (q.natDegree : K) := by
            exact_mod_cast Nat.sub_add_cancel hq_deg_pos
          rw [hdeg_cast] at hcoeff
          have hcast : ((q.natDegree : K)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          exact mul_ne_zero (leadingCoeff_ne_zero.mpr hq_ne) hcast hcoeff
        have hq_not_dvd_dq : ¬ q ∣ derivative q := by
          intro h
          have hle := natDegree_le_of_dvd h hdq_ne
          have hlt := natDegree_derivative_lt (by omega : q.natDegree ≠ 0)
          omega
        rw [derivative_mul] at hq_dvd_dQ
        have hq_dvd_dqB : q ∣ derivative q * B := by
          rcases hq_dvd_dQ with ⟨c, hc⟩
          refine ⟨c - derivative B, ?_⟩
          rw [mul_sub, ← hc, add_sub_cancel_right]
        have hq_dvd_B : q ∣ B := (hq_prime.dvd_or_dvd hq_dvd_dqB).resolve_left hq_not_dvd_dq
        obtain ⟨P₁, k, hP₁_monic, hP₁_sep, hP₁_dvd_B, hB_dvd_P₁, _⟩ :=
          ih B.natDegree hB_lt B hB_ne rfl
        have hq_dvd_P₁ : q ∣ P₁ := hq_prime.dvd_of_dvd_pow (hq_dvd_B.trans hB_dvd_P₁)
        have hP₁_dvd_QB : P₁ ∣ q * B := hP₁_dvd_B.trans (dvd_mul_left B q)
        have hQB_dvd_pow : q * B ∣ P₁ ^ (k + 1) := by
          rw [pow_succ']
          exact mul_dvd_mul hq_dvd_P₁ hB_dvd_P₁
        have hP₁_deg_pos : 1 ≤ P₁.natDegree := by
          have := natDegree_le_of_dvd hq_dvd_P₁ hP₁_monic.ne_zero
          omega
        exact ⟨P₁, k + 1, hP₁_monic, hP₁_sep, hP₁_dvd_QB, hQB_dvd_pow, fun _ => hP₁_deg_pos⟩

end SquarefreeReduction

section PuncturedDiscReps

private lemma analyticAt_zpow_of_ne_zero {z₀ : ℂ} (hz₀ : z₀ ≠ 0) (n : ℤ) :
    AnalyticAt ℂ (fun z : ℂ => z ^ n) z₀ := by
  rcases n.eq_nat_or_neg with ⟨k, rfl | rfl⟩
  · have hfn : (fun z : ℂ => z ^ (k : ℤ)) = fun z => z ^ k := by ext z; exact zpow_natCast z k
    rw [hfn]
    exact analyticAt_id.pow k
  · have hfn : (fun z : ℂ => z ^ (-(k : ℤ))) =ᶠ[𝓝 z₀] fun z => (z ^ k)⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds hz₀] with z _
      rw [zpow_neg, zpow_natCast]
    exact ((analyticAt_id.pow k).inv (pow_ne_zero k hz₀)).congr hfn.symm

private lemma exists_ball_analyticOnNhd_of_analyticAt {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    ∃ δ > 0, AnalyticOnNhd ℂ g (ball 0 δ) := by
  rcases hg with ⟨p, r, hr⟩
  have hmem : Metric.eball (0 : ℂ) r ∈ 𝓝 (0 : ℂ) := Metric.eball_mem_nhds 0 hr.r_pos
  rcases Metric.mem_nhds_iff.mp hmem with ⟨δ, hδ_pos, hδ_sub⟩
  have hdiff : DifferentiableOn ℂ g (ball 0 δ) :=
    hr.differentiableOn.mono hδ_sub
  exact ⟨δ, hδ_pos, hdiff.analyticOnNhd isOpen_ball⟩

private lemma exists_punctured_rep_elem (x : MeroGerm0) :
    ∃ (δ : ℝ) (f : ℂ → ℂ), 0 < δ ∧ AnalyticOnNhd ℂ f (ball 0 δ \ {0}) ∧
      x.1 = (↑f : Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ) := by
  rcases x.2 with ⟨n, g, hg_an, hxeq⟩
  obtain ⟨δ, hδ_pos, hg_ball⟩ := exists_ball_analyticOnNhd_of_analyticAt hg_an
  refine ⟨δ, fun z => z ^ n * g z, hδ_pos, fun z hz => ?_, hxeq⟩
  exact (analyticAt_zpow_of_ne_zero hz.2 n).mul (hg_ball z hz.1)

private lemma min_pos_range (N : ℕ) (hN : 1 ≤ N) (f : ℕ → ℝ) (hf : ∀ k, 0 < f k) :
    ∃ δ > 0, ∀ k < N, δ ≤ f k := by
  induction N with
  | zero => omega
  | succ n ih =>
      rcases eq_or_lt_of_le hN with h1 | hgt
      · have hn : n = 0 := by omega
        subst hn
        exact ⟨f 0, hf 0, fun k hk => by rw [show k = 0 by omega]⟩
      · obtain ⟨δ, hδ_pos, hδ_le⟩ := ih (by omega)
        refine ⟨min δ (f n), lt_min hδ_pos (hf n), fun k hk => ?_⟩
        by_cases hkn : k < n
        · exact (min_le_left _ _).trans (hδ_le k hkn)
        · have : k = n := by omega
          subst this
          exact min_le_right _ _

private lemma exists_punctured_rep_poly (F : MeroGerm0[X]) :
    ∃ (δ : ℝ) (c : ℕ → ℂ → ℂ), 0 < δ ∧
      (∀ k, AnalyticOnNhd ℂ (c k) (ball 0 δ \ {0})) ∧
      (∀ k, F.natDegree < k → ∀ s, c k s = 0) ∧
      (∀ k, (F.coeff k).1 = (↑(c k) : Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ)) := by
  choose δ_of f_of hδ_pos hf_an hf_eq using
    fun k : ℕ => exists_punctured_rep_elem (F.coeff k)
  let N := F.natDegree + 1
  obtain ⟨δ, hδ, hδ_le⟩ := min_pos_range N (Nat.succ_pos _) δ_of hδ_pos
  let c : ℕ → ℂ → ℂ := fun k s => if k < N then f_of k s else 0
  refine ⟨δ, c, hδ, ?_, ?_, ?_⟩
  · intro k
    by_cases hk : k < N
    · have hfn : c k = f_of k := by ext s; simp [c, hk]
      rw [hfn]
      exact (hf_an k).mono (Set.sdiff_subset_sdiff_left (Metric.ball_subset_ball (hδ_le k hk)))
    · have hfn : c k = 0 := by ext s; simp [c, hk]
      rw [hfn]
      exact analyticOnNhd_const
  · intro k hk s
    have hnot : ¬ k < N := by omega
    simp [c, hnot]
  · intro k
    by_cases hk : k < N
    · have hfn : c k = f_of k := by ext s; simp [c, hk]
      rw [hfn]
      exact hf_eq k
    · have hk_gt : F.natDegree < k := by omega
      have hF0 : F.coeff k = 0 := coeff_eq_zero_of_natDegree_lt hk_gt
      have hfn : c k = 0 := by ext s; simp [c, hk]
      rw [hF0, hfn]
      rfl

private lemma poly_eval_eq_of_coeffs_germ (F₁ F₂ : MeroGerm0[X])
    (c₁ c₂ : ℕ → ℂ → ℂ) (D : ℕ)
    (hc₁ : ∀ k, (F₁.coeff k).1 = (↑(c₁ k) : Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ))
    (hc₂ : ∀ k, (F₂.coeff k).1 = (↑(c₂ k) : Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ))
    (heq : F₁ = F₂) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      (∑ k ∈ Finset.range (D + 1), C (c₁ k s) * X ^ k) =
        ∑ k ∈ Finset.range (D + 1), C (c₂ k s) * X ^ k := by
  have hall : ∀ k ∈ Finset.range (D + 1), ∀ᶠ s in 𝓝[≠] (0 : ℂ), c₁ k s = c₂ k s := by
    intro k _
    have hk_eq : (F₁.coeff k).1 = (F₂.coeff k).1 := congrArg (fun p : MeroGerm0[X] => (p.coeff k).1) heq
    rw [hc₁ k, hc₂ k] at hk_eq
    exact Filter.Germ.coe_eq.mp hk_eq
  rw [← Filter.eventually_all_finset] at hall
  filter_upwards [hall] with s hs
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hs k hk]

private lemma natDegree_range_sum_le (c : ℕ → ℂ → ℂ) (D : ℕ) (s : ℂ) :
    (∑ i ∈ Finset.range (D + 1), C (c i s) * X ^ i).natDegree ≤ D := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rw [finsetSum_coeff]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [coeff_C_mul_X_pow]
  simp [show m ≠ i by omega]

private lemma poly_mul_germ_eq (A B C_p : MeroGerm0[X])
    (cA cB cC : ℕ → ℂ → ℂ) (DA DB DC : ℕ)
    (hDA : ∀ k, DA < k → ∀ s, cA k s = 0)
    (hDB : ∀ k, DB < k → ∀ s, cB k s = 0)
    (hDC : ∀ k, DC < k → ∀ s, cC k s = 0)
    (hcA : ∀ k, (A.coeff k).1 = (↑(cA k) : Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ))
    (hcB : ∀ k, (B.coeff k).1 = (↑(cB k) : Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ))
    (hcC : ∀ k, (C_p.coeff k).1 = (↑(cC k) : Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ))
    (hmul : A * B = C_p) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      (∑ k ∈ Finset.range (DA + 1), C (cA k s) * X ^ k) *
        (∑ k ∈ Finset.range (DB + 1), C (cB k s) * X ^ k) =
      ∑ k ∈ Finset.range (DC + 1), C (cC k s) * X ^ k := by
  let D := max (DA + DB) DC
  have hcoeff : ∀ k ∈ Finset.range (D + 1), ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      ((∑ i ∈ Finset.range (DA + 1), C (cA i s) * X ^ i) *
        (∑ i ∈ Finset.range (DB + 1), C (cB i s) * X ^ i)).coeff k =
      (∑ i ∈ Finset.range (DC + 1), C (cC i s) * X ^ i).coeff k := by
    intro k _
    have hAB_k : ((A * B).coeff k).1 = (C_p.coeff k).1 :=
      congrArg (fun p : MeroGerm0[X] => (p.coeff k).1) hmul
    rw [coeff_mul] at hAB_k
    have hsum_k : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
        (∑ xy ∈ Finset.antidiagonal k, cA xy.1 s * cB xy.2 s) = cC k s := by
      have h1 : (∑ xy ∈ Finset.antidiagonal k, A.coeff xy.1 * B.coeff xy.2).1 =
          ∑ xy ∈ Finset.antidiagonal k, (A.coeff xy.1).1 * (B.coeff xy.2).1 := by
        induction (Finset.antidiagonal k) using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            exact congrArg₂ (· + ·) rfl ih
      rw [h1] at hAB_k
      have hAB_germ :
          ((∑ xy ∈ Finset.antidiagonal k, (A.coeff xy.1).1 * (B.coeff xy.2).1) :
            Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ) =
          (↑(fun s => ∑ xy ∈ Finset.antidiagonal k, cA xy.1 s * cB xy.2 s) :
            Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ) := by
        have : ∀ xy ∈ Finset.antidiagonal k,
            (A.coeff xy.1).1 * (B.coeff xy.2).1 =
              (↑(fun s => cA xy.1 s * cB xy.2 s) : Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ) := by
          intro xy _
          rw [hcA xy.1, hcB xy.2]
          rfl
        rw [Finset.sum_congr rfl this]
        clear this
        induction (Finset.antidiagonal k) using Finset.induction_on with
        | empty =>
            rw [Finset.sum_empty]
            exact Filter.Germ.coe_zero.symm
        | @insert a s ha ih =>
            rw [Finset.sum_insert ha, ih]
            simp only [Finset.sum_insert ha]
            rfl
      rw [hAB_germ, hcC k] at hAB_k
      exact Filter.Germ.coe_eq.mp hAB_k
    filter_upwards [hsum_k] with s hs
    have hc_lhs :
        ((∑ i ∈ Finset.range (DA + 1), C (cA i s) * X ^ i) *
          (∑ i ∈ Finset.range (DB + 1), C (cB i s) * X ^ i)).coeff k =
        ∑ xy ∈ Finset.antidiagonal k, cA xy.1 s * cB xy.2 s := by
      rw [coeff_mul]
      refine Finset.sum_congr rfl fun xy _ => ?_
      have hca : (∑ i ∈ Finset.range (DA + 1), C (cA i s) * X ^ i).coeff xy.1 = cA xy.1 s := by
        rw [finsetSum_coeff]
        simp only [coeff_C_mul_X_pow]
        by_cases h1 : xy.1 ≤ DA
        · rw [Finset.sum_eq_single xy.1]
          · simp
          · intro b _ hb; simp [hb.symm]
          · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; omega
        · rw [Finset.sum_eq_zero, hDA xy.1 (by omega) s]
          intro b hb
          rw [Finset.mem_range] at hb
          simp [show xy.1 ≠ b by omega]
      have hcb : (∑ i ∈ Finset.range (DB + 1), C (cB i s) * X ^ i).coeff xy.2 = cB xy.2 s := by
        rw [finsetSum_coeff]
        simp only [coeff_C_mul_X_pow]
        by_cases h2 : xy.2 ≤ DB
        · rw [Finset.sum_eq_single xy.2]
          · simp
          · intro b _ hb; simp [hb.symm]
          · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; omega
        · rw [Finset.sum_eq_zero, hDB xy.2 (by omega) s]
          intro b hb
          rw [Finset.mem_range] at hb
          simp [show xy.2 ≠ b by omega]
      rw [hca, hcb]
    have hc_rhs : (∑ i ∈ Finset.range (DC + 1), C (cC i s) * X ^ i).coeff k = cC k s := by
      rw [finsetSum_coeff]
      simp only [coeff_C_mul_X_pow]
      by_cases hkC : k ≤ DC
      · rw [Finset.sum_eq_single k]
        · simp
        · intro b _ hb; simp [hb.symm]
        · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; omega
      · rw [Finset.sum_eq_zero, hDC k (by omega) s]
        intro b hb
        rw [Finset.mem_range] at hb
        simp [show k ≠ b by omega]
    rw [hc_lhs, hc_rhs, hs]
  rw [← Filter.eventually_all_finset] at hcoeff
  filter_upwards [hcoeff] with s hs
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
  by_cases hk : k ≤ D
  · exact hs k (Finset.mem_range.mpr (by omega))
  · have hk_gt : D < k := by omega
    have hdeg1 : ((∑ i ∈ Finset.range (DA + 1), C (cA i s) * X ^ i) *
        (∑ i ∈ Finset.range (DB + 1), C (cB i s) * X ^ i)).natDegree ≤ DA + DB :=
      natDegree_mul_le.trans
        (Nat.add_le_add (natDegree_range_sum_le cA DA s) (natDegree_range_sum_le cB DB s))
    have hdeg2 : (∑ i ∈ Finset.range (DC + 1), C (cC i s) * X ^ i).natDegree ≤ DC :=
      natDegree_range_sum_le cC DC s
    change ((∑ i ∈ Finset.range (DA + 1), C (cA i s) * X ^ i) *
        (∑ i ∈ Finset.range (DB + 1), C (cB i s) * X ^ i)).coeff k =
      (∑ i ∈ Finset.range (DC + 1), C (cC i s) * X ^ i).coeff k
    rw [coeff_eq_zero_of_natDegree_lt (by omega : _ < k),
      coeff_eq_zero_of_natDegree_lt (by omega : _ < k)]

private lemma poly_coeff_pow_germ (F : MeroGerm0[X]) (cF : ℕ → ℂ → ℂ) (DF : ℕ)
    (hDF : ∀ k, DF < k → ∀ s, cF k s = 0)
    (hcF : ∀ k, (F.coeff k).1 = (↑(cF k) : Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ)) :
    ∀ (k : ℕ) (i : ℕ),
      ((F ^ k).coeff i).1 =
        (↑(fun s => ((∑ j ∈ Finset.range (DF + 1), C (cF j s) * X ^ j) ^ k).coeff i) :
          Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ) := by
  intro k
  induction k with
  | zero =>
      intro i
      rw [pow_zero, coeff_one]
      split_ifs with hi
      · change (↑(fun _ : ℂ => (1 : ℂ)) : Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ) = _
        refine Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun s => ?_)
        dsimp only
        rw [pow_zero, coeff_one]
        simp [hi]
      · change (↑(fun _ : ℂ => (0 : ℂ)) : Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ) = _
        refine Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun s => ?_)
        dsimp only
        rw [pow_zero, coeff_one]
        simp [hi]
  | succ k ih =>
      intro i
      rw [pow_succ, coeff_mul]
      have h1 : (∑ xy ∈ Finset.antidiagonal i, (F ^ k).coeff xy.1 * F.coeff xy.2).1 =
          ∑ xy ∈ Finset.antidiagonal i, ((F ^ k).coeff xy.1).1 * (F.coeff xy.2).1 := by
        induction (Finset.antidiagonal i) using Finset.induction_on with
        | empty => simp
        | @insert a s ha ihs =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            exact congrArg₂ (· + ·) rfl ihs
      rw [h1]
      have hterm : ∀ xy ∈ Finset.antidiagonal i,
          ((F ^ k).coeff xy.1).1 * (F.coeff xy.2).1 =
            (↑(fun s =>
                ((∑ j ∈ Finset.range (DF + 1), C (cF j s) * X ^ j) ^ k).coeff xy.1 *
                (∑ j ∈ Finset.range (DF + 1), C (cF j s) * X ^ j).coeff xy.2) :
              Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ) := by
        intro xy _
        have hcb : (↑(fun s => (∑ j ∈ Finset.range (DF + 1), C (cF j s) * X ^ j).coeff xy.2) :
            Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ) = ↑(cF xy.2) := by
          refine Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun s => ?_)
          dsimp only
          rw [finsetSum_coeff]
          simp only [coeff_C_mul_X_pow]
          by_cases h2 : xy.2 ≤ DF
          · rw [Finset.sum_eq_single xy.2]
            · simp
            · intro b _ hb; simp [hb.symm]
            · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; omega
          · rw [Finset.sum_eq_zero, hDF xy.2 (by omega) s]
            intro b hb
            rw [Finset.mem_range] at hb
            simp [show xy.2 ≠ b by omega]
        rw [ih xy.1, hcF xy.2, ← hcb]
        rfl
      rw [Finset.sum_congr rfl hterm]
      clear hterm h1
      have hsum_germ :
          (∑ xy ∈ Finset.antidiagonal i,
              (↑(fun s =>
                  ((∑ j ∈ Finset.range (DF + 1), C (cF j s) * X ^ j) ^ k).coeff xy.1 *
                  (∑ j ∈ Finset.range (DF + 1), C (cF j s) * X ^ j).coeff xy.2) :
                Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ)) =
            (↑(fun s => ∑ xy ∈ Finset.antidiagonal i,
                ((∑ j ∈ Finset.range (DF + 1), C (cF j s) * X ^ j) ^ k).coeff xy.1 *
                (∑ j ∈ Finset.range (DF + 1), C (cF j s) * X ^ j).coeff xy.2) :
              Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ) := by
        induction (Finset.antidiagonal i) using Finset.induction_on with
        | empty =>
            rw [Finset.sum_empty]
            exact Filter.Germ.coe_zero.symm
        | @insert a s ha ihs =>
            rw [Finset.sum_insert ha, ihs]
            simp only [Finset.sum_insert ha]
            rfl
      rw [hsum_germ]
      refine Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun s => ?_)
      dsimp only
      rw [pow_succ, coeff_mul]

private lemma extract_punctured_disc_polys {d : ℕ} (hd : 1 ≤ d)
    (Q_coeff : ℕ → ℂ → ℂ) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hQ : ∀ k ≤ d, AnalyticOnNhd ℂ (Q_coeff k) (ball 0 R₀))
    (hQ_monic : ∀ s ∈ ball 0 R₀, Q_coeff d s = 1) :
    ∃ (δ₁ : ℝ) (m k_div : ℕ) (cP : ℕ → ℂ → ℂ),
      0 < δ₁ ∧ δ₁ ≤ R₀ ∧ δ₁ ≤ 1 ∧ 1 ≤ m ∧
      (∀ k ≤ m, AnalyticOnNhd ℂ (cP k) (ball 0 δ₁ \ {0})) ∧
      (∀ k, m < k → ∀ s, cP k s = 0) ∧
      (∀ s ∈ ball 0 δ₁ \ {0}, cP m s = 1) ∧
      (∀ s ∈ ball 0 δ₁ \ {0},
        let P₁s := ∑ k ∈ Finset.range (m + 1), C (cP k s) * X ^ k
        let Qs := ∑ k ∈ Finset.range (d + 1), C (Q_coeff k s) * X ^ k
        P₁s.Separable ∧ P₁s ∣ Qs ∧ Qs ∣ P₁s ^ k_div) := by
  let Q_mero_coeff : ℕ → MeroGerm0 := fun k =>
    if hk : k ≤ d then meroGerm0OfAnalyticAt (hQ k hk 0 (mem_ball_self hR₀)) else 0
  let Q_mero : MeroGerm0[X] :=
    ∑ k ∈ Finset.range (d + 1), C (Q_mero_coeff k) * X ^ k
  have hQd_one : Q_mero_coeff d = 1 := by
    dsimp [Q_mero_coeff]
    simp only [le_refl, ↓reduceDIte]
    apply Subtype.ext
    change (↑(Q_coeff d) : Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ) = ↑(fun _ : ℂ => (1 : ℂ))
    refine Filter.Germ.coe_eq.mpr ?_
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hR₀)] with s hs
    exact hQ_monic s hs
  have hQ_tail_deg :
      (∑ k ∈ Finset.range d, C (Q_mero_coeff k) * X ^ k).degree < (X ^ d : MeroGerm0[X]).degree := by
    rw [degree_X_pow]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (show (⊥ : WithBot ℕ) < d from WithBot.bot_lt_coe d)).2 ?_
    intro k hk
    rw [Finset.mem_range] at hk
    have hC : (C (Q_mero_coeff k)).degree ≤ 0 := Polynomial.degree_C_le
    have hle : (C (Q_mero_coeff k) * X ^ k).degree ≤ (X ^ k : MeroGerm0[X]).degree :=
      (Polynomial.degree_mul_le _ _).trans ((add_le_add hC le_rfl).trans_eq (zero_add _))
    rw [degree_X_pow] at hle
    exact hle.trans_lt (Nat.cast_lt.mpr hk)
  have hQ_eq_add : Q_mero = X ^ d + ∑ k ∈ Finset.range d, C (Q_mero_coeff k) * X ^ k := by
    dsimp [Q_mero]
    rw [Finset.sum_range_succ, hQd_one, map_one, one_mul, add_comm]
  have hQ_mero_monic : Q_mero.Monic := by
    rw [hQ_eq_add]
    exact (monic_X_pow d).add_of_left hQ_tail_deg
  have hQ_mero_deg : Q_mero.natDegree = d := by
    rw [hQ_eq_add, natDegree_add_eq_left_of_degree_lt hQ_tail_deg, natDegree_X_pow]
  obtain ⟨P₁_mero, k_div, hP₁_monic, hP₁_sep, hP₁_dvd_Q, hQ_dvd_pow, hP₁_deg_pos⟩ :=
    exists_separable_factor_of_charZero Q_mero hQ_mero_monic.ne_zero
  let m : ℕ := P₁_mero.natDegree
  have hm_pos : 1 ≤ m := hP₁_deg_pos (by rw [hQ_mero_deg]; exact hd)
  rcases hP₁_dvd_Q with ⟨W_mero, hW_eq⟩
  rcases hQ_dvd_pow with ⟨V₂_mero, hV₂_eq⟩
  obtain ⟨δP, cP, hδP, hcP_an, hcP_deg, hcP_germ⟩ := exists_punctured_rep_poly P₁_mero
  obtain ⟨δW, cW, hδW, _, hcW_deg, hcW_germ⟩ := exists_punctured_rep_poly W_mero
  obtain ⟨δV, cV, hδV, _, hcV_deg, hcV_germ⟩ := exists_punctured_rep_poly V₂_mero
  let cQ : ℕ → ℂ → ℂ := fun k s => if k ≤ d then Q_coeff k s else 0
  have hcQ_deg : ∀ k, d < k → ∀ s, cQ k s = 0 := fun k hk s => by
    simp [cQ, show ¬ k ≤ d by omega]
  have hcQ_germ : ∀ k, (Q_mero.coeff k).1 = (↑(cQ k) : Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ) := by
    intro k
    dsimp [Q_mero]
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    by_cases hk : k ≤ d
    · rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte, cQ, hk, Q_mero_coeff, dite_true]
        rfl
      · intro b _ hb; simp [hb.symm]
      · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; omega
    · rw [Finset.sum_eq_zero]
      · have : cQ k = 0 := by ext s; simp [cQ, show ¬ k ≤ d by omega]
        rw [this]
        rfl
      · intro b hb; rw [Finset.mem_range] at hb; simp [show k ≠ b by omega]
  have hcP_m_germ : ∀ᶠ s in 𝓝[≠] (0 : ℂ), cP m s = 1 := by
    have hm_eq : (P₁_mero.coeff m).1 = (1 : MeroGerm0).1 := by
      have : P₁_mero.coeff m = 1 := hP₁_monic
      rw [this]
    rw [hcP_germ m] at hm_eq
    exact Filter.Germ.coe_eq.mp hm_eq
  have hev_W : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      (∑ k ∈ Finset.range (m + 1), C (cP k s) * X ^ k) *
        (∑ k ∈ Finset.range (W_mero.natDegree + 1), C (cW k s) * X ^ k) =
      ∑ k ∈ Finset.range (d + 1), C (cQ k s) * X ^ k :=
    poly_mul_germ_eq P₁_mero W_mero Q_mero cP cW cQ m W_mero.natDegree d
      hcP_deg hcW_deg hcQ_deg hcP_germ hcW_germ hcQ_germ hW_eq.symm
  have hQ_eval_c : ∀ s, (∑ k ∈ Finset.range (d + 1), C (cQ k s) * X ^ k) =
      ∑ k ∈ Finset.range (d + 1), C (Q_coeff k s) * X ^ k := by
    intro s
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    simp [cQ, show k ≤ d by omega]
  let cPow : ℕ → ℂ → ℂ := fun i s =>
    ((∑ k ∈ Finset.range (m + 1), C (cP k s) * X ^ k) ^ k_div).coeff i
  have hcPow_deg : ∀ i, m * k_div < i → ∀ s, cPow i s = 0 := by
    intro i hi s
    dsimp [cPow]
    have hdeg1 : ((∑ k ∈ Finset.range (m + 1), C (cP k s) * X ^ k) ^ k_div).natDegree ≤
        m * k_div := by
      refine natDegree_pow_le.trans ?_
      exact (Nat.mul_le_mul_left k_div (natDegree_range_sum_le cP m s)).trans (by rw [mul_comm])
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hcPow_germ : ∀ i,
      ((P₁_mero ^ k_div).coeff i).1 = (↑(cPow i) : Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ) :=
    poly_coeff_pow_germ P₁_mero cP m hcP_deg hcP_germ k_div
  have hev_V : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      (∑ k ∈ Finset.range (d + 1), C (cQ k s) * X ^ k) *
        (∑ k ∈ Finset.range (V₂_mero.natDegree + 1), C (cV k s) * X ^ k) =
      ∑ k ∈ Finset.range (m * k_div + 1), C (cPow k s) * X ^ k :=
    poly_mul_germ_eq Q_mero V₂_mero (P₁_mero ^ k_div) cQ cV cPow d V₂_mero.natDegree (m * k_div)
      hcQ_deg hcV_deg hcPow_deg hcQ_germ hcV_germ hcPow_germ hV₂_eq.symm
  rcases hP₁_sep with ⟨U_mero, V_mero, hUV_eq⟩
  obtain ⟨δU, cU, hδU, _, hcU_deg, hcU_germ⟩ := exists_punctured_rep_poly U_mero
  obtain ⟨δV1, cV1, hδV1, _, hcV1_deg, hcV1_germ⟩ := exists_punctured_rep_poly V_mero
  let cdP : ℕ → ℂ → ℂ := fun k s => ((k + 1 : ℕ) : ℂ) * cP (k + 1) s
  have hcdP_deg : ∀ k, m < k → ∀ s, cdP k s = 0 := fun k hk s => by
    simp [cdP, hcP_deg (k + 1) (by omega) s]
  have hnat_germ : ∀ n : ℕ, ((n : MeroGerm0).1 : Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ) =
      ↑(fun _ : ℂ => (n : ℂ)) := by
    intro n
    induction n with
    | zero => exact Filter.Germ.coe_zero.symm
    | succ n ih =>
        rw [Nat.cast_succ]
        have hsum : ((n : MeroGerm0) + 1).1 = (n : MeroGerm0).1 + (1 : MeroGerm0).1 := rfl
        rw [hsum, ih]
        refine Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => by simp)
  have hcdP_germ : ∀ k,
      ((derivative P₁_mero).coeff k).1 = (↑(cdP k) : Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ) := by
    intro k
    rw [coeff_derivative]
    have hcast : ((k : MeroGerm0) + 1) = ((k + 1 : ℕ) : MeroGerm0) := by push_cast; rfl
    have h1 : (P₁_mero.coeff (k + 1) * ((k : MeroGerm0) + 1)).1 =
        ((k + 1 : ℕ) : MeroGerm0).1 * (P₁_mero.coeff (k + 1)).1 := by
      rw [hcast, mul_comm]; rfl
    rw [h1, hnat_germ (k + 1), hcP_germ (k + 1)]
    rfl
  obtain ⟨δUP, cUP, hδUP, _, hcUP_deg, hcUP_germ⟩ :=
    exists_punctured_rep_poly (U_mero * P₁_mero)
  obtain ⟨δVdP, cVdP, hδVdP, _, hcVdP_deg, hcVdP_germ⟩ :=
    exists_punctured_rep_poly (V_mero * derivative P₁_mero)
  have hev_UP := poly_mul_germ_eq U_mero P₁_mero (U_mero * P₁_mero)
    cU cP cUP U_mero.natDegree m (U_mero * P₁_mero).natDegree
    hcU_deg hcP_deg hcUP_deg hcU_germ hcP_germ hcUP_germ rfl
  have hev_VdP := poly_mul_germ_eq V_mero (derivative P₁_mero) (V_mero * derivative P₁_mero)
    cV1 cdP cVdP V_mero.natDegree m (V_mero * derivative P₁_mero).natDegree
    hcV1_deg hcdP_deg hcVdP_deg hcV1_germ hcdP_germ hcVdP_germ rfl
  have hev_one : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      (∑ k ∈ Finset.range ((U_mero * P₁_mero).natDegree + 1), C (cUP k s) * X ^ k) +
      (∑ k ∈ Finset.range ((V_mero * derivative P₁_mero).natDegree + 1), C (cVdP k s) * X ^ k) = 1 := by
    let D_s := max (U_mero * P₁_mero).natDegree (V_mero * derivative P₁_mero).natDegree
    have hcoeff_s : ∀ k ∈ Finset.range (D_s + 1), ∀ᶠ s in 𝓝[≠] (0 : ℂ),
        cUP k s + cVdP k s = (1 : ℂ[X]).coeff k := by
      intro k _
      have hk_eq : ((U_mero * P₁_mero + V_mero * derivative P₁_mero).coeff k).1 =
          ((1 : MeroGerm0[X]).coeff k).1 := congrArg (fun p : MeroGerm0[X] => (p.coeff k).1) hUV_eq
      rw [coeff_add] at hk_eq
      have hsum : ((U_mero * P₁_mero).coeff k + (V_mero * derivative P₁_mero).coeff k).1 =
          ((U_mero * P₁_mero).coeff k).1 + ((V_mero * derivative P₁_mero).coeff k).1 := rfl
      rw [hsum, hcUP_germ k, hcVdP_germ k] at hk_eq
      have h1_eq : ((1 : MeroGerm0[X]).coeff k).1 =
          (↑(fun _ : ℂ => (1 : ℂ[X]).coeff k) : Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ) := by
        by_cases hk0 : k = 0
        · simp only [coeff_one, hk0, ↓reduceIte]; rfl
        · simp only [coeff_one, hk0, ↓reduceIte]; exact Filter.Germ.coe_zero.symm
      rw [h1_eq] at hk_eq
      exact Filter.Germ.coe_eq.mp hk_eq
    rw [← Filter.eventually_all_finset] at hcoeff_s
    filter_upwards [hcoeff_s] with s hs
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
    change ((∑ i ∈ Finset.range ((U_mero * P₁_mero).natDegree + 1), C (cUP i s) * X ^ i) +
        (∑ i ∈ Finset.range ((V_mero * derivative P₁_mero).natDegree + 1), C (cVdP i s) * X ^ i)).coeff k =
      (1 : ℂ[X]).coeff k
    rw [coeff_add]
    by_cases hk : k ≤ D_s
    · have hA : (∑ i ∈ Finset.range ((U_mero * P₁_mero).natDegree + 1), C (cUP i s) * X ^ i).coeff k = cUP k s := by
        rw [finsetSum_coeff]; simp only [coeff_C_mul_X_pow]
        by_cases h1 : k ≤ (U_mero * P₁_mero).natDegree
        · rw [Finset.sum_eq_single k]
          · simp
          · intro b _ hb; simp [hb.symm]
          · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; omega
        · rw [Finset.sum_eq_zero, hcUP_deg k (by omega) s]
          intro b hb; rw [Finset.mem_range] at hb; simp [show k ≠ b by omega]
      have hB : (∑ i ∈ Finset.range ((V_mero * derivative P₁_mero).natDegree + 1), C (cVdP i s) * X ^ i).coeff k = cVdP k s := by
        rw [finsetSum_coeff]; simp only [coeff_C_mul_X_pow]
        by_cases h1 : k ≤ (V_mero * derivative P₁_mero).natDegree
        · rw [Finset.sum_eq_single k]
          · simp
          · intro b _ hb; simp [hb.symm]
          · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; omega
        · rw [Finset.sum_eq_zero, hcVdP_deg k (by omega) s]
          intro b hb; rw [Finset.mem_range] at hb; simp [show k ≠ b by omega]
      rw [hA, hB]
      exact hs k (Finset.mem_range.mpr (by omega))
    · have hk_gt : D_s < k := by omega
      have hdegA := natDegree_range_sum_le cUP (U_mero * P₁_mero).natDegree s
      have hdegB := natDegree_range_sum_le cVdP (V_mero * derivative P₁_mero).natDegree s
      rw [coeff_eq_zero_of_natDegree_lt (by omega : _ < k),
        coeff_eq_zero_of_natDegree_lt (by omega : _ < k), add_zero]
      symm
      exact coeff_eq_zero_of_natDegree_lt (by rw [natDegree_one]; omega)
  have hall_ev : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      cP m s = 1 ∧
      ((∑ k ∈ Finset.range (m + 1), C (cP k s) * X ^ k) *
        (∑ k ∈ Finset.range (W_mero.natDegree + 1), C (cW k s) * X ^ k) =
        ∑ k ∈ Finset.range (d + 1), C (cQ k s) * X ^ k) ∧
      ((∑ k ∈ Finset.range (d + 1), C (cQ k s) * X ^ k) *
        (∑ k ∈ Finset.range (V₂_mero.natDegree + 1), C (cV k s) * X ^ k) =
        ∑ k ∈ Finset.range (m * k_div + 1), C (cPow k s) * X ^ k) ∧
      ((∑ k ∈ Finset.range (U_mero.natDegree + 1), C (cU k s) * X ^ k) *
        (∑ k ∈ Finset.range (m + 1), C (cP k s) * X ^ k) =
        ∑ k ∈ Finset.range ((U_mero * P₁_mero).natDegree + 1), C (cUP k s) * X ^ k) ∧
      ((∑ k ∈ Finset.range (V_mero.natDegree + 1), C (cV1 k s) * X ^ k) *
        (∑ k ∈ Finset.range (m + 1), C (cdP k s) * X ^ k) =
        ∑ k ∈ Finset.range ((V_mero * derivative P₁_mero).natDegree + 1), C (cVdP k s) * X ^ k) ∧
      ((∑ k ∈ Finset.range ((U_mero * P₁_mero).natDegree + 1), C (cUP k s) * X ^ k) +
        (∑ k ∈ Finset.range ((V_mero * derivative P₁_mero).natDegree + 1), C (cVdP k s) * X ^ k) = 1) :=
    hcP_m_germ.and (hev_W.and (hev_V.and (hev_UP.and (hev_VdP.and hev_one))))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hall_ev
  rcases hall_ev with ⟨δ_ev, hδ_ev_pos, hδ_ev⟩
  let δ₁ : ℝ := min (min R₀ 1) (min δP δ_ev)
  have hδ₁_pos : 0 < δ₁ := lt_min (lt_min hR₀ zero_lt_one) (lt_min hδP hδ_ev_pos)
  refine ⟨δ₁, m, k_div, cP, hδ₁_pos,
    (min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _),
    hm_pos, fun k _ => (hcP_an k).mono (Set.sdiff_subset_sdiff_left
      (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)))),
    hcP_deg, fun s hs => ?_, fun s hs => ?_⟩
  · have hsp := hδ_ev (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hs.1) hs.2
    exact hsp.1
  · have hsp := hδ_ev (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hs.1) hs.2
    rcases hsp with ⟨_, hW_s, hV_s, hUP_s, hVdP_s, hone_s⟩
    dsimp only
    have hderiv_P : derivative (∑ k ∈ Finset.range (m + 1), C (cP k s) * X ^ k) =
        ∑ k ∈ Finset.range (m + 1), C (cdP k s) * X ^ k := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
      change (derivative (∑ i ∈ Finset.range (m + 1), C (cP i s) * X ^ i)).coeff k =
        (∑ i ∈ Finset.range (m + 1), C (cdP i s) * X ^ i).coeff k
      rw [coeff_derivative, finsetSum_coeff, finsetSum_coeff]
      simp only [coeff_C_mul_X_pow]
      by_cases hk : k < m
      · rw [Finset.sum_eq_single (k + 1), Finset.sum_eq_single k]
        · simp [cdP]; ring
        · intro b _ hb; simp [hb.symm]
        · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; omega
        · intro b _ hb; simp [hb.symm]
        · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; omega
      · rw [Finset.sum_eq_zero, zero_mul]
        · by_cases hkm : k = m
          · rw [Finset.sum_eq_single m]
            · simp [cdP, hkm, hcP_deg (m + 1) (by omega) s]
            · intro b _ hb; simp [hkm, hb.symm]
            · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; omega
          · symm; refine Finset.sum_eq_zero fun b hb => ?_
            rw [Finset.mem_range] at hb
            simp [show k ≠ b by omega]
        · intro b hb; rw [Finset.mem_range] at hb; simp [show k + 1 ≠ b by omega]
    have hpow_eq : (∑ k ∈ Finset.range (m * k_div + 1), C (cPow k s) * X ^ k) =
        (∑ k ∈ Finset.range (m + 1), C (cP k s) * X ^ k) ^ k_div := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
      change (∑ i ∈ Finset.range (m * k_div + 1), C (cPow i s) * X ^ i).coeff k =
        ((∑ i ∈ Finset.range (m + 1), C (cP i s) * X ^ i) ^ k_div).coeff k
      rw [finsetSum_coeff]
      simp only [coeff_C_mul_X_pow]
      by_cases hk : k ≤ m * k_div
      · rw [Finset.sum_eq_single k]
        · simp [cPow]
        · intro b _ hb; simp [hb.symm]
        · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; omega
      · rw [Finset.sum_eq_zero]
        · symm; exact hcPow_deg k (by omega) s
        · intro b hb; rw [Finset.mem_range] at hb; simp [show k ≠ b by omega]
    refine ⟨?_, ?_, ?_⟩
    · rw [separable_def']
      refine ⟨∑ k ∈ Finset.range (U_mero.natDegree + 1), C (cU k s) * X ^ k,
        ∑ k ∈ Finset.range (V_mero.natDegree + 1), C (cV1 k s) * X ^ k, ?_⟩
      rw [hderiv_P, hUP_s, hVdP_s, hone_s]
    · refine ⟨∑ k ∈ Finset.range (W_mero.natDegree + 1), C (cW k s) * X ^ k, ?_⟩
      rw [← hQ_eval_c s, hW_s]
    · refine ⟨∑ k ∈ Finset.range (V₂_mero.natDegree + 1), C (cV k s) * X ^ k, ?_⟩
      rw [← hQ_eval_c s, ← hpow_eq, hV_s]

end PuncturedDiscReps

section CoveringLifting

private lemma poly_root_norm_le {d : ℕ} (hd : 1 ≤ d) {p : ℂ[X]}
    (hp_monic : p.Monic) (hp_deg : p.natDegree = d) {r : ℂ} (hr : p.eval r = 0) :
    ‖r‖ ≤ 1 + ∑ k ∈ Finset.range d, ‖p.coeff k‖ := by
  by_cases hr1 : ‖r‖ ≤ 1
  · have hnonneg : 0 ≤ ∑ k ∈ Finset.range d, ‖p.coeff k‖ :=
      Finset.sum_nonneg fun k _ => norm_nonneg _
    linarith
  · push Not at hr1
    have hr_pos : 0 < ‖r‖ := zero_lt_one.trans hr1
    have hr_ne : r ≠ 0 := norm_pos_iff.mp hr_pos
    have heval : p.eval r = r ^ d + ∑ k ∈ Finset.range d, p.coeff k * r ^ k := by
      rw [eval_eq_sum_range, hp_deg, Finset.sum_range_succ, ← hp_deg, ← leadingCoeff,
        hp_monic.leadingCoeff, one_mul, add_comm]
    have hpow : r ^ d = - ∑ k ∈ Finset.range d, p.coeff k * r ^ k := by
      rw [heval] at hr
      exact eq_neg_of_add_eq_zero_left hr
    have hnorm : ‖r‖ ^ d ≤ ∑ k ∈ Finset.range d, ‖p.coeff k‖ * ‖r‖ ^ k := by
      calc
        ‖r‖ ^ d = ‖r ^ d‖ := (norm_pow r d).symm
        _ = ‖∑ k ∈ Finset.range d, p.coeff k * r ^ k‖ := by rw [hpow, norm_neg]
        _ ≤ ∑ k ∈ Finset.range d, ‖p.coeff k * r ^ k‖ := norm_sum_le _ _
        _ = ∑ k ∈ Finset.range d, ‖p.coeff k‖ * ‖r‖ ^ k := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [norm_mul, norm_pow]
    have hbound : (∑ k ∈ Finset.range d, ‖p.coeff k‖ * ‖r‖ ^ k) ≤
        (∑ k ∈ Finset.range d, ‖p.coeff k‖) * ‖r‖ ^ (d - 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [Finset.mem_range] at hk
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact pow_le_pow_right₀ hr1.le (by omega)
    have hmul_le : ‖r‖ * ‖r‖ ^ (d - 1) ≤ (∑ k ∈ Finset.range d, ‖p.coeff k‖) * ‖r‖ ^ (d - 1) := by
      have hpow_d : ‖r‖ * ‖r‖ ^ (d - 1) = ‖r‖ ^ d := by
        rw [← pow_succ', Nat.sub_add_cancel hd]
      rw [hpow_d]
      exact hnorm.trans hbound
    have hle_sum : ‖r‖ ≤ ∑ k ∈ Finset.range d, ‖p.coeff k‖ :=
      le_of_mul_le_mul_right hmul_le (pow_pos hr_pos (d - 1))
    linarith

private lemma analyticOnNhd_eval_poly {U : Set ℂ} (D : ℕ) (c : ℕ → ℂ → ℂ)
    (hc : ∀ k ≤ D, AnalyticOnNhd ℂ (c k) U) :
    AnalyticOnNhd ℂ
      (fun p : ℂ × ℂ => (∑ k ∈ Finset.range (D + 1), C (c k p.1) * X ^ k).eval p.2)
      (U ×ˢ Set.univ) := by
  have heq : (fun p : ℂ × ℂ => (∑ k ∈ Finset.range (D + 1), C (c k p.1) * X ^ k).eval p.2) =
      fun p => ∑ k ∈ Finset.range (D + 1), c k p.1 * p.2 ^ k := by
    ext p
    simp [eval_finsetSum]
  rw [heq]
  intro p hp
  refine analyticAt_finset_sum (Finset.range (D + 1)) _ p fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hc1 : AnalyticAt ℂ (fun q : ℂ × ℂ => c k q.1) p :=
    (hc k (by omega) p.1 hp.1).comp ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt p)
  have hc2 : AnalyticAt ℂ (fun q : ℂ × ℂ => q.2 ^ k) p :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt p).pow k
  exact hc1.mul hc2

private lemma implicit_local_root {U : Set ℂ} (hU : IsOpen U) {Φ : ℂ × ℂ → ℂ}
    (hΦ : AnalyticOnNhd ℂ Φ (U ×ˢ Set.univ)) {u₀ r₀ : ℂ} (hu₀ : u₀ ∈ U)
    (hΦ0 : Φ (u₀, r₀) = 0) (hd_ne : deriv (fun r => Φ (u₀, r)) r₀ ≠ 0) :
    ∃ (δ ρ : ℝ) (g : ℂ → ℂ), 0 < δ ∧ 0 < ρ ∧ ball u₀ δ ⊆ U ∧
      ContinuousOn g (ball u₀ δ) ∧ g u₀ = r₀ ∧
      (∀ u ∈ ball u₀ δ, g u ∈ ball r₀ ρ ∧ Φ (u, g u) = 0) ∧
      (∀ u ∈ ball u₀ δ, ∀ r ∈ ball r₀ ρ, Φ (u, r) = 0 → r = g u) := by
  let F : ℂ × ℂ → ℂ × ℂ := fun p => (p.1, Φ p)
  have hΦ_at : AnalyticAt ℂ Φ (u₀, r₀) := hΦ (u₀, r₀) ⟨hu₀, Set.mem_univ _⟩
  have hF_an : AnalyticAt ℂ F (u₀, r₀) := by
    have hfn : F = fun p => ContinuousLinearMap.inl ℂ ℂ ℂ p.1 + ContinuousLinearMap.inr ℂ ℂ ℂ (Φ p) := by
      ext p <;> simp [F]
    rw [hfn]
    exact ((ContinuousLinearMap.inl ℂ ℂ ℂ).analyticAt _ |>.comp
        ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _)).add
      ((ContinuousLinearMap.inr ℂ ℂ ℂ).analyticAt _ |>.comp hΦ_at)
  let a : ℂ := fderiv ℂ Φ (u₀, r₀) (1, 0)
  let b : ℂ := fderiv ℂ Φ (u₀, r₀) (0, 1)
  have hb_eq : b = deriv (fun r => Φ (u₀, r)) r₀ := by
    have hlin : HasDerivAt (fun r : ℂ => (u₀, r)) (0, 1) r₀ := by
      have := (hasDerivAt_const r₀ u₀).prodMk (hasDerivAt_id r₀)
      simpa using this
    exact (hΦ_at.differentiableAt.hasFDerivAt.comp_hasDerivAt r₀ hlin).deriv.symm
  have hb_ne : b ≠ 0 := by rw [hb_eq]; exact hd_ne
  let e : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
    { toFun := fun p => (p.1, a * p.1 + b * p.2)
      invFun := fun q => (q.1, b⁻¹ * (q.2 - a * q.1))
      map_add' := fun p₁ p₂ => by
        ext
        · simp
        · simp; ring
      map_smul' := fun c p => by
        ext
        · simp
        · simp; ring
      left_inv := fun p => by
        ext
        · rfl
        · dsimp; field_simp [hb_ne]; ring
      right_inv := fun q => by
        ext
        · rfl
        · dsimp; field_simp [hb_ne]; ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hDF : fderiv ℂ F (u₀, r₀) = (e : ℂ × ℂ →L[ℂ] ℂ × ℂ) := by
    have hF_fd : HasFDerivAt F (fderiv ℂ F (u₀, r₀)) (u₀, r₀) :=
      hF_an.differentiableAt.hasFDerivAt
    have h1 : HasFDerivAt (fun p : ℂ × ℂ => p.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) (u₀, r₀) :=
      (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt
    have h2 : HasFDerivAt Φ (fderiv ℂ Φ (u₀, r₀)) (u₀, r₀) :=
      hΦ_at.differentiableAt.hasFDerivAt
    have hprod := h1.prodMk h2
    have hfd_eq := hF_fd.unique hprod
    apply ContinuousLinearMap.ext
    intro p
    ext
    · have := congrArg (fun L : ℂ × ℂ →L[ℂ] ℂ × ℂ => (L p).1) hfd_eq
      simpa [e] using this
    · have := congrArg (fun L : ℂ × ℂ →L[ℂ] ℂ × ℂ => (L p).2) hfd_eq
      have hp_decomp : p = p.1 • (1, 0) + p.2 • (0, 1) := by ext <;> simp
      rw [this]
      change (fderiv ℂ Φ (u₀, r₀)) p = a * p.1 + b * p.2
      conv_lhs => rw [hp_decomp]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      dsimp [a, b]
      ring
  have hF_sfd : HasStrictFDerivAt F (e : ℂ × ℂ →L[ℂ] ℂ × ℂ) (u₀, r₀) := by
    rw [← hDF]
    exact hF_an.hasStrictFDerivAt
  let φ := hF_sfd.toOpenPartialHomeomorph F
  have hsrc : (u₀, r₀) ∈ φ.source := hF_sfd.mem_toOpenPartialHomeomorph_source
  have htrg : (u₀, (0 : ℂ)) ∈ φ.target := by
    have hF0 : F (u₀, r₀) = (u₀, 0) := by simp [F, hΦ0]
    rw [← hF0]
    exact hF_sfd.image_mem_toOpenPartialHomeomorph_target
  rcases Metric.mem_nhds_iff.mp (φ.open_source.mem_nhds hsrc) with ⟨η, hη_pos, hη_sub⟩
  have hcont_line : Continuous (fun u : ℂ => (u, (0 : ℂ))) :=
    continuous_id.prodMk continuous_const
  have htrg_u : (fun u : ℂ => (u, (0 : ℂ))) ⁻¹' φ.target ∈ 𝓝 u₀ :=
    (φ.open_target.preimage hcont_line).mem_nhds htrg
  have hsymm_cont : ContinuousAt (fun u : ℂ => (φ.symm (u, 0)).2) u₀ := by
    have hs := φ.continuousOn_symm.continuousAt (φ.open_target.mem_nhds htrg)
    exact continuousAt_snd.comp (hs.comp (f := fun u : ℂ => (u, (0 : ℂ))) hcont_line.continuousAt)
  have hsymm_at0 : (φ.symm (u₀, 0)).2 = r₀ := by
    have hF0 : F (u₀, r₀) = (u₀, 0) := by simp [F, hΦ0]
    have hleft := φ.left_inv hsrc
    change φ.symm (F (u₀, r₀)) = (u₀, r₀) at hleft
    rw [hF0] at hleft
    exact congrArg Prod.snd hleft
  have hball_symm : (fun u : ℂ => (φ.symm (u, 0)).2) ⁻¹' ball r₀ η ∈ 𝓝 u₀ := by
    apply hsymm_cont.preimage_mem_nhds
    rw [hsymm_at0]
    exact ball_mem_nhds r₀ hη_pos
  have hall : U ∩ ((fun u : ℂ => (u, (0 : ℂ))) ⁻¹' φ.target) ∩
      ((fun u : ℂ => (φ.symm (u, 0)).2) ⁻¹' ball r₀ η) ∩ ball u₀ η ∈ 𝓝 u₀ :=
    Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (hU.mem_nhds hu₀) htrg_u) hball_symm)
      (ball_mem_nhds u₀ hη_pos)
  rcases Metric.mem_nhds_iff.mp hall with ⟨δ, hδ_pos, hδ_sub⟩
  let g : ℂ → ℂ := fun u => (φ.symm (u, 0)).2
  refine ⟨δ, η, g, hδ_pos, hη_pos, fun u hu => (hδ_sub hu).1.1.1, ?_, hsymm_at0, ?_, ?_⟩
  · intro u hu
    have hut : (u, (0 : ℂ)) ∈ φ.target := (hδ_sub hu).1.1.2
    have hcont : ContinuousAt g u :=
      continuousAt_snd.comp ((φ.continuousOn_symm.continuousAt (φ.open_target.mem_nhds hut)).comp
        (f := fun v : ℂ => (v, (0 : ℂ))) hcont_line.continuousAt)
    exact hcont.continuousWithinAt
  · intro u hu
    have hut : (u, (0 : ℂ)) ∈ φ.target := (hδ_sub hu).1.1.2
    have hgb : g u ∈ ball r₀ η := (hδ_sub hu).1.2
    have hright := φ.right_inv hut
    change F (φ.symm (u, 0)) = (u, 0) at hright
    have hΦg : Φ (u, g u) = 0 := by
      have h1 : (φ.symm (u, 0)).1 = u := congrArg Prod.fst hright
      have h2 : Φ (φ.symm (u, 0)) = 0 := congrArg Prod.snd hright
      have hpair : ((φ.symm (u, 0)).1, (φ.symm (u, 0)).2) = φ.symm (u, 0) := Prod.mk.eta
      rw [← hpair, h1] at h2
      exact h2
    exact ⟨hgb, hΦg⟩
  · intro u hu r hr hΦur
    have hdist_u : dist u u₀ < η := (hδ_sub hu).2
    have hpair_mem : (u, r) ∈ φ.source := by
      apply hη_sub
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt hdist_u hr
    have hleft := φ.left_inv hpair_mem
    have hFur : F (u, r) = (u, 0) := by simp [F, hΦur]
    change φ.symm (F (u, r)) = (u, r) at hleft
    rw [hFur] at hleft
    exact (congrArg Prod.snd hleft).symm

private lemma differentiableAt_implicit_root {U : Set ℂ} (_hU : IsOpen U) {Φ : ℂ × ℂ → ℂ}
    (hΦ : AnalyticOnNhd ℂ Φ (U ×ˢ Set.univ)) {u₀ : ℂ} (hu₀ : u₀ ∈ U)
    {w : ℂ → ℂ} (hw_cont : ContinuousAt w u₀)
    (hΦw : ∀ᶠ u in 𝓝 u₀, Φ (u, w u) = 0)
    (hd_ne : deriv (fun r => Φ (u₀, r)) (w u₀) ≠ 0) :
    DifferentiableAt ℂ w u₀ := by
  have hΦ0 : Φ (u₀, w u₀) = 0 := hΦw.self_of_nhds
  let F : ℂ × ℂ → ℂ × ℂ := fun p => (p.1, Φ p)
  have hΦ_at : AnalyticAt ℂ Φ (u₀, w u₀) := hΦ (u₀, w u₀) ⟨hu₀, Set.mem_univ _⟩
  have hF_an : AnalyticAt ℂ F (u₀, w u₀) := by
    have hfn : F = fun p => ContinuousLinearMap.inl ℂ ℂ ℂ p.1 + ContinuousLinearMap.inr ℂ ℂ ℂ (Φ p) := by
      ext p <;> simp [F]
    rw [hfn]
    exact ((ContinuousLinearMap.inl ℂ ℂ ℂ).analyticAt _ |>.comp
        ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _)).add
      ((ContinuousLinearMap.inr ℂ ℂ ℂ).analyticAt _ |>.comp hΦ_at)
  let a : ℂ := fderiv ℂ Φ (u₀, w u₀) (1, 0)
  let b : ℂ := fderiv ℂ Φ (u₀, w u₀) (0, 1)
  have hb_eq : b = deriv (fun r => Φ (u₀, r)) (w u₀) := by
    have hlin : HasDerivAt (fun r : ℂ => (u₀, r)) (0, 1) (w u₀) := by
      have := (hasDerivAt_const (w u₀) u₀).prodMk (hasDerivAt_id (w u₀))
      simpa using this
    exact (hΦ_at.differentiableAt.hasFDerivAt.comp_hasDerivAt (w u₀) hlin).deriv.symm
  have hb_ne : b ≠ 0 := by rw [hb_eq]; exact hd_ne
  let e : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
    { toFun := fun p => (p.1, a * p.1 + b * p.2)
      invFun := fun q => (q.1, b⁻¹ * (q.2 - a * q.1))
      map_add' := fun p₁ p₂ => by
        ext
        · simp
        · simp; ring
      map_smul' := fun c p => by
        ext
        · simp
        · simp; ring
      left_inv := fun p => by ext <;> [rfl; (dsimp; field_simp [hb_ne]; ring)]
      right_inv := fun q => by ext <;> [rfl; (dsimp; field_simp [hb_ne]; ring)]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hDF : fderiv ℂ F (u₀, w u₀) = (e : ℂ × ℂ →L[ℂ] ℂ × ℂ) := by
    have hF_fd : HasFDerivAt F (fderiv ℂ F (u₀, w u₀)) (u₀, w u₀) :=
      hF_an.differentiableAt.hasFDerivAt
    have h1 : HasFDerivAt (fun p : ℂ × ℂ => p.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) (u₀, w u₀) :=
      (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt
    have h2 : HasFDerivAt Φ (fderiv ℂ Φ (u₀, w u₀)) (u₀, w u₀) :=
      hΦ_at.differentiableAt.hasFDerivAt
    have hfd_eq := hF_fd.unique (h1.prodMk h2)
    apply ContinuousLinearMap.ext
    intro p
    ext
    · have := congrArg (fun L : ℂ × ℂ →L[ℂ] ℂ × ℂ => (L p).1) hfd_eq
      simpa [e] using this
    · have := congrArg (fun L : ℂ × ℂ →L[ℂ] ℂ × ℂ => (L p).2) hfd_eq
      have hp_decomp : p = p.1 • (1, 0) + p.2 • (0, 1) := by ext <;> simp
      rw [this]
      change (fderiv ℂ Φ (u₀, w u₀)) p = a * p.1 + b * p.2
      conv_lhs => rw [hp_decomp]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      dsimp [a, b]; ring
  have hF_sfd : HasStrictFDerivAt F (e : ℂ × ℂ →L[ℂ] ℂ × ℂ) (u₀, w u₀) := by
    rw [← hDF]; exact hF_an.hasStrictFDerivAt
  have hsrc : (u₀, w u₀) ∈ (hF_sfd.toOpenPartialHomeomorph F).source :=
    hF_sfd.mem_toOpenPartialHomeomorph_source
  have hpair_ev : ∀ᶠ u in 𝓝 u₀, (u, w u) ∈ (hF_sfd.toOpenPartialHomeomorph F).source := by
    have hcont : ContinuousAt (fun u : ℂ => (u, w u)) u₀ := continuousAt_id.prodMk hw_cont
    exact hcont.preimage_mem_nhds ((hF_sfd.toOpenPartialHomeomorph F).open_source.mem_nhds hsrc)
  have hw_eq_inv : ∀ᶠ u in 𝓝 u₀, w u = (hF_sfd.localInverse F e (u₀, w u₀) (u, 0)).2 := by
    filter_upwards [hpair_ev, hΦw] with u hmem hΦu
    have hleft := (hF_sfd.toOpenPartialHomeomorph F).left_inv hmem
    have hFu : F (u, w u) = (u, 0) := by simp [F, hΦu]
    change hF_sfd.localInverse F e (u₀, w u₀) (F (u, w u)) = (u, w u) at hleft
    rw [hFu] at hleft
    exact (congrArg Prod.snd hleft).symm
  have hinv_diff : DifferentiableAt ℂ (fun u : ℂ => (hF_sfd.localInverse F e (u₀, w u₀) (u, 0)).2) u₀ := by
    have hF0 : F (u₀, w u₀) = (u₀, (0 : ℂ)) := by simp [F, hΦ0]
    have h1 := hF_sfd.to_localInverse.differentiableAt
    rw [hF0] at h1
    change DifferentiableAt ℂ (hF_sfd.localInverse F e (u₀, w u₀)) (u₀, (0 : ℂ)) at h1
    have h2 : DifferentiableAt ℂ (fun u : ℂ => (u, (0 : ℂ))) u₀ :=
      differentiableAt_id.prodMk (differentiableAt_const 0)
    exact differentiableAt_snd.comp u₀ (h1.comp u₀ h2)
  exact hinv_diff.congr_of_eventuallyEq hw_eq_inv

private def hornerQuot (D : ℕ) (p : ℂ[X]) (a : ℂ) : ℂ[X] :=
  ∑ l ∈ Finset.range D,
    C (∑ i ∈ Finset.Ico (l + 1) (D + 1), p.coeff i * a ^ (i - (l + 1))) * X ^ l

private lemma hornerQuot_coeff (D : ℕ) (p : ℂ[X]) (a : ℂ) (l : ℕ) :
    (hornerQuot D p a).coeff l =
      if l < D then ∑ i ∈ Finset.Ico (l + 1) (D + 1), p.coeff i * a ^ (i - (l + 1)) else 0 := by
  dsimp [hornerQuot]
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hl : l < D
  · simp only [hl, ↓reduceIte]
    rw [Finset.sum_eq_single l]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; exact hl
  · simp only [hl, ↓reduceIte]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [Finset.mem_range] at hb
    simp [show l ≠ b by omega]

private lemma hornerQuot_spec {D : ℕ} (p : ℂ[X]) (a : ℂ) (hD : ∀ k, D < k → p.coeff k = 0) :
    (X - C a) * hornerQuot D p a + C (p.eval a) = p := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
  rw [coeff_add, sub_mul, coeff_sub, coeff_C_mul]
  rcases k with _ | k
  · simp only [coeff_X_mul_zero, coeff_C_zero, hornerQuot_coeff]
    by_cases h0 : 0 < D
    · simp only [h0, ↓reduceIte, zero_sub, Finset.mul_sum]
      have hmul :
          (∑ i ∈ Finset.Ico 1 (D + 1), a * (p.coeff i * a ^ (i - 1))) =
            ∑ i ∈ Finset.Ico 1 (D + 1), p.coeff i * a ^ i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_Ico] at hi
        calc
          a * (p.coeff i * a ^ (i - 1)) = p.coeff i * (a ^ (i - 1) * a) := by ring
          _ = p.coeff i * a ^ i := by rw [← pow_succ, Nat.sub_add_cancel hi.1]
      have heval : p.eval a = p.coeff 0 + ∑ i ∈ Finset.Ico 1 (D + 1), p.coeff i * a ^ i := by
        have hnat : p.natDegree ≤ D := natDegree_le_iff_coeff_eq_zero.mpr hD
        rw [eval_eq_sum_range' (by omega : p.natDegree < D + 1),
          ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos D)]
        simp
      rw [hmul, heval]
      ring
    · have hD0 : D = 0 := by omega
      subst hD0
      have hnat : p.natDegree ≤ 0 := natDegree_le_iff_coeff_eq_zero.mpr hD
      simp only [lt_irrefl, ↓reduceIte, mul_zero, sub_zero, zero_add]
      rw [eval_eq_sum_range' (by omega : p.natDegree < 1)]
      simp
  · rw [coeff_X_mul]
    simp only [coeff_C_succ, add_zero, hornerQuot_coeff]
    by_cases hk : k + 1 ≤ D
    · have hk_lt : k < D := by omega
      simp only [hk_lt, ↓reduceIte]
      by_cases hk1 : k + 1 < D
      · simp only [hk1, ↓reduceIte]
        have hsplit := Finset.sum_eq_sum_Ico_succ_bot (show k + 1 < D + 1 by omega)
          (fun i => p.coeff i * a ^ (i - (k + 1)))
        rw [hsplit, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
        have hshift :
            (∑ i ∈ Finset.Ico (k + 2) (D + 1), a * (p.coeff i * a ^ (i - (k + 2)))) =
              ∑ i ∈ Finset.Ico (k + 2) (D + 1), p.coeff i * a ^ (i - (k + 1)) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_Ico] at hi
          have hsub : (i - (k + 2)) + 1 = i - (k + 1) := by omega
          calc
            a * (p.coeff i * a ^ (i - (k + 2))) = p.coeff i * (a ^ (i - (k + 2)) * a) := by ring
            _ = p.coeff i * a ^ (i - (k + 1)) := by rw [← pow_succ, hsub]
        rw [hshift]
        ring
      · have hkm : k + 1 = D := by omega
        simp only [hkm, Nat.Ico_succ_singleton]
        simp
    · have hk1 : ¬ k < D := by omega
      have hk2 : ¬ k + 1 < D := by omega
      simp only [hk1, hk2, ↓reduceIte, mul_zero, sub_zero, hD (k + 1) (by omega)]

private lemma hornerQuot_monic {D : ℕ} (hD : 1 ≤ D) {p : ℂ[X]}
    (hp_monic : p.Monic) (hp_deg : p.natDegree = D) (a : ℂ) :
    (hornerQuot D p a).Monic ∧ (hornerQuot D p a).natDegree = D - 1 := by
  have hdeg_le : (hornerQuot D p a).natDegree ≤ D - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [hornerQuot_coeff]
    split_ifs with hlt
    · omega
    · rfl
  have hcoeff_top : (hornerQuot D p a).coeff (D - 1) = 1 := by
    simp only [hornerQuot_coeff, show D - 1 < D by omega, ↓reduceIte]
    have hsub : D - 1 + 1 = D := Nat.sub_add_cancel hD
    rw [hsub, Nat.Ico_succ_singleton, Finset.sum_singleton, Nat.sub_self, pow_zero, mul_one,
      ← hp_deg, ← leadingCoeff, hp_monic.leadingCoeff]
  have hne : hornerQuot D p a ≠ 0 := by
    intro h0
    rw [h0, coeff_zero] at hcoeff_top
    exact zero_ne_one hcoeff_top
  have hdeg_eq : (hornerQuot D p a).natDegree = D - 1 :=
    le_antisymm hdeg_le (le_natDegree_of_ne_zero (by rw [hcoeff_top]; exact one_ne_zero))
  exact ⟨by rw [Monic, leadingCoeff, hdeg_eq, hcoeff_top], hdeg_eq⟩

private lemma analyticOnNhd_coeff_hornerQuot {U : Set ℂ} (D : ℕ)
    (p : ℂ → ℂ[X]) (a : ℂ → ℂ)
    (hp : ∀ k, AnalyticOnNhd ℂ (fun τ => (p τ).coeff k) U)
    (ha : AnalyticOnNhd ℂ a U) (l : ℕ) :
    AnalyticOnNhd ℂ (fun τ => (hornerQuot D (p τ) (a τ)).coeff l) U := by
  have hfn : (fun τ => (hornerQuot D (p τ) (a τ)).coeff l) =
      fun τ => if l < D then ∑ i ∈ Finset.Ico (l + 1) (D + 1), (p τ).coeff i * a τ ^ (i - (l + 1)) else 0 := by
    ext τ
    exact hornerQuot_coeff D (p τ) (a τ) l
  rw [hfn]
  by_cases hl : l < D
  · simp only [hl, ↓reduceIte]
    intro τ hτ
    refine analyticAt_finset_sum (Finset.Ico (l + 1) (D + 1)) _ τ fun i _ => ?_
    exact (hp i τ hτ).mul ((ha τ hτ).pow _)
  · simp only [hl, ↓reduceIte]
    exact analyticOnNhd_const

private lemma distinct_roots_fin_of_separable_monic {p : ℂ[X]} {m : ℕ}
    (hp_monic : p.Monic) (hp_deg : p.natDegree = m) (hp_sep : p.Separable) :
    ∃ r : Fin m → ℂ, Function.Injective r ∧ (∀ i, p.eval (r i) = 0) ∧
      (∀ z : ℂ, p.eval z = 0 → ∃ i, z = r i) := by
  have hsplit : p.Splits := IsAlgClosed.splits p
  have hnodup : p.roots.Nodup := nodup_roots hp_sep
  have hcard : Multiset.card p.roots = m := by
    rw [← hp_deg]
    exact hsplit.natDegree_eq_card_roots.symm
  have hlen : p.roots.toList.length = m := by rw [Multiset.length_toList, hcard]
  have hlnodup : p.roots.toList.Nodup :=
    Multiset.coe_nodup.mp (by rw [Multiset.coe_toList]; exact hnodup)
  let r : Fin m → ℂ := fun i => p.roots.toList[i.1]'(by rw [hlen]; exact i.2)
  refine ⟨r, ?_, ?_, ?_⟩
  · intro i j hij
    have hidx : i.1 = j.1 := (hlnodup.getElem_inj_iff).mp hij
    exact Fin.ext hidx
  · intro i
    have hmem : r i ∈ p.roots := Multiset.mem_toList.mp (List.getElem_mem _)
    exact (mem_roots hp_monic.ne_zero).mp hmem
  · intro z hz
    have hmem : z ∈ p.roots := (mem_roots hp_monic.ne_zero).mpr hz
    have hmem_l : z ∈ p.roots.toList := Multiset.mem_toList.mpr hmem
    obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hmem_l
    refine ⟨⟨k, by rw [← hlen]; exact hk_lt⟩, hk_eq.symm⟩

private lemma exists_local_log_at {τ₀ : ℂ} (hτ₀ : τ₀ ≠ 0) :
    ∃ (ℓ : ℂ → ℂ), DifferentiableAt ℂ ℓ τ₀ ∧
      (∀ᶠ τ in 𝓝 τ₀, Complex.exp (ℓ τ) = τ) := by
  let e : ℂ ≃L[ℂ] ℂ :=
    { toFun := fun z => τ₀ * z
      invFun := fun z => τ₀⁻¹ * z
      map_add' := fun x y => by ring
      map_smul' := fun c x => by dsimp; ring
      left_inv := fun x => by dsimp; field_simp [hτ₀]
      right_inv := fun x => by dsimp; field_simp [hτ₀]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hexp_deriv : HasStrictDerivAt Complex.exp τ₀ (Complex.log τ₀) := by
    have := Complex.hasStrictDerivAt_exp (Complex.log τ₀)
    rwa [Complex.exp_log hτ₀] at this
  have hexp_fd : HasStrictFDerivAt Complex.exp (e : ℂ →L[ℂ] ℂ) (Complex.log τ₀) := by
    have h0 := hexp_deriv.hasStrictFDerivAt
    have heq : ContinuousLinearMap.toSpanSingleton ℂ τ₀ = (e : ℂ →L[ℂ] ℂ) := by
      apply ContinuousLinearMap.ext
      intro z
      simp [e, smul_eq_mul, mul_comm]
    rwa [heq] at h0
  refine ⟨hexp_fd.localInverse Complex.exp e (Complex.log τ₀), ?_, ?_⟩
  · have h1 := hexp_fd.to_localInverse.differentiableAt
    rwa [Complex.exp_log hτ₀] at h1
  · have h2 := hexp_fd.eventually_right_inverse
    rwa [Complex.exp_log hτ₀] at h2

private lemma continuousAt_finset_sum' {E : Type*} [TopologicalSpace E]
    {ι : Type*} (s : Finset ι) (f : ι → E → ℂ) (x : E)
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | @insert a s ha ih =>
      have hfn : (fun y => ∑ i ∈ insert a s, f i y) = fun y => f a y + ∑ i ∈ s, f i y := by
        ext y; exact Finset.sum_insert ha
      rw [hfn]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private def puiseuxH (δ₁ : ℝ) : Set ℂ := {u : ℂ | u.re < Real.log δ₁}

private def puiseuxP₁ (cP : ℕ → ℂ → ℂ) (m : ℕ) (s : ℂ) : ℂ[X] :=
  ∑ k ∈ Finset.range (m + 1), C (cP k s) * X ^ k

private abbrev CovTotal (cP : ℕ → ℂ → ℂ) (m : ℕ) (δ₁ : ℝ) : Type :=
  {p : (puiseuxH δ₁) × ℂ // (puiseuxP₁ cP m (Complex.exp p.1.1)).eval p.2 = 0}

private def covProj {cP : ℕ → ℂ → ℂ} {m : ℕ} {δ₁ : ℝ} (q : CovTotal cP m δ₁) : puiseuxH δ₁ :=
  q.1.1

private lemma puiseuxH_exp_mem {δ₁ : ℝ} (hδ₁ : 0 < δ₁) {u : ℂ} (hu : u ∈ puiseuxH δ₁) :
    Complex.exp u ∈ ball (0 : ℂ) δ₁ \ {0} := by
  refine ⟨?_, Complex.exp_ne_zero u⟩
  rw [Metric.mem_ball, dist_zero_right, Complex.norm_exp]
  exact (Real.exp_lt_exp.mpr hu).trans_eq (Real.exp_log hδ₁)

private lemma puiseuxP₁_monic {cP : ℕ → ℂ → ℂ} {m : ℕ} {δ₁ : ℝ}
    (hcP_monic : ∀ s ∈ ball (0 : ℂ) δ₁ \ {0}, cP m s = 1)
    {s : ℂ} (hs : s ∈ ball (0 : ℂ) δ₁ \ {0}) :
    (puiseuxP₁ cP m s).Monic ∧ (puiseuxP₁ cP m s).natDegree = m := by
  have htail : (∑ k ∈ Finset.range m, C (cP k s) * X ^ k).degree < (X ^ m : ℂ[X]).degree := by
    rw [degree_X_pow]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (show (⊥ : WithBot ℕ) < m from WithBot.bot_lt_coe m)).2 ?_
    intro k hk
    rw [Finset.mem_range] at hk
    have hC : (C (cP k s)).degree ≤ 0 := Polynomial.degree_C_le
    have hle : (C (cP k s) * X ^ k).degree ≤ (X ^ k : ℂ[X]).degree :=
      (Polynomial.degree_mul_le _ _).trans ((add_le_add hC le_rfl).trans_eq (zero_add _))
    rw [degree_X_pow] at hle
    exact hle.trans_lt (Nat.cast_lt.mpr hk)
  have hadd : puiseuxP₁ cP m s = X ^ m + ∑ k ∈ Finset.range m, C (cP k s) * X ^ k := by
    dsimp [puiseuxP₁]
    rw [Finset.sum_range_succ, hcP_monic s hs, map_one, one_mul, add_comm]
  rw [hadd]
  exact ⟨(monic_X_pow m).add_of_left htail, by
    rw [natDegree_add_eq_left_of_degree_lt htail, natDegree_X_pow]⟩

private lemma puiseuxΦ_deriv_ne {cP : ℕ → ℂ → ℂ} {m : ℕ} {δ₁ : ℝ}
    (hsep : ∀ s ∈ ball (0 : ℂ) δ₁ \ {0}, (puiseuxP₁ cP m s).Separable)
    {s : ℂ} (hs : s ∈ ball (0 : ℂ) δ₁ \ {0}) {r : ℂ}
    (hr : (puiseuxP₁ cP m s).eval r = 0) :
    (derivative (puiseuxP₁ cP m s)).eval r ≠ 0 := by
  rcases hsep s hs with ⟨U_p, V_p, hUV⟩
  intro h0
  have hev := congrArg (eval r) hUV
  simp only [eval_add, eval_mul, eval_one] at hev
  rw [hr, h0, mul_zero, mul_zero, add_zero] at hev
  exact zero_ne_one hev

private lemma puiseux_covering_map {δ₁ : ℝ} {m : ℕ} {cP : ℕ → ℂ → ℂ}
    (hδ₁ : 0 < δ₁) (hm : 1 ≤ m)
    (hcP_an : ∀ k ≤ m, AnalyticOnNhd ℂ (cP k) (ball (0 : ℂ) δ₁ \ {0}))
    (hcP_monic : ∀ s ∈ ball (0 : ℂ) δ₁ \ {0}, cP m s = 1)
    (hsep : ∀ s ∈ ball (0 : ℂ) δ₁ \ {0}, (puiseuxP₁ cP m s).Separable) :
    IsCoveringMap (covProj (cP := cP) (m := m) (δ₁ := δ₁)) := by
  have hH_open : IsOpen (puiseuxH δ₁) := isOpen_Iio.preimage Complex.continuous_re
  let Φ : ℂ × ℂ → ℂ := fun p => (puiseuxP₁ cP m (Complex.exp p.1)).eval p.2
  have hΦ_an : AnalyticOnNhd ℂ Φ ((puiseuxH δ₁) ×ˢ Set.univ) := by
    refine analyticOnNhd_eval_poly m (fun k u => cP k (Complex.exp u)) fun k hk u hu => ?_
    exact (hcP_an k hk _ (puiseuxH_exp_mem hδ₁ hu)).comp analyticAt_cexp
  intro u₀
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Fin m) ?_
  have hs₀ : Complex.exp u₀.1 ∈ ball (0 : ℂ) δ₁ \ {0} := puiseuxH_exp_mem hδ₁ u₀.2
  have hPu₀ := puiseuxP₁_monic hcP_monic hs₀
  obtain ⟨r₀, hr₀_inj, hr₀_root, _⟩ :=
    distinct_roots_fin_of_separable_monic hPu₀.1 hPu₀.2 (hsep _ hs₀)
  have hderiv_ne : ∀ i : Fin m, deriv (fun t => Φ (u₀.1, t)) (r₀ i) ≠ 0 := by
    intro i
    have hd := (puiseuxP₁ cP m (Complex.exp u₀.1)).hasDerivAt (r₀ i)
    rw [hd.deriv]
    exact puiseuxΦ_deriv_ne hsep hs₀ (hr₀_root i)
  choose δ_of ρ_of g_of hδ_pos hρ_pos _ hg_cont hg_at0 hg_mem _ using
    fun i : Fin m => implicit_local_root hH_open hΦ_an u₀.2 (hr₀_root i) (hderiv_ne i)
  have hm2_pos : 1 ≤ m * m := Nat.mul_pos hm hm
  let pairSep : ℕ → ℝ := fun idx =>
    if h : idx < m * m then
      let i : Fin m := ⟨idx / m, Nat.div_lt_of_lt_mul h⟩
      let j : Fin m := ⟨idx % m, Nat.mod_lt idx hm⟩
      if i = j then 1 else dist (r₀ i) (r₀ j) / 2
    else 1
  have hpair_pos : ∀ idx, 0 < pairSep idx := by
    intro idx
    dsimp [pairSep]
    split_ifs with h1 h2
    · exact zero_lt_one
    · exact half_pos (dist_pos.mpr fun heq => h2 (hr₀_inj heq))
    · exact zero_lt_one
  obtain ⟨ρ₁, hρ₁_pos, _⟩ := min_pos_range m hm (fun i => if hi : i < m then ρ_of ⟨i, hi⟩ else 1)
    (fun i => by split_ifs; exact hρ_pos _; exact zero_lt_one)
  obtain ⟨ρ₂, hρ₂_pos, hρ₂_le⟩ := min_pos_range (m * m) hm2_pos pairSep hpair_pos
  let ρ : ℝ := min ρ₁ ρ₂
  have hρ_pos' : 0 < ρ := lt_min hρ₁_pos hρ₂_pos
  have hdisj : ∀ i j : Fin m, i ≠ j → Disjoint (ball (r₀ i) ρ) (ball (r₀ j) ρ) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro z hzi hzj
    rw [Metric.mem_ball] at hzi hzj
    have htri : dist (r₀ i) (r₀ j) ≤ dist (r₀ i) z + dist z (r₀ j) := dist_triangle _ _ _
    rw [dist_comm (r₀ i) z] at htri
    have hidx : i.1 * m + j.1 < m * m := by
      have hi : i.1 + 1 ≤ m := i.2
      have hj : j.1 < m := j.2
      nlinarith
    have hsep_val := hρ₂_le (i.1 * m + j.1) hidx
    have hi_div : (i.1 * m + j.1) / m = i.1 := by
      rw [add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j.2, zero_add]
    have hj_mod : (i.1 * m + j.1) % m = j.1 := by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
    have hpair_lt : pairSep (i.1 * m + j.1) =
        if (⟨(i.1 * m + j.1) / m, Nat.div_lt_of_lt_mul hidx⟩ : Fin m) =
            ⟨(i.1 * m + j.1) % m, Nat.mod_lt _ hm⟩ then 1
        else dist (r₀ ⟨(i.1 * m + j.1) / m, Nat.div_lt_of_lt_mul hidx⟩)
          (r₀ ⟨(i.1 * m + j.1) % m, Nat.mod_lt _ hm⟩) / 2 := by
      simp only [pairSep, hidx, ↓reduceDIte]
    have hne_ij : (⟨(i.1 * m + j.1) / m, Nat.div_lt_of_lt_mul hidx⟩ : Fin m) ≠
        ⟨(i.1 * m + j.1) % m, Nat.mod_lt _ hm⟩ := by
      intro heq
      apply hij
      exact Fin.ext (by
        have h := congrArg Fin.val heq
        dsimp at h
        rw [hi_div, hj_mod] at h
        exact h)
    rw [hpair_lt] at hsep_val
    simp only [hne_ij, ↓reduceIte] at hsep_val
    have hr1 : r₀ ⟨(i.1 * m + j.1) / m, Nat.div_lt_of_lt_mul hidx⟩ = r₀ i :=
      congrArg r₀ (Fin.ext hi_div)
    have hr2 : r₀ ⟨(i.1 * m + j.1) % m, Nat.mod_lt _ hm⟩ = r₀ j :=
      congrArg r₀ (Fin.ext hj_mod)
    rw [hr1, hr2] at hsep_val
    have hρ_le2 : ρ ≤ ρ₂ := min_le_right _ _
    linarith
  choose δ_g hδ_g_pos hδ_g_ball using fun i : Fin m =>
    Metric.mem_nhds_iff.mp ((hg_cont i).continuousAt (ball_mem_nhds u₀.1 (hδ_pos i)) |>.preimage_mem_nhds
      (by rw [hg_at0 i]; exact ball_mem_nhds _ hρ_pos'))
  obtain ⟨δ_a, hδ_a_pos, hδ_a_le⟩ := min_pos_range m hm
    (fun i => if hi : i < m then δ_of ⟨i, hi⟩ else 1)
    (fun i => by split_ifs; exact hδ_pos _; exact zero_lt_one)
  obtain ⟨δ_b, hδ_b_pos, hδ_b_le⟩ := min_pos_range m hm
    (fun i => if hi : i < m then δ_g ⟨i, hi⟩ else 1)
    (fun i => by split_ifs; exact hδ_g_pos _; exact zero_lt_one)
  let δ_u : ℝ := min δ_a δ_b
  have hδ_u_pos : 0 < δ_u := lt_min hδ_a_pos hδ_b_pos
  let U_open : Set (puiseuxH δ₁) := {u : puiseuxH δ₁ | u.1 ∈ ball u₀.1 δ_u}
  have hU_open : IsOpen U_open := isOpen_ball.preimage continuous_subtype_val
  have hu₀_mem : u₀ ∈ U_open := mem_ball_self hδ_u_pos
  have hU_cov_open : IsOpen (covProj (cP := cP) (m := m) (δ₁ := δ₁) ⁻¹' U_open) :=
    hU_open.preimage (continuous_fst.comp continuous_subtype_val)
  have hg_all : ∀ (u : puiseuxH δ₁), u ∈ U_open → ∀ i : Fin m,
      u.1 ∈ ball u₀.1 (δ_of i) ∧ g_of i u.1 ∈ ball (r₀ i) ρ ∧
      Φ (u.1, g_of i u.1) = 0 := by
    intro u hu i
    have hle_a : δ_a ≤ δ_of i := by
      have h := hδ_a_le i.1 i.2
      simpa only [i.2, ↓reduceDIte] using h
    have hle_b : δ_b ≤ δ_g i := by
      have h := hδ_b_le i.1 i.2
      simpa only [i.2, ↓reduceDIte] using h
    have ha : u.1 ∈ ball u₀.1 (δ_of i) :=
      ball_subset_ball ((min_le_left _ _).trans hle_a) hu
    have hb : u.1 ∈ ball u₀.1 (δ_g i) :=
      ball_subset_ball ((min_le_right _ _).trans hle_b) hu
    exact ⟨ha, hδ_g_ball i hb, (hg_mem i u.1 ha).2⟩
  have hroot_char : ∀ (u : puiseuxH δ₁), u ∈ U_open → ∀ (r : ℂ), Φ (u.1, r) = 0 →
      ∃! i : Fin m, r = g_of i u.1 := by
    intro u hu r hr
    let S : Finset ℂ := Finset.image (fun i : Fin m => g_of i u.1) Finset.univ
    have hg_inj : Function.Injective (fun i : Fin m => g_of i u.1) := by
      intro i j hij
      by_contra hne
      have hi := (hg_all u hu i).2.1
      have hj := (hg_all u hu j).2.1
      dsimp only at hij
      rw [hij] at hi
      exact (hdisj i j hne).notMem_of_mem_left hi hj
    have hS_card : S.card = m := by
      rw [Finset.card_image_of_injective _ hg_inj, Finset.card_fin]
    have hPu := puiseuxP₁_monic hcP_monic (puiseuxH_exp_mem hδ₁ u.2)
    have hS_sub : S.val ≤ (puiseuxP₁ cP m (Complex.exp u.1)).roots := by
      rw [Finset.val_le_iff_val_subset]
      intro x hx
      rw [Finset.mem_val, Finset.mem_image] at hx
      rcases hx with ⟨i, _, rfl⟩
      exact (mem_roots hPu.1.ne_zero).mpr (hg_all u hu i).2.2
    have hr_mem : r ∈ S := by
      by_contra hr_not
      have hS'_sub : (insert r S).val ≤ (puiseuxP₁ cP m (Complex.exp u.1)).roots := by
        rw [Finset.val_le_iff_val_subset]
        intro x hx
        rw [Finset.mem_val, Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · exact (mem_roots hPu.1.ne_zero).mpr hr
        · exact (Finset.val_le_iff_val_subset.mp hS_sub) hx
      have hcard_le : (insert r S).card ≤ (puiseuxP₁ cP m (Complex.exp u.1)).roots.card :=
        Multiset.card_le_card hS'_sub
      rw [Finset.card_insert_of_notMem hr_not, hS_card] at hcard_le
      have hroots_le : (puiseuxP₁ cP m (Complex.exp u.1)).roots.card ≤ m :=
        (Polynomial.card_roots' _).trans_eq hPu.2
      omega
    rw [Finset.mem_image] at hr_mem
    rcases hr_mem with ⟨i, _, hi_eq⟩
    refine ⟨i, hi_eq.symm, fun j hj => hg_inj (hj.symm.trans hi_eq.symm)⟩
  have hidx_ball : ∀ (u : puiseuxH δ₁) (hu : u ∈ U_open) (r : ℂ) (hr : Φ (u.1, r) = 0) (i : Fin m),
      Classical.choose (hroot_char u hu r hr) = i ↔ r ∈ ball (r₀ i) ρ := by
    intro u hu r hr i
    have hspec := Classical.choose_spec (hroot_char u hu r hr)
    constructor
    · intro hchoose
      rw [hspec.1, hchoose]
      exact (hg_all u hu i).2.1
    · intro hr_ball
      by_contra hne
      let j := Classical.choose (hroot_char u hu r hr)
      change j ≠ i at hne
      have hj_ball : r ∈ ball (r₀ j) ρ := by
        rw [hspec.1]
        exact (hg_all u hu j).2.1
      exact (hdisj j i hne).notMem_of_mem_left hj_ball hr_ball
  let toF : (covProj (cP := cP) (m := m) (δ₁ := δ₁) ⁻¹' U_open) → U_open × Fin m := fun q =>
    (⟨covProj q.1, q.2⟩, Classical.choose (hroot_char (covProj q.1) q.2 q.1.1.2 q.1.2))
  let invF : U_open × Fin m → (covProj (cP := cP) (m := m) (δ₁ := δ₁) ⁻¹' U_open) := fun ui =>
    ⟨⟨⟨ui.1.1, g_of ui.2 ui.1.1.1⟩, (hg_all ui.1.1 ui.1.2 ui.2).2.2⟩, ui.1.2⟩
  have hcont_to : Continuous toF := by
    refine Continuous.prodMk ?_ ?_
    · refine Continuous.subtype_mk ?_ _
      exact continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
    · rw [continuous_discrete_rng]
      intro i
      have hpre : (fun q : covProj (cP := cP) (m := m) (δ₁ := δ₁) ⁻¹' U_open =>
          Classical.choose (hroot_char (covProj q.1) q.2 q.1.1.2 q.1.2)) ⁻¹' {i} =
          {q | q.1.1.2 ∈ ball (r₀ i) ρ} := by
        ext q
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        exact hidx_ball (covProj q.1) q.2 q.1.1.2 q.1.2 i
      rw [hpre]
      exact isOpen_ball.preimage (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
  have hcont_inv : Continuous invF := by
    rw [continuous_iff_continuousAt]
    rintro ⟨u, i⟩
    have hnhd : (Set.univ ×ˢ ({i} : Set (Fin m))) ∈ 𝓝 (u, i) :=
      prod_mem_nhds Filter.univ_mem (isOpen_discrete _ |>.mem_nhds rfl)
    have hloc : invF =ᶠ[𝓝 (u, i)] fun p : U_open × Fin m =>
        ⟨⟨⟨p.1.1, g_of i p.1.1.1⟩, (hg_all p.1.1 p.1.2 i).2.2⟩, p.1.2⟩ := by
      filter_upwards [hnhd] with p hp
      have hpi : p.2 = i := hp.2
      subst hpi
      rfl
    refine ContinuousAt.congr_of_eventuallyEq ?_ hloc
    have hg_cont_at : ContinuousAt (fun p : U_open × Fin m => g_of i p.1.1.1) (u, i) := by
      have hu_mem : u.1.1 ∈ ball u₀.1 (δ_of i) := (hg_all u.1 u.2 i).1
      have h1' : ContinuousAt (g_of i) u.1.1 :=
        (hg_cont i).continuousAt (isOpen_ball.mem_nhds hu_mem)
      exact h1'.comp (f := fun p : U_open × Fin m => p.1.1.1)
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).continuousAt
    rw [ContinuousAt, tendsto_subtype_rng, tendsto_subtype_rng]
    exact ((continuous_subtype_val.comp continuous_fst).continuousAt.prodMk hg_cont_at).tendsto
  refine ⟨inferInstance, U_open, hu₀_mem, hU_open, hU_cov_open,
    { toFun := toF
      invFun := invF
      left_inv := fun q => by
        rcases q with ⟨⟨⟨u, r⟩, hr⟩, hu⟩
        apply Subtype.ext; apply Subtype.ext; ext
        · rfl
        · exact (Classical.choose_spec (hroot_char u hu r hr)).1.symm
      right_inv := fun ⟨⟨u, hu⟩, i⟩ => by
        apply Prod.ext
        · rfl
        · exact (hidx_ball u hu (g_of i u.1) (hg_all u hu i).2.2 i).mpr (hg_all u hu i).2.1
      continuous_toFun := hcont_to
      continuous_invFun := hcont_inv },
    fun _ => rfl⟩

private lemma puiseuxH_open (δ₁ : ℝ) : IsOpen (puiseuxH δ₁) :=
  isOpen_Iio.preimage Complex.continuous_re

private lemma puiseuxH_convex (δ₁ : ℝ) : Convex ℝ (puiseuxH δ₁) :=
  (convex_Iio (Real.log δ₁)).linear_preimage Complex.reCLM.toLinearMap

private lemma puiseuxH_nonempty (δ₁ : ℝ) : (puiseuxH δ₁).Nonempty :=
  ⟨((Real.log δ₁ - 1 : ℝ) : ℂ), by simp [puiseuxH]⟩

private lemma puiseuxH_simplyConnected (δ₁ : ℝ) : SimplyConnectedSpace (puiseuxH δ₁) := by
  have : ContractibleSpace (puiseuxH δ₁) :=
    (puiseuxH_convex δ₁).contractibleSpace (puiseuxH_nonempty δ₁)
  exact SimplyConnectedSpace.ofContractible _

private lemma puiseuxH_locallyPathConnected (δ₁ : ℝ) : LocallyPathConnectedSpace (puiseuxH δ₁) :=
  (puiseuxH_open δ₁).locallyPathConnectedSpace

private lemma puiseuxH_preconnected (δ₁ : ℝ) : PreconnectedSpace (puiseuxH δ₁) :=
  Subtype.preconnectedSpace (puiseuxH_convex δ₁).isPreconnected

private lemma puiseux_global_lifts {δ₁ : ℝ} {m : ℕ} {cP : ℕ → ℂ → ℂ}
    (hδ₁ : 0 < δ₁) (hm : 1 ≤ m)
    (hcP_an : ∀ k ≤ m, AnalyticOnNhd ℂ (cP k) (ball (0 : ℂ) δ₁ \ {0}))
    (hcP_monic : ∀ s ∈ ball (0 : ℂ) δ₁ \ {0}, cP m s = 1)
    (hsep : ∀ s ∈ ball (0 : ℂ) δ₁ \ {0}, (puiseuxP₁ cP m s).Separable) :
    ∃ (u₀ : puiseuxH δ₁) (r₀ : Fin m → ℂ) (r_tilde : Fin m → puiseuxH δ₁ → ℂ),
      Function.Injective r₀ ∧
      (∀ i, (puiseuxP₁ cP m (Complex.exp u₀.1)).eval (r₀ i) = 0) ∧
      (∀ z, (puiseuxP₁ cP m (Complex.exp u₀.1)).eval z = 0 → ∃ i, z = r₀ i) ∧
      (∀ i (u : puiseuxH δ₁), (puiseuxP₁ cP m (Complex.exp u.1)).eval (r_tilde i u) = 0) ∧
      (∀ (u : puiseuxH δ₁) (i j : Fin m), r_tilde i u = r_tilde j u → i = j) ∧
      (∀ i, Continuous (r_tilde i)) ∧
      (∀ i, r_tilde i u₀ = r₀ i) := by
  classical
  have := puiseuxH_simplyConnected δ₁
  have := puiseuxH_locallyPathConnected δ₁
  have := puiseuxH_preconnected δ₁
  have hcov := puiseux_covering_map hδ₁ hm hcP_an hcP_monic hsep
  obtain ⟨u₀_val, hu₀_mem⟩ := puiseuxH_nonempty δ₁
  let u₀ : puiseuxH δ₁ := ⟨u₀_val, hu₀_mem⟩
  have hs₀ := puiseuxH_exp_mem hδ₁ u₀.2
  have hPu₀ := puiseuxP₁_monic hcP_monic hs₀
  obtain ⟨r₀, hr₀_inj, hr₀_root, hr₀_cov⟩ :=
    distinct_roots_fin_of_separable_monic hPu₀.1 hPu₀.2 (hsep _ hs₀)
  let q₀ : Fin m → CovTotal cP m δ₁ := fun i => ⟨⟨u₀, r₀ i⟩, hr₀_root i⟩
  obtain ⟨L, hL⟩ := Classical.axiomOfChoice fun i : Fin m =>
    (hcov.existsUnique_continuousMap_lifts (ContinuousMap.id (puiseuxH δ₁)) u₀ (q₀ i) rfl).exists
  have hL_at0 : ∀ i : Fin m, L i u₀ = q₀ i := fun i => (hL i).1
  have hL_proj : ∀ i : Fin m, covProj ∘ L i = ContinuousMap.id (puiseuxH δ₁) := fun i => (hL i).2
  let r_tilde : Fin m → puiseuxH δ₁ → ℂ := fun i u => (L i u).1.2
  have hr_tilde_root : ∀ i (u : puiseuxH δ₁),
      (puiseuxP₁ cP m (Complex.exp u.1)).eval (r_tilde i u) = 0 := by
    intro i u
    have hproj : covProj (L i u) = u := congrFun (hL_proj i) u
    have hr : (puiseuxP₁ cP m (Complex.exp (covProj (L i u)).1)).eval (r_tilde i u) = 0 :=
      (L i u).2
    rw [hproj] at hr
    exact hr
  have hr_tilde_inj : ∀ (u : puiseuxH δ₁) (i j : Fin m), r_tilde i u = r_tilde j u → i = j := by
    intro u i j hij
    have hL_eq_at_u : L i u = L j u := by
      apply Subtype.ext; apply Prod.ext
      · have h1 : covProj (L i u) = u := congrFun (hL_proj i) u
        have h2 : covProj (L j u) = u := congrFun (hL_proj j) u
        exact h1.trans h2.symm
      · exact hij
    have hLi : (L i : puiseuxH δ₁ → CovTotal cP m δ₁) =
        (L j : puiseuxH δ₁ → CovTotal cP m δ₁) :=
      hcov.eq_of_comp_eq (L i).continuous (L j).continuous
        ((hL_proj i).trans (hL_proj j).symm) u hL_eq_at_u
    have h0 := congrArg (fun F : puiseuxH δ₁ → CovTotal cP m δ₁ => (F u₀).1.2) hLi
    change r_tilde i u₀ = r_tilde j u₀ at h0
    have hi0 : r_tilde i u₀ = r₀ i := congrArg (fun q : CovTotal cP m δ₁ => q.1.2) (hL_at0 i)
    have hj0 : r_tilde j u₀ = r₀ j := congrArg (fun q : CovTotal cP m δ₁ => q.1.2) (hL_at0 j)
    rw [hi0, hj0] at h0
    exact hr₀_inj h0
  have hr_tilde_cont : ∀ i, Continuous (r_tilde i) := fun i =>
    continuous_snd.comp (continuous_subtype_val.comp (L i).continuous)
  have hr_tilde_at0 : ∀ i, r_tilde i u₀ = r₀ i := fun i =>
    congrArg (fun q : CovTotal cP m δ₁ => q.1.2) (hL_at0 i)
  exact ⟨u₀, r₀, r_tilde, hr₀_inj, hr₀_root, hr₀_cov, hr_tilde_root, hr_tilde_inj,
    hr_tilde_cont, hr_tilde_at0⟩

private lemma puiseux_ext_diff {δ₁ : ℝ} {m : ℕ} {cP : ℕ → ℂ → ℂ}
    (hδ₁ : 0 < δ₁)
    (hcP_an : ∀ k ≤ m, AnalyticOnNhd ℂ (cP k) (ball (0 : ℂ) δ₁ \ {0}))
    (hsep : ∀ s ∈ ball (0 : ℂ) δ₁ \ {0}, (puiseuxP₁ cP m s).Separable)
    (r_tilde : Fin m → puiseuxH δ₁ → ℂ)
    (hr_tilde_root : ∀ i (u : puiseuxH δ₁), (puiseuxP₁ cP m (Complex.exp u.1)).eval (r_tilde i u) = 0)
    (hr_tilde_cont : ∀ i, Continuous (r_tilde i)) :
    ∃ (r_ext : Fin m → ℂ → ℂ),
      (∀ i (u : puiseuxH δ₁), r_ext i u.1 = r_tilde i u) ∧
      (∀ i (u₀ : puiseuxH δ₁), DifferentiableAt ℂ (r_ext i) u₀.1) := by
  classical
  have hH_open : IsOpen (puiseuxH δ₁) := isOpen_Iio.preimage Complex.continuous_re
  let Φ : ℂ × ℂ → ℂ := fun p => (puiseuxP₁ cP m (Complex.exp p.1)).eval p.2
  have hΦ_an : AnalyticOnNhd ℂ Φ ((puiseuxH δ₁) ×ˢ Set.univ) := by
    refine analyticOnNhd_eval_poly m (fun k u => cP k (Complex.exp u)) fun k hk u hu => ?_
    exact (hcP_an k hk _ (puiseuxH_exp_mem hδ₁ hu)).comp analyticAt_cexp
  let r_ext : Fin m → ℂ → ℂ := fun i u => if hu : u ∈ puiseuxH δ₁ then r_tilde i ⟨u, hu⟩ else 0
  have hr_ext_eq : ∀ i (u : puiseuxH δ₁), r_ext i u.1 = r_tilde i u := fun i u => by
    dsimp [r_ext]
    split_ifs with hu
    · rfl
    · exact absurd u.2 hu
  refine ⟨r_ext, hr_ext_eq, fun i u_pt => ?_⟩
  let f : ℂ → ℂ := r_ext i
  have hf_cont : ContinuousAt f u_pt.1 := by
    rw [ContinuousAt, show f u_pt.1 = r_tilde i u_pt from hr_ext_eq i u_pt]
    intro s hs
    rw [Filter.mem_map]
    have hpre : (r_tilde i) ⁻¹' s ∈ 𝓝 u_pt := (hr_tilde_cont i).continuousAt hs
    rw [nhds_subtype_eq_comap] at hpre
    rcases Filter.mem_comap.mp hpre with ⟨t, ht, hsub_t⟩
    filter_upwards [hH_open.mem_nhds u_pt.2, ht] with u huH hut
    have hmem : r_tilde i ⟨u, huH⟩ ∈ s := hsub_t hut
    have hfeq : f u = r_tilde i ⟨u, huH⟩ := hr_ext_eq i ⟨u, huH⟩
    rw [Set.mem_preimage, hfeq]
    exact hmem
  have hf_root : ∀ᶠ u in 𝓝 u_pt.1, Φ (u, f u) = 0 := by
    filter_upwards [hH_open.mem_nhds u_pt.2] with u huH
    have hfeq : f u = r_tilde i ⟨u, huH⟩ := hr_ext_eq i ⟨u, huH⟩
    rw [hfeq]
    exact hr_tilde_root i ⟨u, huH⟩
  refine differentiableAt_implicit_root hH_open hΦ_an u_pt.2 hf_cont hf_root ?_
  rw [show r_ext i u_pt.1 = r_tilde i u_pt from hr_ext_eq i u_pt]
  have hd := (puiseuxP₁ cP m (Complex.exp u_pt.1)).hasDerivAt (r_tilde i u_pt)
  rw [hd.deriv]
  exact puiseuxΦ_deriv_ne hsep (puiseuxH_exp_mem hδ₁ u_pt.2) (hr_tilde_root i u_pt)

private lemma puiseux_monodromy_period {δ₁ : ℝ} {m : ℕ} {cP : ℕ → ℂ → ℂ}
    (hδ₁ : 0 < δ₁) (hm : 1 ≤ m)
    (hcP_an : ∀ k ≤ m, AnalyticOnNhd ℂ (cP k) (ball (0 : ℂ) δ₁ \ {0}))
    (hcP_monic : ∀ s ∈ ball (0 : ℂ) δ₁ \ {0}, cP m s = 1)
    (hsep : ∀ s ∈ ball (0 : ℂ) δ₁ \ {0}, (puiseuxP₁ cP m s).Separable) :
    ∃ (N : ℕ) (r_tilde : Fin m → puiseuxH δ₁ → ℂ) (r_ext : Fin m → ℂ → ℂ),
      1 ≤ N ∧
      (∀ i (u : puiseuxH δ₁), (puiseuxP₁ cP m (Complex.exp u.1)).eval (r_tilde i u) = 0) ∧
      (∀ (u : puiseuxH δ₁) (i j : Fin m), r_tilde i u = r_tilde j u → i = j) ∧
      (∀ i (u : puiseuxH δ₁), r_ext i u.1 = r_tilde i u) ∧
      (∀ i (u₀ : puiseuxH δ₁), DifferentiableAt ℂ (r_ext i) u₀.1) ∧
      (∀ (k : ℤ) (i : Fin m) (u : puiseuxH δ₁)
        (hk : u.1 + (k : ℂ) * ((N : ℂ) * (2 * π * I)) ∈ puiseuxH δ₁),
        r_tilde i ⟨u.1 + (k : ℂ) * ((N : ℂ) * (2 * π * I)), hk⟩ = r_tilde i u) := by
  classical
  have := puiseuxH_preconnected δ₁
  have hcov := puiseux_covering_map hδ₁ hm hcP_an hcP_monic hsep
  obtain ⟨u₀, r₀, r_tilde, hr₀_inj, hr₀_root, hr₀_cov, hr_tilde_root, hr_tilde_inj,
      hr_tilde_cont, hr_tilde_at0⟩ :=
    puiseux_global_lifts hδ₁ hm hcP_an hcP_monic hsep
  let T_shift : puiseuxH δ₁ → puiseuxH δ₁ := fun u => ⟨u.1 + 2 * π * I, by
    change (u.1 + 2 * (π : ℂ) * I).re < Real.log δ₁
    have h2piI : (2 * (π : ℂ) * I).re = 0 := by
      rw [show (2 : ℂ) * (π : ℂ) * I = ((2 * π : ℝ) : ℂ) * I by push_cast; ring,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
      ring
    rw [Complex.add_re, h2piI, add_zero]
    exact u.2⟩
  have hexp_shift : ∀ u : puiseuxH δ₁, Complex.exp (T_shift u).1 = Complex.exp u.1 := fun u => by
    dsimp [T_shift]; rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hshift_root : ∀ i (u : puiseuxH δ₁),
      (puiseuxP₁ cP m (Complex.exp u.1)).eval (r_tilde i (T_shift u)) = 0 := fun i u => by
    rw [← hexp_shift u]; exact hr_tilde_root i (T_shift u)
  let σ_fun : Fin m → Fin m := fun i =>
    Classical.choose (hr₀_cov (r_tilde i (T_shift u₀)) (hshift_root i u₀))
  have hσ_spec : ∀ i, r_tilde i (T_shift u₀) = r₀ (σ_fun i) := fun i =>
    Classical.choose_spec (hr₀_cov (r_tilde i (T_shift u₀)) (hshift_root i u₀))
  have hσ_inj : Function.Injective σ_fun := by
    intro i j hij
    have h1 := hσ_spec i
    have h2 := hσ_spec j
    rw [hij] at h1
    exact hr_tilde_inj (T_shift u₀) i j (h1.trans h2.symm)
  let σ : Equiv.Perm (Fin m) := Equiv.ofBijective σ_fun (Finite.injective_iff_bijective.mp hσ_inj)
  have hshift_eq : ∀ i (u : puiseuxH δ₁), r_tilde i (T_shift u) = r_tilde (σ i) u := by
    intro i u
    have hT_cont : Continuous T_shift :=
      Continuous.subtype_mk (continuous_subtype_val.add continuous_const) _
    let f₁ : puiseuxH δ₁ → CovTotal cP m δ₁ :=
      fun v => ⟨⟨v, r_tilde i (T_shift v)⟩, hshift_root i v⟩
    let f₂ : puiseuxH δ₁ → CovTotal cP m δ₁ :=
      fun v => ⟨⟨v, r_tilde (σ i) v⟩, hr_tilde_root (σ i) v⟩
    have hf₁ : Continuous f₁ :=
      Continuous.subtype_mk (continuous_id.prodMk ((hr_tilde_cont i).comp hT_cont)) _
    have hf₂ : Continuous f₂ :=
      Continuous.subtype_mk (continuous_id.prodMk (hr_tilde_cont (σ i))) _
    have hf_proj : covProj ∘ f₁ = covProj ∘ f₂ := rfl
    have hf_at0 : f₁ u₀ = f₂ u₀ := by
      apply Subtype.ext; apply Prod.ext
      · rfl
      · exact (hσ_spec i).trans (hr_tilde_at0 (σ i)).symm
    have hEq := hcov.eq_of_comp_eq hf₁ hf₂ hf_proj u₀ hf_at0
    exact congrArg (fun F : puiseuxH δ₁ → CovTotal cP m δ₁ => (F u).1.2) hEq
  let N : ℕ := Fintype.card (Equiv.Perm (Fin m))
  have hN_pos : 1 ≤ N := Fintype.card_pos
  have hσ_pow : σ ^ N = 1 := pow_card_eq_one
  have hN_shift_nat : ∀ (n : ℕ) (i : Fin m) (u : puiseuxH δ₁)
      (hn : u.1 + ((n : ℤ) : ℂ) * (2 * π * I) ∈ puiseuxH δ₁),
      r_tilde i ⟨u.1 + ((n : ℤ) : ℂ) * (2 * π * I), hn⟩ = r_tilde ((σ ^ n) i) u := by
    intro n
    induction n with
    | zero =>
        intro i u hn
        have hsub : (⟨u.1 + (((0 : ℕ) : ℤ) : ℂ) * (2 * π * I), hn⟩ : puiseuxH δ₁) = u := by
          ext; simp
        rw [hsub]
        simp only [pow_zero, Equiv.Perm.coe_one, id_eq]
    | succ n ih =>
        intro i u hn
        have hstep : u.1 + (((n + 1 : ℕ) : ℤ) : ℂ) * (2 * π * I) =
            (T_shift u).1 + ((n : ℤ) : ℂ) * (2 * π * I) := by
          have hT : (T_shift u).1 = u.1 + 2 * π * I := rfl
          rw [hT]; push_cast; rw [add_mul, one_mul, add_comm ((n : ℂ) * _), add_assoc]
        have hn' : (T_shift u).1 + ((n : ℤ) : ℂ) * (2 * π * I) ∈ puiseuxH δ₁ := by
          rw [← hstep]; exact hn
        have hsub : (⟨u.1 + (((n + 1 : ℕ) : ℤ) : ℂ) * (2 * π * I), hn⟩ : puiseuxH δ₁) =
            ⟨(T_shift u).1 + ((n : ℤ) : ℂ) * (2 * π * I), hn'⟩ := by ext; exact hstep
        rw [hsub, ih i (T_shift u) hn', hshift_eq ((σ ^ n) i) u, pow_succ', Equiv.Perm.mul_apply]
  have hN_period_nat : ∀ (n : ℕ) (i : Fin m) (u : puiseuxH δ₁)
      (hn : u.1 + ((n : ℤ) : ℂ) * ((N : ℂ) * (2 * π * I)) ∈ puiseuxH δ₁),
      r_tilde i ⟨u.1 + ((n : ℤ) : ℂ) * ((N : ℂ) * (2 * π * I)), hn⟩ = r_tilde i u := by
    intro n i u hn
    have heq : u.1 + ((n : ℤ) : ℂ) * ((N : ℂ) * (2 * π * I)) =
        u.1 + (((n * N : ℕ) : ℤ) : ℂ) * (2 * π * I) := by
      push_cast; rw [← mul_assoc (n : ℂ) (N : ℂ) _]
    have hn' : u.1 + (((n * N : ℕ) : ℤ) : ℂ) * (2 * π * I) ∈ puiseuxH δ₁ := by rw [← heq]; exact hn
    have hsub : (⟨u.1 + ((n : ℤ) : ℂ) * ((N : ℂ) * (2 * π * I)), hn⟩ : puiseuxH δ₁) =
        ⟨u.1 + (((n * N : ℕ) : ℤ) : ℂ) * (2 * π * I), hn'⟩ := by ext; exact heq
    rw [hsub, hN_shift_nat (n * N) i u hn', mul_comm n N, pow_mul, hσ_pow, one_pow,
      Equiv.Perm.coe_one, id_eq]
  have hN_period : ∀ (k : ℤ) (i : Fin m) (u : puiseuxH δ₁)
      (hk : u.1 + (k : ℂ) * ((N : ℂ) * (2 * π * I)) ∈ puiseuxH δ₁),
      r_tilde i ⟨u.1 + (k : ℂ) * ((N : ℂ) * (2 * π * I)), hk⟩ = r_tilde i u := by
    intro k i u hk
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · exact hN_period_nat n i u hk
    · let v : puiseuxH δ₁ := ⟨u.1 + (-(n : ℤ) : ℂ) * ((N : ℂ) * (2 * π * I)), hk⟩
      have hv_add : v.1 + ((n : ℤ) : ℂ) * ((N : ℂ) * (2 * π * I)) = u.1 := by
        have hv1 : v.1 = u.1 + (-(n : ℤ) : ℂ) * ((N : ℂ) * (2 * π * I)) := rfl
        rw [hv1]
        simp only [Int.cast_natCast, neg_mul, add_assoc, neg_add_cancel, add_zero]
      have hv_mem : v.1 + ((n : ℤ) : ℂ) * ((N : ℂ) * (2 * π * I)) ∈ puiseuxH δ₁ := by
        rw [hv_add]; exact u.2
      have hsymm := hN_period_nat n i v hv_mem
      have hu_eq : (⟨v.1 + ((n : ℤ) : ℂ) * ((N : ℂ) * (2 * π * I)), hv_mem⟩ : puiseuxH δ₁) = u := by
        ext; exact hv_add
      rw [hu_eq] at hsymm
      exact hsymm.symm
  obtain ⟨r_ext, hr_ext_eq, hr_ext_diff⟩ :=
    puiseux_ext_diff hδ₁ hcP_an hsep r_tilde hr_tilde_root hr_tilde_cont
  exact ⟨N, r_tilde, r_ext, hN_pos, hr_tilde_root, hr_tilde_inj, hr_ext_eq, hr_ext_diff, hN_period⟩

private lemma puiseux_descend_holomorphic {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    {δ₁ R₀ : ℝ} (hδ₁ : 0 < δ₁) (hδ₁_R₀ : δ₁ ≤ R₀)
    (Q_coeff cP : ℕ → ℂ → ℂ)
    (hQ : ∀ k ≤ d, AnalyticOnNhd ℂ (Q_coeff k) (ball (0 : ℂ) R₀))
    (hQ_monic : ∀ s ∈ ball (0 : ℂ) R₀, Q_coeff d s = 1)
    (hcP_an : ∀ k ≤ m, AnalyticOnNhd ℂ (cP k) (ball (0 : ℂ) δ₁ \ {0}))
    (hcP_monic : ∀ s ∈ ball (0 : ℂ) δ₁ \ {0}, cP m s = 1)
    (hsep : ∀ s ∈ ball (0 : ℂ) δ₁ \ {0}, (puiseuxP₁ cP m s).Separable)
    (hP_dvd_Q : ∀ s ∈ ball (0 : ℂ) δ₁ \ {0},
      puiseuxP₁ cP m s ∣ ∑ k ∈ Finset.range (d + 1), C (Q_coeff k s) * X ^ k) :
    ∃ (N : ℕ) (δ₃ : ℝ) (w : Fin m → ℂ → ℂ),
      1 ≤ N ∧ 0 < δ₃ ∧
      (∀ τ ∈ ball (0 : ℂ) δ₃, ‖τ ^ N‖ < δ₁) ∧
      (∀ i, AnalyticOnNhd ℂ (w i) (ball (0 : ℂ) δ₃)) ∧
      (∀ τ ∈ ball (0 : ℂ) δ₃ \ {0}, ∀ i j : Fin m, w i τ = w j τ → i = j) ∧
      (∀ τ ∈ ball (0 : ℂ) δ₃ \ {0}, ∀ i : Fin m, (puiseuxP₁ cP m (τ ^ N)).eval (w i τ) = 0) := by
  classical
  obtain ⟨N, r_tilde, r_ext, hN_pos, hr_tilde_root, hr_tilde_inj, hr_ext_eq, hr_ext_diff, hN_period⟩ :=
    puiseux_monodromy_period hδ₁ hm hcP_an hcP_monic hsep
  have hH_open : IsOpen (puiseuxH δ₁) := isOpen_Iio.preimage Complex.continuous_re
  let δ_τ : ℝ := (δ₁ ^ ((1 : ℝ) / N)) / 2
  have hδ_τ_pos : 0 < δ_τ := half_pos (Real.rpow_pos_of_pos hδ₁ _)
  have hpow_lt_δ₁ : ∀ τ ∈ ball (0 : ℂ) δ_τ, ‖τ ^ N‖ < δ₁ := by
    intro τ hτ
    rw [Metric.mem_ball, dist_zero_right] at hτ
    rw [norm_pow]
    have hlt_rpow : ‖τ‖ < δ₁ ^ ((1 : ℝ) / N) := by
      have := hδ_τ_pos; linarith [show δ_τ = δ₁ ^ ((1 : ℝ) / N) / 2 by rfl]
    calc
      ‖τ‖ ^ N = ‖τ‖ ^ (N : ℝ) := (Real.rpow_natCast _ N).symm
      _ < (δ₁ ^ ((1 : ℝ) / N)) ^ (N : ℝ) := Real.rpow_lt_rpow (norm_nonneg _) hlt_rpow (by exact_mod_cast hN_pos)
      _ = δ₁ ^ (((1 : ℝ) / N) * N) := (Real.rpow_mul hδ₁.le _ _).symm
      _ = δ₁ := by
            have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
            rw [one_div_mul_cancel hN_ne, Real.rpow_one]
  have hlog_mem_H : ∀ {τ : ℂ}, τ ∈ ball (0 : ℂ) δ_τ → τ ≠ 0 →
      (N : ℂ) * Complex.log τ ∈ puiseuxH δ₁ := by
    intro τ hτ hτ0
    dsimp [puiseuxH]
    have hexp_re : Real.exp (((N : ℂ) * Complex.log τ).re) < Real.exp (Real.log δ₁) := by
      rw [Real.exp_log hδ₁, ← Complex.norm_exp]
      have heq : Complex.exp ((N : ℂ) * Complex.log τ) = τ ^ N := by
        rw [Complex.exp_nat_mul, Complex.exp_log hτ0]
      rw [heq]; exact hpow_lt_δ₁ τ hτ
    exact Real.exp_lt_exp.mp hexp_re
  let w_raw : Fin m → ℂ → ℂ := fun i τ =>
    if h : τ ∈ ball (0 : ℂ) δ_τ ∧ τ ≠ 0 then r_tilde i ⟨(N : ℂ) * Complex.log τ, hlog_mem_H h.1 h.2⟩
    else 0
  have hw_raw_diff : ∀ i, DifferentiableOn ℂ (w_raw i) (ball (0 : ℂ) δ_τ \ {0}) := by
    intro i τ₀ ⟨hτ₀_ball, hτ₀_ne⟩
    obtain ⟨ℓ, hℓ_diff, hℓ_exp⟩ := exists_local_log_at hτ₀_ne
    let u₀ : puiseuxH δ₁ := ⟨(N : ℂ) * ℓ τ₀, by
      have h0 := hℓ_exp.self_of_nhds
      have h1 : Complex.exp ((N : ℂ) * ℓ τ₀) = τ₀ ^ N := by
        rw [Complex.exp_nat_mul, h0]
      have h2 : Real.exp (((N : ℂ) * ℓ τ₀).re) < Real.exp (Real.log δ₁) := by
        rw [Real.exp_log hδ₁, ← Complex.norm_exp, h1]; exact hpow_lt_δ₁ τ₀ hτ₀_ball
      exact Real.exp_lt_exp.mp h2⟩
    have hcomp_diff : DifferentiableAt ℂ (fun τ => r_ext i ((N : ℂ) * ℓ τ)) τ₀ :=
      (hr_ext_diff i u₀).comp τ₀ ((differentiableAt_const _).mul hℓ_diff)
    have hev_eq : w_raw i =ᶠ[𝓝 τ₀] fun τ => r_ext i ((N : ℂ) * ℓ τ) := by
      have hball_nhd : ball (0 : ℂ) δ_τ \ {0} ∈ 𝓝 τ₀ :=
        (isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hτ₀_ball, hτ₀_ne⟩
      filter_upwards [hball_nhd, ((continuousAt_const.mul hℓ_diff.continuousAt).preimage_mem_nhds
        (hH_open.mem_nhds u₀.2)), hℓ_exp] with τ hτ hτH hτ_exp
      change (N : ℂ) * ℓ τ ∈ puiseuxH δ₁ at hτH
      dsimp [w_raw]
      split_ifs with hw
      · rw [hr_ext_eq i ⟨(N : ℂ) * ℓ τ, hτH⟩]
        have hexp_eq : Complex.exp (Complex.log τ) = Complex.exp (ℓ τ) := by
          rw [Complex.exp_log hτ.2, hτ_exp]
        rw [Complex.exp_eq_exp_iff_exists_int] at hexp_eq
        rcases hexp_eq with ⟨k, hk⟩
        have hN_mul : (N : ℂ) * Complex.log τ = (N : ℂ) * ℓ τ + (k : ℂ) * ((N : ℂ) * (2 * π * I)) := by
          rw [hk]; ring
        have hmem1 : (N : ℂ) * ℓ τ + (k : ℂ) * ((N : ℂ) * (2 * π * I)) ∈ puiseuxH δ₁ := by
          rw [← hN_mul]; exact hlog_mem_H hτ.1 hτ.2
        have hsub : (⟨(N : ℂ) * Complex.log τ, hlog_mem_H hτ.1 hτ.2⟩ : puiseuxH δ₁) =
            ⟨(N : ℂ) * ℓ τ + (k : ℂ) * ((N : ℂ) * (2 * π * I)), hmem1⟩ := by ext; exact hN_mul
        rw [hsub]
        exact hN_period k i ⟨(N : ℂ) * ℓ τ, hτH⟩ hmem1
      · exact absurd ⟨hτ.1, hτ.2⟩ hw
    exact (hcomp_diff.congr_of_eventuallyEq hev_eq).differentiableWithinAt
  let Q_poly : ℂ → ℂ[X] := fun s => ∑ k ∈ Finset.range (d + 1), C (Q_coeff k s) * X ^ k
  have hQ_poly_monic : ∀ s ∈ ball (0 : ℂ) R₀, (Q_poly s).Monic ∧ (Q_poly s).natDegree = d := by
    intro s hs
    have htail : (∑ k ∈ Finset.range d, C (Q_coeff k s) * X ^ k).degree < (X ^ d : ℂ[X]).degree := by
      rw [degree_X_pow]
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      refine (Finset.sup_lt_iff (show (⊥ : WithBot ℕ) < d from WithBot.bot_lt_coe d)).2 ?_
      intro k hk
      rw [Finset.mem_range] at hk
      have hC : (C (Q_coeff k s)).degree ≤ 0 := Polynomial.degree_C_le
      have hle : (C (Q_coeff k s) * X ^ k).degree ≤ (X ^ k : ℂ[X]).degree :=
        (Polynomial.degree_mul_le _ _).trans ((add_le_add hC le_rfl).trans_eq (zero_add _))
      rw [degree_X_pow] at hle
      exact hle.trans_lt (Nat.cast_lt.mpr hk)
    have hadd : Q_poly s = X ^ d + ∑ k ∈ Finset.range d, C (Q_coeff k s) * X ^ k := by
      dsimp [Q_poly]; rw [Finset.sum_range_succ, hQ_monic s hs, map_one, one_mul, add_comm]
    rw [hadd]
    exact ⟨(monic_X_pow d).add_of_left htail, by
      rw [natDegree_add_eq_left_of_degree_lt htail, natDegree_X_pow]⟩
  have hQ_coeff_eval : ∀ s ∈ ball (0 : ℂ) R₀, ∀ k ≤ d, (Q_poly s).coeff k = Q_coeff k s := by
    intro s _ k hk
    dsimp [Q_poly]; rw [finsetSum_coeff]; simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; omega
  have hw_raw_P_root : ∀ i, ∀ τ ∈ ball (0 : ℂ) δ_τ \ {0},
      (puiseuxP₁ cP m (τ ^ N)).eval (w_raw i τ) = 0 := by
    intro i τ ⟨hτ_ball, hτ_ne⟩
    have hlog := hlog_mem_H hτ_ball hτ_ne
    have hexp_eq : Complex.exp ((N : ℂ) * Complex.log τ) = τ ^ N := by
      rw [Complex.exp_nat_mul, Complex.exp_log hτ_ne]
    dsimp [w_raw]
    split_ifs with hw
    · have h0 := hr_tilde_root i ⟨(N : ℂ) * Complex.log τ, hlog⟩
      rwa [hexp_eq] at h0
    · exact absurd ⟨hτ_ball, hτ_ne⟩ hw
  let δ₃ : ℝ := δ_τ / 2
  have hδ₃_pos : 0 < δ₃ := half_pos hδ_τ_pos
  have hw_bdd : ∀ i, BddAbove (norm ∘ w_raw i '' (ball (0 : ℂ) δ₃ \ {0})) := by
    intro i
    let r_bound : ℝ := δ₁ * (1 / 2 : ℝ) ^ N
    have hcl_sub : closedBall (0 : ℂ) r_bound ⊆ ball (0 : ℂ) R₀ := by
      intro s hs
      rw [Metric.mem_closedBall, dist_zero_right] at hs
      rw [Metric.mem_ball, dist_zero_right]
      have hpow_lt : (1 / 2 : ℝ) ^ N < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
      have hlt : δ₁ * (1 / 2 : ℝ) ^ N < δ₁ * 1 := mul_lt_mul_of_pos_left hpow_lt hδ₁
      linarith [hδ₁_R₀]
    have hcoeff_bdd : ∀ k ≤ d, ∃ B_k : ℝ, ∀ s ∈ closedBall (0 : ℂ) r_bound, ‖Q_coeff k s‖ ≤ B_k := by
      intro k hk
      exact (isCompact_closedBall (0 : ℂ) r_bound).exists_bound_of_continuousOn
        ((hQ k hk).continuousOn.mono hcl_sub)
    choose B_of hB_of using fun k : Fin d => hcoeff_bdd k.1 k.2.le
    refine ⟨1 + ∑ k : Fin d, max (B_of k) 0, ?_⟩
    rintro y ⟨τ, ⟨hτ_ball, hτ_ne⟩, rfl⟩
    have hτ_ball' : τ ∈ ball (0 : ℂ) δ_τ := ball_subset_ball (by dsimp [δ₃]; linarith) hτ_ball
    have hτN_cl : τ ^ N ∈ closedBall (0 : ℂ) r_bound := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_pow]
      rw [Metric.mem_ball, dist_zero_right] at hτ_ball
      have h1 : ‖τ‖ ^ N ≤ δ_τ ^ N := by
        have hle : ‖τ‖ ≤ δ_τ := hτ_ball.le.trans (by dsimp [δ₃]; linarith)
        exact pow_le_pow_left₀ (norm_nonneg _) hle N
      have h2 : δ_τ ^ N = δ₁ * (1 / 2 : ℝ) ^ N := by
        dsimp [δ_τ]
        rw [div_pow, ← Real.rpow_natCast (δ₁ ^ ((1 : ℝ) / N)) N, ← Real.rpow_mul hδ₁.le]
        have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
        rw [one_div_mul_cancel hN_ne, Real.rpow_one, div_eq_mul_inv, ← inv_pow, ← one_div]
      exact h1.trans_eq h2
    have hτN_ball : τ ^ N ∈ ball (0 : ℂ) R₀ := hcl_sub hτN_cl
    have hQm := hQ_poly_monic (τ ^ N) hτN_ball
    have hs_mem : τ ^ N ∈ ball (0 : ℂ) δ₁ \ {0} :=
      ⟨by rw [Metric.mem_ball, dist_zero_right]; exact hpow_lt_δ₁ τ hτ_ball', pow_ne_zero N hτ_ne⟩
    have hQr : (Q_poly (τ ^ N)).eval (w_raw i τ) = 0 := by
      rcases hP_dvd_Q (τ ^ N) hs_mem with ⟨W_s, hW_s⟩
      change (∑ k ∈ Finset.range (d + 1), C (Q_coeff k (τ ^ N)) * X ^ k).eval (w_raw i τ) = 0
      rw [hW_s, eval_mul, hw_raw_P_root i τ ⟨hτ_ball', hτ_ne⟩, zero_mul]
    have hroot_le := poly_root_norm_le hd hQm.1 hQm.2 hQr
    refine hroot_le.trans (add_le_add le_rfl ?_)
    have hsum_eq : (∑ k ∈ Finset.range d, ‖(Q_poly (τ ^ N)).coeff k‖) =
        ∑ k : Fin d, ‖(Q_poly (τ ^ N)).coeff k.1‖ :=
      (Fin.sum_univ_eq_sum_range (fun k => ‖(Q_poly (τ ^ N)).coeff k‖) d).symm
    rw [hsum_eq]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [hQ_coeff_eval (τ ^ N) hτN_ball k.1 k.2.le]
    exact (hB_of k (τ ^ N) hτN_cl).trans (le_max_left _ _)
  let w : Fin m → ℂ → ℂ := fun i =>
    Function.update (w_raw i) 0 (limUnder (𝓝[≠] (0 : ℂ)) (w_raw i))
  have hw_an : ∀ i, AnalyticOnNhd ℂ (w i) (ball (0 : ℂ) δ₃) := by
    intro i
    have hdiff_punct : DifferentiableOn ℂ (w_raw i) (ball (0 : ℂ) δ₃ \ {0}) :=
      (hw_raw_diff i).mono (Set.sdiff_subset_sdiff_left (ball_subset_ball (by dsimp [δ₃]; linarith)))
    exact (Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds 0 hδ₃_pos)
      hdiff_punct (hw_bdd i)).analyticOnNhd isOpen_ball
  have hw_eq_raw : ∀ i, ∀ τ ∈ ball (0 : ℂ) δ₃ \ {0}, w i τ = w_raw i τ := fun i τ hτ =>
    Function.update_of_ne hτ.2 _ _
  refine ⟨N, δ₃, w, hN_pos, hδ₃_pos,
    fun τ hτ => hpow_lt_δ₁ τ (ball_subset_ball (by dsimp [δ₃]; linarith) hτ),
    hw_an, ?_, ?_⟩
  · intro τ ⟨hτ_ball, hτ_ne⟩ i j hij
    rw [hw_eq_raw i τ ⟨hτ_ball, hτ_ne⟩, hw_eq_raw j τ ⟨hτ_ball, hτ_ne⟩] at hij
    have hτ_ball' : τ ∈ ball (0 : ℂ) δ_τ := ball_subset_ball (by dsimp [δ₃]; linarith) hτ_ball
    have hw_eval : ∀ k : Fin m,
        w_raw k τ = r_tilde k ⟨(N : ℂ) * Complex.log τ, hlog_mem_H hτ_ball' hτ_ne⟩ := by
      intro k
      dsimp [w_raw]
      split_ifs with hw
      · rfl
      · exact absurd ⟨hτ_ball', hτ_ne⟩ hw
    rw [hw_eval i, hw_eval j] at hij
    exact hr_tilde_inj ⟨(N : ℂ) * Complex.log τ, hlog_mem_H hτ_ball' hτ_ne⟩ i j hij
  · intro τ ⟨hτ_ball, hτ_ne⟩ i
    rw [hw_eq_raw i τ ⟨hτ_ball, hτ_ne⟩]
    exact hw_raw_P_root i τ ⟨ball_subset_ball (by dsimp [δ₃]; linarith) hτ_ball, hτ_ne⟩

private lemma analyticAt_pow_nat (N : ℕ) (z : ℂ) :
    AnalyticAt ℂ (fun x : ℂ => x ^ N) z :=
  (analyticAt_id (𝕜 := ℂ)).pow N

private lemma analyticAt_comp' {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (g : F → G) (f : E → F) {x : E}
    (hg : AnalyticAt ℂ g (f x)) (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun y => g (f y)) x :=
  hg.comp hf

private lemma analyticAt_comp_pow {F : ℂ → ℂ} {N : ℕ} {τ : ℂ}
    (hF : AnalyticAt ℂ F (τ ^ N)) : AnalyticAt ℂ (fun x => F (x ^ N)) τ :=
  analyticAt_comp' F (fun x : ℂ => x ^ N) hF (analyticAt_pow_nat N τ)

private lemma analyticAt_comp_pow_vec {m N : ℕ} {z : ℂ → Fin m → ℂ} {τ : ℂ}
    (hz : AnalyticAt ℂ z (τ ^ N)) : AnalyticAt ℂ (fun x => z (x ^ N)) τ :=
  analyticAt_comp' z (fun x : ℂ => x ^ N) hz (analyticAt_pow_nat N τ)

private lemma puiseux_constant_multiplicities {d m k_div N : ℕ} (_hd : 1 ≤ d)
    {δ₁ δ₃ R₀ : ℝ} (hδ₃ : 0 < δ₃) (hδ₁_R₀ : δ₁ ≤ R₀)
    (Q_coeff cP : ℕ → ℂ → ℂ) (w : Fin m → ℂ → ℂ)
    (hQ : ∀ k ≤ d, AnalyticOnNhd ℂ (Q_coeff k) (ball (0 : ℂ) R₀))
    (hQ_monic : ∀ s ∈ ball (0 : ℂ) R₀, Q_coeff d s = 1)
    (hcP_monic : ∀ s ∈ ball (0 : ℂ) δ₁ \ {0}, cP m s = 1)
    (hP_dvd_Q : ∀ s ∈ ball (0 : ℂ) δ₁ \ {0},
      puiseuxP₁ cP m s ∣ ∑ k ∈ Finset.range (d + 1), C (Q_coeff k s) * X ^ k)
    (hQ_dvd_Ppow : ∀ s ∈ ball (0 : ℂ) δ₁ \ {0},
      (∑ k ∈ Finset.range (d + 1), C (Q_coeff k s) * X ^ k) ∣ puiseuxP₁ cP m s ^ k_div)
    (hpow_lt : ∀ τ ∈ ball (0 : ℂ) δ₃, ‖τ ^ N‖ < δ₁)
    (hw_an : ∀ i, AnalyticOnNhd ℂ (w i) (ball (0 : ℂ) δ₃))
    (hw_inj : ∀ τ ∈ ball (0 : ℂ) δ₃ \ {0}, ∀ i j : Fin m, w i τ = w j τ → i = j)
    (hw_P_root : ∀ τ ∈ ball (0 : ℂ) δ₃ \ {0}, ∀ i : Fin m,
      (puiseuxP₁ cP m (τ ^ N)).eval (w i τ) = 0) :
    ∃ (δ₄ : ℝ) (e : Fin m → ℕ), 0 < δ₄ ∧ δ₄ ≤ δ₃ ∧ (∑ j : Fin m, e j = d) ∧
      (∀ τ ∈ ball (0 : ℂ) δ₄,
        (∑ k ∈ Finset.range (d + 1), C (Q_coeff k (τ ^ N)) * X ^ k) =
          ∏ j : Fin m, (X - C (w j τ)) ^ e j) := by
  classical
  let Q_poly : ℂ → ℂ[X] := fun s => ∑ k ∈ Finset.range (d + 1), C (Q_coeff k s) * X ^ k
  have hQ_poly_monic : ∀ s ∈ ball (0 : ℂ) R₀, (Q_poly s).Monic ∧ (Q_poly s).natDegree = d := by
    intro s hs
    have htail : (∑ k ∈ Finset.range d, C (Q_coeff k s) * X ^ k).degree < (X ^ d : ℂ[X]).degree := by
      rw [degree_X_pow]
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      refine (Finset.sup_lt_iff (show (⊥ : WithBot ℕ) < d from WithBot.bot_lt_coe d)).2 ?_
      intro k hk
      rw [Finset.mem_range] at hk
      have hC : (C (Q_coeff k s)).degree ≤ 0 := Polynomial.degree_C_le
      have hle : (C (Q_coeff k s) * X ^ k).degree ≤ (X ^ k : ℂ[X]).degree :=
        (Polynomial.degree_mul_le _ _).trans ((add_le_add hC le_rfl).trans_eq (zero_add _))
      rw [degree_X_pow] at hle
      exact hle.trans_lt (Nat.cast_lt.mpr hk)
    have hadd : Q_poly s = X ^ d + ∑ k ∈ Finset.range d, C (Q_coeff k s) * X ^ k := by
      dsimp [Q_poly]; rw [Finset.sum_range_succ, hQ_monic s hs, map_one, one_mul, add_comm]
    rw [hadd]
    exact ⟨(monic_X_pow d).add_of_left htail, by
      rw [natDegree_add_eq_left_of_degree_lt htail, natDegree_X_pow]⟩
  have hQ_coeff_eval : ∀ s ∈ ball (0 : ℂ) R₀, ∀ k ≤ d, (Q_poly s).coeff k = Q_coeff k s := by
    intro s _ k hk
    dsimp [Q_poly]; rw [finsetSum_coeff]; simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; omega
  let Q_tau : ℂ → ℂ[X] := fun τ => Q_poly (τ ^ N)
  have hQ_tau_mem_R₀ : ∀ τ ∈ ball (0 : ℂ) δ₃, τ ^ N ∈ ball (0 : ℂ) R₀ := by
    intro τ hτ
    rw [Metric.mem_ball, dist_zero_right]
    exact (hpow_lt τ hτ).trans_le hδ₁_R₀
  have hQ_tau_coeff_an : ∀ k, AnalyticOnNhd ℂ (fun τ => (Q_tau τ).coeff k) (ball (0 : ℂ) δ₃) := by
    intro k
    by_cases hk : k ≤ d
    · intro τ hτ
      have hev : (fun τ' => (Q_tau τ').coeff k) =ᶠ[𝓝 τ] fun τ' => Q_coeff k (τ' ^ N) := by
        filter_upwards [isOpen_ball.mem_nhds hτ] with τ' hτ'
        exact hQ_coeff_eval (τ' ^ N) (hQ_tau_mem_R₀ τ' hτ') k hk
      exact (analyticAt_comp_pow (hQ k hk (τ ^ N) (hQ_tau_mem_R₀ τ hτ))).congr hev.symm
    · intro τ hτ
      have hev : (fun τ' => (Q_tau τ').coeff k) =ᶠ[𝓝 τ] fun _ => 0 := by
        filter_upwards [isOpen_ball.mem_nhds hτ] with τ' hτ'
        exact coeff_eq_zero_of_natDegree_lt
          (by rw [(hQ_poly_monic (τ' ^ N) (hQ_tau_mem_R₀ τ' hτ')).2]; omega)
      exact analyticAt_const.congr hev.symm
  let Q_div : Fin m → ℕ → ℂ → ℂ[X] := fun j k τ =>
    Nat.recOn k (Q_tau τ) (fun k q => hornerQuot (d - k) q (w j τ))
  have hQ_div_props : ∀ j (k : ℕ), k ≤ d →
      (∀ τ ∈ ball (0 : ℂ) δ₃, (Q_div j k τ).Monic ∧ (Q_div j k τ).natDegree = d - k) ∧
      (∀ l, AnalyticOnNhd ℂ (fun τ => (Q_div j k τ).coeff l) (ball (0 : ℂ) δ₃)) := by
    intro j k hk
    induction k with
    | zero =>
        exact ⟨fun τ hτ => hQ_poly_monic (τ ^ N) (hQ_tau_mem_R₀ τ hτ), hQ_tau_coeff_an⟩
    | succ k ih =>
        obtain ⟨ih_monic, ih_an⟩ := ih (by omega)
        constructor
        · intro τ hτ
          have hhq := hornerQuot_monic (by omega : 1 ≤ d - k) (ih_monic τ hτ).1 (ih_monic τ hτ).2 (w j τ)
          have hsub : d - k - 1 = d - (k + 1) := by omega
          rwa [hsub] at hhq
        · intro l
          exact analyticOnNhd_coeff_hornerQuot (d - k) (Q_div j k) (w j) ih_an (hw_an j) l
  let f_div : Fin m → ℕ → ℂ → ℂ := fun j k τ => (Q_div j k τ).eval (w j τ)
  have hf_div_an : ∀ j (k : ℕ), k ≤ d → AnalyticOnNhd ℂ (f_div j k) (ball (0 : ℂ) δ₃) := by
    intro j k hk τ hτ
    have hev : f_div j k =ᶠ[𝓝 τ] fun τ' =>
        ∑ l ∈ Finset.range (d - k + 1), (Q_div j k τ').coeff l * w j τ' ^ l := by
      filter_upwards [isOpen_ball.mem_nhds hτ] with τ' hτ'
      dsimp [f_div]
      rw [eval_eq_sum_range, ((hQ_div_props j k hk).1 τ' hτ').2]
    have hsum_an : AnalyticAt ℂ
        (fun τ' => ∑ l ∈ Finset.range (d - k + 1), (Q_div j k τ').coeff l * w j τ' ^ l) τ :=
      analyticAt_finset_sum _ _ τ fun l _ =>
        ((hQ_div_props j k hk).2 l τ hτ).mul ((hw_an j τ hτ).pow l)
    exact hsum_an.congr hev.symm
  have hf_div_d : ∀ j, ∀ τ ∈ ball (0 : ℂ) δ₃, f_div j d τ = 1 := by
    intro j τ hτ
    have hdm := (hQ_div_props j d le_rfl).1 τ hτ
    have h1 : Q_div j d τ = 1 :=
      hdm.1.degree_le_zero_iff_eq_one.mp (by rw [degree_eq_natDegree hdm.1.ne_zero, hdm.2, Nat.sub_self]; rfl)
    dsimp [f_div]; rw [h1, eval_one]
  have hex_ne : ∀ j : Fin m, ∃ k ≤ d, ¬ Set.EqOn (f_div j k) 0 (ball (0 : ℂ) δ₃) := by
    intro j
    refine ⟨d, le_rfl, fun h0 => ?_⟩
    have h0' := h0 (mem_ball_self hδ₃)
    rw [hf_div_d j 0 (mem_ball_self hδ₃)] at h0'
    exact one_ne_zero h0'
  let e : Fin m → ℕ := fun j => Nat.find (hex_ne j)
  have he_le : ∀ j, e j ≤ d := fun j => (Nat.find_spec (hex_ne j)).1
  have he_nz : ∀ j, ¬ Set.EqOn (f_div j (e j)) 0 (ball (0 : ℂ) δ₃) := fun j =>
    (Nat.find_spec (hex_ne j)).2
  have he_lt_zero : ∀ j (i : ℕ), i < e j → Set.EqOn (f_div j i) 0 (ball (0 : ℂ) δ₃) := by
    intro j i hi
    have hnot := Nat.find_min (hex_ne j) hi
    push Not at hnot
    exact hnot (hi.le.trans (he_le j))
  have he_punct_nz : ∀ j : Fin m, ∀ᶠ τ in 𝓝[≠] (0 : ℂ), f_div j (e j) τ ≠ 0 := by
    intro j
    by_contra hfreq
    rw [Filter.not_eventually] at hfreq
    have hfreq' : ∃ᶠ τ in 𝓝[≠] (0 : ℂ), f_div j (e j) τ = 0 := hfreq.mono fun _ h => not_ne_iff.mp h
    exact he_nz j ((hf_div_an j (e j) (he_le j)).eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball 0 δ₃).isPreconnected (mem_ball_self hδ₃) hfreq')
  have hall_punct : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), ∀ j : Fin m, f_div j (e j) τ ≠ 0 :=
    Filter.eventually_all.mpr he_punct_nz
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hall_punct
  rcases hall_punct with ⟨δ₄_raw, hδ₄_raw_pos, hδ₄_raw⟩
  let δ₄ : ℝ := min δ₃ δ₄_raw
  have hδ₄_pos : 0 < δ₄ := lt_min hδ₃ hδ₄_raw_pos
  have hQ_div_factor : ∀ j (k : ℕ), k ≤ d → ∀ τ ∈ ball (0 : ℂ) δ₃,
      (∀ i < k, f_div j i τ = 0) → Q_tau τ = (X - C (w j τ)) ^ k * Q_div j k τ := by
    intro j k hk τ hτ hzeros
    induction k with
    | zero => simp [Q_div]
    | succ k ih =>
        have h0 := ih (by omega) (fun i hi => hzeros i (Nat.lt_succ_of_lt hi))
        have hfk : f_div j k τ = 0 := hzeros k (Nat.lt_succ_self k)
        have hdeg_le : ∀ l, d - k < l → (Q_div j k τ).coeff l = 0 := fun l hl =>
          coeff_eq_zero_of_natDegree_lt
            (by rw [((hQ_div_props j k (by omega)).1 τ hτ).2]; exact hl)
        have hspec := hornerQuot_spec (Q_div j k τ) (w j τ) hdeg_le
        change (X - C (w j τ)) * Q_div j (k + 1) τ + C (f_div j k τ) = Q_div j k τ at hspec
        rw [hfk, map_zero, add_zero] at hspec
        conv_lhs => rw [h0, ← hspec]
        rw [pow_succ, mul_assoc]
  have hmult_eq : ∀ τ ∈ ball (0 : ℂ) δ₄ \ {0}, ∀ j : Fin m,
      (Q_tau τ).rootMultiplicity (w j τ) = e j := by
    intro τ ⟨hτ_ball, hτ_ne⟩ j
    have hτ3 : τ ∈ ball (0 : ℂ) δ₃ := ball_subset_ball (min_le_left _ _) hτ_ball
    have hτ4 : dist τ 0 < δ₄_raw := ball_subset_ball (min_le_right _ _) hτ_ball
    have hfac := hQ_div_factor j (e j) (he_le j) τ hτ3 (fun i hi => he_lt_zero j i hi hτ3)
    have hnz : (Q_div j (e j) τ).eval (w j τ) ≠ 0 := hδ₄_raw hτ4 hτ_ne j
    have hqd_ne : Q_div j (e j) τ ≠ 0 := ((hQ_div_props j (e j) (he_le j)).1 τ hτ3).1.ne_zero
    rw [hfac, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) hqd_ne),
      rootMultiplicity_X_sub_C_pow, rootMultiplicity_eq_zero hnz, add_zero]
  have hQ_split_punct : ∀ τ ∈ ball (0 : ℂ) δ₄ \ {0},
      Q_tau τ = ∏ j : Fin m, (X - C (w j τ)) ^ e j := by
    intro τ ⟨hτ_ball, hτ_ne⟩
    have hτ3 : τ ∈ ball (0 : ℂ) δ₃ := ball_subset_ball (min_le_left _ _) hτ_ball
    have hτ4 : dist τ 0 < δ₄_raw := ball_subset_ball (min_le_right _ _) hτ_ball
    have hQm := hQ_poly_monic (τ ^ N) (hQ_tau_mem_R₀ τ hτ3)
    have hprod_roots : Q_tau τ = ((Q_tau τ).roots.map fun a => X - C a).prod :=
      (IsAlgClosed.splits (Q_tau τ)).eq_prod_roots_of_monic hQm.1
    have hs_mem : τ ^ N ∈ ball (0 : ℂ) δ₁ \ {0} :=
      ⟨by rw [Metric.mem_ball, dist_zero_right]; exact hpow_lt τ hτ3, pow_ne_zero N hτ_ne⟩
    have hroots_sub : ∀ r ∈ (Q_tau τ).roots, ∃ j : Fin m, r = w j τ := by
      intro r hr
      have hQr : (Q_tau τ).eval r = 0 := (mem_roots hQm.1.ne_zero).mp hr
      rcases hQ_dvd_Ppow (τ ^ N) hs_mem with ⟨V_s, hV_s⟩
      have hP_pow : (puiseuxP₁ cP m (τ ^ N) ^ k_div).eval r = 0 := by
        have hV_ev := congrArg (eval r) hV_s
        change _ = (Q_tau τ * V_s).eval r at hV_ev
        rw [hV_ev, eval_mul, hQr, zero_mul]
      rw [eval_pow] at hP_pow
      have hP_r : (puiseuxP₁ cP m (τ ^ N)).eval r = 0 := by
        by_contra h0
        exact pow_ne_zero k_div h0 hP_pow
      have hP_u := puiseuxP₁_monic hcP_monic hs_mem
      let S : Finset ℂ := Finset.image (fun j : Fin m => w j τ) Finset.univ
      have hS_inj : Function.Injective (fun j : Fin m => w j τ) := hw_inj τ ⟨hτ3, hτ_ne⟩
      have hS_card : S.card = m := by
        rw [Finset.card_image_of_injective _ hS_inj, Finset.card_fin]
      have hS_sub : S.val ≤ (puiseuxP₁ cP m (τ ^ N)).roots := by
        rw [Finset.val_le_iff_val_subset]
        intro x hx
        rw [Finset.mem_val, Finset.mem_image] at hx
        rcases hx with ⟨j, _, rfl⟩
        exact (mem_roots hP_u.1.ne_zero).mpr (hw_P_root τ ⟨hτ3, hτ_ne⟩ j)
      by_cases hrS : r ∈ S
      · rw [Finset.mem_image] at hrS
        rcases hrS with ⟨j, _, hj⟩
        exact ⟨j, hj.symm⟩
      · exfalso
        have hS'_sub : (insert r S).val ≤ (puiseuxP₁ cP m (τ ^ N)).roots := by
          rw [Finset.val_le_iff_val_subset]
          intro x hx
          rw [Finset.mem_val, Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · exact (mem_roots hP_u.1.ne_zero).mpr hP_r
          · exact (Finset.val_le_iff_val_subset.mp hS_sub) hx
        have hcard_le : (insert r S).card ≤ (puiseuxP₁ cP m (τ ^ N)).roots.card :=
          Multiset.card_le_card hS'_sub
        rw [Finset.card_insert_of_notMem hrS, hS_card] at hcard_le
        have hle : (puiseuxP₁ cP m (τ ^ N)).roots.card ≤ m :=
          (Polynomial.card_roots' _).trans_eq hP_u.2
        omega
    have hroots_eq : (Q_tau τ).roots =
        (Finset.univ : Finset (Fin m)).val.bind fun j => Multiset.replicate (e j) (w j τ) := by
      rw [Multiset.ext]
      intro r
      rw [Multiset.count_bind]
      by_cases hr : r ∈ (Q_tau τ).roots
      · obtain ⟨j₀, rfl⟩ := hroots_sub r hr
        rw [count_roots, hmult_eq τ ⟨hτ_ball, hτ_ne⟩ j₀]
        have hsum_rep :
            (Multiset.map (fun j => Multiset.count (w j₀ τ) (Multiset.replicate (e j) (w j τ)))
              (Finset.univ : Finset (Fin m)).val).sum =
            ∑ j : Fin m, if w j τ = w j₀ τ then e j else 0 := by
          rw [← Finset.sum_eq_multiset_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Multiset.count_replicate]
        rw [hsum_rep, Finset.sum_eq_single j₀]
        · simp
        · intro j _ hj
          have hne : w j τ ≠ w j₀ τ := fun h => hj (hw_inj τ ⟨hτ3, hτ_ne⟩ j j₀ h)
          simp [hne]
        · intro hnot; exfalso; exact hnot (Finset.mem_univ j₀)
      · rw [Multiset.count_eq_zero.mpr hr]
        symm
        have hsum_rep :
            (Multiset.map (fun j => Multiset.count r (Multiset.replicate (e j) (w j τ)))
              (Finset.univ : Finset (Fin m)).val).sum =
            ∑ j : Fin m, if w j τ = r then e j else 0 := by
          rw [← Finset.sum_eq_multiset_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Multiset.count_replicate]
        rw [hsum_rep]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hrj : w j τ = r
        · exfalso
          have hrj' : r = w j τ := hrj.symm
          subst hrj'
          have hw_root : (Q_tau τ).eval (w j τ) = 0 := by
            rcases hP_dvd_Q (τ ^ N) hs_mem with ⟨W_s, hW_s⟩
            have hP_root := hw_P_root τ ⟨hτ3, hτ_ne⟩ j
            change (Q_tau τ) = puiseuxP₁ cP m (τ ^ N) * W_s at hW_s
            rw [hW_s, eval_mul, hP_root, zero_mul]
          exact hr ((mem_roots hQm.1.ne_zero).mpr hw_root)
        · simp [hrj]
    rw [hprod_roots, hroots_eq, Multiset.map_bind, Multiset.prod_bind, ← Finset.prod_eq_multiset_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [Multiset.map_replicate, Multiset.prod_replicate]
  have hQ_split_all : ∀ τ ∈ ball (0 : ℂ) δ₄, Q_tau τ = ∏ j : Fin m, (X - C (w j τ)) ^ e j := by
    intro τ hτ
    by_cases hτ0 : τ = 0
    · subst hτ0
      refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
      let rhs : ℂ → ℂ[X] := fun t => ∏ j : Fin m, (X - C (w j t)) ^ e j
      have hrhs_cont : ContinuousAt (fun t => (rhs t).coeff k) 0 := by
        have hpoly_cont : ∀ j : Fin m, ∀ l : ℕ,
            ContinuousAt (fun t => ((X - C (w j t)) ^ e j).coeff l) 0 := by
          intro j l
          induction e j generalizing l with
          | zero => simp only [pow_zero]; exact continuousAt_const
          | succ n ih =>
              have hfn : (fun t => ((X - C (w j t)) ^ (n + 1)).coeff l) =
                  fun t => ∑ xy ∈ Finset.antidiagonal l,
                    ((X - C (w j t)) ^ n).coeff xy.1 * (X - C (w j t)).coeff xy.2 := by
                ext t; rw [pow_succ, coeff_mul]
              rw [hfn]
              refine continuousAt_finset_sum' _ _ 0 fun xy _ => ?_
              refine (ih xy.1).mul ?_
              have hw_cont : ContinuousAt (w j) 0 := (hw_an j 0 (mem_ball_self hδ₃)).continuousAt
              rcases xy.2 with _ | xy2
              · simpa [coeff_sub, coeff_C_zero, coeff_X_zero] using hw_cont.neg
              · rcases xy2 with _ | xy2'
                · simp; exact continuousAt_const
                · simp; exact continuousAt_const
        have hprod_cont : ∀ (s : Finset (Fin m)) (l : ℕ),
            ContinuousAt (fun t => (∏ j ∈ s, (X - C (w j t)) ^ e j).coeff l) 0 := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro l; simp only [Finset.prod_empty]; exact continuousAt_const
          | @insert a s ha ih =>
              intro l
              have hfn : (fun t => (∏ j ∈ insert a s, (X - C (w j t)) ^ e j).coeff l) =
                  fun t => ∑ xy ∈ Finset.antidiagonal l,
                    ((X - C (w a t)) ^ e a).coeff xy.1 *
                    (∏ j ∈ s, (X - C (w j t)) ^ e j).coeff xy.2 := by
                ext t
                rw [Finset.prod_insert ha, coeff_mul]
              rw [hfn]
              exact continuousAt_finset_sum' _ _ 0 fun xy _ => (hpoly_cont a xy.1).mul (ih xy.2)
        exact hprod_cont Finset.univ k
      have hlhs_cont : ContinuousAt (fun t => (Q_tau t).coeff k) 0 :=
        (hQ_tau_coeff_an k 0 (mem_ball_self hδ₃)).continuousAt
      have hev_eq : (fun t => (Q_tau t).coeff k) =ᶠ[𝓝[≠] (0 : ℂ)] fun t => (rhs t).coeff k := by
        change ∀ᶠ t in 𝓝[≠] (0 : ℂ), (Q_tau t).coeff k = (rhs t).coeff k
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
        refine ⟨δ₄, hδ₄_pos, fun t ht ht0 => ?_⟩
        rw [hQ_split_punct t ⟨ht, ht0⟩]
      exact tendsto_nhds_unique hlhs_cont.continuousWithinAt.tendsto
        (hrhs_cont.continuousWithinAt.tendsto.congr' hev_eq.symm)
    · exact hQ_split_punct τ ⟨hτ, hτ0⟩
  have hsum_e : ∑ j : Fin m, e j = d := by
    let τ_test : ℂ := δ₄ / 2
    have hτ_mem : τ_test ∈ ball (0 : ℂ) δ₄ := by
      dsimp [τ_test]
      rw [Metric.mem_ball, dist_zero_right, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hδ₄_pos.le, show ‖(2 : ℂ)‖ = 2 by norm_num]
      linarith
    have hτ3 : τ_test ∈ ball (0 : ℂ) δ₃ := ball_subset_ball (min_le_left _ _) hτ_mem
    have hQm := hQ_poly_monic (τ_test ^ N) (hQ_tau_mem_R₀ τ_test hτ3)
    have hsplit := hQ_split_all τ_test hτ_mem
    have hprod_deg : (∏ j : Fin m, (X - C (w j τ_test)) ^ e j).natDegree = ∑ j : Fin m, e j := by
      have hdeg_ind : ∀ s : Finset (Fin m),
          (∏ j ∈ s, (X - C (w j τ_test)) ^ e j).Monic ∧
          (∏ j ∈ s, (X - C (w j τ_test)) ^ e j).natDegree = ∑ j ∈ s, e j := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha]
            have ha_mon : ((X - C (w a τ_test)) ^ e a).Monic := (monic_X_sub_C _).pow (e a)
            have ha_deg : ((X - C (w a τ_test)) ^ e a).natDegree = e a := by
              rw [natDegree_pow, natDegree_X_sub_C, mul_one]
            exact ⟨ha_mon.mul ih.1,
              (natDegree_mul ha_mon.ne_zero ih.1.ne_zero).trans (by rw [ha_deg, ih.2])⟩
      exact (hdeg_ind Finset.univ).2
    have hQm_deg : (Q_tau τ_test).natDegree = d := hQm.2
    rw [hsplit, hprod_deg] at hQm_deg
    exact hQm_deg
  exact ⟨δ₄, e, hδ₄_pos, min_le_left _ _, hsum_e, hQ_split_all⟩

/-- **Puiseux branch lifting theorem**: any monic polynomial `Q(s, ·)` of degree `d ≥ 1`
with holomorphic coefficients on `ball 0 R₀` splits into `d` holomorphic branches
`r_branch i (τ)` after a finite cyclic base change `s = τ ^ N` (`1 ≤ N`) on some
disc `ball 0 δ_τ`. -/
theorem puiseux_branches_monic_analytic {d : ℕ} (hd : 1 ≤ d)
    (Q_coeff : ℕ → ℂ → ℂ) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hQ : ∀ k ≤ d, AnalyticOnNhd ℂ (Q_coeff k) (ball 0 R₀))
    (hQ_monic : ∀ s ∈ ball 0 R₀, Q_coeff d s = 1) :
    ∃ (N : ℕ) (δ_τ : ℝ) (r_branch : Fin d → ℂ → ℂ),
      1 ≤ N ∧ 0 < δ_τ ∧
      (∀ τ ∈ ball (0 : ℂ) δ_τ, τ ^ N ∈ ball (0 : ℂ) R₀) ∧
      (∀ i : Fin d, AnalyticOnNhd ℂ (r_branch i) (ball (0 : ℂ) δ_τ)) ∧
      (∀ τ ∈ ball (0 : ℂ) δ_τ,
        (∑ k ∈ Finset.range (d + 1), C (Q_coeff k (τ ^ N)) * X ^ k) =
          ∏ i : Fin d, (X - C (r_branch i τ))) := by
  classical
  obtain ⟨δ₁, m, k_div, cP, hδ₁_pos, hδ₁_R₀, _, hm_pos, hcP_an, _, hcP_monic,
      hcP_props⟩ := extract_punctured_disc_polys hd Q_coeff hR₀ hQ hQ_monic
  obtain ⟨N, δ₃, w, hN_pos, hδ₃_pos, hpow_lt, hw_an, hw_inj, hw_P_root⟩ :=
    puiseux_descend_holomorphic hd hm_pos hδ₁_pos hδ₁_R₀ Q_coeff cP hQ hQ_monic
      hcP_an hcP_monic
      (fun s hs => (hcP_props s hs).1) (fun s hs => (hcP_props s hs).2.1)
  obtain ⟨δ₄, e, hδ₄_pos, hδ₄_le, hsum_e, hQ_split_all⟩ :=
    puiseux_constant_multiplicities hd hδ₃_pos hδ₁_R₀ Q_coeff cP w hQ hQ_monic hcP_monic
      (fun s hs => (hcP_props s hs).2.1) (fun s hs => (hcP_props s hs).2.2)
      hpow_lt hw_an hw_inj hw_P_root
  let M_idx : Multiset (Fin m) := (Finset.univ : Finset (Fin m)).val.bind fun j => Multiset.replicate (e j) j
  have hM_card : Multiset.card M_idx = d := by
    dsimp [M_idx]
    rw [Multiset.card_bind]
    simp only [Function.comp_def, Multiset.card_replicate]
    rw [← Finset.sum_eq_multiset_sum]
    exact hsum_e
  have hM_len : M_idx.toList.length = d := by rw [Multiset.length_toList, hM_card]
  let idx_of : Fin d → Fin m := fun i => M_idx.toList[i.1]'(by rw [hM_len]; exact i.2)
  have hM_eq_map : M_idx = Finset.univ.val.map idx_of := by
    have hL : (List.finRange d).map idx_of = M_idx.toList := by
      apply List.ext_getElem (by simp [hM_len])
      intro i hi₁ hi₂
      simp [idx_of]
    calc
      M_idx = (M_idx.toList : Multiset (Fin m)) := (Multiset.coe_toList M_idx).symm
      _ = ((List.finRange d).map idx_of : Multiset (Fin m)) := congrArg Multiset.ofList hL.symm
      _ = Finset.univ.val.map idx_of := by rw [Fin.univ_def]; simp
  let r_branch : Fin d → ℂ → ℂ := fun i τ => w (idx_of i) τ
  refine ⟨N, δ₄, r_branch, hN_pos, hδ₄_pos,
    fun τ hτ => by
      rw [Metric.mem_ball, dist_zero_right]
      exact (hpow_lt τ (ball_subset_ball hδ₄_le hτ)).trans_le hδ₁_R₀,
    fun i => (hw_an (idx_of i)).mono (ball_subset_ball hδ₄_le),
    fun τ hτ => ?_⟩
  have hprod_eq : (∏ i : Fin d, (X - C (r_branch i τ))) =
      ∏ j : Fin m, (X - C (w j τ)) ^ e j := by
    rw [Finset.prod_eq_multiset_prod]
    have hmap : (Finset.univ : Finset (Fin d)).val.map (fun i => X - C (r_branch i τ)) =
        M_idx.map fun j => X - C (w j τ) := by
      rw [hM_eq_map, Multiset.map_map]
      rfl
    rw [hmap]
    dsimp [M_idx]
    rw [Multiset.map_bind, Multiset.prod_bind, ← Finset.prod_eq_multiset_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [Multiset.map_replicate, Multiset.prod_replicate]
  rw [hprod_eq]
  exact hQ_split_all τ hτ

end CoveringLifting

end PuiseuxLifting

section LemmaRoots

open Polynomial

/-- Abstract contact-order transfer property (`\eqref{eq:contact}`) at `x ∈ X` along `η`:
every local analytic arc in `X` through `x` approximating `x + λ(s) η` up to `O(|s|^{2k})`
has complex-orthogonal projection `η · (arc(s) - x)` vanishing to order at least `2k` at `s = 0`. -/
def HasContactOrder {n : ℕ} (X : Set (Fin n → ℂ)) (x η : Fin n → ℂ) : Prop :=
  ∀ (k : ℕ), 1 ≤ k →
    ∀ (arc : ℂ → (Fin n → ℂ)) (lam : ℂ → ℂ) (M_δ : ℝ),
      (∀ᶠ s in 𝓝 (0 : ℂ), arc s ∈ X) →
      arc 0 = x →
      ContinuousAt lam 0 →
      lam 0 = 0 →
      (∀ᶠ s in 𝓝 (0 : ℂ),
        normSqC (fun i => arc s i - x i - lam s * η i) ≤ M_δ * ‖s‖ ^ (2 * k)) →
      AnalyticAt ℂ (fun s => cdotC η (fun i => arc s i - x i)) 0 →
      ((2 * k : ℕ) : ℕ∞) ≤ analyticOrderAt (fun s => cdotC η (fun i => arc s i - x i)) 0

/-- Section 2 disc-minimality (`contact_order_of_disc_min`) implies `HasContactOrder`
with `η = eta_fn (x - a)`. -/
theorem hasContactOrder_of_disc_min {n : ℕ} {X : Set (Fin n → ℂ)} {x a : Fin n → ℂ}
    (hmin : ∀ y ∈ X, rho (x - a) ≤ rho (y - a))
    (hw : ¬ IsRealRay (x - a)) :
    HasContactOrder X x (eta_fn (x - a)) := by
  intro k hk arc lam M_δ harc_X harc0 hlam_cont hlam0 happrox h_hol
  simpa using contact_order_of_disc_min hmin hw hk harc_X harc0 hlam_cont hlam0 happrox h_hol

private lemma analyticAt_prodMk' {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E → F} {g : E → G} {x : E} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y => (f y, g y)) x := by
  have hfn : (fun y => (f y, g y)) =
      fun y => ContinuousLinearMap.inl ℂ F G (f y) + ContinuousLinearMap.inr ℂ F G (g y) := by
    ext y <;> simp
  rw [hfn]
  exact ((ContinuousLinearMap.inl ℂ F G).analyticAt _ |>.comp hf).add
    ((ContinuousLinearMap.inr ℂ F G).analyticAt _ |>.comp hg)

private lemma analyticAt_comp_prod {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {φ : F × G → ℂ} {f : E → F} {g : E → G} {x : E}
    (hφ : AnalyticAt ℂ φ (f x, g x)) (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y => φ (f y, g y)) x :=
  analyticAt_comp' φ (fun y => (f y, g y)) hφ (analyticAt_prodMk' hf hg)

private lemma continuousAt_comp_pow {f : ℂ → ℂ} {N : ℕ} {τ : ℂ}
    (hf : ContinuousAt f (τ ^ N)) : ContinuousAt (fun x => f (x ^ N)) τ := by
  rw [ContinuousAt]
  exact hf.tendsto.comp ((continuous_pow N).continuousAt (x := τ)).tendsto

private lemma analyticAt_cdotC {n : ℕ} (η : Fin n → ℂ) {v : ℂ → (Fin n → ℂ)} {s₀ : ℂ}
    (hv : ∀ i : Fin n, AnalyticAt ℂ (fun s => v s i) s₀) :
    AnalyticAt ℂ (fun s => cdotC η (v s)) s₀ := by
  dsimp [cdotC]
  exact analyticAt_finset_sum Finset.univ (fun i s => η i * v s i) s₀ fun i _ =>
    analyticAt_const.mul (hv i)

private lemma normSqC_add_le {n : ℕ} (u v : Fin n → ℂ) :
    normSqC (fun i => u i + v i) ≤ 2 * normSqC u + 2 * normSqC v := by
  have hterm : ∀ i : Fin n,
      Complex.normSq (u i + v i) ≤ 2 * Complex.normSq (u i) + 2 * Complex.normSq (v i) := by
    intro i
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
    nlinarith [sq_nonneg ((u i).re - (v i).re), sq_nonneg ((u i).im - (v i).im)]
  dsimp [normSqC]
  calc
    (∑ i : Fin n, Complex.normSq (u i + v i))
        ≤ ∑ i : Fin n, (2 * Complex.normSq (u i) + 2 * Complex.normSq (v i)) :=
          Finset.sum_le_sum fun i _ => hterm i
    _ = 2 * (∑ i : Fin n, Complex.normSq (u i)) + 2 * (∑ i : Fin n, Complex.normSq (v i)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private lemma normSqC_le_of_norm_le {n : ℕ} {v : Fin n → ℂ} {C r : ℝ} (_hC : 0 ≤ C) (_hr : 0 ≤ r)
    (hv : ∀ i : Fin n, ‖v i‖ ≤ C * r) :
    normSqC v ≤ (n : ℝ) * C ^ 2 * r ^ 2 := by
  dsimp [normSqC]
  calc
    (∑ i : Fin n, Complex.normSq (v i))
        = ∑ i : Fin n, ‖v i‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => Complex.normSq_eq_norm_sq (v i)
    _ ≤ ∑ _i : Fin n, (C * r) ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hv i) 2
    _ = (n : ℝ) * C ^ 2 * r ^ 2 := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

private lemma analyticAt_norm_bound_of_le_order {f : ℂ → ℂ} {k : ℕ}
    (hf : AnalyticAt ℂ f 0) (hk : (k : ℕ∞) ≤ analyticOrderAt f 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ τ in 𝓝 (0 : ℂ), ‖f τ‖ ≤ C * ‖τ‖ ^ k := by
  obtain ⟨F, hF, hFeq⟩ := (natCast_le_analyticOrderAt hf).mp hk
  refine ⟨‖F 0‖ + 1, by positivity, ?_⟩
  have hF_bd : ∀ᶠ τ in 𝓝 (0 : ℂ), ‖F τ‖ ≤ ‖F 0‖ + 1 := by
    have hball := hF.continuousAt.tendsto.eventually (ball_mem_nhds (F 0) zero_lt_one)
    filter_upwards [hball] with τ hτ
    rw [dist_eq_norm] at hτ
    have htri : ‖F τ‖ ≤ ‖F 0‖ + ‖F τ - F 0‖ := norm_le_insert' (F τ) (F 0)
    linarith
  filter_upwards [hFeq, hF_bd] with τ hτ hτ_bd
  rw [hτ, sub_zero, smul_eq_mul, norm_mul, norm_pow, mul_comm (‖τ‖ ^ k)]
  exact mul_le_mul_of_nonneg_right hτ_bd (pow_nonneg (norm_nonneg τ) k)

private lemma le_order_of_norm_bound {h : ℂ → ℂ} {K : ℕ}
    (hh : AnalyticAt ℂ h 0) {C : ℝ} (hbd : ∀ᶠ τ in 𝓝 (0 : ℂ), ‖h τ‖ ≤ C * ‖τ‖ ^ K) :
    (K : ℕ∞) ≤ analyticOrderAt h 0 := by
  by_contra hlt
  push Not at hlt
  have hne_top : analyticOrderAt h 0 ≠ ⊤ := hlt.ne_top
  obtain ⟨p, hp⟩ := ENat.ne_top_iff_exists.mp hne_top
  have hp_lt : p < K := by
    rw [← hp] at hlt
    exact Nat.cast_lt.mp hlt
  obtain ⟨g, hg, hg0, hheq⟩ := hh.analyticOrderAt_eq_natCast.mp hp.symm
  have hlim_zero : Tendsto (fun τ : ℂ => ‖g τ‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have hnorm_le : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), ‖g τ‖ ≤ max C 0 * ‖τ‖ ^ (K - p) := by
      filter_upwards [self_mem_nhdsWithin, hbd.filter_mono nhdsWithin_le_nhds,
        hheq.filter_mono nhdsWithin_le_nhds] with τ hτ hτ_bd hτ_eq
      have hτ_pos : 0 < ‖τ‖ := norm_pos_iff.mpr hτ
      have hpow_pos : 0 < ‖τ‖ ^ p := pow_pos hτ_pos p
      rw [hτ_eq, sub_zero, smul_eq_mul, norm_mul, norm_pow] at hτ_bd
      have hC_le : ‖τ‖ ^ p * ‖g τ‖ ≤ max C 0 * ‖τ‖ ^ K :=
        hτ_bd.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg hτ_pos.le K))
      have hpow_split : ‖τ‖ ^ K = ‖τ‖ ^ p * ‖τ‖ ^ (K - p) := by
        rw [← pow_add, Nat.add_sub_cancel' hp_lt.le]
      rw [hpow_split] at hC_le
      have hmul : ‖τ‖ ^ p * ‖g τ‖ ≤ ‖τ‖ ^ p * (max C 0 * ‖τ‖ ^ (K - p)) := by linarith
      exact le_of_mul_le_mul_left hmul hpow_pos
    have h0_tend : Tendsto (fun τ : ℂ => max C 0 * ‖τ‖ ^ (K - p)) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      have hpow_tend : Tendsto (fun τ : ℂ => ‖τ‖ ^ (K - p)) (𝓝 (0 : ℂ)) (𝓝 (‖(0 : ℂ)‖ ^ (K - p))) :=
        ((continuous_norm (E := ℂ)).continuousAt (x := (0 : ℂ))).tendsto.pow (K - p)
      rw [norm_zero, zero_pow (Nat.sub_ne_zero_of_lt hp_lt)] at hpow_tend
      simpa using (tendsto_const_nhds.mul hpow_tend).mono_left nhdsWithin_le_nhds
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hnorm_le h0_tend
  have hlim_g : Tendsto (fun τ : ℂ => ‖g τ‖) (𝓝[≠] (0 : ℂ)) (𝓝 ‖g 0‖) :=
    hg.continuousAt.norm.continuousWithinAt.tendsto
  have hg_norm0 : ‖g 0‖ = 0 := tendsto_nhds_unique hlim_g hlim_zero
  exact hg0 (norm_eq_zero.mp hg_norm0)

private lemma order_comp_pow {F : ℂ → ℂ} {N k : ℕ} (hN : 1 ≤ N)
    (hF : AnalyticAt ℂ F 0)
    (hcomp : ((2 * N * k : ℕ) : ℕ∞) ≤ analyticOrderAt (fun τ => F (τ ^ N)) 0) :
    ((2 * k : ℕ) : ℕ∞) ≤ analyticOrderAt F 0 := by
  cases hord : analyticOrderAt F 0 with
  | top => exact le_top
  | coe p =>
      obtain ⟨G, hG, hG0, hFeq⟩ := hF.analyticOrderAt_eq_natCast.mp hord
      have hpow0 : (0 : ℂ) ^ N = 0 := zero_pow (by omega)
      have hev : (fun τ => F (τ ^ N)) =ᶠ[𝓝 (0 : ℂ)] fun τ => τ ^ (p * N) * G (τ ^ N) := by
        have hpull := (continuous_pow N).continuousAt.preimage_mem_nhds (by rw [hpow0]; exact hFeq)
        filter_upwards [hpull] with τ hτ
        rw [hτ, sub_zero, smul_eq_mul, ← pow_mul']
      have hG_comp : AnalyticAt ℂ (fun τ => G (τ ^ N)) 0 := by
        have h0 : AnalyticAt ℂ G ((0 : ℂ) ^ N) := by rw [hpow0]; exact hG
        exact analyticAt_comp_pow h0
      have hG_ord : analyticOrderAt (fun τ => G (τ ^ N)) 0 = 0 :=
        analyticOrderAt_eq_zero.mpr (Or.inr (by simpa [hpow0] using hG0))
      have hpow_ord : analyticOrderAt (fun τ : ℂ => τ ^ (p * N)) 0 = ((p * N : ℕ) : ℕ∞) := by
        rw [show (fun τ : ℂ => τ ^ (p * N)) = (id ^ (p * N)) by rfl,
          analyticOrderAt_pow analyticAt_id (p * N), analyticOrderAt_id, nsmul_eq_mul, mul_one]
      have hcomp_ord : analyticOrderAt (fun τ => F (τ ^ N)) 0 = ((p * N : ℕ) : ℕ∞) := by
        rw [analyticOrderAt_congr hev,
          analyticOrderAt_fun_mul (analyticAt_pow_nat (p * N) 0) hG_comp,
          hpow_ord, hG_ord, add_zero]
      rw [hcomp_ord] at hcomp
      have hnat : 2 * N * k ≤ p * N := Nat.cast_le.mp hcomp
      have hnat' : (2 * k) * N ≤ p * N := by linarith
      have hk_le : 2 * k ≤ p := Nat.le_of_mul_le_mul_right hnat' (by omega)
      exact_mod_cast hk_le

private lemma pow_nat_surj_nhds {N : ℕ} (hN : 1 ≤ N) {δ : ℝ} (hδ : 0 < δ) :
    ∀ s ∈ ball (0 : ℂ) (δ ^ N), ∃ τ ∈ ball (0 : ℂ) δ, τ ^ N = s := by
  intro s hs
  by_cases hs0 : s = 0
  · subst hs0
    exact ⟨0, mem_ball_self hδ, zero_pow (by omega)⟩
  · refine ⟨Complex.exp (Complex.log s / N), ?_, ?_⟩
    · have hpow_eq : (Complex.exp (Complex.log s / N)) ^ N = s := by
        have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hN_ne, Complex.exp_log hs0]
      rw [Metric.mem_ball, dist_zero_right] at hs ⊢
      by_contra hle
      push Not at hle
      have hpow_le : δ ^ N ≤ ‖Complex.exp (Complex.log s / N)‖ ^ N :=
        pow_le_pow_left₀ hδ.le hle N
      rw [← norm_pow, hpow_eq] at hpow_le
      linarith
    · have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hN_ne, Complex.exp_log hs0]

private lemma local_lipschitz_uncurry_r {m n : ℕ} {U_z : Set (Fin m → ℂ)} {W : Set ℂ}
    {A : (Fin m → ℂ) → ℂ → (Fin n → ℂ)}
    (hA : ∀ idx : Fin n, AnalyticOnNhd ℂ (fun p : (Fin m → ℂ) × ℂ => A p.1 p.2 idx) (U_z ×ˢ W))
    {z₀ : Fin m → ℂ} (hz₀ : z₀ ∈ U_z) {r₀ : ℂ} (hr₀ : r₀ ∈ W)
    {z : ℂ → Fin m → ℂ} (hz_cont : ContinuousAt z 0) (hz0 : z 0 = z₀)
    {r₁ r₂ : ℂ → ℂ} (hr₁_cont : ContinuousAt r₁ 0) (hr₁0 : r₁ 0 = r₀)
    (hr₂_cont : ContinuousAt r₂ 0) (hr₂0 : r₂ 0 = r₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ τ in 𝓝 (0 : ℂ), ∀ idx : Fin n,
      ‖A (z τ) (r₁ τ) idx - A (z τ) (r₂ τ) idx‖ ≤ C * ‖r₁ τ - r₂ τ‖ := by
  have hcoord : ∀ idx : Fin n, ∃ C_idx : ℝ, 0 ≤ C_idx ∧ ∀ᶠ τ in 𝓝 (0 : ℂ),
      ‖A (z τ) (r₁ τ) idx - A (z τ) (r₂ τ) idx‖ ≤ C_idx * ‖r₁ τ - r₂ τ‖ := by
    intro idx
    let φ : (Fin m → ℂ) × ℂ → ℂ := fun p => A p.1 p.2 idx
    have hφ_at : AnalyticAt ℂ φ (z₀, r₀) := hA idx (z₀, r₀) ⟨hz₀, hr₀⟩
    let L := fderiv ℂ φ (z₀, r₀)
    have hφ_sfd : HasStrictFDerivAt φ L (z₀, r₀) := hφ_at.hasStrictFDerivAt
    have hbound := hφ_sfd.isLittleO.bound zero_lt_one
    have hpair_cont : ContinuousAt (fun τ : ℂ => ((z τ, r₁ τ), (z τ, r₂ τ))) 0 :=
      (hz_cont.prodMk hr₁_cont).prodMk (hz_cont.prodMk hr₂_cont)
    have hpair0 : ((z 0, r₁ 0), (z 0, r₂ 0)) = ((z₀, r₀), (z₀, r₀)) := by
      rw [hz0, hr₁0, hr₂0]
    have hpull := hpair_cont.preimage_mem_nhds (by rw [hpair0]; exact hbound)
    refine ⟨‖L‖ + 1, by positivity, ?_⟩
    filter_upwards [hpull] with τ hτ
    have hdiff : (z τ, r₁ τ) - (z τ, r₂ τ) = ((0 : Fin m → ℂ), r₁ τ - r₂ τ) := by
      ext <;> simp
    have hnorm_diff : ‖((0 : Fin m → ℂ), r₁ τ - r₂ τ)‖ = ‖r₁ τ - r₂ τ‖ := by
      simp [Prod.norm_def]
    have hτ' : ‖φ (z τ, r₁ τ) - φ (z τ, r₂ τ) - L ((z τ, r₁ τ) - (z τ, r₂ τ))‖ ≤
        1 * ‖(z τ, r₁ τ) - (z τ, r₂ τ)‖ := hτ
    rw [hdiff, hnorm_diff, one_mul] at hτ'
    have htri := norm_le_insert' (φ (z τ, r₁ τ) - φ (z τ, r₂ τ)) (L ((0 : Fin m → ℂ), r₁ τ - r₂ τ))
    have hL_le : ‖L ((0 : Fin m → ℂ), r₁ τ - r₂ τ)‖ ≤ ‖L‖ * ‖r₁ τ - r₂ τ‖ := by
      simpa [hnorm_diff] using L.le_opNorm ((0 : Fin m → ℂ), r₁ τ - r₂ τ)
    have hsum : ‖φ (z τ, r₁ τ) - φ (z τ, r₂ τ)‖ ≤ (‖L‖ + 1) * ‖r₁ τ - r₂ τ‖ := by linarith
    exact hsum
  choose C_of hC_nn hC_ev using hcoord
  refine ⟨∑ idx : Fin n, C_of idx, Finset.sum_nonneg fun idx _ => hC_nn idx, ?_⟩
  have hall : ∀ᶠ τ in 𝓝 (0 : ℂ), ∀ idx : Fin n,
      ‖A (z τ) (r₁ τ) idx - A (z τ) (r₂ τ) idx‖ ≤ C_of idx * ‖r₁ τ - r₂ τ‖ :=
    Filter.eventually_all.mpr hC_ev
  filter_upwards [hall] with τ hτ idx
  have hle : C_of idx ≤ ∑ j : Fin n, C_of j :=
    Finset.single_le_sum (fun j _ => hC_nn j) (Finset.mem_univ idx)
  exact (hτ idx).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

private lemma cdotC_diff_order_le_of_deriv_ne {m n : ℕ} {U_z : Set (Fin m → ℂ)} {W : Set ℂ}
    {A : (Fin m → ℂ) → ℂ → (Fin n → ℂ)}
    (hA : ∀ idx : Fin n, AnalyticOnNhd ℂ (fun p : (Fin m → ℂ) × ℂ => A p.1 p.2 idx) (U_z ×ˢ W))
    {z₀ : Fin m → ℂ} (hz₀ : z₀ ∈ U_z) {r₀ : ℂ} (hr₀ : r₀ ∈ W)
    (x η : Fin n → ℂ)
    (htransv : cdotC η (fun idx => deriv (fun r => A z₀ r idx) r₀) ≠ 0)
    {z : ℂ → Fin m → ℂ} (hz_an : AnalyticAt ℂ z 0) (hz0 : z 0 = z₀)
    {r₁ r₂ : ℂ → ℂ} (hr₁_an : AnalyticAt ℂ r₁ 0) (hr₁0 : r₁ 0 = r₀)
    (hr₂_an : AnalyticAt ℂ r₂ 0) (hr₂0 : r₂ 0 = r₀)
    {e₀ : ℕ} (hord_r : analyticOrderAt (fun τ => r₁ τ - r₂ τ) 0 = (e₀ : ℕ∞)) :
    analyticOrderAt
      (fun τ => cdotC η (fun idx => A (z τ) (r₁ τ) idx - x idx) -
        cdotC η (fun idx => A (z τ) (r₂ τ) idx - x idx)) 0 ≤ (e₀ : ℕ∞) := by
  let ψ : (Fin m → ℂ) × ℂ → ℂ := fun p => cdotC η (fun idx => A p.1 p.2 idx - x idx)
  have hψ_at : AnalyticAt ℂ ψ (z₀, r₀) := by
    change AnalyticAt ℂ
      (fun p : (Fin m → ℂ) × ℂ => ∑ idx : Fin n, η idx * (A p.1 p.2 idx - x idx)) (z₀, r₀)
    exact Finset.analyticAt_fun_sum Finset.univ fun idx _ =>
      analyticAt_const.mul ((hA idx (z₀, r₀) ⟨hz₀, hr₀⟩).sub analyticAt_const)
  let c : ℂ := deriv (fun r => ψ (z₀, r)) r₀
  have hc_eq : c = cdotC η (fun idx => deriv (fun r => A z₀ r idx) r₀) := by
    have hterm : ∀ idx : Fin n,
        HasDerivAt (fun r => η idx * (A z₀ r idx - x idx))
          (η idx * deriv (fun r => A z₀ r idx) r₀) r₀ := by
      intro idx
      have hlin : AnalyticAt ℂ (fun r : ℂ => (z₀, r)) r₀ :=
        analyticAt_prodMk' analyticAt_const analyticAt_id
      have hA_r : AnalyticAt ℂ (fun r => A z₀ r idx) r₀ :=
        (hA idx (z₀, r₀) ⟨hz₀, hr₀⟩).comp hlin
      have hd1 : HasDerivAt (fun r => A z₀ r idx - x idx) (deriv (fun r => A z₀ r idx) r₀) r₀ := by
        simpa using hA_r.differentiableAt.hasDerivAt.sub_const (x idx)
      exact hd1.const_mul (η idx)
    have hsum : HasDerivAt (fun r => ψ (z₀, r))
        (∑ idx : Fin n, η idx * deriv (fun r => A z₀ r idx) r₀) r₀ := by
      simpa [ψ, cdotC] using HasDerivAt.fun_sum fun idx _ => hterm idx
    exact hsum.deriv
  have hc_ne : c ≠ 0 := by rw [hc_eq]; exact htransv
  let L := fderiv ℂ ψ (z₀, r₀)
  have hL01 : L ((0 : Fin m → ℂ), (1 : ℂ)) = c := by
    have hlin : HasDerivAt (fun r : ℂ => (z₀, r)) ((0 : Fin m → ℂ), (1 : ℂ)) r₀ := by
      simpa using (hasDerivAt_const r₀ z₀).prodMk (hasDerivAt_id r₀)
    exact (hψ_at.differentiableAt.hasFDerivAt.comp_hasDerivAt r₀ hlin).deriv.symm
  have hL0dr : ∀ dr : ℂ, L ((0 : Fin m → ℂ), dr) = dr * c := by
    intro dr
    have hsm : ((0 : Fin m → ℂ), dr) = dr • ((0 : Fin m → ℂ), (1 : ℂ)) := by ext <;> simp
    rw [hsm, map_smul, smul_eq_mul, hL01]
  have hψ_sfd : HasStrictFDerivAt ψ L (z₀, r₀) := hψ_at.hasStrictFDerivAt
  have hbound := hψ_sfd.isLittleO.bound (half_pos (norm_pos_iff.mpr hc_ne))
  have hpair_cont : ContinuousAt (fun τ : ℂ => ((z τ, r₁ τ), (z τ, r₂ τ))) 0 :=
    (hz_an.continuousAt.prodMk hr₁_an.continuousAt).prodMk
      (hz_an.continuousAt.prodMk hr₂_an.continuousAt)
  have hpair0 : ((z 0, r₁ 0), (z 0, r₂ 0)) = ((z₀, r₀), (z₀, r₀)) := by
    rw [hz0, hr₁0, hr₂0]
  have hpull := hpair_cont.preimage_mem_nhds (by rw [hpair0]; exact hbound)
  have hlow : ∀ᶠ τ in 𝓝 (0 : ℂ),
      (‖c‖ / 2) * ‖r₁ τ - r₂ τ‖ ≤ ‖ψ (z τ, r₁ τ) - ψ (z τ, r₂ τ)‖ := by
    filter_upwards [hpull] with τ hτ
    have hdiff : (z τ, r₁ τ) - (z τ, r₂ τ) = ((0 : Fin m → ℂ), r₁ τ - r₂ τ) := by
      ext <;> simp
    have hnorm_diff : ‖((0 : Fin m → ℂ), r₁ τ - r₂ τ)‖ = ‖r₁ τ - r₂ τ‖ := by
      simp [Prod.norm_def]
    have hτ' : ‖ψ (z τ, r₁ τ) - ψ (z τ, r₂ τ) - L ((z τ, r₁ τ) - (z τ, r₂ τ))‖ ≤
        (‖c‖ / 2) * ‖(z τ, r₁ τ) - (z τ, r₂ τ)‖ := hτ
    rw [hdiff, hnorm_diff, hL0dr] at hτ'
    have hrev : ‖(r₁ τ - r₂ τ) * c‖ - ‖ψ (z τ, r₁ τ) - ψ (z τ, r₂ τ)‖ ≤
        ‖(r₁ τ - r₂ τ) * c - (ψ (z τ, r₁ τ) - ψ (z τ, r₂ τ))‖ :=
      norm_sub_norm_le _ _
    rw [norm_sub_rev ((r₁ τ - r₂ τ) * c)] at hrev
    rw [norm_mul] at hrev
    linarith
  by_contra hgt
  push Not at hgt
  have hge : ((e₀ + 1 : ℕ) : ℕ∞) ≤
      analyticOrderAt (fun τ => ψ (z τ, r₁ τ) - ψ (z τ, r₂ τ)) 0 := by
    simpa [Nat.cast_add, Nat.cast_one] using Order.add_one_le_of_lt hgt
  have hψ_diff_an : AnalyticAt ℂ (fun τ => ψ (z τ, r₁ τ) - ψ (z τ, r₂ τ)) 0 := by
    have h1 : AnalyticAt ℂ (fun τ => ψ (z τ, r₁ τ)) 0 :=
      analyticAt_comp_prod (by rw [hz0, hr₁0]; exact hψ_at) hz_an hr₁_an
    have h2 : AnalyticAt ℂ (fun τ => ψ (z τ, r₂ τ)) 0 :=
      analyticAt_comp_prod (by rw [hz0, hr₂0]; exact hψ_at) hz_an hr₂_an
    exact h1.sub h2
  obtain ⟨C₂, _, hbd₂⟩ := analyticAt_norm_bound_of_le_order hψ_diff_an hge
  obtain ⟨g, hg, hg0, hr_eq⟩ := (hr₁_an.sub hr₂_an).analyticOrderAt_eq_natCast.mp hord_r
  have hlim_zero : Tendsto (fun τ : ℂ => (‖c‖ / 2) * ‖g τ‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have hle_ev : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), (‖c‖ / 2) * ‖g τ‖ ≤ max C₂ 0 * ‖τ‖ := by
      filter_upwards [self_mem_nhdsWithin, hlow.filter_mono nhdsWithin_le_nhds,
        hbd₂.filter_mono nhdsWithin_le_nhds, hr_eq.filter_mono nhdsWithin_le_nhds]
        with τ hτ hτ_low hτ_bd hτ_req
      have hτ_pos : 0 < ‖τ‖ := norm_pos_iff.mpr hτ
      have hpow_pos : 0 < ‖τ‖ ^ e₀ := pow_pos hτ_pos e₀
      have hreq_norm : ‖r₁ τ - r₂ τ‖ = ‖τ‖ ^ e₀ * ‖g τ‖ := by
        change r₁ τ - r₂ τ = (τ - 0) ^ e₀ • g τ at hτ_req
        rw [hτ_req, sub_zero, smul_eq_mul, norm_mul, norm_pow]
      rw [hreq_norm] at hτ_low
      have hbd_le : ‖ψ (z τ, r₁ τ) - ψ (z τ, r₂ τ)‖ ≤ max C₂ 0 * ‖τ‖ ^ (e₀ + 1) :=
        hτ_bd.trans (mul_le_mul_of_nonneg_right (le_max_left C₂ 0) (pow_nonneg hτ_pos.le _))
      have hcomb : ‖τ‖ ^ e₀ * ((‖c‖ / 2) * ‖g τ‖) ≤ ‖τ‖ ^ e₀ * (max C₂ 0 * ‖τ‖) := by
        calc
          ‖τ‖ ^ e₀ * ((‖c‖ / 2) * ‖g τ‖) = (‖c‖ / 2) * (‖τ‖ ^ e₀ * ‖g τ‖) := by ring
          _ ≤ ‖ψ (z τ, r₁ τ) - ψ (z τ, r₂ τ)‖ := hτ_low
          _ ≤ max C₂ 0 * ‖τ‖ ^ (e₀ + 1) := hbd_le
          _ = ‖τ‖ ^ e₀ * (max C₂ 0 * ‖τ‖) := by rw [pow_succ]; ring
      exact le_of_mul_le_mul_left hcomb hpow_pos
    have h0_tend : Tendsto (fun τ : ℂ => max C₂ 0 * ‖τ‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      have hn : Tendsto (fun τ : ℂ => ‖τ‖) (𝓝 (0 : ℂ)) (𝓝 ‖(0 : ℂ)‖) :=
        ((continuous_norm (E := ℂ)).continuousAt (x := (0 : ℂ))).tendsto
      rw [norm_zero] at hn
      simpa using (tendsto_const_nhds.mul hn).mono_left nhdsWithin_le_nhds
    exact squeeze_zero' (Eventually.of_forall fun _ => by positivity) hle_ev h0_tend
  have hlim_g : Tendsto (fun τ : ℂ => (‖c‖ / 2) * ‖g τ‖) (𝓝[≠] (0 : ℂ)) (𝓝 ((‖c‖ / 2) * ‖g 0‖)) :=
    (tendsto_const_nhds.mul hg.continuousAt.norm.tendsto).mono_left nhdsWithin_le_nhds
  have h0_val : (‖c‖ / 2) * ‖g 0‖ = 0 := tendsto_nhds_unique hlim_g hlim_zero
  rcases mul_eq_zero.mp h0_val with hc0 | hg0'
  · have : 0 < ‖c‖ / 2 := half_pos (norm_pos_iff.mpr hc_ne)
    linarith
  · exact hg0 (norm_eq_zero.mp hg0')

/-- **Puiseux root-branch lifting along a holomorphic arc**:
given `P` analytic on `U_z ×ˢ W`, nonvanishing on `U_z ×ˢ sphere c ε`, with `U_z` open and
preconnected, `rootCount P c ε z₀ = d ≥ 1`, and `r₀` the unique zero of `P z₀` inside `ball c ε`,
along any arc `z(s)` analytic at `0` with `z 0 = z₀`, the roots inside `ball c ε` lift after
a cyclic base change `s = τ ^ N` (`1 ≤ N`) to `d` analytic branches `r_branch i τ` summing
to `d * rootMean P c ε d (z (τ ^ N))`. -/
theorem puiseux_root_branches_along_arc {m d : ℕ}
    {U_z : Set (Fin m → ℂ)} {W : Set ℂ} {P : (Fin m → ℂ) → ℂ → ℂ} {c : ℂ} {ε : ℝ}
    (hU : IsOpen U_z) (hU_conn : IsPreconnected U_z) (hW : IsOpen W)
    (hP : AnalyticOnNhd ℂ (Function.uncurry P) (U_z ×ˢ W))
    (hε : 0 < ε) (hcl : closedBall c ε ⊆ W)
    (hP_sph : ∀ z ∈ U_z, ∀ r ∈ sphere c ε, P z r ≠ 0)
    {z₀ : Fin m → ℂ} (hz₀ : z₀ ∈ U_z) {r₀ : ℂ}
    (hr₀_uniq : ∀ r ∈ ball c ε, P z₀ r = 0 → r = r₀)
    (hd : 1 ≤ d) (hcnt : rootCount P c ε z₀ = (d : ℂ))
    {z : ℂ → Fin m → ℂ} (hz_an : AnalyticAt ℂ z 0) (hz0 : z 0 = z₀) :
    ∃ (N : ℕ) (δ_τ : ℝ) (r_branch : Fin d → ℂ → ℂ),
      1 ≤ N ∧ 0 < δ_τ ∧
      (∀ τ ∈ ball (0 : ℂ) δ_τ, z (τ ^ N) ∈ U_z) ∧
      (∀ i : Fin d, AnalyticOnNhd ℂ (r_branch i) (ball (0 : ℂ) δ_τ)) ∧
      (∀ i : Fin d, r_branch i 0 = r₀) ∧
      (∀ τ ∈ ball (0 : ℂ) δ_τ, ∀ i : Fin d,
        r_branch i τ ∈ ball c ε ∧ P (z (τ ^ N)) (r_branch i τ) = 0) ∧
      (∀ τ ∈ ball (0 : ℂ) δ_τ,
        ∑ i : Fin d, r_branch i τ = (d : ℂ) * rootMean P c ε d (z (τ ^ N))) := by
  have hcnt_all : ∀ z' ∈ U_z, rootCount P c ε z' = (d : ℂ) :=
    rootCount_eq_const hU hU_conn hW hP hε hcl hP_sph hz₀ hcnt
  have hz_mem_nhd : ∀ᶠ s in 𝓝 (0 : ℂ), z s ∈ U_z :=
    hz_an.continuousAt.preimage_mem_nhds (by rw [hz0]; exact hU.mem_nhds hz₀)
  rcases Metric.mem_nhds_iff.mp hz_mem_nhd with ⟨R₁, hR₁_pos, hR₁_sub⟩
  obtain ⟨R₂, hR₂_pos, hz_anOn⟩ := hz_an.exists_ball_analyticOnNhd
  let R₀ : ℝ := min R₁ R₂
  have hR₀_pos : 0 < R₀ := lt_min hR₁_pos hR₂_pos
  have hR₀_U : ∀ s ∈ ball (0 : ℂ) R₀, z s ∈ U_z := fun s hs =>
    hR₁_sub (ball_subset_ball (min_le_left _ _) hs)
  have hR₀_an : AnalyticOnNhd ℂ z (ball (0 : ℂ) R₀) :=
    hz_anOn.mono (ball_subset_ball (min_le_right _ _))
  let Q_coeff : ℕ → ℂ → ℂ := fun k s =>
    (monicPolyFromPowerSums d (fun j => rootPowerSum P c ε j (z s))).coeff k
  have hQ_an : ∀ k ≤ d, AnalyticOnNhd ℂ (Q_coeff k) (ball (0 : ℂ) R₀) := by
    intro k _ s hs
    exact (analyticOnNhd_coeff_monicPolyFromPowerSums hU hW hP hε hcl hP_sph d k
      (z s) (hR₀_U s hs)).comp (hR₀_an s hs)
  have hQ_monic : ∀ s ∈ ball (0 : ℂ) R₀, Q_coeff d s = 1 := by
    intro s _
    dsimp [Q_coeff]
    have hmon := monicPolyFromPowerSums_monic d (fun j => rootPowerSum P c ε j (z s))
    have hdeg := monicPolyFromPowerSums_natDegree d (fun j => rootPowerSum P c ε j (z s))
    have hl : (monicPolyFromPowerSums d (fun j => rootPowerSum P c ε j (z s))).coeff
        (monicPolyFromPowerSums d (fun j => rootPowerSum P c ε j (z s))).natDegree = 1 :=
      hmon.leadingCoeff
    rw [hdeg] at hl
    exact hl
  obtain ⟨N, δ_τ, r_branch, hN_pos, hδ_pos, hpow_mem, hr_an, hsplit⟩ :=
    puiseux_branches_monic_analytic hd Q_coeff hR₀_pos hQ_an hQ_monic
  have hpoly_eq : ∀ τ ∈ ball (0 : ℂ) δ_τ,
      monicPolyFromPowerSums d (fun j => rootPowerSum P c ε j (z (τ ^ N))) =
        ∏ i : Fin d, (X - C (r_branch i τ)) := by
    intro τ hτ
    have hdeg := monicPolyFromPowerSums_natDegree d (fun j => rootPowerSum P c ε j (z (τ ^ N)))
    have hsum :
        (∑ k ∈ Finset.range (d + 1), C (Q_coeff k (τ ^ N)) * X ^ k) =
          monicPolyFromPowerSums d (fun j => rootPowerSum P c ε j (z (τ ^ N))) := by
      dsimp [Q_coeff]
      have hsum_deg :=
        as_sum_range_C_mul_X_pow (monicPolyFromPowerSums d (fun j => rootPowerSum P c ε j (z (τ ^ N))))
      rw [hdeg] at hsum_deg
      exact hsum_deg.symm
    rw [← hsum]
    exact hsplit τ hτ
  have hr₀_at0 : ∀ i : Fin d, r_branch i 0 = r₀ := by
    intro i
    have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) δ_τ := mem_ball_self hδ_pos
    have h0_pow : (0 : ℂ) ^ N = 0 := zero_pow (by omega)
    have hpoly0 := hpoly_eq 0 h0_mem
    rw [h0_pow, hz0] at hpoly0
    obtain ⟨_, huniq_poly⟩ :=
      rootMean_eq_of_unique_zero hW hP hε hcl hP_sph hz₀ hr₀_uniq hd hcnt
    rw [huniq_poly] at hpoly0
    have hev := congrArg (eval (r_branch i 0)) hpoly0
    simp only [eval_pow, eval_sub, eval_X, eval_C, eval_prod] at hev
    have hprod0 : ∏ j : Fin d, (r_branch i 0 - r_branch j 0) = 0 := by
      rw [Finset.prod_eq_zero_iff]
      exact ⟨i, Finset.mem_univ i, sub_self _⟩
    rw [hprod0] at hev
    exact sub_eq_zero.mp (by by_contra h0; exact pow_ne_zero d h0 hev)
  refine ⟨N, δ_τ, r_branch, hN_pos, hδ_pos,
    fun τ hτ => hR₀_U (τ ^ N) (hpow_mem τ hτ), hr_an, hr₀_at0, ?_, ?_⟩
  · intro τ hτ i
    have hz_in : z (τ ^ N) ∈ U_z := hR₀_U (τ ^ N) (hpow_mem τ hτ)
    obtain ⟨r_tuple, hr_mem, _, htuple_poly, _⟩ :=
      exists_roots_tuple_of_rootCount hW hP hε hcl hP_sph hz_in (hcnt_all _ hz_in)
    have hprod_eq : ∏ j : Fin d, (X - C (r_tuple j)) = ∏ j : Fin d, (X - C (r_branch j τ)) :=
      htuple_poly.symm.trans (hpoly_eq τ hτ)
    have hev := congrArg (eval (r_branch i τ)) hprod_eq
    simp only [eval_prod, eval_sub, eval_X, eval_C] at hev
    have hrhs0 : ∏ j : Fin d, (r_branch i τ - r_branch j τ) = 0 := by
      rw [Finset.prod_eq_zero_iff]
      exact ⟨i, Finset.mem_univ i, sub_self _⟩
    rw [hrhs0, Finset.prod_eq_zero_iff] at hev
    rcases hev with ⟨j, _, hj⟩
    rw [sub_eq_zero.mp hj]
    exact hr_mem j
  · intro τ hτ
    have hz_in : z (τ ^ N) ∈ U_z := hR₀_U (τ ^ N) (hpow_mem τ hτ)
    obtain ⟨r_tuple, _, _, htuple_poly, htuple_mean⟩ :=
      exists_roots_tuple_of_rootCount hW hP hε hcl hP_sph hz_in (hcnt_all _ hz_in)
    have hprod_eq : ∏ i : Fin d, (X - C (r_branch i τ)) = ∏ j : Fin d, (X - C (r_tuple j)) :=
      (hpoly_eq τ hτ).symm.trans htuple_poly
    have hroots_b : (∏ i : Fin d, (X - C (r_branch i τ))).roots =
        Finset.univ.val.map fun i => r_branch i τ := by
      rw [Finset.prod_eq_multiset_prod]
      have hm : (Finset.univ.val.map fun i : Fin d => X - C (r_branch i τ)) =
          (Finset.univ.val.map fun i : Fin d => r_branch i τ).map fun a => X - C a := by
        rw [Multiset.map_map]; rfl
      rw [hm, roots_multiset_prod_X_sub_C]
    have hroots_t : (∏ j : Fin d, (X - C (r_tuple j))).roots = Finset.univ.val.map r_tuple := by
      rw [Finset.prod_eq_multiset_prod]
      have hm : (Finset.univ.val.map fun j : Fin d => X - C (r_tuple j)) =
          (Finset.univ.val.map r_tuple).map fun a => X - C a := by
        rw [Multiset.map_map]; rfl
      rw [hm, roots_multiset_prod_X_sub_C]
    have hroots_eq : (Finset.univ.val.map fun i : Fin d => r_branch i τ) =
        Finset.univ.val.map r_tuple := by
      rw [← hroots_b, ← hroots_t, hprod_eq]
    have hsum_eq := congrArg Multiset.sum hroots_eq
    rw [← Finset.sum_eq_multiset_sum, ← Finset.sum_eq_multiset_sum] at hsum_eq
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hsum_eq, htuple_mean]
    field_simp [hd_ne]

/-- **Lemma 4.1 (`lem:roots`), Part 1 (Contact-Order Transfer)**:
under the hypotheses of `puiseux_root_branches_along_arc` together with an analytic
parametrization `A(z, r) ∈ X` on `{P = 0} ∩ (U_z ×ˢ ball c ε)` satisfying `A z₀ r₀ = x`,
`HasContactOrder X x η`, and `η · ∂_r A(z₀, r₀) ≠ 0`, any `O(|s|^{2k})` approximation of
`Y(z(s)) := A(z(s), rootMean P c ε d (z(s)))` to `x + λ(s) η` forces `η · (Y(z(s)) - x)`
to vanish at `s = 0` to order at least `2k`. -/
theorem lemma_roots_contact_order {m n d : ℕ}
    {X : Set (Fin n → ℂ)} {x η : Fin n → ℂ} (hX : HasContactOrder X x η)
    {U_z : Set (Fin m → ℂ)} {W : Set ℂ}
    {P : (Fin m → ℂ) → ℂ → ℂ} {A : (Fin m → ℂ) → ℂ → (Fin n → ℂ)} {c : ℂ} {ε : ℝ}
    (hU : IsOpen U_z) (hU_conn : IsPreconnected U_z) (hW : IsOpen W)
    (hP : AnalyticOnNhd ℂ (Function.uncurry P) (U_z ×ˢ W))
    (hA : ∀ idx : Fin n, AnalyticOnNhd ℂ (fun p : (Fin m → ℂ) × ℂ => A p.1 p.2 idx) (U_z ×ˢ W))
    (hε : 0 < ε) (hcl : closedBall c ε ⊆ W)
    (hP_sph : ∀ z ∈ U_z, ∀ r ∈ sphere c ε, P z r ≠ 0)
    (hAX : ∀ z ∈ U_z, ∀ r ∈ ball c ε, P z r = 0 → A z r ∈ X)
    {z₀ : Fin m → ℂ} (hz₀ : z₀ ∈ U_z) {r₀ : ℂ}
    (hr₀_mem : r₀ ∈ ball c ε)
    (hr₀_uniq : ∀ r ∈ ball c ε, P z₀ r = 0 → r = r₀)
    (hAx : A z₀ r₀ = x)
    (htransv : cdotC η (fun idx => deriv (fun r => A z₀ r idx) r₀) ≠ 0)
    (hd : 1 ≤ d) (hcnt : rootCount P c ε z₀ = (d : ℂ))
    {z : ℂ → Fin m → ℂ} (hz_an : AnalyticAt ℂ z 0) (hz0 : z 0 = z₀)
    {k : ℕ} (hk : 1 ≤ k) {lam : ℂ → ℂ} {M_δ : ℝ}
    (hlam_cont : ContinuousAt lam 0) (hlam0 : lam 0 = 0)
    (happrox : ∀ᶠ s in 𝓝 (0 : ℂ),
      normSqC (fun idx => A (z s) (rootMean P c ε d (z s)) idx - x idx - lam s * η idx) ≤
        M_δ * ‖s‖ ^ (2 * k)) :
    ((2 * k : ℕ) : ℕ∞) ≤
      analyticOrderAt
        (fun s => cdotC η (fun idx => A (z s) (rootMean P c ε d (z s)) idx - x idx)) 0 := by
  let R : (Fin m → ℂ) → ℂ := rootMean P c ε d
  have hR_an_U : AnalyticOnNhd ℂ R U_z :=
    analyticOnNhd_rootMean hU hW hP hε hcl hP_sph d
  have hR_at0 : R z₀ = r₀ :=
    (rootMean_eq_of_unique_zero hW hP hε hcl hP_sph hz₀ hr₀_uniq hd hcnt).1
  have hRz_an : AnalyticAt ℂ (fun s => R (z s)) 0 := by
    have h0 : AnalyticAt ℂ R (z 0) := by rw [hz0]; exact hR_an_U z₀ hz₀
    exact h0.comp hz_an
  have hRz0 : R (z 0) = r₀ := by rw [hz0, hR_at0]
  have hY_an : ∀ idx : Fin n, AnalyticAt ℂ (fun s => A (z s) (R (z s)) idx - x idx) 0 := by
    intro idx
    have h0 : AnalyticAt ℂ (fun p : (Fin m → ℂ) × ℂ => A p.1 p.2 idx) (z 0, R (z 0)) := by
      rw [hz0, hR_at0]
      exact hA idx (z₀, r₀) ⟨hz₀, hcl (ball_subset_closedBall hr₀_mem)⟩
    exact (analyticAt_comp_prod h0 hz_an hRz_an).sub analyticAt_const
  have hY_cdot_an : AnalyticAt ℂ (fun s => cdotC η (fun idx => A (z s) (R (z s)) idx - x idx)) 0 :=
    analyticAt_cdotC η hY_an
  obtain ⟨N, δ_τ, r_branch, hN_pos, hδ_pos, hz_pow_U, hr_an, hr0, hr_zero, hr_sum⟩ :=
    puiseux_root_branches_along_arc hU hU_conn hW hP hε hcl hP_sph hz₀ hr₀_uniq hd hcnt hz_an hz0
  have hpow0 : (0 : ℂ) ^ N = 0 := zero_pow (by omega)
  have hz_pow_an : AnalyticAt ℂ (fun τ => z (τ ^ N)) 0 :=
    analyticAt_comp_pow_vec (by rw [hpow0]; exact hz_an)
  have hz_pow0 : z ((0 : ℂ) ^ N) = z₀ := by rw [hpow0, hz0]
  let δ : Fin d → ℂ → ℂ := fun i τ => r_branch i τ - R (z (τ ^ N))
  have hR_pow_an : AnalyticAt ℂ (fun τ => R (z (τ ^ N))) 0 :=
    analyticAt_comp' R (fun τ => z (τ ^ N)) (by rw [hz_pow0]; exact hR_an_U z₀ hz₀) hz_pow_an
  have hδ_an : ∀ i : Fin d, AnalyticAt ℂ (δ i) 0 := fun i =>
    (hr_an i 0 (mem_ball_self hδ_pos)).sub hR_pow_an
  have hδ_at0 : ∀ i : Fin d, δ i 0 = 0 := fun i => by
    dsimp [δ]; rw [hr0 i, hz_pow0, hR_at0, sub_self]
  have hδ_sum : ∀ τ ∈ ball (0 : ℂ) δ_τ, ∑ i : Fin d, δ i τ = 0 := by
    intro τ hτ
    dsimp [δ]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      hr_sum τ hτ, sub_self]
  let i_ne : Finset (Fin d) := Finset.univ
  have hne : i_ne.Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  let M_ord : ℕ∞ := i_ne.inf' hne (fun i => analyticOrderAt (δ i) 0)
  obtain ⟨i₁, _, hi₁_ord⟩ := Finset.exists_mem_eq_inf' hne (fun i => analyticOrderAt (δ i) 0)
  have hi₁_eq : M_ord = analyticOrderAt (δ i₁) 0 := hi₁_ord
  have hM_le : ∀ i : Fin d, M_ord ≤ analyticOrderAt (δ i) 0 := fun i =>
    Finset.inf'_le _ (Finset.mem_univ i)
  cases hM_case : M_ord with
  | top =>
      have hδ₀_top : analyticOrderAt (δ ⟨0, hd⟩) 0 = ⊤ := by
        have h := hM_le ⟨0, hd⟩
        rw [hM_case] at h
        exact top_le_iff.mp h
      have hδ₀_zero : ∀ᶠ τ in 𝓝 (0 : ℂ), δ ⟨0, hd⟩ τ = 0 :=
        analyticOrderAt_eq_top.mp hδ₀_top
      have hτ_ball : ∀ᶠ τ in 𝓝 (0 : ℂ), τ ∈ ball (0 : ℂ) δ_τ := ball_mem_nhds 0 hδ_pos
      have hR_tau : ∀ᶠ τ in 𝓝 (0 : ℂ),
          R (z (τ ^ N)) ∈ ball c ε ∧ P (z (τ ^ N)) (R (z (τ ^ N))) = 0 := by
        filter_upwards [hτ_ball, hδ₀_zero] with τ hτ hδ_0
        have heq : R (z (τ ^ N)) = r_branch ⟨0, hd⟩ τ := (sub_eq_zero.mp hδ_0).symm
        rw [heq]
        exact hr_zero τ hτ ⟨0, hd⟩
      rcases Metric.mem_nhds_iff.mp hR_tau with ⟨δ₂, hδ₂_pos, hδ₂_sub⟩
      have hR_s : ∀ᶠ s in 𝓝 (0 : ℂ), R (z s) ∈ ball c ε ∧ P (z s) (R (z s)) = 0 := by
        filter_upwards [ball_mem_nhds (0 : ℂ) (pow_pos hδ₂_pos N)] with s hs
        obtain ⟨τ, hτ_ball, hτ_pow⟩ := pow_nat_surj_nhds hN_pos hδ₂_pos s hs
        rw [← hτ_pow]
        exact hδ₂_sub hτ_ball
      have hYz_X : ∀ᶠ s in 𝓝 (0 : ℂ), A (z s) (R (z s)) ∈ X := by
        have hz_U : ∀ᶠ s in 𝓝 (0 : ℂ), z s ∈ U_z :=
          hz_an.continuousAt.preimage_mem_nhds (by rw [hz0]; exact hU.mem_nhds hz₀)
        filter_upwards [hz_U, hR_s] with s hzU ⟨hRs_ball, hRs_P⟩
        exact hAX (z s) hzU (R (z s)) hRs_ball hRs_P
      have hYz0 : A (z 0) (R (z 0)) = x := by rw [hz0, hR_at0, hAx]
      exact hX k hk (fun s => A (z s) (R (z s))) lam M_δ hYz_X hYz0 hlam_cont hlam0
        happrox hY_cdot_an
  | coe e₀ =>
      have he₀_pos : 1 ≤ e₀ := by
        by_contra h0
        have he₀0 : e₀ = 0 := by omega
        have hi₁_0 : analyticOrderAt (δ i₁) 0 = 0 := by rw [← hi₁_eq, hM_case, he₀0]; rfl
        rcases analyticOrderAt_eq_zero.mp hi₁_0 with hnot | hnz
        · exact hnot (hδ_an i₁)
        · exact hnz (hδ_at0 i₁)
      have hex_pair : ∃ i₂ : Fin d, analyticOrderAt (fun τ => δ i₁ τ - δ i₂ τ) 0 = (e₀ : ℕ∞) := by
        by_contra hnone
        push Not at hnone
        have hge_succ : ∀ i : Fin d,
            ((e₀ + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun τ => δ i₁ τ - δ i τ) 0 := by
          intro i
          have hi₁_e : (e₀ : ℕ∞) ≤ analyticOrderAt (δ i₁) 0 := by rw [← hi₁_eq, hM_case]
          have hi_e : (e₀ : ℕ∞) ≤ analyticOrderAt (δ i) 0 := by
            have h := hM_le i; rw [hM_case] at h; exact h
          have hsub_ge : (e₀ : ℕ∞) ≤ analyticOrderAt (fun τ => δ i₁ τ - δ i τ) 0 :=
            (le_min hi₁_e hi_e).trans le_analyticOrderAt_sub
          have hne_i := hnone i
          have hlt : (e₀ : ℕ∞) < analyticOrderAt (fun τ => δ i₁ τ - δ i τ) 0 :=
            lt_of_le_of_ne hsub_ge hne_i.symm
          simpa [Nat.cast_add, Nat.cast_one] using Order.add_one_le_of_lt hlt
        have hsum_ge : ∀ s : Finset (Fin d),
            ((e₀ + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun τ => ∑ i ∈ s, (δ i₁ τ - δ i τ)) 0 := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
              have hfn : (fun τ => ∑ i ∈ insert a s, (δ i₁ τ - δ i τ)) =
                  (fun τ => δ i₁ τ - δ a τ) + fun τ => ∑ i ∈ s, (δ i₁ τ - δ i τ) := by
                ext τ; exact Finset.sum_insert ha
              rw [hfn]
              exact (le_min (hge_succ a) ih).trans le_analyticOrderAt_add
        have hsum_ev : (fun τ => ∑ i : Fin d, (δ i₁ τ - δ i τ)) =ᶠ[𝓝 (0 : ℂ)]
            fun τ => (d : ℂ) * δ i₁ τ := by
          filter_upwards [ball_mem_nhds 0 hδ_pos] with τ hτ
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
            hδ_sum τ hτ, sub_zero]
        have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hord_mul : analyticOrderAt (fun τ => (d : ℂ) * δ i₁ τ) 0 = (e₀ : ℕ∞) := by
          have hfn : (fun τ => (d : ℂ) * δ i₁ τ) = (fun _ => (d : ℂ)) * δ i₁ := rfl
          rw [hfn]
          classical
          rw [analyticOrderAt_const_mul (hδ_an i₁) (d : ℂ)]
          simp only [hd_ne, ↓reduceIte, ← hi₁_eq, hM_case]
        have hcontra := (hsum_ge Finset.univ).trans_eq ((analyticOrderAt_congr hsum_ev).trans hord_mul)
        have hnat : e₀ + 1 ≤ e₀ := Nat.cast_le.mp hcontra
        omega
      obtain ⟨i₂, hi₂_ord⟩ := hex_pair
      have hdiff_ord : analyticOrderAt (fun τ => r_branch i₁ τ - r_branch i₂ τ) 0 = (e₀ : ℕ∞) := by
        simpa [δ, sub_sub_sub_cancel_right] using hi₂_ord
      have hδ_le_branch : ∀ i : Fin d, ∃ C_i : ℝ, 0 ≤ C_i ∧ ∀ᶠ τ in 𝓝 (0 : ℂ),
          ‖r_branch i τ - R (z (τ ^ N))‖ ≤ C_i * ‖τ‖ ^ e₀ := by
        intro i
        have hge : (e₀ : ℕ∞) ≤ analyticOrderAt (δ i) 0 := by
          have h := hM_le i; rw [hM_case] at h; exact h
        exact analyticAt_norm_bound_of_le_order (hδ_an i) hge
      let q : ℕ := min (N * k) e₀
      have hq_pos : 1 ≤ q := by
        have hNk : 1 ≤ N * k := Nat.mul_pos hN_pos hk
        exact le_min hNk he₀_pos
      have hq_le_Nk : q ≤ N * k := min_le_left _ _
      have hq_le_e : q ≤ e₀ := min_le_right _ _
      have hbranch_order : ∀ i : Fin d,
          ((2 * q : ℕ) : ℕ∞) ≤
            analyticOrderAt (fun τ => cdotC η (fun idx => A (z (τ ^ N)) (r_branch i τ) idx - x idx)) 0 := by
        intro i
        let arc_i : ℂ → (Fin n → ℂ) := fun τ => A (z (τ ^ N)) (r_branch i τ)
        let lam_i : ℂ → ℂ := fun τ => lam (τ ^ N)
        have harc_X : ∀ᶠ τ in 𝓝 (0 : ℂ), arc_i τ ∈ X := by
          filter_upwards [ball_mem_nhds 0 hδ_pos] with τ hτ
          exact hAX (z (τ ^ N)) (hz_pow_U τ hτ) (r_branch i τ) (hr_zero τ hτ i).1 (hr_zero τ hτ i).2
        have harc0 : arc_i 0 = x := by
          dsimp [arc_i]; rw [hr0 i, hz_pow0, hAx]
        have hlam_i_cont : ContinuousAt lam_i 0 := by
          have h0 : ContinuousAt lam ((0 : ℂ) ^ N) := by rw [hpow0]; exact hlam_cont
          exact continuousAt_comp_pow h0
        have hlam_i0 : lam_i 0 = 0 := by dsimp [lam_i]; rw [hpow0, hlam0]
        have hr_i_an : AnalyticAt ℂ (r_branch i) 0 := hr_an i 0 (mem_ball_self hδ_pos)
        obtain ⟨C_lip, hC_lip_nn, hlip⟩ :=
          local_lipschitz_uncurry_r hA hz₀ (hcl (ball_subset_closedBall hr₀_mem))
            hz_pow_an.continuousAt hz_pow0 hr_i_an.continuousAt (hr0 i)
            hR_pow_an.continuousAt (by rw [hz_pow0, hR_at0])
        obtain ⟨C_i, hC_i_nn, hδ_i_bd⟩ := hδ_le_branch i
        have happrox_pow : ∀ᶠ τ in 𝓝 (0 : ℂ),
            normSqC (fun idx => A (z (τ ^ N)) (R (z (τ ^ N))) idx - x idx - lam_i τ * η idx) ≤
              M_δ * ‖τ ^ N‖ ^ (2 * k) := by
          have hpull := (continuous_pow N).continuousAt.preimage_mem_nhds (by rw [hpow0]; exact happrox)
          filter_upwards [hpull] with τ hτ
          exact hτ
        have htau_le_one : ∀ᶠ τ in 𝓝 (0 : ℂ), ‖τ‖ ≤ (1 : ℝ) := by
          filter_upwards [ball_mem_nhds (0 : ℂ) zero_lt_one] with τ hτ
          rw [Metric.mem_ball, dist_zero_right] at hτ
          exact hτ.le
        let M_i : ℝ := 2 * ((n : ℝ) * (C_lip * C_i) ^ 2) + 2 * max M_δ 0
        have happrox_i : ∀ᶠ τ in 𝓝 (0 : ℂ),
            normSqC (fun idx => arc_i τ idx - x idx - lam_i τ * η idx) ≤ M_i * ‖τ‖ ^ (2 * q) := by
          filter_upwards [hlip, hδ_i_bd, happrox_pow, htau_le_one] with τ hτ_lip hτ_δ hτ_ap hτ1
          have hsplit_vec :
              (fun idx => arc_i τ idx - x idx - lam_i τ * η idx) =
                fun idx => (A (z (τ ^ N)) (r_branch i τ) idx - A (z (τ ^ N)) (R (z (τ ^ N))) idx) +
                  (A (z (τ ^ N)) (R (z (τ ^ N))) idx - x idx - lam_i τ * η idx) := by
            ext idx; ring
          rw [hsplit_vec]
          have h1 : ∀ idx : Fin n,
              ‖A (z (τ ^ N)) (r_branch i τ) idx - A (z (τ ^ N)) (R (z (τ ^ N))) idx‖ ≤
                (C_lip * C_i) * ‖τ‖ ^ q := by
            intro idx
            have hpow_q : ‖τ‖ ^ e₀ ≤ ‖τ‖ ^ q := pow_le_pow_of_le_one (norm_nonneg τ) hτ1 hq_le_e
            calc
              ‖A (z (τ ^ N)) (r_branch i τ) idx - A (z (τ ^ N)) (R (z (τ ^ N))) idx‖
                  ≤ C_lip * ‖r_branch i τ - R (z (τ ^ N))‖ := hτ_lip idx
              _ ≤ C_lip * (C_i * ‖τ‖ ^ e₀) := mul_le_mul_of_nonneg_left hτ_δ hC_lip_nn
              _ ≤ C_lip * (C_i * ‖τ‖ ^ q) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_q hC_i_nn) hC_lip_nn
              _ = (C_lip * C_i) * ‖τ‖ ^ q := by ring
          have hns1 : normSqC (fun idx => A (z (τ ^ N)) (r_branch i τ) idx -
                A (z (τ ^ N)) (R (z (τ ^ N))) idx) ≤
              (n : ℝ) * (C_lip * C_i) ^ 2 * ‖τ‖ ^ (2 * q) := by
            have hle := normSqC_le_of_norm_le (mul_nonneg hC_lip_nn hC_i_nn)
              (pow_nonneg (norm_nonneg τ) q) h1
            have hsq : (‖τ‖ ^ q) ^ 2 = ‖τ‖ ^ (2 * q) := by rw [← pow_mul]; ring_nf
            rwa [hsq] at hle
          have hns2 : normSqC (fun idx => A (z (τ ^ N)) (R (z (τ ^ N))) idx - x idx - lam_i τ * η idx) ≤
              max M_δ 0 * ‖τ‖ ^ (2 * q) := by
            have hpow_2q : ‖τ ^ N‖ ^ (2 * k) ≤ ‖τ‖ ^ (2 * q) := by
              rw [norm_pow, ← pow_mul, show N * (2 * k) = 2 * (N * k) by ring]
              exact pow_le_pow_of_le_one (norm_nonneg τ) hτ1 (by omega)
            calc
              normSqC (fun idx => A (z (τ ^ N)) (R (z (τ ^ N))) idx - x idx - lam_i τ * η idx)
                  ≤ M_δ * ‖τ ^ N‖ ^ (2 * k) := hτ_ap
              _ ≤ max M_δ 0 * ‖τ ^ N‖ ^ (2 * k) :=
                    mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (norm_nonneg _) _)
              _ ≤ max M_δ 0 * ‖τ‖ ^ (2 * q) :=
                    mul_le_mul_of_nonneg_left hpow_2q (le_max_right _ _)
          have hadd := normSqC_add_le
            (fun idx => A (z (τ ^ N)) (r_branch i τ) idx - A (z (τ ^ N)) (R (z (τ ^ N))) idx)
            (fun idx => A (z (τ ^ N)) (R (z (τ ^ N))) idx - x idx - lam_i τ * η idx)
          calc
            normSqC (fun idx => (A (z (τ ^ N)) (r_branch i τ) idx - A (z (τ ^ N)) (R (z (τ ^ N))) idx) +
                (A (z (τ ^ N)) (R (z (τ ^ N))) idx - x idx - lam_i τ * η idx))
                ≤ 2 * normSqC (fun idx => A (z (τ ^ N)) (r_branch i τ) idx -
                    A (z (τ ^ N)) (R (z (τ ^ N))) idx) +
                  2 * normSqC (fun idx => A (z (τ ^ N)) (R (z (τ ^ N))) idx - x idx - lam_i τ * η idx) :=
                    hadd
            _ ≤ 2 * ((n : ℝ) * (C_lip * C_i) ^ 2 * ‖τ‖ ^ (2 * q)) +
                  2 * (max M_δ 0 * ‖τ‖ ^ (2 * q)) := by linarith
            _ = M_i * ‖τ‖ ^ (2 * q) := by dsimp [M_i]; ring
        have harc_cdot_an : AnalyticAt ℂ (fun τ => cdotC η (fun idx => arc_i τ idx - x idx)) 0 := by
          refine analyticAt_cdotC η fun idx => ?_
          have h0 : AnalyticAt ℂ (fun p : (Fin m → ℂ) × ℂ => A p.1 p.2 idx)
              (z ((0 : ℂ) ^ N), r_branch i 0) := by
            rw [hz_pow0, hr0 i]
            exact hA idx (z₀, r₀) ⟨hz₀, hcl (ball_subset_closedBall hr₀_mem)⟩
          exact (analyticAt_comp_prod h0 hz_pow_an hr_i_an).sub analyticAt_const
        exact hX q hq_pos arc_i lam_i M_i harc_X harc0 hlam_i_cont hlam_i0 happrox_i harc_cdot_an
      have hdiff_ge : ((2 * q : ℕ) : ℕ∞) ≤
          analyticOrderAt
            (fun τ => cdotC η (fun idx => A (z (τ ^ N)) (r_branch i₁ τ) idx - x idx) -
              cdotC η (fun idx => A (z (τ ^ N)) (r_branch i₂ τ) idx - x idx)) 0 :=
        (le_min (hbranch_order i₁) (hbranch_order i₂)).trans le_analyticOrderAt_sub
      have hdiff_le : analyticOrderAt
            (fun τ => cdotC η (fun idx => A (z (τ ^ N)) (r_branch i₁ τ) idx - x idx) -
              cdotC η (fun idx => A (z (τ ^ N)) (r_branch i₂ τ) idx - x idx)) 0 ≤ (e₀ : ℕ∞) :=
        cdotC_diff_order_le_of_deriv_ne hA hz₀ (hcl (ball_subset_closedBall hr₀_mem)) x η htransv
          hz_pow_an hz_pow0 (hr_an i₁ 0 (mem_ball_self hδ_pos)) (hr0 i₁)
          (hr_an i₂ 0 (mem_ball_self hδ_pos)) (hr0 i₂) hdiff_ord
      have hq_nat : 2 * q ≤ e₀ := Nat.cast_le.mp (hdiff_ge.trans hdiff_le)
      have hNk_le_e : 2 * (N * k) ≤ e₀ := by
        dsimp [q] at hq_nat
        omega
      have hq_eq : q = N * k := min_eq_left (by omega)
      have hcomp_R : ((2 * N * k : ℕ) : ℕ∞) ≤
          analyticOrderAt (fun τ => cdotC η (fun idx => A (z (τ ^ N)) (R (z (τ ^ N))) idx - x idx)) 0 := by
        let f₁ : ℂ → ℂ := fun τ => cdotC η (fun idx => A (z (τ ^ N)) (r_branch i₁ τ) idx - x idx)
        let f₂ : ℂ → ℂ := fun τ =>
          cdotC η (fun idx => A (z (τ ^ N)) (r_branch i₁ τ) idx - x idx) -
          cdotC η (fun idx => A (z (τ ^ N)) (R (z (τ ^ N))) idx - x idx)
        have hf₁_ge : ((2 * N * k : ℕ) : ℕ∞) ≤ analyticOrderAt f₁ 0 := by
          have h := hbranch_order i₁
          rw [hq_eq] at h
          simpa [f₁, mul_assoc] using h
        have hf₂_an : AnalyticAt ℂ f₂ 0 := by
          have hA1 : AnalyticAt ℂ f₁ 0 := by
            refine analyticAt_cdotC η fun idx => ?_
            have h0 : AnalyticAt ℂ (fun p : (Fin m → ℂ) × ℂ => A p.1 p.2 idx)
                (z ((0 : ℂ) ^ N), r_branch i₁ 0) := by
              rw [hz_pow0, hr0 i₁]
              exact hA idx (z₀, r₀) ⟨hz₀, hcl (ball_subset_closedBall hr₀_mem)⟩
            exact (analyticAt_comp_prod h0 hz_pow_an (hr_an i₁ 0 (mem_ball_self hδ_pos))).sub
              analyticAt_const
          have hA2 : AnalyticAt ℂ
              (fun τ => cdotC η (fun idx => A (z (τ ^ N)) (R (z (τ ^ N))) idx - x idx)) 0 :=
            analyticAt_comp_pow (by rw [hpow0]; exact hY_cdot_an)
          exact hA1.sub hA2
        obtain ⟨C_lip, hC_lip_nn, hlip⟩ :=
          local_lipschitz_uncurry_r hA hz₀ (hcl (ball_subset_closedBall hr₀_mem))
            hz_pow_an.continuousAt hz_pow0
            (hr_an i₁ 0 (mem_ball_self hδ_pos)).continuousAt (hr0 i₁)
            hR_pow_an.continuousAt (by rw [hz_pow0, hR_at0])
        obtain ⟨C₁, hC₁_nn, hδ₁_bd⟩ := hδ_le_branch i₁
        have htau_le_one : ∀ᶠ τ in 𝓝 (0 : ℂ), ‖τ‖ ≤ (1 : ℝ) := by
          filter_upwards [ball_mem_nhds (0 : ℂ) zero_lt_one] with τ hτ
          rw [Metric.mem_ball, dist_zero_right] at hτ
          exact hτ.le
        let C_η : ℝ := ∑ idx : Fin n, ‖η idx‖
        have hf₂_bd : ∀ᶠ τ in 𝓝 (0 : ℂ), ‖f₂ τ‖ ≤ (C_η * C_lip * C₁) * ‖τ‖ ^ (2 * N * k) := by
          filter_upwards [hlip, hδ₁_bd, htau_le_one] with τ hτ_lip hτ_δ hτ1
          have hf₂_eq : f₂ τ =
              ∑ idx : Fin n, η idx *
                (A (z (τ ^ N)) (r_branch i₁ τ) idx - A (z (τ ^ N)) (R (z (τ ^ N))) idx) := by
            dsimp [f₂, cdotC]
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun idx _ => by ring
          rw [hf₂_eq]
          have hpow_le : ‖τ‖ ^ e₀ ≤ ‖τ‖ ^ (2 * N * k) := by
            rw [show 2 * N * k = 2 * (N * k) by ring]
            exact pow_le_pow_of_le_one (norm_nonneg τ) hτ1 (by omega)
          calc
            ‖∑ idx : Fin n, η idx *
                (A (z (τ ^ N)) (r_branch i₁ τ) idx - A (z (τ ^ N)) (R (z (τ ^ N))) idx)‖
                ≤ ∑ idx : Fin n, ‖η idx *
                    (A (z (τ ^ N)) (r_branch i₁ τ) idx - A (z (τ ^ N)) (R (z (τ ^ N))) idx)‖ :=
                  norm_sum_le _ _
            _ = ∑ idx : Fin n, ‖η idx‖ *
                  ‖A (z (τ ^ N)) (r_branch i₁ τ) idx - A (z (τ ^ N)) (R (z (τ ^ N))) idx‖ := by
                refine Finset.sum_congr rfl fun idx _ => norm_mul _ _
            _ ≤ ∑ idx : Fin n, ‖η idx‖ * (C_lip * (C₁ * ‖τ‖ ^ (2 * N * k))) := by
                refine Finset.sum_le_sum fun idx _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
                calc
                  ‖A (z (τ ^ N)) (r_branch i₁ τ) idx - A (z (τ ^ N)) (R (z (τ ^ N))) idx‖
                      ≤ C_lip * ‖r_branch i₁ τ - R (z (τ ^ N))‖ := hτ_lip idx
                  _ ≤ C_lip * (C₁ * ‖τ‖ ^ e₀) := mul_le_mul_of_nonneg_left hτ_δ hC_lip_nn
                  _ ≤ C_lip * (C₁ * ‖τ‖ ^ (2 * N * k)) :=
                        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le hC₁_nn) hC_lip_nn
            _ = (C_η * C_lip * C₁) * ‖τ‖ ^ (2 * N * k) := by
                rw [← Finset.sum_mul]; dsimp [C_η]; ring
        have hf₂_ge : ((2 * N * k : ℕ) : ℕ∞) ≤ analyticOrderAt f₂ 0 :=
          le_order_of_norm_bound hf₂_an hf₂_bd
        have hsub_eq : (fun τ => cdotC η (fun idx => A (z (τ ^ N)) (R (z (τ ^ N))) idx - x idx)) =
            f₁ - f₂ := by
          ext τ; dsimp [f₁, f₂]; ring
        rw [hsub_eq]
        exact (le_min hf₁_ge hf₂_ge).trans le_analyticOrderAt_sub
      exact order_comp_pow hN_pos hY_cdot_an hcomp_R

/-- Convenience wrapper for `lemma_roots_contact_order` using Section 2's
`rho (x - a)` disc minimality and `¬ IsRealRay (x - a)` directly. -/
theorem lemma_roots_contact_order_of_disc_min {m n d : ℕ}
    {X : Set (Fin n → ℂ)} {x a : Fin n → ℂ}
    (hmin : ∀ y ∈ X, rho (x - a) ≤ rho (y - a))
    (hw : ¬ IsRealRay (x - a))
    {U_z : Set (Fin m → ℂ)} {W : Set ℂ}
    {P : (Fin m → ℂ) → ℂ → ℂ} {A : (Fin m → ℂ) → ℂ → (Fin n → ℂ)} {c : ℂ} {ε : ℝ}
    (hU : IsOpen U_z) (hU_conn : IsPreconnected U_z) (hW : IsOpen W)
    (hP : AnalyticOnNhd ℂ (Function.uncurry P) (U_z ×ˢ W))
    (hA : ∀ idx : Fin n, AnalyticOnNhd ℂ (fun p : (Fin m → ℂ) × ℂ => A p.1 p.2 idx) (U_z ×ˢ W))
    (hε : 0 < ε) (hcl : closedBall c ε ⊆ W)
    (hP_sph : ∀ z ∈ U_z, ∀ r ∈ sphere c ε, P z r ≠ 0)
    (hAX : ∀ z ∈ U_z, ∀ r ∈ ball c ε, P z r = 0 → A z r ∈ X)
    {z₀ : Fin m → ℂ} (hz₀ : z₀ ∈ U_z) {r₀ : ℂ}
    (hr₀_mem : r₀ ∈ ball c ε)
    (hr₀_uniq : ∀ r ∈ ball c ε, P z₀ r = 0 → r = r₀)
    (hAx : A z₀ r₀ = x)
    (htransv : cdotC (eta_fn (x - a)) (fun idx => deriv (fun r => A z₀ r idx) r₀) ≠ 0)
    (hd : 1 ≤ d) (hcnt : rootCount P c ε z₀ = (d : ℂ))
    {z : ℂ → Fin m → ℂ} (hz_an : AnalyticAt ℂ z 0) (hz0 : z 0 = z₀)
    {k : ℕ} (hk : 1 ≤ k) {lam : ℂ → ℂ} {M_δ : ℝ}
    (hlam_cont : ContinuousAt lam 0) (hlam0 : lam 0 = 0)
    (happrox : ∀ᶠ s in 𝓝 (0 : ℂ),
      normSqC (fun idx => A (z s) (rootMean P c ε d (z s)) idx - x idx - lam s * eta_fn (x - a) idx) ≤
        M_δ * ‖s‖ ^ (2 * k)) :
    ((2 * k : ℕ) : ℕ∞) ≤
      analyticOrderAt
        (fun s => cdotC (eta_fn (x - a))
          (fun idx => A (z s) (rootMean P c ε d (z s)) idx - x idx)) 0 :=
  lemma_roots_contact_order (hasContactOrder_of_disc_min hmin hw)
    hU hU_conn hW hP hA hε hcl hP_sph hAX hz₀ hr₀_mem hr₀_uniq hAx htransv hd hcnt
    hz_an hz0 hk hlam_cont hlam0 happrox

/-- **Lemma 4.1 (`lem:roots`), Part 2 (Line-Germ Membership)**:
if the `O(|s|^{2k})` approximation of `Y(z(s)) := A(z(s), rootMean P c ε d (z(s)))` to
`x + λ(s) η` holds along an analytic curve `z(s)` for *every* `k ≥ 1`, then every Puiseux
branch agrees with `R(z(s))` near `s = 0` and hence `A(z(s), rootMean P c ε d (z(s))) ∈ X`
on a neighborhood of `s = 0`. -/
theorem lemma_roots_line_germ {m n d : ℕ}
    {X : Set (Fin n → ℂ)} {x η : Fin n → ℂ} (hX : HasContactOrder X x η)
    {U_z : Set (Fin m → ℂ)} {W : Set ℂ}
    {P : (Fin m → ℂ) → ℂ → ℂ} {A : (Fin m → ℂ) → ℂ → (Fin n → ℂ)} {c : ℂ} {ε : ℝ}
    (hU : IsOpen U_z) (hU_conn : IsPreconnected U_z) (hW : IsOpen W)
    (hP : AnalyticOnNhd ℂ (Function.uncurry P) (U_z ×ˢ W))
    (hA : ∀ idx : Fin n, AnalyticOnNhd ℂ (fun p : (Fin m → ℂ) × ℂ => A p.1 p.2 idx) (U_z ×ˢ W))
    (hε : 0 < ε) (hcl : closedBall c ε ⊆ W)
    (hP_sph : ∀ z ∈ U_z, ∀ r ∈ sphere c ε, P z r ≠ 0)
    (hAX : ∀ z ∈ U_z, ∀ r ∈ ball c ε, P z r = 0 → A z r ∈ X)
    {z₀ : Fin m → ℂ} (hz₀ : z₀ ∈ U_z) {r₀ : ℂ}
    (hr₀_mem : r₀ ∈ ball c ε)
    (hr₀_uniq : ∀ r ∈ ball c ε, P z₀ r = 0 → r = r₀)
    (hAx : A z₀ r₀ = x)
    (htransv : cdotC η (fun idx => deriv (fun r => A z₀ r idx) r₀) ≠ 0)
    (hd : 1 ≤ d) (hcnt : rootCount P c ε z₀ = (d : ℂ))
    {z : ℂ → Fin m → ℂ} (hz_an : AnalyticAt ℂ z 0) (hz0 : z 0 = z₀)
    (h_all_k : ∀ k : ℕ, 1 ≤ k → ∃ (lam : ℂ → ℂ) (M_δ : ℝ),
      ContinuousAt lam 0 ∧ lam 0 = 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ),
        normSqC (fun idx => A (z s) (rootMean P c ε d (z s)) idx - x idx - lam s * η idx) ≤
          M_δ * ‖s‖ ^ (2 * k)) :
    ∀ᶠ s in 𝓝 (0 : ℂ), A (z s) (rootMean P c ε d (z s)) ∈ X := by
  let R : (Fin m → ℂ) → ℂ := rootMean P c ε d
  have hR_an_U : AnalyticOnNhd ℂ R U_z :=
    analyticOnNhd_rootMean hU hW hP hε hcl hP_sph d
  have hR_at0 : R z₀ = r₀ :=
    (rootMean_eq_of_unique_zero hW hP hε hcl hP_sph hz₀ hr₀_uniq hd hcnt).1
  obtain ⟨N, δ_τ, r_branch, hN_pos, hδ_pos, hz_pow_U, hr_an, hr0, hr_zero, hr_sum⟩ :=
    puiseux_root_branches_along_arc hU hU_conn hW hP hε hcl hP_sph hz₀ hr₀_uniq hd hcnt hz_an hz0
  have hpow0 : (0 : ℂ) ^ N = 0 := zero_pow (by omega)
  have hz_pow_an : AnalyticAt ℂ (fun τ => z (τ ^ N)) 0 :=
    analyticAt_comp_pow_vec (by rw [hpow0]; exact hz_an)
  have hz_pow0 : z ((0 : ℂ) ^ N) = z₀ := by rw [hpow0, hz0]
  let δ : Fin d → ℂ → ℂ := fun i τ => r_branch i τ - R (z (τ ^ N))
  have hR_pow_an : AnalyticAt ℂ (fun τ => R (z (τ ^ N))) 0 :=
    analyticAt_comp' R (fun τ => z (τ ^ N)) (by rw [hz_pow0]; exact hR_an_U z₀ hz₀) hz_pow_an
  have hδ_an : ∀ i : Fin d, AnalyticAt ℂ (δ i) 0 := fun i =>
    (hr_an i 0 (mem_ball_self hδ_pos)).sub hR_pow_an
  have hδ_at0 : ∀ i : Fin d, δ i 0 = 0 := fun i => by
    dsimp [δ]; rw [hr0 i, hz_pow0, hR_at0, sub_self]
  have hδ_sum : ∀ τ ∈ ball (0 : ℂ) δ_τ, ∑ i : Fin d, δ i τ = 0 := by
    intro τ hτ
    dsimp [δ]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      hr_sum τ hτ, sub_self]
  let i_ne : Finset (Fin d) := Finset.univ
  have hne : i_ne.Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  let M_ord : ℕ∞ := i_ne.inf' hne (fun i => analyticOrderAt (δ i) 0)
  obtain ⟨i₁, _, hi₁_ord⟩ := Finset.exists_mem_eq_inf' hne (fun i => analyticOrderAt (δ i) 0)
  have hi₁_eq : M_ord = analyticOrderAt (δ i₁) 0 := hi₁_ord
  have hM_le : ∀ i : Fin d, M_ord ≤ analyticOrderAt (δ i) 0 := fun i =>
    Finset.inf'_le _ (Finset.mem_univ i)
  cases hM_case : M_ord with
  | top =>
      have hδ₀_top : analyticOrderAt (δ ⟨0, hd⟩) 0 = ⊤ := by
        have h := hM_le ⟨0, hd⟩
        rw [hM_case] at h
        exact top_le_iff.mp h
      have hδ₀_zero : ∀ᶠ τ in 𝓝 (0 : ℂ), δ ⟨0, hd⟩ τ = 0 :=
        analyticOrderAt_eq_top.mp hδ₀_top
      have hR_tau : ∀ᶠ τ in 𝓝 (0 : ℂ),
          R (z (τ ^ N)) ∈ ball c ε ∧ P (z (τ ^ N)) (R (z (τ ^ N))) = 0 := by
        filter_upwards [ball_mem_nhds 0 hδ_pos, hδ₀_zero] with τ hτ hδ_0
        have heq : R (z (τ ^ N)) = r_branch ⟨0, hd⟩ τ := (sub_eq_zero.mp hδ_0).symm
        rw [heq]
        exact hr_zero τ hτ ⟨0, hd⟩
      rcases Metric.mem_nhds_iff.mp hR_tau with ⟨δ₂, hδ₂_pos, hδ₂_sub⟩
      have hR_s : ∀ᶠ s in 𝓝 (0 : ℂ), R (z s) ∈ ball c ε ∧ P (z s) (R (z s)) = 0 := by
        filter_upwards [ball_mem_nhds (0 : ℂ) (pow_pos hδ₂_pos N)] with s hs
        obtain ⟨τ, hτ_ball, hτ_pow⟩ := pow_nat_surj_nhds hN_pos hδ₂_pos s hs
        rw [← hτ_pow]
        exact hδ₂_sub hτ_ball
      have hz_U : ∀ᶠ s in 𝓝 (0 : ℂ), z s ∈ U_z :=
        hz_an.continuousAt.preimage_mem_nhds (by rw [hz0]; exact hU.mem_nhds hz₀)
      filter_upwards [hz_U, hR_s] with s hzU ⟨hRs_ball, hRs_P⟩
      exact hAX (z s) hzU (R (z s)) hRs_ball hRs_P
  | coe e₀ =>
      exfalso
      have he₀_pos : 1 ≤ e₀ := by
        by_contra h0
        have he₀0 : e₀ = 0 := by omega
        have hi₁_0 : analyticOrderAt (δ i₁) 0 = 0 := by rw [← hi₁_eq, hM_case, he₀0]; rfl
        rcases analyticOrderAt_eq_zero.mp hi₁_0 with hnot | hnz
        · exact hnot (hδ_an i₁)
        · exact hnz (hδ_at0 i₁)
      have hex_pair : ∃ i₂ : Fin d, analyticOrderAt (fun τ => δ i₁ τ - δ i₂ τ) 0 = (e₀ : ℕ∞) := by
        by_contra hnone
        push Not at hnone
        have hge_succ : ∀ i : Fin d,
            ((e₀ + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun τ => δ i₁ τ - δ i τ) 0 := by
          intro i
          have hi₁_e : (e₀ : ℕ∞) ≤ analyticOrderAt (δ i₁) 0 := by rw [← hi₁_eq, hM_case]
          have hi_e : (e₀ : ℕ∞) ≤ analyticOrderAt (δ i) 0 := by
            have h := hM_le i; rw [hM_case] at h; exact h
          have hsub_ge : (e₀ : ℕ∞) ≤ analyticOrderAt (fun τ => δ i₁ τ - δ i τ) 0 :=
            (le_min hi₁_e hi_e).trans le_analyticOrderAt_sub
          have hne_i := hnone i
          have hlt : (e₀ : ℕ∞) < analyticOrderAt (fun τ => δ i₁ τ - δ i τ) 0 :=
            lt_of_le_of_ne hsub_ge hne_i.symm
          simpa [Nat.cast_add, Nat.cast_one] using Order.add_one_le_of_lt hlt
        have hsum_ge : ∀ s : Finset (Fin d),
            ((e₀ + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun τ => ∑ i ∈ s, (δ i₁ τ - δ i τ)) 0 := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
              have hfn : (fun τ => ∑ i ∈ insert a s, (δ i₁ τ - δ i τ)) =
                  (fun τ => δ i₁ τ - δ a τ) + fun τ => ∑ i ∈ s, (δ i₁ τ - δ i τ) := by
                ext τ; exact Finset.sum_insert ha
              rw [hfn]
              exact (le_min (hge_succ a) ih).trans le_analyticOrderAt_add
        have hsum_ev : (fun τ => ∑ i : Fin d, (δ i₁ τ - δ i τ)) =ᶠ[𝓝 (0 : ℂ)]
            fun τ => (d : ℂ) * δ i₁ τ := by
          filter_upwards [ball_mem_nhds 0 hδ_pos] with τ hτ
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
            hδ_sum τ hτ, sub_zero]
        have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hord_mul : analyticOrderAt (fun τ => (d : ℂ) * δ i₁ τ) 0 = (e₀ : ℕ∞) := by
          have hfn : (fun τ => (d : ℂ) * δ i₁ τ) = (fun _ => (d : ℂ)) * δ i₁ := rfl
          rw [hfn]
          classical
          rw [analyticOrderAt_const_mul (hδ_an i₁) (d : ℂ)]
          simp only [hd_ne, ↓reduceIte, ← hi₁_eq, hM_case]
        have hcontra := (hsum_ge Finset.univ).trans_eq ((analyticOrderAt_congr hsum_ev).trans hord_mul)
        have hnat : e₀ + 1 ≤ e₀ := Nat.cast_le.mp hcontra
        omega
      obtain ⟨i₂, hi₂_ord⟩ := hex_pair
      have hdiff_ord : analyticOrderAt (fun τ => r_branch i₁ τ - r_branch i₂ τ) 0 = (e₀ : ℕ∞) := by
        simpa [δ, sub_sub_sub_cancel_right] using hi₂_ord
      have hδ_le_branch : ∀ i : Fin d, ∃ C_i : ℝ, 0 ≤ C_i ∧ ∀ᶠ τ in 𝓝 (0 : ℂ),
          ‖r_branch i τ - R (z (τ ^ N))‖ ≤ C_i * ‖τ‖ ^ e₀ := by
        intro i
        have hge : (e₀ : ℕ∞) ≤ analyticOrderAt (δ i) 0 := by
          have h := hM_le i; rw [hM_case] at h; exact h
        exact analyticAt_norm_bound_of_le_order (hδ_an i) hge
      let k : ℕ := e₀ + 1
      have hk : 1 ≤ k := by omega
      obtain ⟨lam, M_δ, hlam_cont, hlam0, happrox⟩ := h_all_k k hk
      let q : ℕ := min (N * k) e₀
      have hq_pos : 1 ≤ q := le_min (Nat.mul_pos hN_pos hk) he₀_pos
      have hq_le_e : q ≤ e₀ := min_le_right _ _
      have hbranch_order : ∀ i : Fin d,
          ((2 * q : ℕ) : ℕ∞) ≤
            analyticOrderAt (fun τ => cdotC η (fun idx => A (z (τ ^ N)) (r_branch i τ) idx - x idx)) 0 := by
        intro i
        let arc_i : ℂ → (Fin n → ℂ) := fun τ => A (z (τ ^ N)) (r_branch i τ)
        let lam_i : ℂ → ℂ := fun τ => lam (τ ^ N)
        have harc_X : ∀ᶠ τ in 𝓝 (0 : ℂ), arc_i τ ∈ X := by
          filter_upwards [ball_mem_nhds 0 hδ_pos] with τ hτ
          exact hAX (z (τ ^ N)) (hz_pow_U τ hτ) (r_branch i τ) (hr_zero τ hτ i).1 (hr_zero τ hτ i).2
        have harc0 : arc_i 0 = x := by dsimp [arc_i]; rw [hr0 i, hz_pow0, hAx]
        have hlam_i_cont : ContinuousAt lam_i 0 := by
          have h0 : ContinuousAt lam ((0 : ℂ) ^ N) := by rw [hpow0]; exact hlam_cont
          exact continuousAt_comp_pow h0
        have hlam_i0 : lam_i 0 = 0 := by dsimp [lam_i]; rw [hpow0, hlam0]
        have hr_i_an : AnalyticAt ℂ (r_branch i) 0 := hr_an i 0 (mem_ball_self hδ_pos)
        obtain ⟨C_lip, hC_lip_nn, hlip⟩ :=
          local_lipschitz_uncurry_r hA hz₀ (hcl (ball_subset_closedBall hr₀_mem))
            hz_pow_an.continuousAt hz_pow0 hr_i_an.continuousAt (hr0 i)
            hR_pow_an.continuousAt (by rw [hz_pow0, hR_at0])
        obtain ⟨C_i, hC_i_nn, hδ_i_bd⟩ := hδ_le_branch i
        have happrox_pow : ∀ᶠ τ in 𝓝 (0 : ℂ),
            normSqC (fun idx => A (z (τ ^ N)) (R (z (τ ^ N))) idx - x idx - lam_i τ * η idx) ≤
              M_δ * ‖τ ^ N‖ ^ (2 * k) := by
          have hpull := (continuous_pow N).continuousAt.preimage_mem_nhds (by rw [hpow0]; exact happrox)
          filter_upwards [hpull] with τ hτ
          exact hτ
        have htau_le_one : ∀ᶠ τ in 𝓝 (0 : ℂ), ‖τ‖ ≤ (1 : ℝ) := by
          filter_upwards [ball_mem_nhds (0 : ℂ) zero_lt_one] with τ hτ
          rw [Metric.mem_ball, dist_zero_right] at hτ
          exact hτ.le
        let M_i : ℝ := 2 * ((n : ℝ) * (C_lip * C_i) ^ 2) + 2 * max M_δ 0
        have happrox_i : ∀ᶠ τ in 𝓝 (0 : ℂ),
            normSqC (fun idx => arc_i τ idx - x idx - lam_i τ * η idx) ≤ M_i * ‖τ‖ ^ (2 * q) := by
          filter_upwards [hlip, hδ_i_bd, happrox_pow, htau_le_one] with τ hτ_lip hτ_δ hτ_ap hτ1
          have hsplit_vec :
              (fun idx => arc_i τ idx - x idx - lam_i τ * η idx) =
                fun idx => (A (z (τ ^ N)) (r_branch i τ) idx - A (z (τ ^ N)) (R (z (τ ^ N))) idx) +
                  (A (z (τ ^ N)) (R (z (τ ^ N))) idx - x idx - lam_i τ * η idx) := by
            ext idx; ring
          rw [hsplit_vec]
          have h1 : ∀ idx : Fin n,
              ‖A (z (τ ^ N)) (r_branch i τ) idx - A (z (τ ^ N)) (R (z (τ ^ N))) idx‖ ≤
                (C_lip * C_i) * ‖τ‖ ^ q := by
            intro idx
            have hpow_q : ‖τ‖ ^ e₀ ≤ ‖τ‖ ^ q := pow_le_pow_of_le_one (norm_nonneg τ) hτ1 hq_le_e
            calc
              ‖A (z (τ ^ N)) (r_branch i τ) idx - A (z (τ ^ N)) (R (z (τ ^ N))) idx‖
                  ≤ C_lip * ‖r_branch i τ - R (z (τ ^ N))‖ := hτ_lip idx
              _ ≤ C_lip * (C_i * ‖τ‖ ^ e₀) := mul_le_mul_of_nonneg_left hτ_δ hC_lip_nn
              _ ≤ C_lip * (C_i * ‖τ‖ ^ q) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_q hC_i_nn) hC_lip_nn
              _ = (C_lip * C_i) * ‖τ‖ ^ q := by ring
          have hns1 : normSqC (fun idx => A (z (τ ^ N)) (r_branch i τ) idx -
                A (z (τ ^ N)) (R (z (τ ^ N))) idx) ≤
              (n : ℝ) * (C_lip * C_i) ^ 2 * ‖τ‖ ^ (2 * q) := by
            have hle := normSqC_le_of_norm_le (mul_nonneg hC_lip_nn hC_i_nn)
              (pow_nonneg (norm_nonneg τ) q) h1
            have hsq : (‖τ‖ ^ q) ^ 2 = ‖τ‖ ^ (2 * q) := by rw [← pow_mul]; ring_nf
            rwa [hsq] at hle
          have hns2 : normSqC (fun idx => A (z (τ ^ N)) (R (z (τ ^ N))) idx - x idx - lam_i τ * η idx) ≤
              max M_δ 0 * ‖τ‖ ^ (2 * q) := by
            have hpow_2q : ‖τ ^ N‖ ^ (2 * k) ≤ ‖τ‖ ^ (2 * q) := by
              rw [norm_pow, ← pow_mul, show N * (2 * k) = 2 * (N * k) by ring]
              exact pow_le_pow_of_le_one (norm_nonneg τ) hτ1 (by omega)
            calc
              normSqC (fun idx => A (z (τ ^ N)) (R (z (τ ^ N))) idx - x idx - lam_i τ * η idx)
                  ≤ M_δ * ‖τ ^ N‖ ^ (2 * k) := hτ_ap
              _ ≤ max M_δ 0 * ‖τ ^ N‖ ^ (2 * k) :=
                    mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (norm_nonneg _) _)
              _ ≤ max M_δ 0 * ‖τ‖ ^ (2 * q) :=
                    mul_le_mul_of_nonneg_left hpow_2q (le_max_right _ _)
          have hadd := normSqC_add_le
            (fun idx => A (z (τ ^ N)) (r_branch i τ) idx - A (z (τ ^ N)) (R (z (τ ^ N))) idx)
            (fun idx => A (z (τ ^ N)) (R (z (τ ^ N))) idx - x idx - lam_i τ * η idx)
          calc
            normSqC (fun idx => (A (z (τ ^ N)) (r_branch i τ) idx - A (z (τ ^ N)) (R (z (τ ^ N))) idx) +
                (A (z (τ ^ N)) (R (z (τ ^ N))) idx - x idx - lam_i τ * η idx))
                ≤ 2 * normSqC (fun idx => A (z (τ ^ N)) (r_branch i τ) idx -
                    A (z (τ ^ N)) (R (z (τ ^ N))) idx) +
                  2 * normSqC (fun idx => A (z (τ ^ N)) (R (z (τ ^ N))) idx - x idx - lam_i τ * η idx) :=
                    hadd
            _ ≤ 2 * ((n : ℝ) * (C_lip * C_i) ^ 2 * ‖τ‖ ^ (2 * q)) +
                  2 * (max M_δ 0 * ‖τ‖ ^ (2 * q)) := by linarith
            _ = M_i * ‖τ‖ ^ (2 * q) := by dsimp [M_i]; ring
        have harc_cdot_an : AnalyticAt ℂ (fun τ => cdotC η (fun idx => arc_i τ idx - x idx)) 0 := by
          refine analyticAt_cdotC η fun idx => ?_
          have h0 : AnalyticAt ℂ (fun p : (Fin m → ℂ) × ℂ => A p.1 p.2 idx)
              (z ((0 : ℂ) ^ N), r_branch i 0) := by
            rw [hz_pow0, hr0 i]
            exact hA idx (z₀, r₀) ⟨hz₀, hcl (ball_subset_closedBall hr₀_mem)⟩
          exact (analyticAt_comp_prod h0 hz_pow_an hr_i_an).sub analyticAt_const
        exact hX q hq_pos arc_i lam_i M_i harc_X harc0 hlam_i_cont hlam_i0 happrox_i harc_cdot_an
      have hdiff_ge : ((2 * q : ℕ) : ℕ∞) ≤
          analyticOrderAt
            (fun τ => cdotC η (fun idx => A (z (τ ^ N)) (r_branch i₁ τ) idx - x idx) -
              cdotC η (fun idx => A (z (τ ^ N)) (r_branch i₂ τ) idx - x idx)) 0 :=
        (le_min (hbranch_order i₁) (hbranch_order i₂)).trans le_analyticOrderAt_sub
      have hdiff_le : analyticOrderAt
            (fun τ => cdotC η (fun idx => A (z (τ ^ N)) (r_branch i₁ τ) idx - x idx) -
              cdotC η (fun idx => A (z (τ ^ N)) (r_branch i₂ τ) idx - x idx)) 0 ≤ (e₀ : ℕ∞) :=
        cdotC_diff_order_le_of_deriv_ne hA hz₀ (hcl (ball_subset_closedBall hr₀_mem)) x η htransv
          hz_pow_an hz_pow0 (hr_an i₁ 0 (mem_ball_self hδ_pos)) (hr0 i₁)
          (hr_an i₂ 0 (mem_ball_self hδ_pos)) (hr0 i₂) hdiff_ord
      have hq_nat : 2 * q ≤ e₀ := Nat.cast_le.mp (hdiff_ge.trans hdiff_le)
      have hNk_le : N * (e₀ + 1) ≥ e₀ + 1 := Nat.le_mul_of_pos_left _ hN_pos
      dsimp [q, k] at hq_nat
      omega

/-- Convenience wrapper for `lemma_roots_line_germ` using Section 2's
`rho (x - a)` disc minimality and `¬ IsRealRay (x - a)` directly. -/
theorem lemma_roots_line_germ_of_disc_min {m n d : ℕ}
    {X : Set (Fin n → ℂ)} {x a : Fin n → ℂ}
    (hmin : ∀ y ∈ X, rho (x - a) ≤ rho (y - a))
    (hw : ¬ IsRealRay (x - a))
    {U_z : Set (Fin m → ℂ)} {W : Set ℂ}
    {P : (Fin m → ℂ) → ℂ → ℂ} {A : (Fin m → ℂ) → ℂ → (Fin n → ℂ)} {c : ℂ} {ε : ℝ}
    (hU : IsOpen U_z) (hU_conn : IsPreconnected U_z) (hW : IsOpen W)
    (hP : AnalyticOnNhd ℂ (Function.uncurry P) (U_z ×ˢ W))
    (hA : ∀ idx : Fin n, AnalyticOnNhd ℂ (fun p : (Fin m → ℂ) × ℂ => A p.1 p.2 idx) (U_z ×ˢ W))
    (hε : 0 < ε) (hcl : closedBall c ε ⊆ W)
    (hP_sph : ∀ z ∈ U_z, ∀ r ∈ sphere c ε, P z r ≠ 0)
    (hAX : ∀ z ∈ U_z, ∀ r ∈ ball c ε, P z r = 0 → A z r ∈ X)
    {z₀ : Fin m → ℂ} (hz₀ : z₀ ∈ U_z) {r₀ : ℂ}
    (hr₀_mem : r₀ ∈ ball c ε)
    (hr₀_uniq : ∀ r ∈ ball c ε, P z₀ r = 0 → r = r₀)
    (hAx : A z₀ r₀ = x)
    (htransv : cdotC (eta_fn (x - a)) (fun idx => deriv (fun r => A z₀ r idx) r₀) ≠ 0)
    (hd : 1 ≤ d) (hcnt : rootCount P c ε z₀ = (d : ℂ))
    {z : ℂ → Fin m → ℂ} (hz_an : AnalyticAt ℂ z 0) (hz0 : z 0 = z₀)
    (h_all_k : ∀ k : ℕ, 1 ≤ k → ∃ (lam : ℂ → ℂ) (M_δ : ℝ),
      ContinuousAt lam 0 ∧ lam 0 = 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ),
        normSqC (fun idx => A (z s) (rootMean P c ε d (z s)) idx - x idx - lam s * eta_fn (x - a) idx) ≤
          M_δ * ‖s‖ ^ (2 * k)) :
    ∀ᶠ s in 𝓝 (0 : ℂ), A (z s) (rootMean P c ε d (z s)) ∈ X :=
  lemma_roots_line_germ (hasContactOrder_of_disc_min hmin hw)
    hU hU_conn hW hP hA hε hcl hP_sph hAX hz₀ hr₀_mem hr₀_uniq hAx htransv hd hcnt
    hz_an hz0 h_all_k

end LemmaRoots

end LewisContact

