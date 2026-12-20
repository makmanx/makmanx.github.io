import LewisContact.CurvedGraph
import LewisContact.BranchAveraging
import LewisContact.FactorCounting
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Lewis Conjecture — Section 5: Non-existence of Null-Gradient Points on `u = 1` (`prop:empty`)

This file formalizes Section 5 of `lewis_complex_contact.tex`:
* Basic properties of `X = {x ∈ ℂⁿ | u(x) = 1, G(x) = 0}` and real-ray exclusion;
* Compactness and open ball `ball 0 δ_a` of centers `a` admitting `ρ`-minimizers `x ∈ X` off `IsRealRay`;
* Local holomorphic gradient flow `γ'(s) = ∇u(γ(s))`, `γ(0) = x`, proved via Cauchy-product majorants
  on `flowSeries`, yielding `η · ∇u(x) = 0` (`eq:ortho`) and linear independence of `(∇u, ∇G)` in the
  parallel-normal case;
* Elimination of `n = 2` via `ℂ²` algebra and the inverse function theorem;
* Elimination of `n ≥ 3` via countable implicit-function and root-averaging charts plus Lemma 3.1
  (`curvedGraph_centers_perm_measure_zero`) and countable additivity of Lebesgue measure zero;
* **Proposition 5.1 (`emptySlice_of_gradSq_dvd_infLap`)**: `EmptySlice u`.
-/

noncomputable section

open scoped BigOperators Topology ENNReal NNReal ContDiff
open Filter Metric Set MeasureTheory Complex MvPolynomial

namespace LewisContact

private lemma omega_ne_zero' : (ω : ℕ∞ω) ≠ 0 := by simp

section ComplexLevelSet

/-- The complex hypersurface intersection `X = {x ∈ ℂⁿ | u(x) = 1 ∧ G(x) = 0}`. -/
def levelNullSet {n : ℕ} (u : MvPolynomial (Fin n) ℝ) : Set (Fin n → ℂ) :=
  {x | MvPolynomial.eval x (ofRealPoly u) = 1 ∧
    MvPolynomial.eval x (gradSq (ofRealPoly u)) = 0}

lemma continuous_mvPolynomial_eval {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    Continuous (fun x : Fin n → ℂ => MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact continuous_const
  | add p q hp hq => simp only [eval_add]; exact hp.add hq
  | mul_X p i hp => simp only [eval_mul, eval_X]; exact hp.mul (continuous_apply i)

lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma continuous_finset_sumC' {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma analyticAt_mvPolynomial_eval {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    AnalyticAt ℂ (fun z : Fin n → ℂ => MvPolynomial.eval z P) x := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact analyticAt_const
  | add p q hp hq => simp only [eval_add]; exact hp.add hq
  | mul_X p i hp =>
      simp only [eval_mul, eval_X]
      exact hp.mul ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt x)

lemma infLap_ofRealPoly {n : ℕ} (u : MvPolynomial (Fin n) ℝ) :
    ofRealPoly (infLap u) = infLap (ofRealPoly u) := by
  simp only [infLap, ofRealPoly, map_sum, map_mul, pderiv_map]

lemma continuousAt_finset_sum' {α E ι : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → α → E} {x : α}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun a => ∑ i ∈ s, f i a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma hasDerivAt_cdotC_const {n : ℕ} (η : Fin n → ℂ) {f : ℂ → (Fin n → ℂ)} {f' : Fin n → ℂ} {s : ℂ}
    (hf : ∀ i : Fin n, HasDerivAt (fun t => f t i) (f' i) s) :
    HasDerivAt (fun t => cdotC η (f t)) (cdotC η f') s := by
  classical
  have hind : ∀ t_set : Finset (Fin n),
      HasDerivAt (fun t => ∑ i ∈ t_set, η i * f t i) (∑ i ∈ t_set, η i * f' i) s := by
    intro t_set
    induction t_set using Finset.induction_on with
    | empty => simp [hasDerivAt_const]
    | @insert i s₀ hi ih =>
        simp_rw [Finset.sum_insert hi]
        exact ((hf i).const_mul (η i)).add ih
  exact hind Finset.univ

lemma isClosed_levelNullSet {n : ℕ} (u : MvPolynomial (Fin n) ℝ) :
    IsClosed (levelNullSet u) := by
  have hu_cont : Continuous (fun x : Fin n → ℂ => MvPolynomial.eval x (ofRealPoly u)) :=
    continuous_mvPolynomial_eval _
  have hG_cont : Continuous (fun x : Fin n → ℂ => MvPolynomial.eval x (gradSq (ofRealPoly u))) :=
    continuous_mvPolynomial_eval _
  exact (isClosed_eq hu_cont continuous_const).inter (isClosed_eq hG_cont continuous_const)

lemma isClosed_isRealRay_eq {n : ℕ} : IsClosed {w : Fin n → ℂ | IsRealRay w} := by
  have hset : {w : Fin n → ℂ | IsRealRay w} = {w : Fin n → ℂ | L_fn w = 0} := by
    ext w
    exact (L_fn_eq_zero_iff w).symm
  rw [hset]
  have hr : Continuous (fun w : Fin n → ℂ => r_fn w) := by
    dsimp [r_fn, normSqC]
    exact continuous_finset_sum' _ fun i _ => Complex.continuous_normSq.comp (continuous_apply i)
  have hQ : Continuous (fun w : Fin n → ℂ => Q_fn w) := by
    dsimp [Q_fn, cdotC]
    exact continuous_finset_sumC' _ fun i _ => (continuous_apply i).mul (continuous_apply i)
  have hLsq : Continuous (fun w : Fin n → ℂ => L_sq w) :=
    (hr.pow 2).sub (Complex.continuous_normSq.comp hQ)
  exact isClosed_eq hLsq.sqrt continuous_const

lemma rho_continuous {n : ℕ} : Continuous (fun w : Fin n → ℂ => rho w) := by
  have hr : Continuous (fun w : Fin n → ℂ => r_fn w) := by
    dsimp [r_fn, normSqC]
    exact continuous_finset_sum' _ fun i _ => Complex.continuous_normSq.comp (continuous_apply i)
  have hQ : Continuous (fun w : Fin n → ℂ => Q_fn w) := by
    dsimp [Q_fn, cdotC]
    exact continuous_finset_sumC' _ fun i _ => (continuous_apply i).mul (continuous_apply i)
  have hLsq : Continuous (fun w : Fin n → ℂ => L_sq w) :=
    (hr.pow 2).sub (Complex.continuous_normSq.comp hQ)
  exact hr.add hLsq.sqrt

lemma eval_euler_on_X {n m : ℕ} {u : MvPolynomial (Fin n) ℝ} (hu : u.IsHomogeneous m)
    {x : Fin n → ℂ} (hx : x ∈ levelNullSet u) :
    cdotC x (fun i => MvPolynomial.eval x (pderiv i (ofRealPoly u))) = (m : ℂ) := by
  have hU_hom : (ofRealPoly u).IsHomogeneous m := hu.map Complex.ofRealHom
  have heul := congr_arg (MvPolynomial.eval x) (euler_homogeneous (ofRealPoly u) hU_hom)
  simp only [map_sum, map_mul, eval_X, map_natCast] at heul
  rw [hx.1, mul_one] at heul
  exact heul

lemma grad_ne_zero_on_X {n m : ℕ} {u : MvPolynomial (Fin n) ℝ} (hm : 1 ≤ m)
    (hu : u.IsHomogeneous m) {x : Fin n → ℂ} (hx : x ∈ levelNullSet u) :
    (fun i => MvPolynomial.eval x (pderiv i (ofRealPoly u))) ≠ 0 := by
  intro h0
  have h0' : ∀ i : Fin n, MvPolynomial.eval x (pderiv i (ofRealPoly u)) = 0 := congr_fun h0
  have heul := eval_euler_on_X hu hx
  have hcdot : cdotC x (fun i => MvPolynomial.eval x (pderiv i (ofRealPoly u))) = 0 := by
    simp [cdotC, h0']
  rw [hcdot] at heul
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact hm0 heul.symm

lemma eval_euler_gradSq_zero_on_X {n m : ℕ} {u : MvPolynomial (Fin n) ℝ}
    (hm : 1 ≤ m) (hu : u.IsHomogeneous m) {x : Fin n → ℂ} (hx : x ∈ levelNullSet u) :
    cdotC x (fun i => MvPolynomial.eval x (pderiv i (gradSq (ofRealPoly u)))) = 0 := by
  have hU_hom : (ofRealPoly u).IsHomogeneous m := hu.map Complex.ofRealHom
  have hG_hom := isHomogeneous_gradSq hm hU_hom
  have heul := congr_arg (MvPolynomial.eval x) (euler_homogeneous (gradSq (ofRealPoly u)) hG_hom)
  simp only [map_sum, map_mul, eval_X, map_natCast] at heul
  rw [hx.2, mul_zero] at heul
  exact heul

lemma disjoint_levelNullSet_isRealRay {n m : ℕ} {u : MvPolynomial (Fin n) ℝ}
    (hm : 1 ≤ m) (hu : u.IsHomogeneous m) {x : Fin n → ℂ}
    (hx : x ∈ levelNullSet u) : ¬ IsRealRay x := by
  rintro ⟨c, r, hr⟩
  have hU_hom : (ofRealPoly u).IsHomogeneous m := hu.map Complex.ofRealHom
  have hc0 : c ≠ 0 := by
    intro hc
    have hx0 : x = 0 := by
      ext i
      rw [hr i, hc, zero_mul]
      rfl
    have hu0 : MvPolynomial.eval (0 : Fin n → ℂ) (ofRealPoly u) = 0 := by
      have hm_pos : 0 < m := by omega
      have hc0 : (ofRealPoly u).coeff 0 = 0 := by
        by_contra hne
        have hw := hU_hom hne
        simp at hw
        omega
      rw [eval_zero]
      exact hc0
    have h1 := hx.1
    rw [hx0, hu0] at h1
    exact zero_ne_one h1
  have hr_eq : x = c • fun i : Fin n => (r i : ℂ) := by
    ext i; exact hr i
  have hG_real_zero : MvPolynomial.eval (fun i => (r i : ℂ)) (gradSq (ofRealPoly u)) = 0 := by
    have hG_hom := isHomogeneous_gradSq hm hU_hom
    have hscale := hG_hom.eval_smul c (fun i : Fin n => (r i : ℂ))
    change MvPolynomial.eval (c • fun i => (r i : ℂ)) (gradSq (ofRealPoly u)) =
      c ^ (2 * m - 2) * MvPolynomial.eval (fun i => (r i : ℂ)) (gradSq (ofRealPoly u)) at hscale
    rw [← hr_eq, hx.2] at hscale
    have hpow0 : c ^ (2 * m - 2) ≠ 0 := pow_ne_zero _ hc0
    exact (mul_eq_zero.mp hscale.symm).resolve_left hpow0
  have hgrad_real_zero : ∀ i : Fin n,
      MvPolynomial.eval (fun j => (r j : ℂ)) (pderiv i (ofRealPoly u)) = 0 := by
    have him : ∀ i : Fin n,
        (MvPolynomial.eval (fun j => (r j : ℂ)) (pderiv i (ofRealPoly u))).im = 0 := by
      intro i
      have hconj := eval_conjPoly_real r (pderiv i (ofRealPoly u))
      rw [← pderiv_conjPoly, conjPoly_ofRealPoly] at hconj
      exact Complex.conj_eq_iff_im.mp hconj.symm
    have hsum0 : ∑ i : Fin n,
        (MvPolynomial.eval (fun j => (r j : ℂ)) (pderiv i (ofRealPoly u))).re ^ 2 = 0 := by
      have h0re := congr_arg Complex.re hG_real_zero
      simp only [gradSq, map_sum, Complex.re_sum, Complex.zero_re] at h0re
      have hterm : ∀ i : Fin n,
          (MvPolynomial.eval (fun j => (r j : ℂ)) (pderiv i (ofRealPoly u) ^ 2)).re =
          (MvPolynomial.eval (fun j => (r j : ℂ)) (pderiv i (ofRealPoly u))).re ^ 2 := by
        intro i
        rw [map_pow, sq, Complex.mul_re, him i]
        ring
      have hsum_eq : (∑ i : Fin n,
            (MvPolynomial.eval (fun j => (r j : ℂ)) (pderiv i (ofRealPoly u) ^ 2)).re) =
          ∑ i : Fin n, (MvPolynomial.eval (fun j => (r j : ℂ)) (pderiv i (ofRealPoly u))).re ^ 2 :=
        Finset.sum_congr rfl fun i _ => hterm i
      rwa [hsum_eq] at h0re
    intro i
    have hi0 : (MvPolynomial.eval (fun j => (r j : ℂ)) (pderiv i (ofRealPoly u))).re ^ 2 = 0 :=
      Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _) |>.mp hsum0 i (Finset.mem_univ i)
    exact Complex.ext (sq_eq_zero_iff.mp hi0) (him i)
  have hu_real_zero : MvPolynomial.eval (fun j => (r j : ℂ)) (ofRealPoly u) = 0 := by
    have heul := congr_arg (MvPolynomial.eval (fun j => (r j : ℂ)))
      (euler_homogeneous (ofRealPoly u) hU_hom)
    simp only [map_sum, map_mul, eval_X, map_natCast] at heul
    have hsum : ∑ i : Fin n, (r i : ℂ) *
        MvPolynomial.eval (fun j => (r j : ℂ)) (pderiv i (ofRealPoly u)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => by rw [hgrad_real_zero i, mul_zero]
    rw [hsum] at heul
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (mul_eq_zero.mp heul.symm).resolve_left hm0
  have hscale_u := hU_hom.eval_smul c (fun i : Fin n => (r i : ℂ))
  change MvPolynomial.eval (c • fun i => (r i : ℂ)) (ofRealPoly u) =
    c ^ m * MvPolynomial.eval (fun i => (r i : ℂ)) (ofRealPoly u) at hscale_u
  rw [← hr_eq, hx.1, hu_real_zero, mul_zero] at hscale_u
  exact one_ne_zero hscale_u

lemma norm_sq_le_normSqC {n : ℕ} (w : Fin n → ℂ) : ‖w‖ ^ 2 ≤ normSqC w := by
  have hpi : ∀ i : Fin n, ‖w i‖ ^ 2 ≤ normSqC w := by
    intro i
    rw [← Complex.normSq_eq_norm_sq, normSqC]
    exact Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (w j)) (Finset.mem_univ i)
  have hle_sqrt : ‖w‖ ≤ Real.sqrt (normSqC w) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => Real.le_sqrt_of_sq_le (hpi i)
  calc
    ‖w‖ ^ 2 ≤ (Real.sqrt (normSqC w)) ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hle_sqrt 2
    _ = normSqC w := Real.sq_sqrt (normSqC_nonneg w)

lemma normSqC_le_mul_norm_sq {n : ℕ} (w : Fin n → ℂ) : normSqC w ≤ (n : ℝ) * ‖w‖ ^ 2 := by
  dsimp [normSqC]
  calc
    ∑ i : Fin n, Complex.normSq (w i) = ∑ i : Fin n, ‖w i‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => Complex.normSq_eq_norm_sq (w i)
    _ ≤ ∑ _i : Fin n, ‖w‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hle := norm_le_pi_norm w i
        nlinarith [norm_nonneg (w i), norm_nonneg w]
    _ = (n : ℝ) * ‖w‖ ^ 2 := by simp

/-- Existence of a small open ball `ball 0 δ_a` of centers `a` admitting `ρ`-minimizers `x ∈ X`
such that EVERY `y ∈ X` with `rho (y - a) ≤ rho (x - a)` satisfies `¬ IsRealRay (y - a)`. -/
theorem exists_ball_centers_minimizers {n m : ℕ} {u : MvPolynomial (Fin n) ℝ}
    (hm : 1 ≤ m) (hu : u.IsHomogeneous m) {x_star : Fin n → ℂ} (hx_star : x_star ∈ levelNullSet u) :
    ∃ δ_a : ℝ, 0 < δ_a ∧ δ_a ≤ 1 ∧
      ∀ a ∈ ball (0 : Fin n → ℂ) δ_a,
        ∃ x ∈ levelNullSet u,
          (∀ y ∈ levelNullSet u, rho (x - a) ≤ rho (y - a)) ∧
          ¬ IsRealRay (x - a) ∧
          (∀ y ∈ levelNullSet u, rho (y - a) ≤ rho (x - a) → ¬ IsRealRay (y - a)) := by
  let X := levelNullSet u
  let M_rho : ℝ := 2 * ((n : ℝ) * (‖x_star‖ + 1) ^ 2)
  let R_box : ℝ := 1 + Real.sqrt M_rho
  let K : Set (Fin n → ℂ) := X ∩ closedBall (0 : Fin n → ℂ) R_box
  have hX_closed : IsClosed X := isClosed_levelNullSet u
  have hK_compact : IsCompact K := (isCompact_closedBall (0 : Fin n → ℂ) R_box).inter_left hX_closed
  have hx_star_K : x_star ∈ K := by
    refine ⟨hx_star, mem_closedBall_zero_iff.mpr ?_⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      cases n with
      | zero =>
          have hnot := disjoint_levelNullSet_isRealRay hm hu hx_star
          exfalso
          exact hnot ⟨1, Fin.elim0, fun i => Fin.elim0 i⟩
      | succ k => exact_mod_cast Nat.succ_pos k
    have hM_ge : (‖x_star‖ + 1) ^ 2 ≤ M_rho := by
      dsimp [M_rho]
      nlinarith [sq_nonneg (‖x_star‖ + 1)]
    have hsqrt : ‖x_star‖ + 1 ≤ Real.sqrt M_rho := by
      calc
        ‖x_star‖ + 1 = Real.sqrt ((‖x_star‖ + 1) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt M_rho := Real.sqrt_le_sqrt hM_ge
    dsimp [R_box]
    linarith
  have hR_closed : IsClosed {w : Fin n → ℂ | IsRealRay w} := isClosed_isRealRay_eq
  have hKR_disj : Disjoint K {w : Fin n → ℂ | IsRealRay w} := by
    rw [Set.disjoint_left]
    intro x hxK hreal
    exact disjoint_levelNullSet_isRealRay hm hu hxK.1 hreal
  have hδ_exists : ∃ δ_a : ℝ, 0 < δ_a ∧ δ_a ≤ 1 ∧
      ∀ x ∈ K, ∀ a ∈ ball (0 : Fin n → ℂ) δ_a, ¬ IsRealRay (x - a) := by
    by_cases hR_empty : ({w : Fin n → ℂ | IsRealRay w} : Set (Fin n → ℂ)).Nonempty
    · let d_R : (Fin n → ℂ) → ℝ := fun y => Metric.infDist y {w : Fin n → ℂ | IsRealRay w}
      have hd_cont : ContinuousOn d_R K :=
        (Metric.continuous_infDist_pt {w : Fin n → ℂ | IsRealRay w}).continuousOn
      obtain ⟨x_m, hx_mK, hx_m_min⟩ := hK_compact.exists_isMinOn ⟨x_star, hx_star_K⟩ hd_cont
      have hx_m_not : x_m ∉ ({w : Fin n → ℂ | IsRealRay w} : Set (Fin n → ℂ)) :=
        Set.disjoint_left.mp hKR_disj hx_mK
      have hδ₀_pos : 0 < d_R x_m := (hR_closed.notMem_iff_infDist_pos hR_empty).mp hx_m_not
      refine ⟨min (d_R x_m) 1, lt_min hδ₀_pos one_pos, min_le_right _ _, fun x hxK a ha hreal => ?_⟩
      have hdist_le : d_R x_m ≤ dist x (x - a) :=
        (hx_m_min hxK).trans (Metric.infDist_le_dist_of_mem hreal)
      have ha_lt : dist x (x - a) < d_R x_m := by
        have hlt := (mem_ball_zero_iff.mp ha).trans_le (min_le_left _ _)
        simpa [dist_eq_norm, sub_sub_cancel_left, norm_neg] using hlt
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hR_empty
      refine ⟨1, one_pos, le_rfl, fun x _ a _ hreal => ?_⟩
      have : x - a ∈ ({w : Fin n → ℂ | IsRealRay w} : Set (Fin n → ℂ)) := hreal
      rw [hR_empty] at this
      exact this
  obtain ⟨δ_a, hδ_pos, hδ_le, hno_real⟩ := hδ_exists
  refine ⟨δ_a, hδ_pos, hδ_le, fun a ha => ?_⟩
  have ha_le1 : ‖a‖ ≤ 1 := (mem_ball_zero_iff.mp ha).le.trans hδ_le
  have hρ_star : rho (x_star - a) ≤ M_rho := by
    have hnorm : ‖x_star - a‖ ≤ ‖x_star‖ + 1 := (norm_sub_le x_star a).trans (by linarith)
    calc
      rho (x_star - a) ≤ 2 * normSqC (x_star - a) := rho_le_two_normSqC _
      _ ≤ 2 * ((n : ℝ) * ‖x_star - a‖ ^ 2) := by gcongr; exact normSqC_le_mul_norm_sq _
      _ ≤ 2 * ((n : ℝ) * (‖x_star‖ + 1) ^ 2) := by gcongr
      _ = M_rho := rfl
  let f : (Fin n → ℂ) → ℝ := fun y => rho (y - a)
  have hf_cont : ContinuousOn f K :=
    (rho_continuous.comp (continuous_id.sub continuous_const)).continuousOn
  obtain ⟨x, hxK, hxmin⟩ := hK_compact.exists_isMinOn ⟨x_star, hx_star_K⟩ hf_cont
  have hx_min_all : ∀ y ∈ X, rho (x - a) ≤ rho (y - a) := by
    intro y hyX
    by_cases hyK : y ∈ K
    · exact hxmin hyK
    · have hy_gt : R_box < ‖y‖ := by
        by_contra hle
        push Not at hle
        exact hyK ⟨hyX, mem_closedBall_zero_iff.mpr hle⟩
      have hya_gt : Real.sqrt M_rho < ‖y - a‖ := by
        have htri : ‖y‖ - ‖a‖ ≤ ‖y - a‖ := norm_sub_norm_le y a
        dsimp [R_box] at hy_gt
        linarith
      have hρy : M_rho < rho (y - a) := by
        have hsq : M_rho < ‖y - a‖ ^ 2 := by
          have h0 : 0 ≤ M_rho := by dsimp [M_rho]; positivity
          have h1 : Real.sqrt M_rho ^ 2 < ‖y - a‖ ^ 2 := pow_lt_pow_left₀ hya_gt (by positivity) (by norm_num)
          rwa [Real.sq_sqrt h0] at h1
        calc
          M_rho < ‖y - a‖ ^ 2 := hsq
          _ ≤ normSqC (y - a) := norm_sq_le_normSqC _
          _ ≤ rho (y - a) := normSqC_le_rho _
      exact (hxmin hx_star_K).trans (hρ_star.trans hρy.le)
  have hno_min : ∀ y ∈ X, rho (y - a) ≤ rho (x - a) → ¬ IsRealRay (y - a) := by
    intro y hyX hy_rho
    have hy_K : y ∈ K := by
      refine ⟨hyX, mem_closedBall_zero_iff.mpr ?_⟩
      have hy_M : rho (y - a) ≤ M_rho := hy_rho.trans ((hxmin hx_star_K).trans hρ_star)
      have hsq : ‖y - a‖ ^ 2 ≤ M_rho := (norm_sq_le_normSqC _).trans ((normSqC_le_rho _).trans hy_M)
      have hnorm_sub : ‖y - a‖ ≤ Real.sqrt M_rho := by
        rw [← Real.sqrt_sq (norm_nonneg (y - a))]
        exact Real.sqrt_le_sqrt hsq
      have htri : ‖y‖ ≤ ‖y - a‖ + ‖a‖ := by
        simpa using norm_add_le (y - a) a
      dsimp [R_box]
      linarith
    exact hno_real y hy_K a ha
  exact ⟨x, hxK.1, hx_min_all, hno_real x hxK a ha, hno_min⟩

/-- A `ρ`-minimizer `x ∈ X` off `IsRealRay` (together with `hno_min`) cannot admit a germ of the
line `x + ℂ η` inside `X`. -/
theorem no_line_germ_in_levelNullSet {n : ℕ} {u : MvPolynomial (Fin n) ℝ}
    {x a : Fin n → ℂ}
    (hw : ¬ IsRealRay (x - a))
    (hno_min : ∀ y ∈ levelNullSet u, rho (y - a) ≤ rho (x - a) → ¬ IsRealRay (y - a)) :
    ¬ ∀ᶠ s in 𝓝 (0 : ℂ), x + s • eta_fn (x - a) ∈ levelNullSet u := by
  intro hgerm
  let η := eta_fn (x - a)
  let linePoly : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Polynomial ℂ :=
    MvPolynomial.aeval fun i => Polynomial.C (x i) + Polynomial.C (η i) * Polynomial.X
  have heval_line : ∀ (P : MvPolynomial (Fin n) ℂ) (s : ℂ),
      (linePoly P).eval s = MvPolynomial.eval (x + s • η) P := by
    intro P s
    induction P using MvPolynomial.induction_on with
    | C c => simp [linePoly]
    | add p q hp hq => simp [map_add, Polynomial.eval_add, hp, hq]
    | mul_X p i hp =>
        simp only [map_mul, linePoly, aeval_X, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X, hp, eval_X,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
  have hpoly_zero_of_ev : ∀ P : Polynomial ℂ, (∀ᶠ s in 𝓝 (0 : ℂ), P.eval s = 0) → P = 0 := by
    intro P hP
    rw [Metric.eventually_nhds_iff] at hP
    obtain ⟨r, hr_pos, hr⟩ := hP
    by_contra hP0
    have hfin : (P.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
    have hinf : (ball (0 : ℂ) r).Infinite := by
      by_contra hnot
      let g : ℕ → ℂ := fun k => ((r / ((k : ℝ) + 2) : ℝ) : ℂ)
      have hinj : Function.Injective g := by
        intro k₁ k₂ hab
        have hR : r / ((k₁ : ℝ) + 2) = r / ((k₂ : ℝ) + 2) :=
          Complex.ofReal_injective (by simpa [g] using hab)
        have hpos1 : (0 : ℝ) < (k₁ : ℝ) + 2 := by positivity
        have hpos2 : (0 : ℝ) < (k₂ : ℝ) + 2 := by positivity
        field_simp [hpos1.ne', hpos2.ne'] at hR
        exact_mod_cast (by linarith : (k₁ : ℝ) = (k₂ : ℝ))
      have hmem : ∀ k : ℕ, g k ∈ ball (0 : ℂ) r := by
        intro k
        rw [mem_ball_zero_iff]
        dsimp [g]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact div_lt_self hr_pos (by linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity])
      have hnat : (Set.range g).Infinite := Set.infinite_range_of_injective hinj
      exact hnat ((not_not.mp hnot).subset (Set.range_subset_iff.mpr hmem))
    have hsub : ball (0 : ℂ) r ⊆ P.roots.toFinset := by
      intro s hs
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP0]
      exact hr hs
    exact hinf (hfin.subset hsub)
  have hu_all : ∀ s : ℂ, MvPolynomial.eval (x + s • η) (ofRealPoly u) = 1 := by
    have hp0 : linePoly (ofRealPoly u) - 1 = 0 := by
      apply hpoly_zero_of_ev
      filter_upwards [hgerm] with s hs
      have hs1 := hs.1
      dsimp [η] at heval_line
      simp only [Polynomial.eval_sub, Polynomial.eval_one, heval_line, hs1, sub_self]
    intro s
    have hps := congr_arg (fun p : Polynomial ℂ => p.eval s) hp0
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_zero, heval_line] at hps
    exact sub_eq_zero.mp hps
  have hG_all : ∀ s : ℂ, MvPolynomial.eval (x + s • η) (gradSq (ofRealPoly u)) = 0 := by
    have hp0 : linePoly (gradSq (ofRealPoly u)) = 0 := by
      apply hpoly_zero_of_ev
      filter_upwards [hgerm] with s hs
      have hs2 := hs.2
      dsimp [η] at heval_line
      simp only [heval_line, hs2]
    intro s
    have hps := congr_arg (fun p : Polynomial ℂ => p.eval s) hp0
    simpa [heval_line] using hps
  let t : ℂ := t_fn (x - a)
  let s₀ : ℂ := (1 / 2 : ℂ) - t
  have hs₀_X : x + s₀ • η ∈ levelNullSet u := ⟨hu_all s₀, hG_all s₀⟩
  have hdiff_eq : (x + s₀ • η) - a = w_disc η (1 / 2 : ℂ) := by
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, w_disc, s₀]
    have hdec := w_decomp hw i
    change x i - a i = star (η i) / 2 + t * η i at hdec
    linear_combination hdec
  have hreal : IsRealRay ((x + s₀ • η) - a) := by
    rw [hdiff_eq]
    exact disc_boundary_realRay (eta_null hw) (by norm_num : ‖(1 / 2 : ℂ)‖ = 1 / 2)
  have hρ_le : rho ((x + s₀ • η) - a) ≤ rho (x - a) := by
    have ht_lt := norm_t_lt_half hw
    have hρx : rho (x - a) = normSqC η / 2 := by
      have h1 := rho_on_disc (eta_null hw) (le_of_lt ht_lt)
      have hw_eq : w_disc η t = x - a := by
        ext i; exact (w_decomp hw i).symm
      rwa [hw_eq] at h1
    rw [hdiff_eq, hρx, rho_on_disc (eta_null hw) (by norm_num : ‖(1 / 2 : ℂ)‖ ≤ 1 / 2)]
  exact hno_min (x + s₀ • η) hs₀_X hρ_le hreal

end ComplexLevelSet

section HolomorphicGradFlow

lemma sum_inv_sq_le_two (N : ℕ) :
    (∑ a ∈ Finset.range (N + 1), (1 : ℝ) / ((a : ℝ) + 1) ^ 2) ≤ 2 := by
  have hstep : (∑ a ∈ Finset.range (N + 1), (1 : ℝ) / ((a : ℝ) + 1) ^ 2) ≤
      2 - 1 / ((N : ℝ) + 1) := by
    induction N with
    | zero => norm_num
    | succ m ihm =>
        rw [Finset.sum_range_succ]
        have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
        have hfrac : (1 : ℝ) / ((m : ℝ) + 2) ^ 2 ≤
            1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2) := by
          rw [div_sub_div _ _ hm1.ne' hm2.ne']
          have hnum : 1 * ((m : ℝ) + 2) - ((m : ℝ) + 1) * 1 = 1 := by ring
          rw [hnum]
          exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hm1 hm2) (by nlinarith)
        have hadd2 : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
        push_cast at ihm ⊢
        rw [hadd2]
        linarith
  have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
  linarith

lemma sum_antidiagonal_inv_sq_le (m : ℕ) :
    (∑ ab ∈ Finset.antidiagonal m,
      ((1 : ℝ) / ((ab.1 : ℝ) + 1) ^ 2) * ((1 : ℝ) / ((ab.2 : ℝ) + 1) ^ 2)) ≤
      16 / ((m : ℝ) + 1) ^ 2 := by
  let S1 := (Finset.antidiagonal m).filter fun ab : ℕ × ℕ => 2 * ab.1 ≤ m
  let S2 := (Finset.antidiagonal m).filter fun ab : ℕ × ℕ => m < 2 * ab.1
  have hunion : Finset.antidiagonal m = S1 ∪ S2 := by
    ext ab
    simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      by_cases hle : 2 * ab.1 ≤ m
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr ⟨h, by omega⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro ab h1 h2
    simp only [S1, S2, Finset.mem_filter] at h1 h2
    omega
  have hsum_anti_1 : (∑ ab ∈ Finset.antidiagonal m, (1 : ℝ) / ((ab.1 : ℝ) + 1) ^ 2) =
      ∑ a ∈ Finset.range (m + 1), (1 : ℝ) / ((a : ℝ) + 1) ^ 2 := by
    refine Finset.sum_nbij' (fun ab => ab.1) (fun a => (a, m - a)) ?_ ?_ ?_ ?_ ?_
    · intro ab hab
      rw [Finset.mem_antidiagonal] at hab
      rw [Finset.mem_range]
      omega
    · intro a ha
      rw [Finset.mem_range] at ha
      rw [Finset.mem_antidiagonal]
      omega
    · intro ab hab
      rw [Finset.mem_antidiagonal] at hab
      exact Prod.ext rfl (by omega)
    · intro a ha
      rfl
    · intro _ _; rfl
  have hsum_anti_2 : (∑ ab ∈ Finset.antidiagonal m, (1 : ℝ) / ((ab.2 : ℝ) + 1) ^ 2) =
      ∑ b ∈ Finset.range (m + 1), (1 : ℝ) / ((b : ℝ) + 1) ^ 2 := by
    refine Finset.sum_nbij' (fun ab => ab.2) (fun b => (m - b, b)) ?_ ?_ ?_ ?_ ?_
    · intro ab hab
      rw [Finset.mem_antidiagonal] at hab
      rw [Finset.mem_range]
      omega
    · intro b hb
      rw [Finset.mem_range] at hb
      rw [Finset.mem_antidiagonal]
      omega
    · intro ab hab
      rw [Finset.mem_antidiagonal] at hab
      exact Prod.ext (by omega) rfl
    · intro b _
      rfl
    · intro _ _; rfl
  have hbound1 : (∑ ab ∈ S1,
      ((1 : ℝ) / ((ab.1 : ℝ) + 1) ^ 2) * ((1 : ℝ) / ((ab.2 : ℝ) + 1) ^ 2)) ≤
      8 / ((m : ℝ) + 1) ^ 2 := by
    have hterm : ∀ ab ∈ S1,
        ((1 : ℝ) / ((ab.1 : ℝ) + 1) ^ 2) * ((1 : ℝ) / ((ab.2 : ℝ) + 1) ^ 2) ≤
        ((1 : ℝ) / ((ab.1 : ℝ) + 1) ^ 2) * (4 / ((m : ℝ) + 1) ^ 2) := by
      intro ab hab
      simp only [S1, Finset.mem_filter, Finset.mem_antidiagonal] at hab
      have hge : ((m : ℝ) + 1) ≤ 2 * ((ab.2 : ℝ) + 1) := by
        have : m + 1 ≤ 2 * (ab.2 + 1) := by omega
        exact_mod_cast this
      have hsq : ((m : ℝ) + 1) ^ 2 ≤ 4 * ((ab.2 : ℝ) + 1) ^ 2 := by
        nlinarith [show (0 : ℝ) ≤ (m : ℝ) + 1 by positivity]
      have hdiv : (1 : ℝ) / ((ab.2 : ℝ) + 1) ^ 2 ≤ 4 / ((m : ℝ) + 1) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      exact mul_le_mul_of_nonneg_left hdiv (by positivity)
    have hsub1 : (∑ ab ∈ S1, (1 : ℝ) / ((ab.1 : ℝ) + 1) ^ 2) ≤
        ∑ ab ∈ Finset.antidiagonal m, (1 : ℝ) / ((ab.1 : ℝ) + 1) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (show S1 ⊆ Finset.antidiagonal m from Finset.filter_subset _ _)
        fun _ _ _ => by positivity
    calc
      (∑ ab ∈ S1, ((1 : ℝ) / ((ab.1 : ℝ) + 1) ^ 2) * ((1 : ℝ) / ((ab.2 : ℝ) + 1) ^ 2))
          ≤ ∑ ab ∈ S1, ((1 : ℝ) / ((ab.1 : ℝ) + 1) ^ 2) * (4 / ((m : ℝ) + 1) ^ 2) :=
            Finset.sum_le_sum hterm
      _ = (∑ ab ∈ S1, (1 : ℝ) / ((ab.1 : ℝ) + 1) ^ 2) * (4 / ((m : ℝ) + 1) ^ 2) := by
            rw [← Finset.sum_mul]
      _ ≤ (∑ ab ∈ Finset.antidiagonal m, (1 : ℝ) / ((ab.1 : ℝ) + 1) ^ 2) *
            (4 / ((m : ℝ) + 1) ^ 2) := by gcongr
      _ = (∑ a ∈ Finset.range (m + 1), (1 : ℝ) / ((a : ℝ) + 1) ^ 2) *
            (4 / ((m : ℝ) + 1) ^ 2) := by rw [hsum_anti_1]
      _ ≤ 2 * (4 / ((m : ℝ) + 1) ^ 2) := by gcongr; exact sum_inv_sq_le_two m
      _ = 8 / ((m : ℝ) + 1) ^ 2 := by ring
  have hbound2 : (∑ ab ∈ S2,
      ((1 : ℝ) / ((ab.1 : ℝ) + 1) ^ 2) * ((1 : ℝ) / ((ab.2 : ℝ) + 1) ^ 2)) ≤
      8 / ((m : ℝ) + 1) ^ 2 := by
    have hterm : ∀ ab ∈ S2,
        ((1 : ℝ) / ((ab.1 : ℝ) + 1) ^ 2) * ((1 : ℝ) / ((ab.2 : ℝ) + 1) ^ 2) ≤
        (4 / ((m : ℝ) + 1) ^ 2) * ((1 : ℝ) / ((ab.2 : ℝ) + 1) ^ 2) := by
      intro ab hab
      simp only [S2, Finset.mem_filter, Finset.mem_antidiagonal] at hab
      have hge : ((m : ℝ) + 1) ≤ 2 * ((ab.1 : ℝ) + 1) := by
        have : m + 1 ≤ 2 * (ab.1 + 1) := by omega
        exact_mod_cast this
      have hsq : ((m : ℝ) + 1) ^ 2 ≤ 4 * ((ab.1 : ℝ) + 1) ^ 2 := by
        nlinarith [show (0 : ℝ) ≤ (m : ℝ) + 1 by positivity]
      have hdiv : (1 : ℝ) / ((ab.1 : ℝ) + 1) ^ 2 ≤ 4 / ((m : ℝ) + 1) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      exact mul_le_mul_of_nonneg_right hdiv (by positivity)
    have hsub2 : (∑ ab ∈ S2, (1 : ℝ) / ((ab.2 : ℝ) + 1) ^ 2) ≤
        ∑ ab ∈ Finset.antidiagonal m, (1 : ℝ) / ((ab.2 : ℝ) + 1) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (show S2 ⊆ Finset.antidiagonal m from Finset.filter_subset _ _)
        fun _ _ _ => by positivity
    calc
      (∑ ab ∈ S2, ((1 : ℝ) / ((ab.1 : ℝ) + 1) ^ 2) * ((1 : ℝ) / ((ab.2 : ℝ) + 1) ^ 2))
          ≤ ∑ ab ∈ S2, (4 / ((m : ℝ) + 1) ^ 2) * ((1 : ℝ) / ((ab.2 : ℝ) + 1) ^ 2) :=
            Finset.sum_le_sum hterm
      _ = (4 / ((m : ℝ) + 1) ^ 2) * (∑ ab ∈ S2, (1 : ℝ) / ((ab.2 : ℝ) + 1) ^ 2) := by
            rw [← Finset.mul_sum]
      _ ≤ (4 / ((m : ℝ) + 1) ^ 2) *
            (∑ ab ∈ Finset.antidiagonal m, (1 : ℝ) / ((ab.2 : ℝ) + 1) ^ 2) := by gcongr
      _ = (4 / ((m : ℝ) + 1) ^ 2) *
            (∑ b ∈ Finset.range (m + 1), (1 : ℝ) / ((b : ℝ) + 1) ^ 2) := by rw [hsum_anti_2]
      _ ≤ (4 / ((m : ℝ) + 1) ^ 2) * 2 := by gcongr; exact sum_inv_sq_le_two m
      _ = 8 / ((m : ℝ) + 1) ^ 2 := by ring
  rw [hunion, Finset.sum_union hdisj]
  exact (add_le_add hbound1 hbound2).trans_eq (by ring)

lemma aeval_weighted_majorant_bound {n : ℕ} (x : Fin n → ℂ) (Q : MvPolynomial (Fin n) ℂ) :
    ∃ C_Q : ℝ, 0 ≤ C_Q ∧
      ∀ (k : ℕ) (R : ℝ) (γ : Fin n → PowerSeries ℂ),
        1 ≤ R →
        (∀ i : Fin n, PowerSeries.coeff 0 (γ i) = x i) →
        (∀ i : Fin n, ∀ m : ℕ, 1 ≤ m → m ≤ k →
          ‖PowerSeries.coeff m (γ i)‖ ≤ R ^ m / ((m : ℝ) + 1) ^ 2) →
        ∀ m : ℕ, m ≤ k →
          ‖PowerSeries.coeff m (MvPolynomial.aeval γ Q)‖ ≤ C_Q * R ^ m / ((m : ℝ) + 1) ^ 2 := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
      refine ⟨‖c‖, norm_nonneg c, fun k R γ hR _ _ m _ => ?_⟩
      cases m with
      | zero => simp [PowerSeries.algebraMap_eq]
      | succ t =>
          simp only [aeval_C, PowerSeries.algebraMap_eq, PowerSeries.coeff_C, Nat.add_eq_zero_iff,
            one_ne_zero, and_false, ↓reduceIte, norm_zero]
          positivity
  | add p q hp hq =>
      obtain ⟨Cp, hCp_nn, hp'⟩ := hp
      obtain ⟨Cq, hCq_nn, hq'⟩ := hq
      refine ⟨Cp + Cq, add_nonneg hCp_nn hCq_nn, fun k R γ hR h0 hbd m hm => ?_⟩
      rw [map_add, map_add (PowerSeries.coeff m)]
      calc
        ‖PowerSeries.coeff m (MvPolynomial.aeval γ p) +
            PowerSeries.coeff m (MvPolynomial.aeval γ q)‖
            ≤ ‖PowerSeries.coeff m (MvPolynomial.aeval γ p)‖ +
              ‖PowerSeries.coeff m (MvPolynomial.aeval γ q)‖ := norm_add_le _ _
        _ ≤ Cp * R ^ m / ((m : ℝ) + 1) ^ 2 + Cq * R ^ m / ((m : ℝ) + 1) ^ 2 :=
            add_le_add (hp' k R γ hR h0 hbd m hm) (hq' k R γ hR h0 hbd m hm)
        _ = (Cp + Cq) * R ^ m / ((m : ℝ) + 1) ^ 2 := by ring
  | mul_X p i hp =>
      obtain ⟨Cp, hCp_nn, hp'⟩ := hp
      refine ⟨(‖x i‖ + 16) * Cp, by positivity, fun k R γ hR h0 hbd m hm => ?_⟩
      rw [map_mul, aeval_X, PowerSeries.coeff_mul]
      have hsplit : ∀ ab ∈ Finset.antidiagonal m,
          ‖PowerSeries.coeff ab.1 (MvPolynomial.aeval γ p) * PowerSeries.coeff ab.2 (γ i)‖ ≤
            (if ab.2 = 0 then Cp * ‖x i‖ * R ^ m / ((m : ℝ) + 1) ^ 2 else 0) +
              (16⁻¹ * 16) * (Cp * R ^ m *
                (((1 : ℝ) / ((ab.1 : ℝ) + 1) ^ 2) * ((1 : ℝ) / ((ab.2 : ℝ) + 1) ^ 2))) := by
        intro ab hab
        rw [Finset.mem_antidiagonal] at hab
        rw [norm_mul]
        by_cases hb0 : ab.2 = 0
        · have ha_eq : ab.1 = m := by omega
          simp only [hb0, ↓reduceIte, h0 i, ha_eq]
          have h1 := hp' k R γ hR h0 hbd m hm
          calc
            ‖PowerSeries.coeff m (MvPolynomial.aeval γ p)‖ * ‖x i‖
                ≤ (Cp * R ^ m / ((m : ℝ) + 1) ^ 2) * ‖x i‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
            _ = Cp * ‖x i‖ * R ^ m / ((m : ℝ) + 1) ^ 2 := by ring
            _ ≤ Cp * ‖x i‖ * R ^ m / ((m : ℝ) + 1) ^ 2 +
                  16⁻¹ * 16 * (Cp * R ^ m * (1 / ((m : ℝ) + 1) ^ 2 * (1 / ((0 : ℕ) + 1) ^ 2))) :=
                le_add_of_nonneg_right (by positivity)
        · have hb1 : 1 ≤ ab.2 := Nat.pos_of_ne_zero hb0
          have ha_le : ab.1 ≤ k := by omega
          have hb_le : ab.2 ≤ k := by omega
          have h1 := hp' k R γ hR h0 hbd ab.1 ha_le
          have h2 := hbd i ab.2 hb1 hb_le
          simp only [hb0, ↓reduceIte, zero_add]
          have hpow : R ^ ab.1 * R ^ ab.2 = R ^ m := by rw [← pow_add, hab]
          calc
            ‖PowerSeries.coeff ab.1 (MvPolynomial.aeval γ p)‖ * ‖PowerSeries.coeff ab.2 (γ i)‖
                ≤ (Cp * R ^ ab.1 / ((ab.1 : ℝ) + 1) ^ 2) * (R ^ ab.2 / ((ab.2 : ℝ) + 1) ^ 2) :=
                  mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
            _ = Cp * (R ^ ab.1 * R ^ ab.2) *
                  (((1 : ℝ) / ((ab.1 : ℝ) + 1) ^ 2) * ((1 : ℝ) / ((ab.2 : ℝ) + 1) ^ 2)) := by ring
            _ = (16⁻¹ * 16) * (Cp * R ^ m *
                  (((1 : ℝ) / ((ab.1 : ℝ) + 1) ^ 2) * ((1 : ℝ) / ((ab.2 : ℝ) + 1) ^ 2))) := by
                  rw [hpow]; ring
      calc
        ‖∑ ab ∈ Finset.antidiagonal m,
            PowerSeries.coeff ab.1 (MvPolynomial.aeval γ p) * PowerSeries.coeff ab.2 (γ i)‖
            ≤ ∑ ab ∈ Finset.antidiagonal m,
              ‖PowerSeries.coeff ab.1 (MvPolynomial.aeval γ p) * PowerSeries.coeff ab.2 (γ i)‖ :=
              norm_sum_le _ _
        _ ≤ ∑ ab ∈ Finset.antidiagonal m,
              ((if ab.2 = 0 then Cp * ‖x i‖ * R ^ m / ((m : ℝ) + 1) ^ 2 else 0) +
                (16⁻¹ * 16) * (Cp * R ^ m *
                  (((1 : ℝ) / ((ab.1 : ℝ) + 1) ^ 2) * ((1 : ℝ) / ((ab.2 : ℝ) + 1) ^ 2)))) :=
              Finset.sum_le_sum hsplit
        _ = (∑ ab ∈ Finset.antidiagonal m,
                if ab.2 = 0 then Cp * ‖x i‖ * R ^ m / ((m : ℝ) + 1) ^ 2 else 0) +
              (Cp * R ^ m) * ∑ ab ∈ Finset.antidiagonal m,
                ((1 : ℝ) / ((ab.1 : ℝ) + 1) ^ 2) * ((1 : ℝ) / ((ab.2 : ℝ) + 1) ^ 2) := by
              rw [Finset.sum_add_distrib]
              congr 1
              simp_rw [show (16⁻¹ * 16 : ℝ) = 1 from by norm_num, one_mul, ← Finset.mul_sum]
        _ ≤ Cp * ‖x i‖ * R ^ m / ((m : ℝ) + 1) ^ 2 +
              (Cp * R ^ m) * (16 / ((m : ℝ) + 1) ^ 2) := by
              gcongr
              · rw [Finset.sum_eq_single (m, 0)]
                · simp
                · intro ab _ hne
                  by_cases h0' : ab.2 = 0
                  · exfalso
                    have hm' : ab.1 + ab.2 = m := Finset.mem_antidiagonal.mp ‹_›
                    exact hne (Prod.ext (by omega) h0')
                  · simp [h0']
                · intro hmem
                  exact False.elim (hmem (Finset.mem_antidiagonal.mpr rfl))
              · exact sum_antidiagonal_inv_sq_le m
        _ = ((‖x i‖ + 16) * Cp) * R ^ m / ((m : ℝ) + 1) ^ 2 := by ring

lemma flowSeries_coeff_bound {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    ∃ R : ℝ, 1 ≤ R ∧
      (∀ (i : Fin n) (m : ℕ), 1 ≤ m →
        ‖PowerSeries.coeff m (flowSeries P x i)‖ ≤ R ^ m / ((m : ℝ) + 1) ^ 2) ∧
      (∀ (i : Fin n) (k : ℕ),
        ‖PowerSeries.coeff k (flowSeries P x i)‖ ≤ (‖x i‖ + 1) * R ^ k) := by
  choose C_arr hC_nn hC_bd using fun i : Fin n => aeval_weighted_majorant_bound x (pderiv i P)
  let C_max : ℝ := ∑ i : Fin n, C_arr i
  let R : ℝ := max 1 (4 * C_max)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hbound : ∀ k : ℕ, ∀ i : Fin n, ∀ m : ℕ, 1 ≤ m → m ≤ k →
      ‖PowerSeries.coeff m (flowSeries P x i)‖ ≤ R ^ m / ((m : ℝ) + 1) ^ 2 := by
    intro k
    induction k with
    | zero => intro _ _ h1 h0; omega
    | succ k ih =>
        intro i m hm1 hmk
        rcases Nat.eq_or_lt_of_le hmk with rfl | hlt
        · have hd := congr_arg (PowerSeries.coeff k) (flowSeries_deriv P x i)
          rw [PowerSeries.coeff_derivative] at hd
          have hk1_C : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
          have hcoeff_eq : PowerSeries.coeff (k + 1) (flowSeries P x i) =
              PowerSeries.coeff k (MvPolynomial.aeval (flowSeries P x) (pderiv i P)) /
                ((k + 1 : ℕ) : ℂ) := by
            rw [← hd]
            push_cast
            field_simp [hk1_C]
          rw [hcoeff_eq, norm_div, Complex.norm_natCast]
          have hnum := hC_bd i k R (flowSeries P x) hR1 (flowSeries_coeff_zero P x) ih k le_rfl
          have hCi_le : C_arr i ≤ C_max :=
            Finset.single_le_sum (fun j _ => hC_nn j) (Finset.mem_univ i)
          have hsq4 : ((k : ℝ) + 2) ^ 2 ≤ 4 * ((k : ℝ) + 1) ^ 3 := by
            have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            nlinarith [sq_nonneg ((k : ℝ) + 1)]
          have h4C_le : 4 * C_arr i ≤ R :=
            (mul_le_mul_of_nonneg_left hCi_le (by norm_num)).trans (le_max_right _ _)
          push_cast
          have hadd2 : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
          have hk1_pos : (k : ℝ) + 1 ≠ 0 := by positivity
          rw [hadd2]
          calc
            ‖PowerSeries.coeff k (MvPolynomial.aeval (flowSeries P x) (pderiv i P))‖ / ((k : ℝ) + 1)
                ≤ (C_arr i * R ^ k / ((k : ℝ) + 1) ^ 2) / ((k : ℝ) + 1) := by gcongr
            _ = (4 * C_arr i) * R ^ k / (4 * ((k : ℝ) + 1) ^ 3) := by
                  field_simp [hk1_pos]
            _ ≤ (R * R ^ k) / (((k : ℝ) + 2) ^ 2) := by
                  apply div_le_div₀ (by positivity)
                  · exact mul_le_mul_of_nonneg_right h4C_le (pow_nonneg (by positivity) k)
                  · positivity
                  · exact hsq4
            _ = R ^ (k + 1) / ((k : ℝ) + 2) ^ 2 := by
                  rw [← pow_succ']
        · exact ih i m hm1 (by omega)
  refine ⟨R, hR1, fun i m hm1 => hbound m i m hm1 le_rfl, fun i k => ?_⟩
  cases k with
  | zero =>
      rw [flowSeries_coeff_zero, pow_zero, mul_one]
      linarith [norm_nonneg (x i)]
  | succ m =>
      have hk := hbound (m + 1) i (m + 1) (by omega) le_rfl
      have hden : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : 1 ≤ m + 1 + 1)
      have hle1 : R ^ (m + 1) / (((m + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ R ^ (m + 1) :=
        div_le_self (pow_nonneg (by positivity) _) (one_le_pow₀ hden)
      calc
        ‖PowerSeries.coeff (m + 1) (flowSeries P x i)‖ ≤ R ^ (m + 1) := hk.trans hle1
        _ ≤ (‖x i‖ + 1) * R ^ (m + 1) :=
            le_mul_of_one_le_left (pow_nonneg (by positivity) _) (by linarith [norm_nonneg (x i)])

lemma geom_bound_sq_mul_pow (k : ℕ) : ((k : ℝ) + 2) ^ 2 * (3 / 8 : ℝ) ^ k ≤ 16 * (3 / 4 : ℝ) ^ k := by
  have h2_le : ((k : ℝ) + 2) ≤ 4 * (2 : ℝ) ^ k := by
    induction k with
    | zero => norm_num
    | succ m ih =>
        have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        push_cast
        rw [pow_succ]
        linarith
  have hsq : ((k : ℝ) + 2) ^ 2 ≤ 16 * (2 : ℝ) ^ (2 * k) := by
    calc
      ((k : ℝ) + 2) ^ 2 ≤ (4 * (2 : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ (by positivity) h2_le 2
      _ = 16 * ((2 : ℝ) ^ k) ^ 2 := by ring
      _ = 16 * (2 : ℝ) ^ (2 * k) := by rw [← pow_mul]; ring_nf
  -- Wait: 4^k * (3/8)^k = (3/2)^k >= 1! Let's bound (k+2)^2 <= 16 * (2^k) instead!
  -- Actually (k+2) <= 2 * 2^k? No: for k=0, 2 <= 2; for k=1, 3 <= 4; for k=2, 4 <= 8!
  -- Even better: for k+2 <= 2 * (4/3)^k? Let's prove ((k : ℝ) + 2)^2 * (3/8)^k ≤ 16 * (3/4)^k
  -- Equivalently ((k : ℝ) + 2)^2 ≤ 16 * 2^k! Let's check: k=0: 4 <= 16; k=1: 9 <= 32; k=2: 16 <= 64!
  clear hsq h2_le
  have hlin_sq : ((k : ℝ) + 2) ^ 2 ≤ 16 * (2 : ℝ) ^ k := by
    induction k with
    | zero => norm_num
    | succ m ih =>
        cases m with
        | zero => norm_num
        | succ m' =>
            have hge : (((m' + 1 : ℕ) : ℝ) + 3) ^ 2 ≤ 2 * (((m' + 1 : ℕ) : ℝ) + 2) ^ 2 := by
              have hm0 : (0 : ℝ) ≤ (m' : ℝ) := Nat.cast_nonneg m'
              push_cast
              nlinarith [sq_nonneg (m' : ℝ)]
            calc
              (((m' + 2 : ℕ) : ℝ) + 2) ^ 2 = (((m' + 1 : ℕ) : ℝ) + 3) ^ 2 := by push_cast; ring
              _ ≤ 2 * (((m' + 1 : ℕ) : ℝ) + 2) ^ 2 := hge
              _ ≤ 2 * (16 * (2 : ℝ) ^ (m' + 1)) := by linarith
              _ = 16 * (2 : ℝ) ^ (m' + 2) := by rw [pow_succ]; ring
  calc
    ((k : ℝ) + 2) ^ 2 * (3 / 8 : ℝ) ^ k ≤ (16 * (2 : ℝ) ^ k) * (3 / 8 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right hlin_sq (by positivity)
    _ = 16 * ((2 : ℝ) * (3 / 8 : ℝ)) ^ k := by rw [mul_pow]; ring
    _ = 16 * (3 / 4 : ℝ) ^ k := by norm_num

lemma norm_pow_add_sub_sub_mul_le {s h : ℂ} {q : ℝ} (hs : ‖s‖ ≤ q) (hsh : ‖s + h‖ ≤ q) (hq : 0 ≤ q) :
    ∀ k : ℕ,
      ‖(s + h) ^ k - s ^ k - (k : ℂ) * h * s ^ (k - 1)‖ ≤
        (k : ℝ) ^ 2 * ‖h‖ ^ 2 * q ^ (k - 2) := by
  intro k
  cases k with
  | zero => simp
  | succ m =>
      cases m with
      | zero => simp
      | succ d =>
          -- (s+h)^(d+2) - s^(d+2) = h * ∑ j ∈ range (d+2), (s+h)^j * s^(d+1-j)
          -- and (d+2)*h*s^(d+1) = h * ∑ j ∈ range (d+2), s^j * s^(d+1-j)
          have hpow_diff : ∀ j : ℕ, (s + h) ^ j - s ^ j =
              h * ∑ l ∈ Finset.range j, (s + h) ^ l * s ^ (j - 1 - l) := by
            intro j
            induction j with
            | zero => simp
            | succ t iht =>
                rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
                have hsplit : (s + h) ^ (t + 1) - s ^ (t + 1) =
                    ((s + h) ^ t - s ^ t) * s + h * (s + h) ^ t := by
                  rw [pow_succ, pow_succ]; ring
                rw [hsplit, iht, mul_assoc, ← mul_add]
                congr 1
                congr 1
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun l hl => ?_
                rw [Finset.mem_range] at hl
                have hexp : t - l = (t - 1 - l) + 1 := by omega
                rw [hexp, pow_succ]
                ring
          have hpow_diff_norm : ∀ j : ℕ, ‖(s + h) ^ j - s ^ j‖ ≤ (j : ℝ) * ‖h‖ * q ^ (j - 1) := by
            intro j
            rw [hpow_diff j, norm_mul]
            have hsum_le : ‖∑ l ∈ Finset.range j, (s + h) ^ l * s ^ (j - 1 - l)‖ ≤
                (j : ℝ) * q ^ (j - 1) := by
              calc
                ‖∑ l ∈ Finset.range j, (s + h) ^ l * s ^ (j - 1 - l)‖
                    ≤ ∑ l ∈ Finset.range j, ‖(s + h) ^ l * s ^ (j - 1 - l)‖ := norm_sum_le _ _
                _ ≤ ∑ _l ∈ Finset.range j, q ^ (j - 1) := by
                    refine Finset.sum_le_sum fun l hl => ?_
                    rw [Finset.mem_range] at hl
                    rw [norm_mul, norm_pow, norm_pow]
                    calc
                      ‖s + h‖ ^ l * ‖s‖ ^ (j - 1 - l) ≤ q ^ l * q ^ (j - 1 - l) :=
                        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hsh l)
                          (pow_le_pow_left₀ (norm_nonneg _) hs _) (by positivity) (by positivity)
                      _ = q ^ (l + (j - 1 - l)) := by rw [← pow_add]
                      _ = q ^ (j - 1) := by rw [Nat.add_sub_of_le (by omega)]
                _ = (j : ℝ) * q ^ (j - 1) := by simp
            calc
              ‖h‖ * ‖∑ l ∈ Finset.range j, (s + h) ^ l * s ^ (j - 1 - l)‖
                  ≤ ‖h‖ * ((j : ℝ) * q ^ (j - 1)) := mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)
              _ = (j : ℝ) * ‖h‖ * q ^ (j - 1) := by ring
          have hfull : (s + h) ^ (d + 2) - s ^ (d + 2) - ((d + 2 : ℕ) : ℂ) * h * s ^ (d + 1) =
              h * ∑ j ∈ Finset.range (d + 2), ((s + h) ^ j - s ^ j) * s ^ (d + 1 - j) := by
            rw [hpow_diff (d + 2)]
            have hlin : ((d + 2 : ℕ) : ℂ) * h * s ^ (d + 1) =
                h * ∑ j ∈ Finset.range (d + 2), s ^ j * s ^ (d + 1 - j) := by
              have hterm : ∀ j ∈ Finset.range (d + 2), s ^ j * s ^ (d + 1 - j) = s ^ (d + 1) := by
                intro j hj
                rw [Finset.mem_range] at hj
                rw [← pow_add, Nat.add_sub_of_le (by omega)]
              rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              ring
            rw [hlin, ← mul_sub, ← Finset.sum_sub_distrib]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            have hexp : d + 2 - 1 - j = d + 1 - j := by omega
            rw [hexp]
            ring
          have hsub1 : d + 2 - 1 = d + 1 := rfl
          have hsub2 : d + 2 - 2 = d := rfl
          rw [hsub1, hsub2, hfull, norm_mul]
          have hsum2 : ‖∑ j ∈ Finset.range (d + 2), ((s + h) ^ j - s ^ j) * s ^ (d + 1 - j)‖ ≤
              (((d + 2 : ℕ) : ℝ) ^ 2) * ‖h‖ * q ^ d := by
            calc
              ‖∑ j ∈ Finset.range (d + 2), ((s + h) ^ j - s ^ j) * s ^ (d + 1 - j)‖
                  ≤ ∑ j ∈ Finset.range (d + 2), ‖((s + h) ^ j - s ^ j) * s ^ (d + 1 - j)‖ :=
                    norm_sum_le _ _
              _ ≤ ∑ _j ∈ Finset.range (d + 2), ((d + 2 : ℕ) : ℝ) * ‖h‖ * q ^ d := by
                  refine Finset.sum_le_sum fun j hj => ?_
                  rw [Finset.mem_range] at hj
                  rw [norm_mul, norm_pow]
                  cases j with
                  | zero => simp; positivity
                  | succ r =>
                      have h1 := hpow_diff_norm (r + 1)
                      have h2 : ‖s‖ ^ (d + 1 - (r + 1)) ≤ q ^ (d - r) := by
                        rw [show d + 1 - (r + 1) = d - r from by omega]
                        exact pow_le_pow_left₀ (norm_nonneg _) hs _
                      have hr_le : ((r + 1 : ℕ) : ℝ) ≤ ((d + 2 : ℕ) : ℝ) := by
                        exact_mod_cast (by omega : r + 1 ≤ d + 2)
                      calc
                        ‖(s + h) ^ (r + 1) - s ^ (r + 1)‖ * ‖s‖ ^ (d + 1 - (r + 1))
                            ≤ ((r + 1 : ℕ) * ‖h‖ * q ^ r) * q ^ (d - r) :=
                              mul_le_mul h1 (by simpa using h2) (by positivity) (by positivity)
                        _ = (r + 1 : ℕ) * ‖h‖ * (q ^ r * q ^ (d - r)) := by ring
                        _ = (r + 1 : ℕ) * ‖h‖ * q ^ d := by
                              rw [← pow_add, Nat.add_sub_of_le (by omega)]
                        _ ≤ ((d + 2 : ℕ) : ℝ) * ‖h‖ * q ^ d := by gcongr
              _ = (((d + 2 : ℕ) : ℝ) ^ 2) * ‖h‖ * q ^ d := by
                  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                  ring
          calc
            ‖h‖ * ‖∑ j ∈ Finset.range (d + 2), ((s + h) ^ j - s ^ j) * s ^ (d + 1 - j)‖
                ≤ ‖h‖ * ((((d + 2 : ℕ) : ℝ) ^ 2) * ‖h‖ * q ^ d) :=
                  mul_le_mul_of_nonneg_left hsum2 (norm_nonneg _)
            _ = ((d + 2 : ℕ) : ℝ) ^ 2 * ‖h‖ ^ 2 * q ^ ((d + 2) - 2) := by
                  rw [Nat.add_sub_cancel]
                  ring

lemma powerSeries_sum_hasDerivAt {c : ℕ → ℂ} {M R : ℝ} (hM : 0 ≤ M) (hR : 1 ≤ R)
    (hbd : ∀ k : ℕ, ‖c k‖ ≤ M * R ^ k) :
    let r₀ := (1 : ℝ) / (2 * R)
    ∀ s ∈ ball (0 : ℂ) (r₀ / 2),
      HasDerivAt (fun t : ℂ => ∑' k : ℕ, c k * t ^ k)
        (∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * c (k + 1) * s ^ k) s := by
  intro r₀ s hs
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; positivity
  have hs_le : ‖s‖ ≤ r₀ / 2 := (mem_ball_zero_iff.mp hs).le
  let q : ℝ := 3 * r₀ / 4
  have hq_nn : 0 ≤ q := by dsimp [q]; positivity
  have hqR : R * q = 3 / 8 := by dsimp [q, r₀]; field_simp [show (0 : ℝ) < R by linarith]; ring
  have hsum_t : ∀ t ∈ ball (0 : ℂ) r₀, Summable (fun k : ℕ => ‖c k * t ^ k‖) := by
    intro t ht
    have ht_lt : ‖t‖ < r₀ := mem_ball_zero_iff.mp ht
    have hq_lt : R * ‖t‖ < 1 / 2 := by
      calc
        R * ‖t‖ < R * r₀ := mul_lt_mul_of_pos_left ht_lt (by linarith)
        _ = 1 / 2 := by dsimp [r₀]; field_simp [show (0 : ℝ) < R by linarith]
    have hR0 : 0 ≤ R := by linarith
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      ((summable_geometric_of_lt_one (mul_nonneg hR0 (norm_nonneg t)) (hq_lt.trans (by norm_num))).mul_left M)
    rw [norm_mul, norm_pow]
    calc
      ‖c k‖ * ‖t‖ ^ k ≤ (M * R ^ k) * ‖t‖ ^ k := mul_le_mul_of_nonneg_right (hbd k) (by positivity)
      _ = M * (R * ‖t‖) ^ k := by rw [mul_pow]; ring
  have hsum_d : Summable (fun k : ℕ => ‖((k + 1 : ℕ) : ℂ) * c (k + 1) * s ^ k‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (3 / 4 : ℝ) < 1)).mul_left (16 * M * R))
    have hnorm : ‖((k + 1 : ℕ) : ℂ) * c (k + 1) * s ^ k‖ ≤
        M * R * ((k : ℝ) + 2) ^ 2 * (3 / 8 : ℝ) ^ k := by
      have hs_q : ‖s‖ ≤ q := hs_le.trans (by dsimp [q]; linarith)
      have hs_q' : R * ‖s‖ ≤ 3 / 8 := by
        calc
          R * ‖s‖ ≤ R * q := mul_le_mul_of_nonneg_left hs_q (by linarith)
          _ = 3 / 8 := hqR
      have hk_le : (k : ℝ) + 1 ≤ ((k : ℝ) + 2) ^ 2 := by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
      calc
        ((k + 1 : ℕ) : ℝ) * ‖c (k + 1)‖ * ‖s‖ ^ k
            ≤ ((k : ℝ) + 1) * (M * R ^ (k + 1)) * ‖s‖ ^ k := by
              push_cast
              gcongr
              exact hbd (k + 1)
        _ = M * R * ((k : ℝ) + 1) * (R * ‖s‖) ^ k := by rw [pow_succ', mul_pow]; ring
        _ ≤ M * R * ((k : ℝ) + 2) ^ 2 * (3 / 8 : ℝ) ^ k := by
              gcongr
    have hgeom := geom_bound_sq_mul_pow k
    calc
      ‖((k + 1 : ℕ) : ℂ) * c (k + 1) * s ^ k‖ ≤ M * R * (((k : ℝ) + 2) ^ 2 * (3 / 8 : ℝ) ^ k) := by
          linarith
      _ ≤ M * R * (16 * (3 / 4 : ℝ) ^ k) := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 16 * M * R * (3 / 4 : ℝ) ^ k := by ring
  let C_rem : ℝ := ∑' k : ℕ, (16 * M * R ^ 2 * (3 / 4 : ℝ) ^ k)
  have hsum_rem : Summable (fun k : ℕ => ‖c (k + 2)‖ * (((k + 2 : ℕ) : ℝ) ^ 2) * q ^ k) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (3 / 4 : ℝ) < 1)).mul_left (16 * M * R ^ 2))
    have hck := hbd (k + 2)
    have hpow : R ^ (k + 2) * q ^ k = R ^ 2 * (3 / 8 : ℝ) ^ k := by
      calc
        R ^ (k + 2) * q ^ k = R ^ 2 * (R * q) ^ k := by rw [pow_add, mul_pow]; ring
        _ = R ^ 2 * (3 / 8 : ℝ) ^ k := by rw [hqR]
    calc
      ‖c (k + 2)‖ * (((k + 2 : ℕ) : ℝ) ^ 2) * q ^ k
          ≤ (M * R ^ (k + 2)) * (((k : ℝ) + 2) ^ 2) * q ^ k := by
            push_cast
            gcongr
      _ = M * (R ^ (k + 2) * q ^ k) * ((k : ℝ) + 2) ^ 2 := by ring
      _ = M * R ^ 2 * (((k : ℝ) + 2) ^ 2 * (3 / 8 : ℝ) ^ k) := by rw [hpow]; ring
      _ ≤ M * R ^ 2 * (16 * (3 / 4 : ℝ) ^ k) := mul_le_mul_of_nonneg_left (geom_bound_sq_mul_pow k) (by positivity)
      _ = 16 * M * R ^ 2 * (3 / 4 : ℝ) ^ k := by ring
  have hrem_bd : ∀ h : ℂ, ‖h‖ < r₀ / 4 →
      ‖(∑' k : ℕ, c k * (s + h) ^ k) - (∑' k : ℕ, c k * s ^ k) -
          h * (∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * c (k + 1) * s ^ k)‖ ≤
        (∑' k : ℕ, ‖c (k + 2)‖ * (((k + 2 : ℕ) : ℝ) ^ 2) * q ^ k) * ‖h‖ ^ 2 := by
    intro h hh
    have hsh_lt : s + h ∈ ball (0 : ℂ) r₀ := by
      rw [mem_ball_zero_iff]
      calc
        ‖s + h‖ ≤ ‖s‖ + ‖h‖ := norm_add_le _ _
        _ < r₀ / 2 + r₀ / 4 := by linarith
        _ < r₀ := by linarith
    have hs_lt : s ∈ ball (0 : ℂ) r₀ := mem_ball_zero_iff.mpr (hs_le.trans_lt (by linarith))
    have hsum1 := (hsum_t (s + h) hsh_lt).of_norm
    have hsum2 := (hsum_t s hs_lt).of_norm
    have hsum3 : Summable (fun k : ℕ => h * (((k + 1 : ℕ) : ℂ) * c (k + 1) * s ^ k)) :=
      hsum_d.of_norm.mul_left h
    have hshift1 : (∑' k : ℕ, c k * (s + h) ^ k) =
        c 0 + c 1 * (s + h) + ∑' k : ℕ, c (k + 2) * (s + h) ^ (k + 2) := by
      have hs0 := hsum1.sum_add_tsum_nat_add 2
      rw [Finset.sum_range_succ, Finset.sum_range_one] at hs0
      simpa using hs0.symm
    have hshift2 : (∑' k : ℕ, c k * s ^ k) =
        c 0 + c 1 * s + ∑' k : ℕ, c (k + 2) * s ^ (k + 2) := by
      have hs0 := hsum2.sum_add_tsum_nat_add 2
      rw [Finset.sum_range_succ, Finset.sum_range_one] at hs0
      simpa using hs0.symm
    have hshift3 : h * (∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * c (k + 1) * s ^ k) =
        c 1 * h + ∑' k : ℕ, h * (((k + 2 : ℕ) : ℂ) * c (k + 2) * s ^ (k + 1)) := by
      have hmul_sum := hsum3.sum_add_tsum_nat_add 1
      rw [Finset.sum_range_one] at hmul_sum
      simp only [Nat.zero_add, Nat.cast_one, one_mul, pow_zero, mul_one] at hmul_sum
      have htail : (∑' k : ℕ, h * (((k + 1 + 1 : ℕ) : ℂ) * c (k + 1 + 1) * s ^ (k + 1))) =
          ∑' k : ℕ, h * (((k + 2 : ℕ) : ℂ) * c (k + 2) * s ^ (k + 1)) := by
        refine tsum_congr fun k => ?_
        push_cast; ring
      calc
        h * (∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * c (k + 1) * s ^ k)
            = ∑' k : ℕ, h * (((k + 1 : ℕ) : ℂ) * c (k + 1) * s ^ k) :=
              (hsum_d.of_norm.tsum_mul_left h).symm
        _ = h * c 1 + ∑' k : ℕ, h * (((k + 1 + 1 : ℕ) : ℂ) * c (k + 1 + 1) * s ^ (k + 1)) :=
              hmul_sum.symm
        _ = c 1 * h + ∑' k : ℕ, h * (((k + 2 : ℕ) : ℂ) * c (k + 2) * s ^ (k + 1)) := by
              rw [htail, mul_comm h (c 1)]
    have hdiff_eq : (∑' k : ℕ, c k * (s + h) ^ k) - (∑' k : ℕ, c k * s ^ k) -
          h * (∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * c (k + 1) * s ^ k) =
        ∑' k : ℕ, c (k + 2) * ((s + h) ^ (k + 2) - s ^ (k + 2) -
          ((k + 2 : ℕ) : ℂ) * h * s ^ (k + 1)) := by
      have h1' : Summable (fun k : ℕ => c (k + 2) * (s + h) ^ (k + 2)) :=
        (summable_nat_add_iff 2).mpr hsum1
      have h2' : Summable (fun k : ℕ => c (k + 2) * s ^ (k + 2)) :=
        (summable_nat_add_iff 2).mpr hsum2
      have h3' : Summable (fun k : ℕ => h * (((k + 2 : ℕ) : ℂ) * c (k + 2) * s ^ (k + 1))) := by
        have h3a := (summable_nat_add_iff 1).mpr hsum3
        refine h3a.congr fun k => ?_
        push_cast; ring
      rw [hshift1, hshift2, hshift3]
      have hsub12 : (∑' k : ℕ, c (k + 2) * (s + h) ^ (k + 2)) - (∑' k : ℕ, c (k + 2) * s ^ (k + 2)) =
          ∑' k : ℕ, (c (k + 2) * (s + h) ^ (k + 2) - c (k + 2) * s ^ (k + 2)) :=
        (Summable.tsum_sub h1' h2').symm
      have hsub123 : (∑' k : ℕ, (c (k + 2) * (s + h) ^ (k + 2) - c (k + 2) * s ^ (k + 2))) -
          (∑' k : ℕ, h * (((k + 2 : ℕ) : ℂ) * c (k + 2) * s ^ (k + 1))) =
          ∑' k : ℕ, ((c (k + 2) * (s + h) ^ (k + 2) - c (k + 2) * s ^ (k + 2)) -
            h * (((k + 2 : ℕ) : ℂ) * c (k + 2) * s ^ (k + 1))) :=
        (Summable.tsum_sub (h1'.sub h2') h3').symm
      calc
        (c 0 + c 1 * (s + h) + ∑' k : ℕ, c (k + 2) * (s + h) ^ (k + 2)) -
            (c 0 + c 1 * s + ∑' k : ℕ, c (k + 2) * s ^ (k + 2)) -
            (c 1 * h + ∑' k : ℕ, h * (((k + 2 : ℕ) : ℂ) * c (k + 2) * s ^ (k + 1)))
            = ((∑' k : ℕ, c (k + 2) * (s + h) ^ (k + 2)) - (∑' k : ℕ, c (k + 2) * s ^ (k + 2))) -
                ∑' k : ℕ, h * (((k + 2 : ℕ) : ℂ) * c (k + 2) * s ^ (k + 1)) := by ring
        _ = ∑' k : ℕ, ((c (k + 2) * (s + h) ^ (k + 2) - c (k + 2) * s ^ (k + 2)) -
              h * (((k + 2 : ℕ) : ℂ) * c (k + 2) * s ^ (k + 1))) := by
              rw [hsub12, hsub123]
        _ = ∑' k : ℕ, c (k + 2) * ((s + h) ^ (k + 2) - s ^ (k + 2) -
              ((k + 2 : ℕ) : ℂ) * h * s ^ (k + 1)) := by
              refine tsum_congr fun k => ?_; ring
    rw [hdiff_eq]
    have hsh_q : ‖s + h‖ ≤ q := by
      have h1 := norm_add_le s h
      dsimp [q]
      linarith
    have hs_q : ‖s‖ ≤ q := hs_le.trans (by dsimp [q]; linarith)
    have hterm_bd : ∀ k : ℕ,
        ‖c (k + 2) * ((s + h) ^ (k + 2) - s ^ (k + 2) - ((k + 2 : ℕ) : ℂ) * h * s ^ (k + 1))‖ ≤
          (‖c (k + 2)‖ * (((k + 2 : ℕ) : ℝ) ^ 2) * q ^ k) * ‖h‖ ^ 2 := by
      intro k
      rw [norm_mul]
      have hpow := norm_pow_add_sub_sub_mul_le hs_q hsh_q hq_nn (k + 2)
      simp only [Nat.add_sub_cancel] at hpow
      calc
        ‖c (k + 2)‖ * ‖(s + h) ^ (k + 2) - s ^ (k + 2) - ((k + 2 : ℕ) : ℂ) * h * s ^ (k + 1)‖
            ≤ ‖c (k + 2)‖ * (((k + 2 : ℕ) : ℝ) ^ 2 * ‖h‖ ^ 2 * q ^ k) :=
              mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
        _ = (‖c (k + 2)‖ * (((k + 2 : ℕ) : ℝ) ^ 2) * q ^ k) * ‖h‖ ^ 2 := by ring
    have hsum_bd : Summable (fun k : ℕ =>
        (‖c (k + 2)‖ * (((k + 2 : ℕ) : ℝ) ^ 2) * q ^ k) * ‖h‖ ^ 2) :=
      hsum_rem.mul_right (‖h‖ ^ 2)
    have hsum_diff_norm : Summable (fun k : ℕ =>
        ‖c (k + 2) * ((s + h) ^ (k + 2) - s ^ (k + 2) - ((k + 2 : ℕ) : ℂ) * h * s ^ (k + 1))‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bd hsum_bd
    calc
      ‖∑' k : ℕ, c (k + 2) * ((s + h) ^ (k + 2) - s ^ (k + 2) - ((k + 2 : ℕ) : ℂ) * h * s ^ (k + 1))‖
          ≤ ∑' k : ℕ, ‖c (k + 2) * ((s + h) ^ (k + 2) - s ^ (k + 2) - ((k + 2 : ℕ) : ℂ) * h * s ^ (k + 1))‖ :=
            norm_tsum_le_tsum_norm hsum_diff_norm
      _ ≤ ∑' k : ℕ, (‖c (k + 2)‖ * (((k + 2 : ℕ) : ℝ) ^ 2) * q ^ k) * ‖h‖ ^ 2 :=
            hsum_diff_norm.tsum_le_tsum hterm_bd hsum_bd
      _ = (∑' k : ℕ, ‖c (k + 2)‖ * (((k + 2 : ℕ) : ℝ) ^ 2) * q ^ k) * ‖h‖ ^ 2 :=
            hsum_rem.tsum_mul_right (‖h‖ ^ 2)
  let B_rem : ℝ := ∑' k : ℕ, ‖c (k + 2)‖ * (((k + 2 : ℕ) : ℝ) ^ 2) * q ^ k
  have hB_nn : 0 ≤ B_rem := tsum_nonneg fun k => by positivity
  rw [hasDerivAt_iff_tendsto]
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Metric.eventually_nhds_iff]
  refine ⟨min (r₀ / 4) (ε / (B_rem + 1)), by positivity, fun {y} hy => ?_⟩
  simp only [dist_zero_right, norm_mul, norm_inv, norm_norm]
  by_cases hy0 : y = s
  · subst hy0; simp [hε]
  · have hy_lt1 : ‖y - s‖ < r₀ / 4 := by
      simpa [dist_eq_norm] using hy.trans_le (min_le_left _ _)
    have hy_lt2 : ‖y - s‖ < ε / (B_rem + 1) := by
      simpa [dist_eq_norm] using hy.trans_le (min_le_right _ _)
    have hnorm_pos : 0 < ‖y - s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy0)
    have hquad := hrem_bd (y - s) hy_lt1
    have hys_add : s + (y - s) = y := add_sub_cancel s y
    rw [hys_add] at hquad
    calc
      ‖y - s‖⁻¹ * ‖(∑' k : ℕ, c k * y ^ k) - (∑' k : ℕ, c k * s ^ k) -
          (y - s) • (∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * c (k + 1) * s ^ k)‖
          = ‖y - s‖⁻¹ * ‖(∑' k : ℕ, c k * y ^ k) - (∑' k : ℕ, c k * s ^ k) -
              (y - s) * (∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * c (k + 1) * s ^ k)‖ := by
            simp only [smul_eq_mul]
      _ ≤ ‖y - s‖⁻¹ * (B_rem * ‖y - s‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hquad (inv_nonneg.mpr (norm_nonneg _))
      _ = B_rem * ‖y - s‖ := by field_simp [hnorm_pos.ne']
      _ ≤ B_rem * (ε / (B_rem + 1)) := mul_le_mul_of_nonneg_left hy_lt2.le hB_nn
      _ < (B_rem + 1) * (ε / (B_rem + 1)) := by
            have hdiv_pos : 0 < ε / (B_rem + 1) := div_pos hε (by positivity)
            nlinarith
      _ = ε := mul_div_cancel₀ _ (by positivity)

lemma powerSeries_aeval_eval_tsum {n : ℕ} (P Q : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ)
    {R : ℝ} (hR : 1 ≤ R)
    (hbd_w : ∀ (i : Fin n) (m : ℕ), 1 ≤ m →
      ‖PowerSeries.coeff m (flowSeries P x i)‖ ≤ R ^ m / ((m : ℝ) + 1) ^ 2) :
    let r₀ := (1 : ℝ) / (2 * R)
    ∀ s ∈ ball (0 : ℂ) r₀,
      Summable (fun k : ℕ => ‖PowerSeries.coeff k (MvPolynomial.aeval (flowSeries P x) Q) * s ^ k‖) ∧
      MvPolynomial.eval (fun i => ∑' k : ℕ, PowerSeries.coeff k (flowSeries P x i) * s ^ k) Q =
        ∑' k : ℕ, PowerSeries.coeff k (MvPolynomial.aeval (flowSeries P x) Q) * s ^ k := by
  intro r₀ s hs
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; positivity
  have hs_lt : R * ‖s‖ < 1 / 2 := by
    have h1 := mem_ball_zero_iff.mp hs
    calc
      R * ‖s‖ < R * r₀ := mul_lt_mul_of_pos_left h1 (by linarith)
      _ = 1 / 2 := by dsimp [r₀]; field_simp [show (0 : ℝ) < R by linarith]
  have hsum_all : ∀ Q' : MvPolynomial (Fin n) ℂ,
      Summable (fun k : ℕ => ‖PowerSeries.coeff k (MvPolynomial.aeval (flowSeries P x) Q') * s ^ k‖) := by
    intro Q'
    obtain ⟨C_Q, hCQ_nn, hCQ⟩ := aeval_weighted_majorant_bound x Q'
    have hR0 : 0 ≤ R := by linarith
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      ((summable_geometric_of_lt_one (mul_nonneg hR0 (norm_nonneg s)) (hs_lt.trans (by norm_num))).mul_left C_Q)
    rw [norm_mul, norm_pow]
    have h1 := hCQ k R (flowSeries P x) hR (flowSeries_coeff_zero P x)
      (fun i m hm _ => hbd_w i m hm) k le_rfl
    have hden : (1 : ℝ) ≤ (k : ℝ) + 1 := by
      linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
    have h2 : C_Q * R ^ k / ((k : ℝ) + 1) ^ 2 ≤ C_Q * R ^ k :=
      div_le_self (mul_nonneg hCQ_nn (pow_nonneg hR0 k)) (one_le_pow₀ hden)
    calc
      ‖PowerSeries.coeff k (MvPolynomial.aeval (flowSeries P x) Q')‖ * ‖s‖ ^ k
          ≤ (C_Q * R ^ k) * ‖s‖ ^ k := mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
      _ = C_Q * (R * ‖s‖) ^ k := by rw [mul_pow]; ring
  have hsum_i : ∀ i : Fin n,
      Summable (fun k : ℕ => ‖PowerSeries.coeff k (flowSeries P x i) * s ^ k‖) := by
    intro i
    simpa [aeval_X] using hsum_all (X i)
  refine ⟨hsum_all Q, ?_⟩
  induction Q using MvPolynomial.induction_on with
  | C c =>
      rw [MvPolynomial.eval_C]
      symm
      rw [tsum_eq_single 0]
      · simp [PowerSeries.algebraMap_eq]
      · intro k hk
        simp [PowerSeries.algebraMap_eq, PowerSeries.coeff_C, hk]
  | add p q hp hq =>
      rw [MvPolynomial.eval_add, hp, hq, ← (hsum_all p).of_norm.tsum_add (hsum_all q).of_norm]
      refine tsum_congr fun k => ?_
      rw [map_add, map_add (PowerSeries.coeff k), add_mul]
  | mul_X p i hp =>
      rw [MvPolynomial.eval_mul, MvPolynomial.eval_X, hp]
      rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hsum_all p) (hsum_i i)]
      refine tsum_congr fun k => ?_
      rw [map_mul, aeval_X, PowerSeries.coeff_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ab hab => ?_
      rw [Finset.mem_antidiagonal] at hab
      rw [← hab, pow_add]
      ring




/-- Local holomorphic gradient flow `γ(0) = x`, `γ'(s) = ∇P(γ(s))` near `0 : ℂ`. -/
theorem exists_holomorphic_grad_flow {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    ∃ (r : ℝ) (γ : ℂ → (Fin n → ℂ)),
      0 < r ∧
      γ 0 = x ∧
      AnalyticOnNhd ℂ γ (ball (0 : ℂ) r) ∧
      ∀ s ∈ ball (0 : ℂ) r, ∀ i : Fin n,
        HasDerivAt (fun t : ℂ => γ t i) (MvPolynomial.eval (γ s) (pderiv i P)) s := by
  obtain ⟨R, hR1, hbd_w, hbd⟩ := flowSeries_coeff_bound P x
  let r₀ : ℝ := 1 / (2 * R)
  let r : ℝ := r₀ / 2
  have hr_pos : 0 < r := by dsimp [r, r₀]; positivity
  let γ : ℂ → (Fin n → ℂ) := fun s i => ∑' k : ℕ, PowerSeries.coeff k (flowSeries P x i) * s ^ k
  have hderiv : ∀ s ∈ ball (0 : ℂ) r, ∀ i : Fin n,
      HasDerivAt (fun t : ℂ => γ t i) (MvPolynomial.eval (γ s) (pderiv i P)) s := by
    intro s hs i
    have h1 := powerSeries_sum_hasDerivAt (by positivity : 0 ≤ ‖x i‖ + 1) hR1 (hbd i) s hs
    have hr₀_pos : 0 < r₀ := by dsimp [r₀]; positivity
    have hs_r₀ : s ∈ ball (0 : ℂ) r₀ := (ball_subset_ball (by dsimp [r]; linarith)) hs
    have h2 := (powerSeries_aeval_eval_tsum P (pderiv i P) x hR1 hbd_w s hs_r₀).2
    have hterm_eq : (fun k : ℕ => ((k + 1 : ℕ) : ℂ) * PowerSeries.coeff (k + 1) (flowSeries P x i) * s ^ k) =
        fun k : ℕ => PowerSeries.coeff k (MvPolynomial.aeval (flowSeries P x) (pderiv i P)) * s ^ k := by
      ext k
      have hd := congr_arg (PowerSeries.coeff k) (flowSeries_deriv P x i)
      rw [PowerSeries.coeff_derivative] at hd
      rw [← hd]
      push_cast
      ring
    rw [hterm_eq, ← h2] at h1
    exact h1
  have hγ_an : AnalyticOnNhd ℂ γ (ball (0 : ℂ) r) := by
    intro s hs
    have hcoord : ∀ i : Fin n, AnalyticAt ℂ (fun t => γ t i) s := by
      intro i
      have hdiff_on : DifferentiableOn ℂ (fun t => γ t i) (ball (0 : ℂ) r) :=
        fun t ht => (hderiv t ht i).differentiableAt.differentiableWithinAt
      exact hdiff_on.analyticAt (isOpen_ball.mem_nhds hs)
    have hsum : γ = fun t => ∑ i : Fin n, γ t i • Pi.single i (1 : ℂ) := by
      ext t j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum]
    exact Finset.analyticAt_fun_sum Finset.univ fun i _ => (hcoord i).smul analyticAt_const
  refine ⟨r, γ, hr_pos, ?_, hγ_an, hderiv⟩
  ext i
  dsimp [γ]
  rw [tsum_eq_single 0]
  · simp [flowSeries_coeff_zero]
  · intro k hk
    simp [hk]

/-- Local uniqueness for analytic linear homogeneous vector ODEs `Φ'(s) = L(s)(Φ(s))`, `Φ(0) = 0`. -/
lemma ode_zero_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {Φ : ℂ → E} {L : ℂ → (E →L[ℂ] E)}
    (hΦ_an : AnalyticAt ℂ Φ 0) (hΦ0 : Φ 0 = 0) (hL_cont : ContinuousAt L 0)
    (hode : ∀ᶠ s in 𝓝 (0 : ℂ), HasDerivAt Φ (L s (Φ s)) s) :
    ∀ᶠ s in 𝓝 (0 : ℂ), Φ s = 0 := by
  by_contra hnot
  have hne_top : analyticOrderAt Φ 0 ≠ ⊤ := by
    intro htop
    apply hnot
    exact analyticOrderAt_eq_top.mp htop
  obtain ⟨m, hm_eq⟩ := ENat.ne_top_iff_exists.mp hne_top
  obtain ⟨g, hg_an, hg0, hg_fac⟩ := hΦ_an.analyticOrderAt_eq_natCast.mp hm_eq.symm
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    subst hm_zero
    have h0_eq : Φ 0 = g 0 := by simpa using hg_fac.self_of_nhds
    exact hg0 (h0_eq.symm.trans hΦ0)
  have hderiv_fac : ∀ᶠ s in 𝓝 (0 : ℂ),
      HasDerivAt (fun t : ℂ => (t ^ m) • g t)
        ((((m : ℂ) * s ^ (m - 1)) • g s) + (s ^ m) • deriv g s) s := by
    have hpow : ∀ s : ℂ, HasDerivAt (fun t : ℂ => t ^ m) ((m : ℂ) * s ^ (m - 1)) s :=
      fun s => hasDerivAt_pow m s
    filter_upwards [hg_an.eventually_analyticAt] with s hs
    exact ((hpow s).smul hs.differentiableAt.hasDerivAt).congr_deriv (add_comm _ _)
  have hderiv_eq : ∀ᶠ s in 𝓝 (0 : ℂ),
      HasDerivAt Φ ((((m : ℂ) * s ^ (m - 1)) • g s) + (s ^ m) • deriv g s) s := by
    have hev : ∀ᶠ s in 𝓝 (0 : ℂ), Φ =ᶠ[𝓝 s] fun t => t ^ m • g t := by
      have hg_fac' : Φ =ᶠ[𝓝 (0 : ℂ)] fun t => t ^ m • g t := by
        filter_upwards [hg_fac] with t ht
        simpa [sub_zero] using ht
      exact hg_fac'.eventuallyEq_nhds
    filter_upwards [hev, hderiv_fac] with s hs_eq hd_fac
    exact hd_fac.congr_of_eventuallyEq hs_eq
  have heq_deriv : ∀ᶠ s in 𝓝 (0 : ℂ),
      ((m : ℂ) * s ^ (m - 1)) • g s + (s ^ m) • deriv g s = (s ^ m) • L s (g s) := by
    filter_upwards [hode, hderiv_eq, hg_fac] with s h1 h2 hfac
    have hd := h2.unique h1
    have hfac' : Φ s = s ^ m • g s := by simpa using hfac
    rw [hd, hfac', map_smul]
  have heq_cancel : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      (m : ℂ) • g s + s • deriv g s = s • L s (g s) := by
    filter_upwards [nhdsWithin_le_nhds heq_deriv, self_mem_nhdsWithin] with s hs hne
    have hne' : s ≠ 0 := hne
    have hsp : s ^ (m - 1) ≠ 0 := pow_ne_zero _ hne'
    have hsm : s ^ m = s ^ (m - 1) * s := by
      have : m = (m - 1) + 1 := (Nat.sub_add_cancel hm_pos).symm
      conv_lhs => rw [this, pow_succ]
    have hdiff_s : (s ^ (m - 1)) • ((m : ℂ) • g s + s • deriv g s) =
        (s ^ (m - 1)) • (s • L s (g s)) := by
      rw [smul_add, ← mul_smul, ← mul_smul, ← mul_smul, mul_comm (s ^ (m - 1)) (m : ℂ), ← hsm]
      exact hs
    exact smul_right_injective E hsp hdiff_s
  have htend1 : Tendsto (fun s : ℂ => (m : ℂ) • g s + s • deriv g s) (𝓝[≠] (0 : ℂ))
      (𝓝 ((m : ℂ) • g 0 + (0 : ℂ) • deriv g 0)) := by
    have hdg_cont : ContinuousAt (deriv g) 0 := hg_an.deriv.continuousAt
    exact ((continuousAt_const.smul hg_an.continuousAt).add
      (continuousAt_id.smul hdg_cont)).tendsto.mono_left nhdsWithin_le_nhds
  have htend2 : Tendsto (fun s : ℂ => s • L s (g s)) (𝓝[≠] (0 : ℂ))
      (𝓝 ((0 : ℂ) • L 0 (g 0))) := by
    have hLg : ContinuousAt (fun s => L s (g s)) 0 := hL_cont.clm_apply hg_an.continuousAt
    exact (continuousAt_id.smul hLg).tendsto.mono_left nhdsWithin_le_nhds
  have hlim : (m : ℂ) • g 0 = 0 := by
    have huniq := tendsto_nhds_unique (htend1.congr' heq_cancel) htend2
    simpa using huniq
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact hg0 (smul_eq_zero.mp hlim |>.resolve_left hmC)

lemma hasDerivAt_eval_along_curve {n : ℕ} {γ : ℂ → (Fin n → ℂ)} {γ' : ℂ → (Fin n → ℂ)} {s : ℂ}
    (hγ : ∀ i : Fin n, HasDerivAt (fun t => γ t i) (γ' s i) s) (P : MvPolynomial (Fin n) ℂ) :
    HasDerivAt (fun t => MvPolynomial.eval (γ t) P)
      (∑ i : Fin n, MvPolynomial.eval (γ s) (pderiv i P) * γ' s i) s := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [hasDerivAt_const]
  | add p q hp hq =>
      have hfun : (fun t => MvPolynomial.eval (γ t) (p + q)) =
          (fun t => MvPolynomial.eval (γ t) p) + fun t => MvPolynomial.eval (γ t) q := by
        ext t; simp
      rw [hfun]
      refine (hp.add hq).congr_deriv ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [map_add, add_mul]
  | mul_X p j hp =>
      have hfun : (fun t => MvPolynomial.eval (γ t) (p * X j)) =
          (fun t => MvPolynomial.eval (γ t) p) * fun t => γ t j := by
        ext t; simp
      rw [hfun]
      refine (hp.mul (hγ j)).congr_deriv ?_
      have h_term : ∀ i : Fin n,
          MvPolynomial.eval (γ s) (pderiv i (p * X j)) * γ' s i =
            MvPolynomial.eval (γ s) (pderiv i p) * γ s j * γ' s i +
              (if i = j then MvPolynomial.eval (γ s) p * γ' s i else 0) := by
        intro i
        rw [pderiv_mul, pderiv_X, map_add, map_mul, map_mul, eval_X]
        by_cases hij : i = j
        · subst hij; simp [Pi.single_eq_same]; ring
        · simp [hij]
      rw [Finset.sum_congr rfl fun i _ => h_term i, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, add_comm]
      rw [Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring

def gradFlowLOp {n : ℕ} (U K : MvPolynomial (Fin n) ℂ) (γ : ℂ → Fin n → ℂ) (s : ℂ) :
    (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
  ∑ i : Fin n, ∑ j : Fin n,
    ((if i = j then 2 * MvPolynomial.eval (γ s) K else 0) -
      MvPolynomial.eval (γ s) (pderiv i (pderiv j U))) •
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).smulRight
        (Pi.single i (1 : ℂ)))

lemma gradFlowLOp_apply {n : ℕ} (U K : MvPolynomial (Fin n) ℂ) (γ : ℂ → Fin n → ℂ) (s : ℂ)
    (v : Fin n → ℂ) (i : Fin n) :
    gradFlowLOp U K γ s v i =
      2 * MvPolynomial.eval (γ s) K * v i -
        ∑ j : Fin n, MvPolynomial.eval (γ s) (pderiv i (pderiv j U)) * v j := by
  simp only [gradFlowLOp, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Pi.single_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  have hsum1 : (∑ j : Fin n, ∑ i' : Fin n,
      (if i = i' then ((if i' = j then 2 * MvPolynomial.eval (γ s) K else 0) -
        MvPolynomial.eval (γ s) (pderiv i' (pderiv j U))) * v j else 0)) =
      ∑ j : Fin n, ((if i = j then 2 * MvPolynomial.eval (γ s) K else 0) -
        MvPolynomial.eval (γ s) (pderiv i (pderiv j U))) * v j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hne; simp [hne.symm]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ i))
  rw [hsum1]
  simp only [sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hne; simp [hne.symm]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ i))

lemma continuousAt_gradFlowLOp {n : ℕ} (U K : MvPolynomial (Fin n) ℂ) {γ : ℂ → Fin n → ℂ}
    (hγc : ContinuousAt γ 0) :
    ContinuousAt (gradFlowLOp U K γ) 0 := by
  unfold gradFlowLOp
  refine continuousAt_finset_sum' Finset.univ fun i _ =>
    continuousAt_finset_sum' Finset.univ fun j _ => ?_
  have hscal : ContinuousAt (fun s : ℂ =>
      (if i = j then 2 * MvPolynomial.eval (γ s) K else 0) -
        MvPolynomial.eval (γ s) (pderiv i (pderiv j U))) 0 := by
    refine ContinuousAt.sub ?_ ((continuous_mvPolynomial_eval _).continuousAt.comp hγc)
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      exact continuousAt_const.mul ((continuous_mvPolynomial_eval _).continuousAt.comp hγc)
    · simp only [hij, ↓reduceIte]
      exact continuousAt_const
  exact hscal.smul continuousAt_const

/-- Along the gradient flow `γ' = ∇u(γ)` starting at `x ∈ X`, `γ(s) ∈ X` near `0`,
hence `η · ∇u(x) = 0`, and if `η ∈ ℂ • ∇u(x)` then `∇u(x)` and `∇G(x)` are independent. -/
theorem gradFlow_full {n m : ℕ} {u : MvPolynomial (Fin n) ℝ}
    (hm : 2 ≤ m) (hu : u.IsHomogeneous m) (hdvd : gradSq u ∣ infLap u)
    {x a : Fin n → ℂ} (hx : x ∈ levelNullSet u)
    (hmin : ∀ y ∈ levelNullSet u, rho (x - a) ≤ rho (y - a))
    (hw : ¬ IsRealRay (x - a))
    (hno_min : ∀ y ∈ levelNullSet u, rho (y - a) ≤ rho (x - a) → ¬ IsRealRay (y - a)) :
    (∃ (r : ℝ) (γ : ℂ → (Fin n → ℂ)),
      0 < r ∧ γ 0 = x ∧ AnalyticOnNhd ℂ γ (ball (0 : ℂ) r) ∧
      (∀ s ∈ ball (0 : ℂ) r, ∀ i : Fin n,
        HasDerivAt (fun t => γ t i) (MvPolynomial.eval (γ s) (pderiv i (ofRealPoly u))) s) ∧
      (∀ᶠ s in 𝓝 (0 : ℂ), γ s ∈ levelNullSet u)) ∧
    cdotC (eta_fn (x - a)) (fun i => MvPolynomial.eval x (pderiv i (ofRealPoly u))) = 0 ∧
    (∀ c : ℂ, eta_fn (x - a) = c • (fun i => MvPolynomial.eval x (pderiv i (ofRealPoly u))) →
      ∀ α β : ℂ,
        α • (fun i => MvPolynomial.eval x (pderiv i (ofRealPoly u))) +
          β • (fun i => MvPolynomial.eval x (pderiv i (gradSq (ofRealPoly u)))) = 0 →
        α = 0 ∧ β = 0) := by
  let U := ofRealPoly u
  let G := gradSq U
  obtain ⟨K_R, hK_R⟩ := hdvd
  let K := ofRealPoly K_R
  have hinfLap_eq : infLap U = K * G := by
    have hinf_R : ofRealPoly (infLap u) = infLap U := infLap_ofRealPoly u
    have hG_R : ofRealPoly (gradSq u) = G := (gradSq_ofRealPoly u).symm
    rw [← hinf_R, hK_R, map_mul, hG_R, mul_comm]
  obtain ⟨r, γ, hr_pos, hγ0, hγ_an, hγ_deriv⟩ := exists_holomorphic_grad_flow U x
  have hG_deriv : ∀ s ∈ ball (0 : ℂ) r,
      HasDerivAt (fun t => MvPolynomial.eval (γ t) G)
        (2 * MvPolynomial.eval (γ s) K * MvPolynomial.eval (γ s) G) s := by
    intro s hs
    have hd := @hasDerivAt_eval_along_curve n γ (fun t i => MvPolynomial.eval (γ t) (pderiv i U)) s (hγ_deriv s hs) G
    have hsum_eq : (∑ i : Fin n, MvPolynomial.eval (γ s) (pderiv i G) *
          MvPolynomial.eval (γ s) (pderiv i U)) =
        2 * MvPolynomial.eval (γ s) K * MvPolynomial.eval (γ s) G := by
      have hid := gradDir_gradSq U
      have hid' : (∑ i : Fin n, pderiv i G * pderiv i U) = 2 * infLap U := by
        calc
          ∑ i : Fin n, pderiv i G * pderiv i U
              = ∑ i : Fin n, pderiv i U * pderiv i G := Finset.sum_congr rfl fun i _ => mul_comm _ _
          _ = gradDir U G := rfl
          _ = 2 * infLap U := hid
      have hev := congr_arg (MvPolynomial.eval (γ s)) hid'
      simp only [map_sum, map_mul, map_ofNat] at hev
      rw [hev, hinfLap_eq, MvPolynomial.eval_mul]
      ring
    rwa [hsum_eq] at hd
  have hmv : ∀ P : MvPolynomial (Fin n) ℂ, AnalyticAt ℂ (fun s => MvPolynomial.eval (γ s) P) 0 := by
    intro P
    have hγ0_an := hγ_an 0 (mem_ball_self hr_pos)
    exact (analyticAt_mvPolynomial_eval P (γ 0)).comp hγ0_an
  have hG_an : AnalyticAt ℂ (fun s => MvPolynomial.eval (γ s) G) 0 := hmv G
  have hG0 : MvPolynomial.eval (γ 0) G = 0 := by rw [hγ0]; exact hx.2
  have hL_cont : ContinuousAt (fun s => (2 * MvPolynomial.eval (γ s) K) • ContinuousLinearMap.id ℂ ℂ) 0 := by
    have hγc : ContinuousAt γ 0 := (hγ_an 0 (mem_ball_self hr_pos)).continuousAt
    have hKc : ContinuousAt (fun s => 2 * MvPolynomial.eval (γ s) K) 0 :=
      continuousAt_const.mul ((continuous_mvPolynomial_eval K).continuousAt.comp hγc)
    exact hKc.smul continuousAt_const
  have hG_ode : ∀ᶠ s in 𝓝 (0 : ℂ),
      HasDerivAt (fun t => MvPolynomial.eval (γ t) G)
        (((2 * MvPolynomial.eval (γ s) K) • ContinuousLinearMap.id ℂ ℂ) (MvPolynomial.eval (γ s) G)) s := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr_pos)] with s hs
    simpa [smul_eq_mul] using hG_deriv s hs
  have hG_zero_ev : ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval (γ s) G = 0 :=
    ode_zero_local hG_an hG0 hL_cont hG_ode
  have hu_deriv_ev : ∀ᶠ s in 𝓝 (0 : ℂ), HasDerivAt (fun t => MvPolynomial.eval (γ t) U) 0 s := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr_pos), hG_zero_ev] with s hs hGs
    have hd := @hasDerivAt_eval_along_curve n γ (fun t i => MvPolynomial.eval (γ t) (pderiv i U)) s (hγ_deriv s hs) U
    have hsumG : (∑ i : Fin n, MvPolynomial.eval (γ s) (pderiv i U) *
          MvPolynomial.eval (γ s) (pderiv i U)) = MvPolynomial.eval (γ s) G := by
      simp only [G, gradSq, map_sum, sq, map_mul]
    rw [hsumG, hGs] at hd
    exact hd
  have hu_one_ev : ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval (γ s) U = 1 := by
    have hΦ_an : AnalyticAt ℂ (fun s => MvPolynomial.eval (γ s) U - 1) 0 := (hmv U).sub analyticAt_const
    have hΦ0 : MvPolynomial.eval (γ 0) U - 1 = 0 := by rw [hγ0, hx.1, sub_self]
    have hΦ_ode : ∀ᶠ s in 𝓝 (0 : ℂ),
        HasDerivAt (fun t => MvPolynomial.eval (γ t) U - 1)
          ((0 : ℂ →L[ℂ] ℂ) (MvPolynomial.eval (γ s) U - 1)) s := by
      filter_upwards [hu_deriv_ev] with s hs
      simpa using hs.sub_const 1
    have hΦ_zero := ode_zero_local hΦ_an hΦ0 continuousAt_const hΦ_ode
    filter_upwards [hΦ_zero] with s hs
    exact sub_eq_zero.mp hs
  have hγ_X : ∀ᶠ s in 𝓝 (0 : ℂ), γ s ∈ levelNullSet u := by
    filter_upwards [hu_one_ev, hG_zero_ev] with s hs1 hs2
    exact ⟨hs1, hs2⟩
  have hη_cdot_an : AnalyticAt ℂ (fun s => cdotC (eta_fn (x - a)) (fun i => γ s i - x i)) 0 := by
    have hγ0_an := hγ_an 0 (mem_ball_self hr_pos)
    dsimp [cdotC]
    exact Finset.analyticAt_fun_sum Finset.univ fun i _ =>
      analyticAt_const.mul ((((ContinuousLinearMap.proj i).analyticAt _).comp hγ0_an).sub analyticAt_const)
  have happrox : ∀ᶠ s in 𝓝 (0 : ℂ),
      normSqC (fun i => γ s i - x i - (0 : ℂ) * eta_fn (x - a) i) ≤
        ((‖deriv γ 0‖ + 1) ^ 2 * (n : ℝ) + 1) * ‖s‖ ^ (2 * 1) := by
    have hγ_diff : HasDerivAt γ (deriv γ 0) 0 :=
      (hγ_an 0 (mem_ball_self hr_pos)).differentiableAt.hasDerivAt
    have hlittle := hγ_diff.isLittleO.bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [hlittle] with s hs
    rw [sub_zero, hγ0] at hs
    have hnorm_le : ‖γ s - x‖ ≤ (1 + ‖deriv γ 0‖) * ‖s‖ := by
      have h1 : ‖γ s - x‖ - ‖s • deriv γ 0‖ ≤ ‖γ s - x - s • deriv γ 0‖ := norm_sub_norm_le _ _
      rw [norm_smul] at h1
      linarith [mul_one ‖s‖]
    have hnsq := normSqC_le_mul_norm_sq (γ s - x)
    have hnsq' : normSqC (fun i => γ s i - x i - (0 : ℂ) * eta_fn (x - a) i) = normSqC (γ s - x) := by
      congr 1; ext i; simp only [Pi.sub_apply]; ring
    rw [hnsq', mul_one]
    calc
      normSqC (γ s - x) ≤ (n : ℝ) * ‖γ s - x‖ ^ 2 := hnsq
      _ ≤ (n : ℝ) * ((1 + ‖deriv γ 0‖) * ‖s‖) ^ 2 := by gcongr
      _ = ((1 + ‖deriv γ 0‖) ^ 2 * (n : ℝ)) * ‖s‖ ^ 2 := by ring
      _ ≤ ((‖deriv γ 0‖ + 1) ^ 2 * (n : ℝ) + 1) * ‖s‖ ^ 2 := by
            have hn0 : 0 ≤ ((‖deriv γ 0‖ + 1) ^ 2 * (n : ℝ)) := by positivity
            nlinarith [sq_nonneg ‖s‖]
  have hord := contact_order_of_disc_min hmin hw (hk := le_rfl) hγ_X hγ0
    continuousAt_const rfl happrox hη_cdot_an
  have hderiv_cdot : HasDerivAt (fun s => cdotC (eta_fn (x - a)) (fun i => γ s i - x i))
      (cdotC (eta_fn (x - a)) (fun i => MvPolynomial.eval x (pderiv i U))) 0 := by
    have hpt : ∀ i : Fin n, HasDerivAt (fun t => γ t i - x i) (MvPolynomial.eval x (pderiv i U)) 0 := by
      intro i
      simpa [hγ0] using (hγ_deriv 0 (mem_ball_self hr_pos) i).sub_const (x i)
    exact hasDerivAt_cdotC_const (eta_fn (x - a)) hpt
  have hortho : cdotC (eta_fn (x - a)) (fun i => MvPolynomial.eval x (pderiv i U)) = 0 := by
    by_contra hne
    have h1_le : analyticOrderAt (fun s => cdotC (eta_fn (x - a)) (fun i => γ s i - x i)) 0 ≤ 1 := by
      by_contra hgt
      push Not at hgt
      rcases eq_or_ne (analyticOrderAt (fun s => cdotC (eta_fn (x - a)) (fun i => γ s i - x i)) 0) ⊤ with htop | hne_top
      · have hev0 := analyticOrderAt_eq_top.mp htop
        have hd0 : deriv (fun s => cdotC (eta_fn (x - a)) (fun i => γ s i - x i)) 0 = 0 :=
          (EventuallyEq.deriv_eq hev0).trans (congrFun (deriv_const' (0 : ℂ)) 0)
        exact hne (hderiv_cdot.deriv.symm.trans hd0)
      · obtain ⟨k, hk_eq⟩ := ENat.ne_top_iff_exists.mp hne_top
        rw [← hk_eq] at hgt
        have hk2 : 2 ≤ k := by exact_mod_cast hgt
        obtain ⟨ψ, hψ_an, _, hψ_fac⟩ := hη_cdot_an.analyticOrderAt_eq_natCast.mp hk_eq.symm
        have hhd0 : HasDerivAt (fun t : ℂ => t ^ k • ψ t)
            (((k : ℂ) * (0 : ℂ) ^ (k - 1)) • ψ 0 + (0 : ℂ) ^ k • deriv ψ 0) 0 :=
          ((hasDerivAt_pow k 0).smul hψ_an.differentiableAt.hasDerivAt).congr_deriv (add_comm _ _)
        have heq_f : (fun s => cdotC (eta_fn (x - a)) (fun i => γ s i - x i)) =ᶠ[𝓝 (0 : ℂ)]
            fun t => t ^ k • ψ t := by
          filter_upwards [hψ_fac] with t ht
          simpa [sub_zero] using ht
        have hderiv0 := hhd0.congr_of_eventuallyEq heq_f
        have h0_val : (((k : ℂ) * (0 : ℂ) ^ (k - 1)) • ψ 0 + (0 : ℂ) ^ k • deriv ψ 0) = 0 := by
          have hk1 : k - 1 ≠ 0 := by omega
          have hk0 : k ≠ 0 := by omega
          simp [zero_pow hk1, zero_pow hk0]
        rw [h0_val] at hderiv0
        exact hne (hderiv_cdot.unique hderiv0)
    have h2_le : (2 : ℕ∞) ≤ analyticOrderAt (fun s => cdotC (eta_fn (x - a)) (fun i => γ s i - x i)) 0 := by
      simpa using hord
    exact absurd (h2_le.trans h1_le) (by decide)
  refine ⟨⟨r, γ, hr_pos, hγ0, hγ_an, hγ_deriv, hγ_X⟩, hortho, ?_⟩
  intro c hηc α β hlin
  have hnablaG_ne : (fun i => MvPolynomial.eval x (pderiv i G)) ≠ 0 := by
    intro hG0_vec
    let Φ : ℂ → (Fin n → ℂ) := fun s i => MvPolynomial.eval (γ s) (pderiv i G)
    have hΦ_an : AnalyticAt ℂ Φ 0 := by
      have hcoord : ∀ i : Fin n, AnalyticAt ℂ (fun s => Φ s i) 0 := fun i => hmv (pderiv i G)
      have hsum : Φ = fun t => ∑ i : Fin n, Φ t i • Pi.single i (1 : ℂ) := by
        ext t j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hsum]
      exact Finset.analyticAt_fun_sum Finset.univ fun i _ => (hcoord i).smul analyticAt_const
    have hΦ0 : Φ 0 = 0 := by ext i; dsimp [Φ]; rw [hγ0]; exact congr_fun hG0_vec i
    have hid_i : ∀ i : Fin n,
        (∑ j : Fin n, pderiv j (pderiv i G) * pderiv j U) =
          2 * G * pderiv i K + 2 * K * pderiv i G -
            ∑ j : Fin n, pderiv i (pderiv j U) * pderiv j G := by
      intro i
      have h1 : (∑ j : Fin n, pderiv j G * pderiv j U) = 2 * K * G := by
        have hid := gradDir_gradSq U
        have hid' : (∑ j : Fin n, pderiv j G * pderiv j U) = 2 * infLap U := by
          calc
            ∑ j : Fin n, pderiv j G * pderiv j U
                = ∑ j : Fin n, pderiv j U * pderiv j G := Finset.sum_congr rfl fun j _ => mul_comm _ _
            _ = gradDir U G := rfl
            _ = 2 * infLap U := hid
        rw [hid', hinfLap_eq]; ring
      have h2 := congr_arg (pderiv i) h1
      have h2C : (2 : MvPolynomial (Fin n) ℂ) = MvPolynomial.C 2 := rfl
      rw [h2C] at h2
      simp only [map_sum, pderiv_mul, Finset.sum_add_distrib, pderiv_C, zero_mul, zero_add] at h2
      rw [← h2C] at h2
      have h3 : (∑ j : Fin n, pderiv i (pderiv j G) * pderiv j U) =
          ∑ j : Fin n, pderiv j (pderiv i G) * pderiv j U := by
        refine Finset.sum_congr rfl fun j _ => by rw [pderiv_comm]
      have h4 : (∑ j : Fin n, pderiv j G * pderiv i (pderiv j U)) =
          ∑ j : Fin n, pderiv i (pderiv j U) * pderiv j G :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [h3, h4] at h2
      linear_combination h2
    let L_op : ℂ → ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) := gradFlowLOp U K γ
    have hL_cont : ContinuousAt L_op 0 :=
      continuousAt_gradFlowLOp U K (hγ_an 0 (mem_ball_self hr_pos)).continuousAt
    have hΦ_ode : ∀ᶠ s in 𝓝 (0 : ℂ), HasDerivAt Φ (L_op s (Φ s)) s := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr_pos), hG_zero_ev] with s hs hGs
      refine hasDerivAt_pi.mpr fun i => ?_
      have hd := @hasDerivAt_eval_along_curve n γ (fun t k => MvPolynomial.eval (γ t) (pderiv k U)) s (hγ_deriv s hs) (pderiv i G)
      have hev := congr_arg (MvPolynomial.eval (γ s)) (hid_i i)
      simp only [map_sub, map_add, map_sum, map_mul, map_ofNat, hGs, mul_zero, zero_mul, zero_add] at hev
      refine hd.congr_deriv ?_
      dsimp [L_op, Φ]
      rw [gradFlowLOp_apply]
      exact hev
    have hΦ_zero_ev := ode_zero_local hΦ_an hΦ0 hL_cont hΦ_ode
    have hγ'_const : ∀ᶠ s in 𝓝 (0 : ℂ), γ s = x + s • (fun i => MvPolynomial.eval x (pderiv i U)) := by
      let Δ : ℂ → (Fin n → ℂ) := fun s => γ s - (x + s • fun i => MvPolynomial.eval x (pderiv i U))
      have hΔ_an : AnalyticAt ℂ Δ 0 := by
        have hγ0_an := hγ_an 0 (mem_ball_self hr_pos)
        exact hγ0_an.sub (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
      have hΔ0 : Δ 0 = 0 := by simp [Δ, hγ0]
      have hΔ_deriv : ∀ᶠ s in 𝓝 (0 : ℂ), HasDerivAt Δ 0 s := by
        have hg_diff0 : ∀ i : Fin n, ∀ᶠ s in 𝓝 (0 : ℂ),
            HasDerivAt (fun t => MvPolynomial.eval (γ t) (pderiv i U) -
              MvPolynomial.eval x (pderiv i U)) 0 s := by
          intro i
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr_pos), hΦ_zero_ev] with s hs hΦs
          have hd := @hasDerivAt_eval_along_curve n γ (fun t k => MvPolynomial.eval (γ t) (pderiv k U)) s (hγ_deriv s hs) (pderiv i U)
          have hG_i : MvPolynomial.eval (γ s) (pderiv i G) =
              2 * ∑ j : Fin n, MvPolynomial.eval (γ s) (pderiv i (pderiv j U)) *
                MvPolynomial.eval (γ s) (pderiv j U) := by
            simp only [G, gradSq, map_sum]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [sq, pderiv_mul, map_add, map_mul]
            ring
          have hsum0 : (∑ j : Fin n, MvPolynomial.eval (γ s) (pderiv j (pderiv i U)) *
              MvPolynomial.eval (γ s) (pderiv j U)) = 0 := by
            have hΦsi := congr_fun hΦs i
            dsimp [Φ] at hΦsi
            have hcomm : (∑ j : Fin n, MvPolynomial.eval (γ s) (pderiv j (pderiv i U)) *
                MvPolynomial.eval (γ s) (pderiv j U)) =
                ∑ j : Fin n, MvPolynomial.eval (γ s) (pderiv i (pderiv j U)) *
                  MvPolynomial.eval (γ s) (pderiv j U) := by
              refine Finset.sum_congr rfl fun j _ => by rw [pderiv_comm]
            rw [hcomm]
            have h20 : (2 : ℂ) ≠ 0 := by norm_num
            have hGi0 : 2 * ∑ j : Fin n, MvPolynomial.eval (γ s) (pderiv i (pderiv j U)) *
                MvPolynomial.eval (γ s) (pderiv j U) = 0 := hG_i.symm.trans hΦsi
            exact (mul_eq_zero.mp hGi0).resolve_left h20
          rw [hsum0] at hd
          exact hd.sub_const _
        have hg_const_i : ∀ i : Fin n, ∀ᶠ s in 𝓝 (0 : ℂ),
            MvPolynomial.eval (γ s) (pderiv i U) = MvPolynomial.eval x (pderiv i U) := by
          intro i
          have hψ_an : AnalyticAt ℂ (fun t => MvPolynomial.eval (γ t) (pderiv i U) -
              MvPolynomial.eval x (pderiv i U)) 0 := (hmv (pderiv i U)).sub analyticAt_const
          have hψ0 : MvPolynomial.eval (γ 0) (pderiv i U) - MvPolynomial.eval x (pderiv i U) = 0 := by
            rw [hγ0, sub_self]
          have hψ_ode : ∀ᶠ s in 𝓝 (0 : ℂ),
              HasDerivAt (fun t => MvPolynomial.eval (γ t) (pderiv i U) -
                MvPolynomial.eval x (pderiv i U))
                ((0 : ℂ →L[ℂ] ℂ)
                  (MvPolynomial.eval (γ s) (pderiv i U) - MvPolynomial.eval x (pderiv i U))) s := by
            filter_upwards [hg_diff0 i] with s hs
            rw [zero_apply]
            exact hs
          have hz := ode_zero_local hψ_an hψ0 continuousAt_const hψ_ode
          filter_upwards [hz] with s hs
          exact sub_eq_zero.mp hs
        have hg_const_all : ∀ᶠ s in 𝓝 (0 : ℂ),
            ∀ i : Fin n, MvPolynomial.eval (γ s) (pderiv i U) = MvPolynomial.eval x (pderiv i U) :=
          eventually_all.mpr hg_const_i
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr_pos), hg_const_all] with s hs hcs
        refine hasDerivAt_pi.mpr fun i => ?_
        have h1 := hγ_deriv s hs i
        rw [hcs i] at h1
        have h2 : HasDerivAt (fun t : ℂ => x i + t * MvPolynomial.eval x (pderiv i U))
            (MvPolynomial.eval x (pderiv i U)) s :=
          ((hasDerivAt_const s (x i)).add
            ((hasDerivAt_id s).mul_const (MvPolynomial.eval x (pderiv i U)))).congr_deriv
            (by ring)
        have hsub : HasDerivAt (fun t : ℂ => Δ t i) 0 s :=
          (h1.sub h2).congr_deriv (sub_self _)
        exact hsub
      have hΔ_zero := ode_zero_local hΔ_an hΔ0 continuousAt_const (by
        filter_upwards [hΔ_deriv] with s hs
        rw [zero_apply]
        exact hs)
      filter_upwards [hΔ_zero] with s hs
      exact sub_eq_zero.mp hs
    have hc0 : c ≠ 0 := by
      intro hc
      rw [hc, zero_smul] at hηc
      have hη_ne : eta_fn (x - a) ≠ 0 := by
        intro h0
        have h0' := congr_fun h0
        have hB0 : normSqC (eta_fn (x - a)) = 0 := by
          simp only [normSqC]
          exact Finset.sum_eq_zero fun i _ => by simp [h0' i]
        rw [normSqC_eta hw] at hB0
        linarith [rho_pos_of_not_isRealRay hw]
      exact hη_ne hηc
    have hline_in_X : ∀ᶠ s in 𝓝 (0 : ℂ), x + s • eta_fn (x - a) ∈ levelNullSet u := by
      have hcomb := hγ_X.and hγ'_const
      have htend : Tendsto (fun s : ℂ => c * s) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
        convert (continuousAt_const.mul continuousAt_id : ContinuousAt (fun s : ℂ => c * s) 0).tendsto
        simp
      filter_upwards [htend.eventually hcomb] with s ⟨hsX, hseq⟩
      have heq_pt : x + s • eta_fn (x - a) = γ (c * s) := by
        rw [hseq, hηc]
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rwa [heq_pt]
    exact no_line_germ_in_levelNullSet hw hno_min hline_in_X
  have heul_g : cdotC x (fun i => MvPolynomial.eval x (pderiv i U)) = (m : ℂ) :=
    eval_euler_on_X hu hx
  have heul_G : cdotC x (fun i => MvPolynomial.eval x (pderiv i G)) = 0 :=
    eval_euler_gradSq_zero_on_X (by omega) hu hx
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcdot_lin := congr_arg (cdotC x) hlin
  have hadd : cdotC x (α • (fun i => MvPolynomial.eval x (pderiv i U)) +
      β • (fun i => MvPolynomial.eval x (pderiv i G))) =
      α * cdotC x (fun i => MvPolynomial.eval x (pderiv i U)) +
        β * cdotC x (fun i => MvPolynomial.eval x (pderiv i G)) := by
    simp only [cdotC, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    congr 1 <;> rw [Finset.mul_sum] <;> refine Finset.sum_congr rfl fun i _ => by ring
  rw [hadd, heul_g, heul_G, mul_zero, add_zero] at hcdot_lin
  have hzero_cdot : cdotC x (0 : Fin n → ℂ) = 0 := by simp [cdotC]
  rw [hzero_cdot] at hcdot_lin
  have hα : α = 0 := (mul_eq_zero.mp hcdot_lin).resolve_right hmC
  rw [hα, zero_smul, zero_add] at hlin
  have hβ : β = 0 := (smul_eq_zero.mp hlin).resolve_right hnablaG_ne
  exact ⟨hα, hβ⟩

end HolomorphicGradFlow

section DimTwo

lemma dim_two_parallel {η v : Fin 2 → ℂ} (hη0 : η ≠ 0) (hη_null : cdotC η η = 0)
    (hortho : cdotC η v = 0) (hv0 : v ≠ 0) :
    ∃ c : ℂ, η = c • v := by
  have hq : η 0 * η 0 + η 1 * η 1 = 0 := by
    simpa [cdotC, Fin.sum_univ_two] using hη_null
  have ho : η 0 * v 0 + η 1 * v 1 = 0 := by
    simpa [cdotC, Fin.sum_univ_two] using hortho
  have hdet : η 0 * v 1 - η 1 * v 0 = 0 := by
    have h0 : η 0 * (η 0 * v 1 - η 1 * v 0) = 0 := by linear_combination v 1 * hq - η 1 * ho
    have h1 : η 1 * (η 0 * v 1 - η 1 * v 0) = 0 := by linear_combination -(v 0 * hq) + η 0 * ho
    by_cases hη00 : η 0 = 0
    · have hη10 : η 1 ≠ 0 := by
        intro h10
        apply hη0
        ext i; fin_cases i <;> assumption
      exact (mul_eq_zero.mp h1).resolve_left hη10
    · exact (mul_eq_zero.mp h0).resolve_left hη00
  by_cases hv00 : v 0 = 0
  · have hv10 : v 1 ≠ 0 := by
      intro h10
      apply hv0
      ext i; fin_cases i <;> assumption
    rw [hv00, mul_zero, sub_zero] at hdet
    have hη00 : η 0 = 0 := (mul_eq_zero.mp hdet).resolve_right hv10
    refine ⟨η 1 / v 1, ?_⟩
    ext i; fin_cases i
    · simp [hη00, hv00]
    · simp [div_mul_cancel₀ _ hv10]
  · refine ⟨η 0 / v 0, ?_⟩
    ext i; fin_cases i
    · simp [div_mul_cancel₀ _ hv00]
    · simp only [Fin.isValue, Pi.smul_apply, smul_eq_mul]
      field_simp [hv00]
      have hv1' : v ⟨1, by omega⟩ = v 1 := rfl
      have hη1' : η ⟨1, by omega⟩ = η 1 := rfl
      rw [hv1', hη1']
      linear_combination -hdet

def cramer2CLE (a₀₀ a₀₁ a₁₀ a₁₁ : ℂ) (hdet : a₀₀ * a₁₁ - a₀₁ * a₁₀ ≠ 0) :
    (Fin 2 → ℂ) ≃L[ℂ] (Fin 2 → ℂ) :=
  let d := a₀₀ * a₁₁ - a₀₁ * a₁₀
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => ![a₀₀ * v 0 + a₀₁ * v 1, a₁₀ * v 0 + a₁₁ * v 1]
      invFun := fun w => ![(a₁₁ * w 0 - a₀₁ * w 1) / d, (-a₁₀ * w 0 + a₀₀ * w 1) / d]
      map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun v => by
        ext i; fin_cases i
        · dsimp [d]; rw [div_eq_iff hdet]; ring
        · dsimp [d]; rw [div_eq_iff hdet]; ring
      right_inv := fun w => by
        ext i; fin_cases i
        · dsimp [d]; rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet]; ring
        · dsimp [d]; rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet]; ring }

lemma hasFDerivAt_mvPolynomial_eval {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (y : Fin n → ℂ) :
    HasFDerivAt (fun z : Fin n → ℂ => MvPolynomial.eval z P)
      (LinearMap.toContinuousLinearMap
        { toFun := fun v => ∑ i : Fin n, MvPolynomial.eval y (pderiv i P) * v i
          map_add' := fun a b => by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun r a => by
            dsimp
            rw [smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Pi.smul_apply, smul_eq_mul]; ring }) y := by
  induction P using MvPolynomial.induction_on with
  | C c =>
      have hfun : (fun z : Fin n → ℂ => MvPolynomial.eval z (C c)) = fun _ => c := by
        ext z; simp
      rw [hfun]
      have h0 : HasFDerivAt (fun _ : Fin n → ℂ => c) (0 : (Fin n → ℂ) →L[ℂ] ℂ) y :=
        hasFDerivAt_const c y
      refine h0.congr_fderiv ?_
      ext v; simp
  | add p q hp hq =>
      have hfun : (fun z : Fin n → ℂ => MvPolynomial.eval z (p + q)) =
          (fun z => MvPolynomial.eval z p) + fun z => MvPolynomial.eval z q := by
        ext z; simp
      rw [hfun]
      refine (hp.add hq).congr_fderiv ?_
      ext v
      simp only [add_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [map_add, add_mul]
  | mul_X p i hp =>
      have hfun : (fun z : Fin n → ℂ => MvPolynomial.eval z (p * X i)) =
          (fun z => MvPolynomial.eval z p) * fun z => z i := by
        ext z; simp
      rw [hfun]
      have hpr := hp.mul ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).hasFDerivAt (x := y))
      refine hpr.congr_fderiv ?_
      ext v
      have h_term : ∀ j : Fin n,
          MvPolynomial.eval y (pderiv j (p * X i)) * v j =
            MvPolynomial.eval y (pderiv j p) * y i * v j +
              (if j = i then MvPolynomial.eval y p * v j else 0) := by
        intro j
        rw [pderiv_mul, pderiv_X, map_add, map_mul, map_mul, eval_X]
        by_cases hij : j = i
        · subst hij; simp [Pi.single_eq_same]; ring
        · simp [hij]
      simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk]
      rw [Finset.sum_congr rfl fun j _ => h_term j, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, add_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring

lemma det_ne_zero_of_indep2 {v w : Fin 2 → ℂ} (hv : v ≠ 0)
    (hindep : ∀ α β : ℂ, α • v + β • w = 0 → α = 0 ∧ β = 0) :
    v 0 * w 1 - v 1 * w 0 ≠ 0 := by
  intro h0
  by_cases hv0 : v 0 = 0
  · have hv1 : v 1 ≠ 0 := fun h1 => hv (by ext i; fin_cases i <;> assumption)
    rw [hv0, zero_mul, zero_sub, neg_eq_zero] at h0
    have hw0 : w 0 = 0 := (mul_eq_zero.mp h0).resolve_left hv1
    have hpair := hindep (-w 1) (v 1) (by
      ext i; fin_cases i
      · dsimp; simp [hv0, hw0]
      · dsimp; ring)
    exact hv1 hpair.2
  · have hpair2 := hindep (w 0) (-v 0) (by
      ext i; fin_cases i
      · simp; ring
      · dsimp; simp; linear_combination -h0)
    exact hv0 (neg_eq_zero.mp hpair2.2)

lemma emptySlice_dim_two {m : ℕ} {u : MvPolynomial (Fin 2) ℝ}
    (hm : 2 ≤ m) (hu : u.IsHomogeneous m) (hdvd : gradSq u ∣ infLap u) :
    EmptySlice u := by
  intro x hx_u hx_G
  have hx : x ∈ levelNullSet u := ⟨hx_u, hx_G⟩
  obtain ⟨δ_a, hδ_pos, _, hmin_a⟩ := exists_ball_centers_minimizers (by omega : 1 ≤ m) hu hx
  obtain ⟨x₀, hx₀, hmin, hw, hno_min⟩ := hmin_a 0 (mem_ball_self hδ_pos)
  obtain ⟨⟨r, γ, hr_pos, hγ0, hγ_an, hγ_deriv, hγ_X⟩, hortho, hindep⟩ :=
    gradFlow_full hm hu hdvd hx₀ hmin hw hno_min
  let U := ofRealPoly u
  let G := gradSq U
  let g0 : Fin 2 → ℂ := fun i => MvPolynomial.eval x₀ (pderiv i U)
  let gG : Fin 2 → ℂ := fun i => MvPolynomial.eval x₀ (pderiv i G)
  have hg0_ne : g0 ≠ 0 := grad_ne_zero_on_X (by omega) hu hx₀
  have hη_ne : eta_fn (x₀ - 0) ≠ 0 := by
    intro h0
    have h0' : ∀ i : Fin 2, eta_fn (x₀ - 0) i = 0 := congr_fun h0
    have hB0 : normSqC (eta_fn (x₀ - 0)) = 0 := by
      simp only [normSqC]
      exact Finset.sum_eq_zero fun i _ => by rw [h0' i, Complex.normSq_zero]
    rw [normSqC_eta hw] at hB0
    linarith [rho_pos_of_not_isRealRay hw]
  obtain ⟨c, hc⟩ := dim_two_parallel hη_ne (eta_null hw) hortho hg0_ne
  have hindep' := hindep c hc
  have hdet : g0 0 * gG 1 - g0 1 * gG 0 ≠ 0 :=
    det_ne_zero_of_indep2 hg0_ne hindep'
  let F : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun y => ![MvPolynomial.eval y U, MvPolynomial.eval y G]
  have hF_an : AnalyticAt ℂ F x₀ := by
    have hsum : F = fun y => MvPolynomial.eval y U • Pi.single 0 (1 : ℂ) +
        MvPolynomial.eval y G • Pi.single 1 (1 : ℂ) := by
      ext y i; fin_cases i <;> simp [F]
    rw [hsum]
    exact ((analyticAt_mvPolynomial_eval U x₀).smul analyticAt_const).add
      ((analyticAt_mvPolynomial_eval G x₀).smul analyticAt_const)
  let e : (Fin 2 → ℂ) ≃L[ℂ] (Fin 2 → ℂ) := cramer2CLE (g0 0) (g0 1) (gG 0) (gG 1) hdet
  have hF_fderiv : HasFDerivAt F (e : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) x₀ := by
    have h0 := hasFDerivAt_mvPolynomial_eval U x₀
    have h1 := hasFDerivAt_mvPolynomial_eval G x₀
    have hF_eq : F = fun y => (MvPolynomial.eval y U) • Pi.single 0 (1 : ℂ) +
        (MvPolynomial.eval y G) • Pi.single 1 (1 : ℂ) := by
      ext y i; fin_cases i <;> simp [F]
    rw [hF_eq]
    refine ((h0.smul_const (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ)).add
      (h1.smul_const (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ))).congr_fderiv ?_
    ext v i
    fin_cases i
    · dsimp [e, cramer2CLE, g0, gG]; simp [Fin.sum_univ_two, mul_comm]
    · dsimp [e, cramer2CLE, g0, gG]; simp [Fin.sum_univ_two, mul_comm]
  have hstrict : HasStrictFDerivAt F (e : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) x₀ :=
    hF_an.contDiffAt.hasStrictFDerivAt hF_fderiv omega_ne_zero'
  have hinv := hstrict.eventually_left_inverse
  have hγ_cont : ContinuousAt γ 0 := (hγ_an 0 (mem_ball_self hr_pos)).continuousAt
  have hγ_inv : ∀ᶠ s in 𝓝 (0 : ℂ), hstrict.localInverse F e x₀ (F (γ s)) = γ s :=
    hγ_cont.tendsto.eventually (by rw [hγ0]; exact hinv)
  have hγ_const : ∀ᶠ s in 𝓝 (0 : ℂ), γ s = x₀ := by
    filter_upwards [hγ_X, hγ_inv] with s hsX hinv_s
    have hFs : F (γ s) = F x₀ := by
      dsimp [F, U, G]
      ext i; fin_cases i
      · simp [hsX.1, hx₀.1]
      · simp [hsX.2, hx₀.2]
    rw [hFs, hstrict.localInverse_apply_image] at hinv_s
    exact hinv_s.symm
  have hderiv0 : HasDerivAt γ 0 0 :=
    (hasDerivAt_const 0 x₀).congr_of_eventuallyEq hγ_const
  have hderiv_g0 : HasDerivAt γ g0 0 :=
    hasDerivAt_pi.mpr fun i => by simpa [g0, hγ0] using hγ_deriv 0 (mem_ball_self hr_pos) i
  exact hg0_ne (hderiv_g0.unique hderiv0)

end DimTwo

section DimGeThree

section PermHelpers

lemma cdotC_comp_equiv {m n : ℕ} (e : Fin m ≃ Fin n) (x y : Fin n → ℂ) :
    cdotC (fun i => x (e i)) (fun i => y (e i)) = cdotC x y := by
  dsimp [cdotC]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

lemma cdotC_sub_right {n : ℕ} (x y z : Fin n → ℂ) :
    cdotC x (y - z) = cdotC x y - cdotC x z := by
  simp only [cdotC, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma cdotC_zero_right {n : ℕ} (x : Fin n → ℂ) :
    cdotC x 0 = 0 := by
  simp only [cdotC, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

lemma normSqC_comp_equiv {m n : ℕ} (e : Fin m ≃ Fin n) (x : Fin n → ℂ) :
    normSqC (fun i => x (e i)) = normSqC x := by
  dsimp [normSqC]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

lemma isRealRay_comp_equiv {m n : ℕ} (e : Fin m ≃ Fin n) (w : Fin n → ℂ) :
    IsRealRay (fun i => w (e i)) ↔ IsRealRay w := by
  constructor
  · rintro ⟨c, b, hb⟩
    refine ⟨c, fun j => b (e.symm j), fun j => ?_⟩
    simpa using hb (e.symm j)
  · rintro ⟨c, b, hb⟩
    exact ⟨c, fun i => b (e i), fun i => hb (e i)⟩

lemma rho_comp_equiv {m n : ℕ} (e : Fin m ≃ Fin n) (w : Fin n → ℂ) :
    rho (fun i => w (e i)) = rho w := by
  have hr : r_fn (fun i => w (e i)) = r_fn w := normSqC_comp_equiv e w
  have hQ : Q_fn (fun i => w (e i)) = Q_fn w := cdotC_comp_equiv e w w
  simp only [rho, L_fn, L_sq, hr, hQ]

lemma eta_fn_comp_equiv {m n : ℕ} (e : Fin m ≃ Fin n) (w : Fin n → ℂ) (i : Fin m) :
    eta_fn (fun j => w (e j)) i = eta_fn w (e i) := by
  have hr : r_fn (fun j => w (e j)) = r_fn w := normSqC_comp_equiv e w
  have hQ : Q_fn (fun j => w (e j)) = Q_fn w := cdotC_comp_equiv e w w
  have hL : L_fn (fun j => w (e j)) = L_fn w := by simp only [L_fn, L_sq, hr, hQ]
  have hρ : rho (fun j => w (e j)) = rho w := rho_comp_equiv e w
  simp only [eta_fn, hρ, hQ, hL]

lemma t_fn_comp_equiv {m n : ℕ} (e : Fin m ≃ Fin n) (w : Fin n → ℂ) :
    t_fn (fun j => w (e j)) = t_fn w := by
  have hQ : Q_fn (fun j => w (e j)) = Q_fn w := cdotC_comp_equiv e w w
  have hρ : rho (fun j => w (e j)) = rho w := rho_comp_equiv e w
  simp only [t_fn, hQ, hρ]

lemma two_indices_perm {n : ℕ} (hn : 2 ≤ n) {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) :
    ∃ σ : Equiv.Perm (Fin n),
      let hm : n - 2 + 2 = n := by omega
      let e := (finCongr hm).trans σ
      e (Fin.natAdd (n - 2) 0) = i₀ ∧ e (Fin.natAdd (n - 2) 1) = i₁ := by
  have hm : n - 2 + 2 = n := by omega
  let fc := finCongr hm
  let j₀ : Fin n := fc (Fin.natAdd (n - 2) 0)
  let j₁ : Fin n := fc (Fin.natAdd (n - 2) 1)
  have hj_ne : j₀ ≠ j₁ := by
    intro heq
    have hinj := fc.injective heq
    have : ((Fin.natAdd (n - 2) (0 : Fin 2) : Fin (n - 2 + 2)) : ℕ) =
        ((Fin.natAdd (n - 2) (1 : Fin 2) : Fin (n - 2 + 2)) : ℕ) :=
      congr_arg Fin.val hinj
    simp at this
  let s1 : Equiv.Perm (Fin n) := Equiv.swap j₀ i₀
  let s2 : Equiv.Perm (Fin n) := Equiv.swap j₁ (s1.symm i₁)
  refine ⟨s1 * s2, ?_, ?_⟩
  · change s1 (s2 j₀) = i₀
    have hj0_s1i1 : j₀ ≠ s1.symm i₁ := by
      intro heq
      have : s1 j₀ = i₁ := by rw [heq, Equiv.apply_symm_apply]
      have hs1 : s1 j₀ = i₀ := Equiv.swap_apply_left j₀ i₀
      exact hne (hs1.symm.trans this)
    rw [Equiv.swap_apply_of_ne_of_ne hj_ne hj0_s1i1]
    exact Equiv.swap_apply_left j₀ i₀
  · change s1 (s2 j₁) = i₁
    rw [Equiv.swap_apply_left, Equiv.apply_symm_apply]

def cramer1CLE (a : ℂ) (ha : a ≠ 0) : ℂ ≃L[ℂ] ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => a * v
      invFun := fun w => w / a
      map_add' := fun u v => by ring
      map_smul' := fun c v => by simp; ring
      left_inv := fun v => by dsimp; rw [mul_comm a v, mul_div_cancel_right₀ v ha]
      right_inv := fun w => by dsimp; exact mul_div_cancel₀ w ha }

def assemble2CLE {n : ℕ} (hm : n - 2 + 2 = n) (σ : Equiv.Perm (Fin n)) :
    ((Fin (n - 2) → ℂ) × (Fin 2 → ℂ)) ≃L[ℂ] (Fin n → ℂ) :=
  let e : Fin (n - 2 + 2) ≃ Fin n := (finCongr hm).trans σ
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p i => (Fin.append p.1 p.2) (e.symm i)
      invFun := fun y => (fun j => y (e (Fin.castAdd 2 j)), fun a => y (e (Fin.natAdd (n - 2) a)))
      map_add' := fun p q => by
        ext i
        induction h : e.symm i using Fin.addCases with
        | left j => dsimp; rw [h]; simp
        | right a => dsimp; rw [h]; simp
      map_smul' := fun c p => by
        ext i
        induction h : e.symm i using Fin.addCases with
        | left j => dsimp; rw [h]; simp
        | right a => dsimp; rw [h]; simp
      left_inv := fun p => by
        refine Prod.ext (funext fun j => ?_) (funext fun a => ?_)
        · have h := e.symm_apply_apply (Fin.castAdd 2 j)
          dsimp [e] at h ⊢; rw [h]; simp
        · have h := e.symm_apply_apply (Fin.natAdd (n - 2) a)
          dsimp [e] at h ⊢; rw [h]; simp
      right_inv := fun y => by
        ext i
        induction h : e.symm i using Fin.addCases with
        | left j =>
            have hi : e (Fin.castAdd 2 j) = i := by rw [← h, Equiv.apply_symm_apply]
            dsimp; rw [h]; simp [hi]
        | right a =>
            have hi : e (Fin.natAdd (n - 2) a) = i := by rw [← h, Equiv.apply_symm_apply]
            dsimp; rw [h]; simp [hi] }

def assemble1CLE {n : ℕ} (hm : n - 2 + 2 = n) (σ : Equiv.Perm (Fin n)) :
    (((Fin (n - 2) → ℂ) × ℂ) × ℂ) ≃L[ℂ] (Fin n → ℂ) :=
  let e : Fin (n - 2 + 2) ≃ Fin n := (finCongr hm).trans σ
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p i => (Fin.append p.1.1 ![p.1.2, p.2]) (e.symm i)
      invFun := fun y =>
        ((fun j => y (e (Fin.castAdd 2 j)), y (e (Fin.natAdd (n - 2) 0))),
          y (e (Fin.natAdd (n - 2) 1)))
      map_add' := fun p q => by
        ext i
        induction h : e.symm i using Fin.addCases with
        | left j => dsimp; rw [h]; simp
        | right a => dsimp; rw [h]; fin_cases a <;> simp
      map_smul' := fun c p => by
        ext i
        induction h : e.symm i using Fin.addCases with
        | left j => dsimp; rw [h]; simp
        | right a => dsimp; rw [h]; fin_cases a <;> simp
      left_inv := fun p => by
        refine Prod.ext (Prod.ext (funext fun j => ?_) ?_) ?_
        · have h := e.symm_apply_apply (Fin.castAdd 2 j)
          dsimp [e] at h ⊢; rw [h]; simp
        · have h := e.symm_apply_apply (Fin.natAdd (n - 2) 0)
          dsimp [e] at h ⊢; rw [h]; simp
        · have h := e.symm_apply_apply (Fin.natAdd (n - 2) 1)
          dsimp [e] at h ⊢; rw [h]; simp
      right_inv := fun y => by
        ext i
        induction h : e.symm i using Fin.addCases with
        | left j =>
            have hi : e (Fin.castAdd 2 j) = i := by rw [← h, Equiv.apply_symm_apply]
            dsimp; rw [h]; simp [hi]
        | right a =>
            dsimp; rw [h, Fin.append_right]
            fin_cases a
            · have hi : e (Fin.natAdd (n - 2) 0) = i := by
                rw [← Equiv.apply_symm_apply e i, h]; rfl
              simp [hi]
            · have hi : e (Fin.natAdd (n - 2) 1) = i := by
                rw [← Equiv.apply_symm_apply e i, h]; rfl
              simp [hi] }

lemma exists_two_minor_ne_zero {n : ℕ} {v w : Fin n → ℂ} (hv : v ≠ 0)
    (hindep : ∀ α β : ℂ, α • v + β • w = 0 → α = 0 ∧ β = 0) :
    ∃ i₀ i₁ : Fin n, i₀ ≠ i₁ ∧ v i₀ * w i₁ - v i₁ * w i₀ ≠ 0 := by
  have hv_ex : ∃ i₀ : Fin n, v i₀ ≠ 0 := Function.ne_iff.mp hv
  obtain ⟨i₀, hi₀⟩ := hv_ex
  have hi₁ : ∃ i₁ : Fin n, v i₀ * w i₁ - v i₁ * w i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hpair := hindep (w i₀) (-v i₀) (by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      linear_combination -(hall i))
    exact hi₀ (neg_eq_zero.mp hpair.2)
  obtain ⟨i₁, hdet⟩ := hi₁
  have hne : i₀ ≠ i₁ := by
    intro heq
    subst heq
    exact hdet (by ring)
  exact ⟨i₀, i₁, hne, hdet⟩

lemma exists_indep_pair {n : ℕ} {η g : Fin n → ℂ} (hg : g ≠ 0)
    (hnot : ¬ ∃ c : ℂ, η = c • g) :
    ∃ i_r i_b : Fin n, i_r ≠ i_b ∧ g i_b ≠ 0 ∧ η i_r * g i_b - η i_b * g i_r ≠ 0 := by
  obtain ⟨i_b, hib⟩ := Function.ne_iff.mp hg
  have hir : ∃ i_r : Fin n, η i_r * g i_b - η i_b * g i_r ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hnot
    refine ⟨η i_b / g i_b, ?_⟩
    ext i
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hib]
    linear_combination hall i
  obtain ⟨i_r, hdet⟩ := hir
  have hne : i_r ≠ i_b := by
    intro heq
    subst heq
    exact hdet (by ring)
  exact ⟨i_r, i_b, hne, hib, hdet⟩

lemma exists_rat_complex_near (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℚ × ℚ, ‖z - ⟨(q.1 : ℝ), (q.2 : ℝ)⟩‖ < ε := by
  obtain ⟨q1, hq1_l, hq1_u⟩ := exists_rat_btwn (by linarith : z.re - ε / 3 < z.re)
  obtain ⟨q2, hq2_l, hq2_u⟩ := exists_rat_btwn (by linarith : z.im - ε / 3 < z.im)
  refine ⟨(q1, q2), ?_⟩
  have h1 : |z.re - (q1 : ℝ)| < ε / 3 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have h2 : |z.im - (q2 : ℝ)| < ε / 3 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have htri : ‖z - ⟨(q1 : ℝ), (q2 : ℝ)⟩‖ ≤ |z.re - (q1 : ℝ)| + |z.im - (q2 : ℝ)| := by
    have := Complex.norm_le_abs_re_add_abs_im (z - ⟨(q1 : ℝ), (q2 : ℝ)⟩)
    simpa using this
  linarith

lemma exists_rat_disc_in_ball (r₀ : ℂ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (c_q : ℚ × ℚ) (ε_q r_W_q : ℚ),
      0 < (ε_q : ℝ) ∧ (ε_q : ℝ) < (r_W_q : ℝ) ∧
      r₀ ∈ ball (⟨(c_q.1 : ℝ), (c_q.2 : ℝ)⟩ : ℂ) (ε_q : ℝ) ∧
      closedBall (⟨(c_q.1 : ℝ), (c_q.2 : ℝ)⟩ : ℂ) (ε_q : ℝ) ⊆
        ball (⟨(c_q.1 : ℝ), (c_q.2 : ℝ)⟩ : ℂ) (r_W_q : ℝ) ∧
      ball (⟨(c_q.1 : ℝ), (c_q.2 : ℝ)⟩ : ℂ) (r_W_q : ℝ) ⊆ ball r₀ ε₀ := by
  obtain ⟨ε_q, hε_l, hε_u⟩ := exists_rat_btwn (by linarith : ε₀ / 6 < ε₀ / 3)
  obtain ⟨r_W_q, hrW_l, hrW_u⟩ := exists_rat_btwn (by linarith : (ε_q : ℝ) < ε₀ / 2)
  have hε_pos : (0 : ℝ) < (ε_q : ℝ) := by linarith
  obtain ⟨c_q, hc_lt⟩ := exists_rat_complex_near r₀ (by linarith : 0 < (ε_q : ℝ) / 2)
  let c_r : ℂ := ⟨(c_q.1 : ℝ), (c_q.2 : ℝ)⟩
  refine ⟨c_q, ε_q, r_W_q, hε_pos, hrW_l, ?_, ?_, ?_⟩
  · rw [mem_ball, dist_eq_norm]
    linarith
  · intro w hw
    rw [mem_closedBall] at hw
    rw [mem_ball]
    exact hw.trans_lt hrW_l
  · intro w hw
    rw [mem_ball, dist_eq_norm] at hw ⊢
    calc
      ‖w - r₀‖ = ‖(w - c_r) + (c_r - r₀)‖ := by congr 1; ring
      _ ≤ ‖w - c_r‖ + ‖c_r - r₀‖ := norm_add_le _ _
      _ = ‖w - c_r‖ + ‖r₀ - c_r‖ := by rw [norm_sub_rev r₀ c_r]
      _ < (r_W_q : ℝ) + (ε_q : ℝ) / 2 := add_lt_add hw hc_lt
      _ < ε₀ := by linarith

lemma exists_rat_pi_ball_in_ball {m : ℕ} (z₀ : Fin m → ℂ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ (z_q : Fin m → ℚ × ℚ) (δ_q : ℚ),
      0 < (δ_q : ℝ) ∧
      z₀ ∈ ball (fun k => (⟨((z_q k).1 : ℝ), ((z_q k).2 : ℝ)⟩ : ℂ)) (δ_q : ℝ) ∧
      ball (fun k => (⟨((z_q k).1 : ℝ), ((z_q k).2 : ℝ)⟩ : ℂ)) (δ_q : ℝ) ⊆ ball z₀ δ₀ := by
  obtain ⟨δ_q, hδ_l, hδ_u⟩ := exists_rat_btwn (by linarith : 0 < δ₀ / 3)
  choose z_q hz_q using fun k : Fin m => exists_rat_complex_near (z₀ k) hδ_l
  let z_c : Fin m → ℂ := fun k => ⟨((z_q k).1 : ℝ), ((z_q k).2 : ℝ)⟩
  refine ⟨z_q, δ_q, hδ_l, ?_, ?_⟩
  · rw [mem_ball, dist_pi_lt_iff hδ_l]
    intro k
    simpa [dist_eq_norm, z_c] using hz_q k
  · intro z hz
    rw [mem_ball] at hz ⊢
    have hdist0 : dist z₀ z_c < (δ_q : ℝ) := (dist_pi_lt_iff hδ_l).mpr fun k => by
      simpa [dist_eq_norm, z_c] using hz_q k
    calc
      dist z z₀ ≤ dist z z_c + dist z_c z₀ := dist_triangle _ _ _
      _ = dist z z_c + dist z₀ z_c := by rw [dist_comm z_c z₀]
      _ < (δ_q : ℝ) + (δ_q : ℝ) := add_lt_add hz hdist0
      _ < δ₀ := by linarith

lemma isolated_zero_of_analyticAt {φ : ℂ → ℂ} {r₀ : ℂ}
    (hφ : AnalyticAt ℂ φ r₀) (h0 : φ r₀ = 0) (hne : analyticOrderAt φ r₀ ≠ ⊤) :
    1 ≤ analyticOrderNatAt φ r₀ ∧
      ∃ ε₀ > 0, ∀ r ∈ ball r₀ ε₀, φ r = 0 → r = r₀ := by
  have hd_pos : 1 ≤ analyticOrderNatAt φ r₀ := by
    have hne0 : analyticOrderAt φ r₀ ≠ 0 := by
      rw [ne_eq, analyticOrderAt_eq_zero]
      push Not
      exact ⟨hφ, h0⟩
    have hcast : (analyticOrderNatAt φ r₀ : ℕ∞) = analyticOrderAt φ r₀ :=
      Nat.cast_analyticOrderNatAt hne
    by_contra hlt
    have hz : analyticOrderNatAt φ r₀ = 0 := by omega
    rw [hz, Nat.cast_zero] at hcast
    exact hne0 hcast.symm
  obtain ⟨g, hg_an, hg0, hfac⟩ := hφ.analyticOrderAt_ne_top.mp hne
  have hg_ne_nhds : ∀ᶠ r in 𝓝 r₀, g r ≠ 0 := hg_an.continuousAt.eventually_ne hg0
  rcases Metric.mem_nhds_iff.mp (hfac.and hg_ne_nhds) with ⟨ε₀, hε₀_pos, hε₀_sub⟩
  refine ⟨hd_pos, ε₀, hε₀_pos, fun r hr hφr => ?_⟩
  obtain ⟨hfac_r, hg_r⟩ := hε₀_sub hr
  have hmul : (r - r₀) ^ analyticOrderNatAt φ r₀ * g r = 0 := by
    simpa [smul_eq_mul] using hfac_r.symm.trans hφr
  have hpow : (r - r₀) ^ analyticOrderNatAt φ r₀ = 0 :=
    (mul_eq_zero.mp hmul).resolve_right hg_r
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow)

lemma mvPolynomial_eval_contDiffAt {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : E →L[ℂ] (Fin n → ℂ)) (P : MvPolynomial (Fin n) ℂ) (x : E) :
    ContDiffAt ℂ ω (fun p : E => MvPolynomial.eval (L p) P) x :=
  ((analyticAt_mvPolynomial_eval P (L x)).comp (L.analyticAt x)).contDiffAt

def evalCompCLM {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : E →L[ℂ] (Fin n → ℂ)) (P : MvPolynomial (Fin n) ℂ) (x : E) : E →L[ℂ] ℂ :=
  (LinearMap.toContinuousLinearMap
    { toFun := fun v => ∑ i : Fin n, MvPolynomial.eval (L x) (pderiv i P) * v i
      map_add' := fun a b => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r a => by
        dsimp
        simp [Finset.mul_sum, mul_left_comm] }) ∘L L

lemma analyticAt_prodMk {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E → F} {g : E → G} {x : E} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y => (f y, g y)) x := by
  have hfn : (fun y => (f y, g y)) =
      fun y => ContinuousLinearMap.inl ℂ F G (f y) + ContinuousLinearMap.inr ℂ F G (g y) := by
    ext y <;> simp
  rw [hfn]
  exact ((ContinuousLinearMap.inl ℂ F G).analyticAt _ |>.comp hf).add
    ((ContinuousLinearMap.inr ℂ F G).analyticAt _ |>.comp hg)

lemma analyticAt_comp' {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (g : F → G) (f : E → F) {x : E}
    (hg : AnalyticAt ℂ g (f x)) (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun y => g (f y)) x :=
  hg.comp hf

lemma analyticAt_comp_prodMk {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (φ : F × G → H) {f : E → F} {g : E → G} {x : E}
    (hφ : AnalyticAt ℂ φ (f x, g x)) (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y => φ (f y, g y)) x :=
  analyticAt_comp' φ (fun y => (f y, g y)) hφ (analyticAt_prodMk hf hg)

lemma analyticOrderAt_le_one_of_hasDerivAt_ne_zero {f : ℂ → ℂ} {c : ℂ}
    (hf : AnalyticAt ℂ f 0) (hd : HasDerivAt f c 0) (hc : c ≠ 0) :
    analyticOrderAt f 0 ≤ 1 := by
  by_contra hgt
  push Not at hgt
  rcases eq_or_ne (analyticOrderAt f 0) ⊤ with htop | hne_top
  · have hev0 := analyticOrderAt_eq_top.mp htop
    have hd0 : deriv f 0 = 0 :=
      (EventuallyEq.deriv_eq hev0).trans (congrFun (deriv_const' (0 : ℂ)) 0)
    exact hc (hd.deriv.symm.trans hd0)
  · obtain ⟨k, hk_eq⟩ := ENat.ne_top_iff_exists.mp hne_top
    rw [← hk_eq] at hgt
    have hk2 : 2 ≤ k := by exact_mod_cast hgt
    obtain ⟨ψ, hψ_an, _, hψ_fac⟩ := hf.analyticOrderAt_eq_natCast.mp hk_eq.symm
    have hhd0 : HasDerivAt (fun t : ℂ => t ^ k • ψ t)
        (((k : ℂ) * (0 : ℂ) ^ (k - 1)) • ψ 0 + (0 : ℂ) ^ k • deriv ψ 0) 0 :=
      ((hasDerivAt_pow k 0).smul hψ_an.differentiableAt.hasDerivAt).congr_deriv (add_comm _ _)
    have heq_f : f =ᶠ[𝓝 (0 : ℂ)] fun t => t ^ k • ψ t := by
      filter_upwards [hψ_fac] with t ht
      simpa [sub_zero] using ht
    have hderiv_z := hhd0.congr_of_eventuallyEq heq_f
    have h0_val : (((k : ℂ) * (0 : ℂ) ^ (k - 1)) • ψ 0 + (0 : ℂ) ^ k • deriv ψ 0) = 0 := by
      have hk1 : k - 1 ≠ 0 := by omega
      have hk0 : k ≠ 0 := by omega
      simp [zero_pow hk1, zero_pow hk0]
    rw [h0_val] at hderiv_z
    exact hc (hd.unique hderiv_z)

lemma normSqC_sub_zero_mul_le_of_analyticAt {n : ℕ} {γ : ℂ → (Fin n → ℂ)}
    {x₀ η : Fin n → ℂ} (hγ : AnalyticAt ℂ γ 0) (hγ0 : γ 0 = x₀) :
    ∃ M : ℝ, ∀ᶠ s in 𝓝 (0 : ℂ),
      normSqC (fun idx => γ s idx - x₀ idx - (0 : ℂ) * η idx) ≤ M * ‖s‖ ^ (2 * 1) := by
  refine ⟨(‖deriv γ 0‖ + 1) ^ 2 * (n : ℝ) + 1, ?_⟩
  have hd_y := hγ.differentiableAt.hasDerivAt
  have hlittle := hd_y.isLittleO.bound (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hlittle] with s hs
  rw [sub_zero, hγ0] at hs
  have hnorm_le : ‖γ s - x₀‖ ≤ (1 + ‖deriv γ 0‖) * ‖s‖ := by
    have h1 := norm_sub_norm_le (γ s - x₀) (s • deriv γ 0)
    rw [norm_smul] at h1
    linarith [mul_one ‖s‖]
  have hnsq := normSqC_le_mul_norm_sq (γ s - x₀)
  have hnsq' : normSqC (fun idx => γ s idx - x₀ idx - (0 : ℂ) * η idx) = normSqC (γ s - x₀) := by
    congr 1; ext idx; simp only [Pi.sub_apply]; ring
  rw [hnsq', pow_mul, pow_one]
  calc
    normSqC (γ s - x₀) ≤ (n : ℝ) * ‖γ s - x₀‖ ^ 2 := hnsq
    _ ≤ (n : ℝ) * ((1 + ‖deriv γ 0‖) * ‖s‖) ^ 2 := by gcongr
    _ = ((1 + ‖deriv γ 0‖) ^ 2 * (n : ℝ)) * ‖s‖ ^ 2 := by ring
    _ ≤ ((‖deriv γ 0‖ + 1) ^ 2 * (n : ℝ) + 1) * ‖s‖ ^ 2 := by
          have hn0 : 0 ≤ ((‖deriv γ 0‖ + 1) ^ 2 * (n : ℝ)) := by positivity
          nlinarith [sq_nonneg ‖s‖]

lemma mvPolynomial_eval_comp_fderiv {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : E →L[ℂ] (Fin n → ℂ)) (P : MvPolynomial (Fin n) ℂ) (x : E) :
    HasFDerivAt (fun p : E => MvPolynomial.eval (L p) P) (evalCompCLM L P x) x :=
  (hasFDerivAt_mvPolynomial_eval P (L x)).comp x L.hasFDerivAt

lemma analyticOnNhd_fin2 {m : ℕ} {U : Set (Fin m → ℂ)} {f : (Fin m → ℂ) → (Fin 2 → ℂ)}
    (hU : IsOpen U) (hf : ∀ z ∈ U, DifferentiableAt ℂ f z) :
    AnalyticOnNhd ℂ f U := by
  have hcomp : ∀ k : Fin 2, AnalyticOnNhd ℂ (fun z => f z k) U := by
    intro k
    refine differentiableOn_analyticOnNhd_fin hU fun z hz => ?_
    have hk : DifferentiableAt ℂ (fun w => f w k) z :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) k).differentiableAt).comp z (hf z hz)
    exact hk.differentiableWithinAt
  intro z hz
  have hsum : f = fun w => f w 0 • (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) +
      f w 1 • (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) := by
    ext w i; fin_cases i <;> simp
  rw [hsum]
  exact ((hcomp 0 z hz).smul analyticAt_const).add ((hcomp 1 z hz).smul analyticAt_const)

lemma cdotC_grad_gradSq_zero {n m : ℕ} {u : MvPolynomial (Fin n) ℝ}
    (hm : 2 ≤ m) (hdvd : gradSq u ∣ infLap u) {x : Fin n → ℂ} (hx : x ∈ levelNullSet u) :
    cdotC (fun i => MvPolynomial.eval x (pderiv i (ofRealPoly u)))
      (fun i => MvPolynomial.eval x (pderiv i (gradSq (ofRealPoly u)))) = 0 := by
  let _ := hm
  let U := ofRealPoly u
  let G := gradSq U
  obtain ⟨K_R, hK_R⟩ := hdvd
  have hinfLap_eq : infLap U = ofRealPoly K_R * G := by
    have hinf_R : ofRealPoly (infLap u) = infLap U := infLap_ofRealPoly u
    have hG_R : ofRealPoly (gradSq u) = G := (gradSq_ofRealPoly u).symm
    rw [← hinf_R, hK_R, map_mul, hG_R, mul_comm]
  have hid := congr_arg (MvPolynomial.eval x) (gradDir_gradSq U)
  simp only [gradDir, map_sum, map_mul, map_ofNat] at hid
  change cdotC (fun i => MvPolynomial.eval x (pderiv i U))
      (fun i => MvPolynomial.eval x (pderiv i G)) =
      2 * MvPolynomial.eval x (infLap U) at hid
  rw [hid, hinfLap_eq, MvPolynomial.eval_mul, hx.2, mul_zero, mul_zero]

end PermHelpers

section ParallelCharts

lemma codim2_parallel_chart_null {n m : ℕ} (hn : 3 ≤ n) (hm_deg : 2 ≤ m)
    {u : MvPolynomial (Fin n) ℝ} (hu : u.IsHomogeneous m) (hdvd : gradSq u ∣ infLap u)
    (σ : Equiv.Perm (Fin n)) :
    let hm : n - 2 + 2 = n := by omega
    let e := (finCongr hm).trans σ
    let U := ofRealPoly u
    let G := gradSq U
    let S_σ : Set (Fin n → ℂ) :=
      {y | y ∈ levelNullSet u ∧
        MvPolynomial.eval y (pderiv (e (Fin.natAdd (n - 2) 0)) U) *
            MvPolynomial.eval y (pderiv (e (Fin.natAdd (n - 2) 1)) G) -
          MvPolynomial.eval y (pderiv (e (Fin.natAdd (n - 2) 1)) U) *
            MvPolynomial.eval y (pderiv (e (Fin.natAdd (n - 2) 0)) G) ≠ 0}
    volume {a : Fin n → ℂ | ∃ y ∈ S_σ,
      (∀ z ∈ levelNullSet u, rho (y - a) ≤ rho (z - a)) ∧
      ¬ IsRealRay (y - a) ∧
      (∀ z ∈ levelNullSet u, rho (z - a) ≤ rho (y - a) → ¬ IsRealRay (z - a)) ∧
      (∃ c : ℂ, eta_fn (y - a) = c • fun i => MvPolynomial.eval y (pderiv i U))} = 0 := by
  intro hm e U G S_σ
  let mm := n - 2
  let L := assemble2CLE hm σ
  let Φ : ((Fin mm → ℂ) × (Fin 2 → ℂ)) → (Fin 2 → ℂ) :=
    fun p => ![MvPolynomial.eval (L p) U - 1, MvPolynomial.eval (L p) G]
  have hchart_at : ∀ y₀ ∈ S_σ, ∃ (V₀ : Set (Fin n → ℂ)) (U₀ : Set (Fin mm → ℂ))
      (f₀ : (Fin mm → ℂ) → (Fin 2 → ℂ)),
      IsOpen V₀ ∧ y₀ ∈ V₀ ∧ IsOpen U₀ ∧ AnalyticOnNhd ℂ f₀ U₀ ∧
      ∀ a : Fin n → ℂ, ∀ y ∈ V₀ ∩ S_σ,
        (∀ z ∈ levelNullSet u, rho (y - a) ≤ rho (z - a)) →
        ¬ IsRealRay (y - a) →
        (∀ z ∈ levelNullSet u, rho (z - a) ≤ rho (y - a) → ¬ IsRealRay (z - a)) →
        (∃ c : ℂ, eta_fn (y - a) = c • fun i => MvPolynomial.eval y (pderiv i U)) →
        ∃ z ∈ U₀, ∃ c₂ : Fin 2 → ℂ, (z, c₂) ∈ CurvedGraphValidSet U₀ f₀ ∧
          ∃ t : ℂ, centerMap f₀ z c₂ t = fun i => a (e i) := by
    intro y₀ hy₀
    have hy₀_X : y₀ ∈ levelNullSet u := hy₀.1
    have hdet₀ : MvPolynomial.eval y₀ (pderiv (e (Fin.natAdd mm 0)) U) *
          MvPolynomial.eval y₀ (pderiv (e (Fin.natAdd mm 1)) G) -
        MvPolynomial.eval y₀ (pderiv (e (Fin.natAdd mm 1)) U) *
          MvPolynomial.eval y₀ (pderiv (e (Fin.natAdd mm 0)) G) ≠ 0 := hy₀.2
    let p₀ := L.symm y₀
    have hLp₀ : L p₀ = y₀ := L.apply_symm_apply y₀
    have hΦ_cd : ContDiffAt ℂ ω Φ p₀ := by
      have h0 : ContDiffAt ℂ ω (fun p => MvPolynomial.eval (L p) U - 1) p₀ :=
        (mvPolynomial_eval_contDiffAt L.toContinuousLinearMap U p₀).sub contDiffAt_const
      have h1 : ContDiffAt ℂ ω (fun p => MvPolynomial.eval (L p) G) p₀ :=
        mvPolynomial_eval_contDiffAt L.toContinuousLinearMap G p₀
      have hsum : Φ = fun p => (MvPolynomial.eval (L p) U - 1) • (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) +
          (MvPolynomial.eval (L p) G) • (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) := by
        ext p i; fin_cases i <;> simp [Φ]
      rw [hsum]
      exact (h0.smul contDiffAt_const).add (h1.smul contDiffAt_const)
    let e_w : (Fin 2 → ℂ) ≃L[ℂ] (Fin 2 → ℂ) := cramer2CLE
      (MvPolynomial.eval y₀ (pderiv (e (Fin.natAdd mm 0)) U))
      (MvPolynomial.eval y₀ (pderiv (e (Fin.natAdd mm 1)) U))
      (MvPolynomial.eval y₀ (pderiv (e (Fin.natAdd mm 0)) G))
      (MvPolynomial.eval y₀ (pderiv (e (Fin.natAdd mm 1)) G)) hdet₀
    have hΦ_fderiv : HasFDerivAt Φ
        (((evalCompCLM L.toContinuousLinearMap U p₀).smulRight
            (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ)) +
          ((evalCompCLM L.toContinuousLinearMap G p₀).smulRight
            (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ))) p₀ := by
      have h0 := (mvPolynomial_eval_comp_fderiv L.toContinuousLinearMap U p₀).sub_const 1
      have h1 := mvPolynomial_eval_comp_fderiv L.toContinuousLinearMap G p₀
      have hsum : Φ = fun p => (MvPolynomial.eval (L p) U - 1) • (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) +
          (MvPolynomial.eval (L p) G) • (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) := by
        ext p i; fin_cases i <;> simp [Φ]
      rw [hsum]
      exact (h0.smul_const _).add (h1.smul_const _)
    have hinr_eq : fderiv ℂ Φ p₀ ∘L ContinuousLinearMap.inr ℂ (Fin mm → ℂ) (Fin 2 → ℂ) =
        (e_w : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) := by
      rw [hΦ_fderiv.fderiv]
      refine ContinuousLinearMap.ext fun w => funext fun a => ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
        add_apply, ContinuousLinearMap.smulRight_apply,
        evalCompCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk]
      have hsum_w : ∀ P : MvPolynomial (Fin n) ℂ,
          (∑ i : Fin n, MvPolynomial.eval (L p₀) (pderiv i P) *
              L ((0 : Fin mm → ℂ), w) i) =
            MvPolynomial.eval y₀ (pderiv (e (Fin.natAdd mm 0)) P) * w 0 +
              MvPolynomial.eval y₀ (pderiv (e (Fin.natAdd mm 1)) P) * w 1 := by
        intro P
        have hcomp : (∑ i : Fin n, MvPolynomial.eval (L p₀) (pderiv i P) * L (0, w) i) =
            ∑ k : Fin (n - 2 + 2), MvPolynomial.eval (L p₀) (pderiv (e k) P) *
              L (0, w) (e k) :=
          (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
        rw [hcomp, Fin.sum_univ_add, Fin.sum_univ_two]
        have hleft : (∑ k : Fin (n - 2), MvPolynomial.eval (L p₀) (pderiv (e (Fin.castAdd 2 k)) P) *
            L (0, w) (e (Fin.castAdd 2 k))) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          have hek : e.symm (e (Fin.castAdd 2 k)) = Fin.castAdd 2 k := e.symm_apply_apply _
          change MvPolynomial.eval (L p₀) _ * (Fin.append (0 : Fin mm → ℂ) w) (e.symm (e (Fin.castAdd 2 k))) = 0
          rw [hek, Fin.append_left]
          simp
        have hr0 : L (0, w) (e (Fin.natAdd mm 0)) = w 0 := by
          change (Fin.append (0 : Fin mm → ℂ) w) (e.symm (e (Fin.natAdd (n - 2) 0))) = w 0
          rw [e.symm_apply_apply, Fin.append_right]
        have hr1 : L (0, w) (e (Fin.natAdd mm 1)) = w 1 := by
          change (Fin.append (0 : Fin mm → ℂ) w) (e.symm (e (Fin.natAdd (n - 2) 1))) = w 1
          rw [e.symm_apply_apply, Fin.append_right]
        rw [hleft, zero_add, hr0, hr1, hLp₀]
      fin_cases a
      · simp [hsum_w U, e_w, cramer2CLE]
      · simp [hsum_w G, e_w, cramer2CLE]
    have hinv : (fderiv ℂ Φ p₀ ∘L ContinuousLinearMap.inr ℂ (Fin mm → ℂ) (Fin 2 → ℂ)).IsInvertible :=
      ⟨e_w, hinr_eq.symm⟩
    let f₀ : (Fin mm → ℂ) → (Fin 2 → ℂ) := hΦ_cd.implicitFunction omega_ne_zero' hinv
    have hf₀_cd : ContDiffAt ℂ ω f₀ p₀.1 := hΦ_cd.contDiffAt_implicitFunction omega_ne_zero' hinv
    have hf₀_cd1 : ContDiffAt ℂ 1 f₀ p₀.1 := hf₀_cd.of_le (by simp : (1 : ℕ∞ω) ≤ ω)
    have hf₀_diff_nhds : ∀ᶠ z in 𝓝 p₀.1, DifferentiableAt ℂ f₀ z :=
      (hf₀_cd1.eventually (by simp)).mono fun _ h =>
        h.differentiableAt (by simp : (1 : ℕ∞ω) ≠ 0)
    have hΦ_p₀ : Φ p₀ = 0 := by
      dsimp [Φ, U, G]
      rw [hLp₀]
      ext i; fin_cases i
      · simp [hy₀_X.1]
      · simp [hy₀_X.2]
    have hev_eq : ∀ᶠ p in 𝓝 p₀, Φ p = 0 ↔ f₀ p.1 = p.2 := by
      simpa [hΦ_p₀] using hΦ_cd.eventually_apply_eq_iff_implicitFunction omega_ne_zero' hinv
    have hev_app : ∀ᶠ z in 𝓝 p₀.1, Φ (z, f₀ z) = 0 := by
      simpa [hΦ_p₀] using hΦ_cd.eventually_apply_implicitFunction omega_ne_zero' hinv
    rcases Metric.mem_nhds_iff.mp (hf₀_diff_nhds.and hev_app) with ⟨r_z, hr_z_pos, hr_z_sub⟩
    rcases Metric.mem_nhds_iff.mp hev_eq with ⟨r_p, hr_p_pos, hr_p_sub⟩
    let r₀ := min r_z r_p
    have hr₀_pos : 0 < r₀ := lt_min hr_z_pos hr_p_pos
    let U₀ : Set (Fin mm → ℂ) := ball p₀.1 r₀
    let W₀ : Set (Fin 2 → ℂ) := ball p₀.2 r_p
    let V₀ : Set (Fin n → ℂ) := L.symm ⁻¹' (U₀ ×ˢ W₀)
    have hU₀_open : IsOpen U₀ := isOpen_ball
    have hV₀_open : IsOpen V₀ := (hU₀_open.prod isOpen_ball).preimage L.symm.continuous
    have hy₀_V₀ : y₀ ∈ V₀ := ⟨mem_ball_self hr₀_pos, mem_ball_self hr_p_pos⟩
    have hf₀_diff_U₀ : ∀ z ∈ U₀, DifferentiableAt ℂ f₀ z := fun z hz =>
      (hr_z_sub ((mem_ball.mp hz).trans_le (min_le_left _ _))).1
    have hf₀_an : AnalyticOnNhd ℂ f₀ U₀ := analyticOnNhd_fin2 hU₀_open hf₀_diff_U₀
    have hX_graph : ∀ z ∈ U₀, L (z, f₀ z) ∈ levelNullSet u := by
      intro z hz
      have hΦz : Φ (z, f₀ z) = 0 := (hr_z_sub ((mem_ball.mp hz).trans_le (min_le_left _ _))).2
      have h0 := congr_fun hΦz 0
      have h1 := congr_fun hΦz 1
      simp only [Φ, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      exact ⟨sub_eq_zero.mp h0, h1⟩
    refine ⟨V₀, U₀, f₀, hV₀_open, hy₀_V₀, hU₀_open, hf₀_an, ?_⟩
    intro a y ⟨hy_V₀, hy_S⟩ hmin hw hno_min ⟨c_par, hc_par⟩
    let p := L.symm y
    have hp_mem : p ∈ U₀ ×ˢ W₀ := hy_V₀
    have hz_mem : p.1 ∈ U₀ := hp_mem.1
    have hp_ball : p ∈ ball p₀ r_p := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨(mem_ball.mp hp_mem.1).trans_le (min_le_right _ _), mem_ball.mp hp_mem.2⟩
    have hy_Lp : y = L p := (L.apply_symm_apply y).symm
    have hΦp : Φ p = 0 := by
      ext i; fin_cases i
      · simp [Φ, ← hy_Lp]; exact sub_eq_zero.mpr hy_S.1.1
      · simp [Φ, ← hy_Lp]; exact hy_S.1.2
    have hfp : f₀ p.1 = p.2 := (hr_p_sub hp_ball).mp hΦp
    have hy_graph : graphMap f₀ p.1 = fun k => y (e k) := by
      ext k
      rw [hy_Lp]
      change (Fin.append p.1 (f₀ p.1)) k = (Fin.append p.1 p.2) (e.symm (e k))
      rw [e.symm_apply_apply, hfp]
    let gU : Fin n → ℂ := fun i => MvPolynomial.eval y (pderiv i U)
    let gG : Fin n → ℂ := fun i => MvPolynomial.eval y (pderiv i G)
    let c₂ : Fin 2 → ℂ := fun j => eta_fn (y - a) (e (Fin.natAdd mm j))
    have hhorth_UG : ∀ (P : MvPolynomial (Fin n) ℂ),
        (∀ z' ∈ U₀, MvPolynomial.eval (L (z', f₀ z')) P = MvPolynomial.eval (L (p.1, f₀ p.1)) P) →
        ∀ b : Fin mm → ℂ,
          cdotC (fun k => MvPolynomial.eval y (pderiv (e k) P))
            (Fin.append b (fderiv ℂ f₀ p.1 b)) = 0 := by
      intro P hconst b
      have hfd1 : HasFDerivAt (fun z' => (z', f₀ z'))
          ((ContinuousLinearMap.id ℂ (Fin mm → ℂ)).prod (fderiv ℂ f₀ p.1)) p.1 :=
        (ContinuousLinearMap.id ℂ (Fin mm → ℂ)).hasFDerivAt.prodMk (hf₀_diff_U₀ p.1 hz_mem).hasFDerivAt
      have hfd2 : HasFDerivAt (fun z' => MvPolynomial.eval (L (z', f₀ z')) P)
          ((evalCompCLM L.toContinuousLinearMap P (p.1, f₀ p.1)).comp
            ((ContinuousLinearMap.id ℂ (Fin mm → ℂ)).prod (fderiv ℂ f₀ p.1))) p.1 := by
        change HasFDerivAt ((fun q => MvPolynomial.eval (L q) P) ∘ (fun z' => (z', f₀ z'))) _ p.1
        exact (mvPolynomial_eval_comp_fderiv L.toContinuousLinearMap P (p.1, f₀ p.1)).comp p.1 hfd1
      have hev_const : (fun z' => MvPolynomial.eval (L (z', f₀ z')) P) =ᶠ[𝓝 p.1]
          fun _ => MvPolynomial.eval (L (p.1, f₀ p.1)) P := by
        filter_upwards [hU₀_open.mem_nhds hz_mem] with z' hz'
        exact hconst z' hz'
      have hfd0 : HasFDerivAt (fun z' => MvPolynomial.eval (L (z', f₀ z')) P)
          (0 : (Fin mm → ℂ) →L[ℂ] ℂ) p.1 :=
        (hasFDerivAt_const (𝕜 := ℂ) (MvPolynomial.eval (L (p.1, f₀ p.1)) P) p.1).congr_of_eventuallyEq
          hev_const
      have hzero_b := congr_arg (fun T : (Fin mm → ℂ) →L[ℂ] ℂ => T b) (hfd2.unique hfd0)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, zero_apply, evalCompCLM,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk] at hzero_b
      have hLp_y : L (p.1, f₀ p.1) = y := by rw [hfp]; exact hy_Lp.symm
      change (∑ i : Fin n, MvPolynomial.eval (L (p.1, f₀ p.1)) (pderiv i P) *
        L (b, fderiv ℂ f₀ p.1 b) i) = 0 at hzero_b
      rw [hLp_y] at hzero_b
      have hcomp := (Fintype.sum_equiv e
        (fun k => MvPolynomial.eval y (pderiv (e k) P) * L (b, fderiv ℂ f₀ p.1 b) (e k))
        (fun i => MvPolynomial.eval y (pderiv i P) * L (b, fderiv ℂ f₀ p.1 b) i)
        (fun _ => rfl)).symm
      rw [hcomp] at hzero_b
      convert hzero_b using 1
      dsimp [cdotC]
      refine Finset.sum_congr rfl fun k _ => ?_
      change _ * (Fin.append b (fderiv ℂ f₀ p.1 b)) k =
        _ * (Fin.append b (fderiv ℂ f₀ p.1 b)) (e.symm (e k))
      rw [e.symm_apply_apply]
    have horth_U := hhorth_UG U (fun z' hz' => by rw [(hX_graph z' hz').1, (hX_graph p.1 hz_mem).1])
    have horth_G := hhorth_UG G (fun z' hz' => by rw [(hX_graph z' hz').2, (hX_graph p.1 hz_mem).2])
    have horth_eta : ∀ b : Fin mm → ℂ,
        cdotC (fun k => eta_fn (y - a) (e k)) (Fin.append b (fderiv ℂ f₀ p.1 b)) = 0 := by
      intro b
      have heq : (fun k => eta_fn (y - a) (e k)) =
          c_par • fun k => MvPolynomial.eval y (pderiv (e k) U) := by
        ext k
        exact congr_fun hc_par (e k)
      rw [heq, cdotC_smul_left, horth_U b, mul_zero]
    have heta_eq : (fun k => eta_fn (y - a) (e k)) = etaGraph f₀ p.1 c₂ :=
      eq_etaGraph_of_orthog f₀ p.1 _ horth_eta
    have hη_ne : eta_fn (y - a) ≠ 0 := by
      intro h0
      have h0' := congr_fun h0
      have hB0 : normSqC (eta_fn (y - a)) = 0 := by
        simp only [normSqC]
        exact Finset.sum_eq_zero fun i _ => by simp [h0' i]
      rw [normSqC_eta hw] at hB0
      linarith [rho_pos_of_not_isRealRay hw]
    have heta_graph_ne : etaGraph f₀ p.1 c₂ ≠ 0 := by
      intro h0
      apply hη_ne
      ext i
      have hi := congr_fun h0 (e.symm i)
      rw [← heta_eq] at hi
      simpa using hi
    have htan : fderiv ℂ f₀ p.1 (normalVec f₀ p.1 c₂) = c₂ := by
      obtain ⟨_, hortho_y, _⟩ := gradFlow_full hm_deg hu hdvd hy_S.1 hmin hw hno_min
      have hUG_zero : cdotC gU gG = 0 := cdotC_grad_gradSq_zero hm_deg hdvd hy_S.1
      have hηG_zero : cdotC (eta_fn (y - a)) gG = 0 := by
        rw [hc_par, cdotC_smul_left]
        simpa [gU, gG] using congrArg (c_par * ·) hUG_zero
      let b := normalVec f₀ p.1 c₂
      have heta_app : Fin.append b c₂ = etaGraph f₀ p.1 c₂ := rfl
      have hdot_U : cdotC (fun k => MvPolynomial.eval y (pderiv (e k) U))
          (Fin.append 0 (fderiv ℂ f₀ p.1 b - c₂)) = 0 := by
        have hsub_app : Fin.append (0 : Fin mm → ℂ) (fderiv ℂ f₀ p.1 b - c₂) =
            Fin.append b (fderiv ℂ f₀ p.1 b) - Fin.append b c₂ := by
          ext k
          induction k using Fin.addCases <;> simp
        have h2 : cdotC (fun k => MvPolynomial.eval y (pderiv (e k) U)) (Fin.append b c₂) = 0 := by
          rw [heta_app, ← heta_eq, cdotC_comm,
            cdotC_comp_equiv e (eta_fn (y - a)) (fun i => MvPolynomial.eval y (pderiv i U))]
          exact hortho_y
        rw [hsub_app, cdotC_sub_right, horth_U b, h2, sub_zero]
      have hdot_G : cdotC (fun k => MvPolynomial.eval y (pderiv (e k) G))
          (Fin.append 0 (fderiv ℂ f₀ p.1 b - c₂)) = 0 := by
        have hsub_app : Fin.append (0 : Fin mm → ℂ) (fderiv ℂ f₀ p.1 b - c₂) =
            Fin.append b (fderiv ℂ f₀ p.1 b) - Fin.append b c₂ := by
          ext k
          induction k using Fin.addCases <;> simp
        have h2 : cdotC (fun k => MvPolynomial.eval y (pderiv (e k) G)) (Fin.append b c₂) = 0 := by
          rw [heta_app, ← heta_eq, cdotC_comm,
            cdotC_comp_equiv e (eta_fn (y - a)) (fun i => MvPolynomial.eval y (pderiv i G))]
          exact hηG_zero
        rw [hsub_app, cdotC_sub_right, horth_G b, h2, sub_zero]
      have hdet_y : MvPolynomial.eval y (pderiv (e (Fin.natAdd mm 0)) U) *
            MvPolynomial.eval y (pderiv (e (Fin.natAdd mm 1)) G) -
          MvPolynomial.eval y (pderiv (e (Fin.natAdd mm 1)) U) *
            MvPolynomial.eval y (pderiv (e (Fin.natAdd mm 0)) G) ≠ 0 := hy_S.2
      let e_y := cramer2CLE
        (MvPolynomial.eval y (pderiv (e (Fin.natAdd mm 0)) U))
        (MvPolynomial.eval y (pderiv (e (Fin.natAdd mm 1)) U))
        (MvPolynomial.eval y (pderiv (e (Fin.natAdd mm 0)) G))
        (MvPolynomial.eval y (pderiv (e (Fin.natAdd mm 1)) G)) hdet_y
      let δ := fderiv ℂ f₀ p.1 b - c₂
      have he_y0 : e_y δ = 0 := by
        have hsum_zero : ∀ P : MvPolynomial (Fin n) ℂ,
            cdotC (fun k => MvPolynomial.eval y (pderiv (e k) P)) (Fin.append (0 : Fin mm → ℂ) δ) =
              MvPolynomial.eval y (pderiv (e (Fin.natAdd (n - 2) 0)) P) * δ 0 +
                MvPolynomial.eval y (pderiv (e (Fin.natAdd (n - 2) 1)) P) * δ 1 := by
          intro P
          dsimp [cdotC]
          rw [Fin.sum_univ_add, Fin.sum_univ_two]
          simp [Fin.append_left, Fin.append_right]
        ext j; fin_cases j
        · change MvPolynomial.eval y (pderiv (e (Fin.natAdd (n - 2) 0)) U) * δ 0 +
              MvPolynomial.eval y (pderiv (e (Fin.natAdd (n - 2) 1)) U) * δ 1 = 0
          rw [← hsum_zero U]
          exact hdot_U
        · change MvPolynomial.eval y (pderiv (e (Fin.natAdd (n - 2) 0)) G) * δ 0 +
              MvPolynomial.eval y (pderiv (e (Fin.natAdd (n - 2) 1)) G) * δ 1 = 0
          rw [← hsum_zero G]
          exact hdot_G
      exact sub_eq_zero.mp (e_y.injective (by rw [map_zero]; exact he_y0))
    have hcont : GraphContactAt f₀ p.1 c₂ := by
      let X_e : Set (Fin (n - 2 + 2) → ℂ) := {w | (fun i => w (e.symm i)) ∈ levelNullSet u}
      let a_e : Fin (n - 2 + 2) → ℂ := fun k => a (e k)
      have hmin_e : ∀ w ∈ X_e, rho (graphMap f₀ p.1 - a_e) ≤ rho (w - a_e) := by
        intro w hw_e
        have h1 : graphMap f₀ p.1 - a_e = fun k => (y - a) (e k) := by
          ext k; simp [hy_graph, a_e]
        have h2 : w - a_e = fun k => ((fun i => w (e.symm i)) - a) (e k) := by
          ext k; simp [a_e]
        rw [h1, h2, rho_comp_equiv, rho_comp_equiv]
        exact hmin _ hw_e
      have hw_e : ¬ IsRealRay (graphMap f₀ p.1 - a_e) := by
        have h1 : graphMap f₀ p.1 - a_e = fun k => (y - a) (e k) := by
          ext k; simp [hy_graph, a_e]
        rw [h1, isRealRay_comp_equiv]
        exact hw
      have hsub_e : ∀ z' ∈ U₀, graphMap f₀ z' ∈ X_e := fun z' hz' =>
        hX_graph z' hz'
      have hc_e : eta_fn (graphMap f₀ p.1 - a_e) = etaGraph f₀ p.1 c₂ := by
        have h1 : graphMap f₀ p.1 - a_e = fun k => (y - a) (e k) := by
          ext k; simp [hy_graph, a_e]
        rw [h1, ← heta_eq]
        ext k
        exact eta_fn_comp_equiv e (y - a) k
      exact contact_of_disc_min_graph hU₀_open hf₀_an hz_mem hmin_e hw_e hsub_e hc_e
    have hnoline : ¬ ∀ᶠ s in 𝓝 (0 : ℂ),
        graphMap f₀ p.1 + s • etaGraph f₀ p.1 c₂ ∈ graphMap f₀ '' U₀ := by
      intro hgerm
      apply no_line_germ_in_levelNullSet hw hno_min
      filter_upwards [hgerm] with s ⟨z', hz', hz'_eq⟩
      have hpt : y + s • eta_fn (y - a) = L (z', f₀ z') := by
        ext i
        have hi := congr_fun hz'_eq (e.symm i)
        have he1 : (graphMap f₀ p.1 + s • etaGraph f₀ p.1 c₂) (e.symm i) =
            (y + s • eta_fn (y - a)) i := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy_graph, ← heta_eq]
          simp
        rw [he1] at hi
        exact hi.symm
      rw [hpt]
      exact hX_graph z' hz'
    refine ⟨p.1, hz_mem, c₂, ⟨hz_mem, heta_graph_ne, htan, hcont, hnoline⟩, t_fn (y - a), ?_⟩
    ext k
    have hw_k := w_decomp hw (e k)
    change y (e k) - a (e k) = star (eta_fn (y - a) (e k)) / 2 + t_fn (y - a) * eta_fn (y - a) (e k) at hw_k
    have hη_k := congr_fun heta_eq k
    have hg_k := congr_fun hy_graph k
    simp only [centerMap, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hg_k, ← hη_k]
    linear_combination hw_k
  choose V_at U_at f_at hV_open hy_V hU_open hf_an hcover using
    fun y₀ : S_σ => hchart_at y₀.1 y₀.2
  obtain ⟨T, hT_count, hT_eq⟩ := TopologicalSpace.isOpen_iUnion_countable V_at hV_open
  have hsub : {a : Fin n → ℂ | ∃ y ∈ S_σ,
      (∀ z ∈ levelNullSet u, rho (y - a) ≤ rho (z - a)) ∧
      ¬ IsRealRay (y - a) ∧
      (∀ z ∈ levelNullSet u, rho (z - a) ≤ rho (y - a) → ¬ IsRealRay (z - a)) ∧
      (∃ c : ℂ, eta_fn (y - a) = c • fun i => MvPolynomial.eval y (pderiv i U))} ⊆
      ⋃ y₀ : T, {a : Fin n → ℂ | ∃ z ∈ U_at y₀.1, ∃ c₂ : Fin 2 → ℂ,
        (z, c₂) ∈ CurvedGraphValidSet (U_at y₀.1) (f_at y₀.1) ∧
        ∃ t : ℂ, centerMap (f_at y₀.1) z c₂ t = fun i => a (e i)} := by
    intro a ⟨y, hyS, hmin, hw, hno_min, hc_par⟩
    have hy_un : y ∈ ⋃ y₀ : S_σ, V_at y₀ := Set.mem_iUnion.mpr ⟨⟨y, hyS⟩, hy_V ⟨y, hyS⟩⟩
    rw [← hT_eq] at hy_un
    rcases Set.mem_iUnion₂.mp hy_un with ⟨y₀, hy₀_T, hy_Vy₀⟩
    refine Set.mem_iUnion.mpr ⟨⟨y₀, hy₀_T⟩, ?_⟩
    exact hcover y₀ a y ⟨hy_Vy₀, hyS⟩ hmin hw hno_min hc_par
  have : Countable T := hT_count.to_subtype
  refine measure_mono_null hsub (measure_iUnion_null fun y₀ => ?_)
  exact curvedGraph_centers_perm_measure_zero (by omega : 2 ≤ n) σ (hU_open y₀.1) (hf_an y₀.1)

end ParallelCharts

section IndepCharts

lemma codim1_psi_cover {n : ℕ} (hn : 3 ≤ n) (u : MvPolynomial (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) :
    let hm : n - 2 + 2 = n := by omega
    let e := (finCongr hm).trans σ
    let U := ofRealPoly u
    let mm := n - 2
    let L₁ := assemble1CLE hm σ
    let S₁ : Set (Fin n → ℂ) :=
      {y | y ∈ levelNullSet u ∧ MvPolynomial.eval y (pderiv (e (Fin.natAdd mm 1)) U) ≠ 0}
    ∃ (ι : Type) (_ : Countable ι)
      (U_ψ : ι → Set ((Fin mm → ℂ) × ℂ)) (W_b : ι → Set ℂ)
      (ψ : ι → ((Fin mm → ℂ) × ℂ) → ℂ),
      (∀ j, IsOpen (U_ψ j)) ∧
      (∀ j, IsOpen (W_b j)) ∧
      (∀ j, DifferentiableOn ℂ (ψ j) (U_ψ j)) ∧
      (∀ j, ∀ p ∈ U_ψ j, MvPolynomial.eval (L₁ (p, ψ j p)) U = 1) ∧
      (∀ j, ∀ p ∈ U_ψ j, ∀ b ∈ W_b j, MvPolynomial.eval (L₁ (p, b)) U = 1 ↔ ψ j p = b) ∧
      S₁ ⊆ ⋃ j : ι, L₁.symm ⁻¹' (U_ψ j ×ˢ W_b j) := by
  intro hm e U mm L₁ S₁
  let Φ₁ : (((Fin mm → ℂ) × ℂ) × ℂ) → ℂ := fun p => MvPolynomial.eval (L₁ p) U - 1
  have hchart_at : ∀ y₀ : S₁, ∃ (U_ψ : Set ((Fin mm → ℂ) × ℂ)) (W_b : Set ℂ)
      (ψ : ((Fin mm → ℂ) × ℂ) → ℂ),
      IsOpen U_ψ ∧ IsOpen W_b ∧ L₁.symm y₀.1 ∈ U_ψ ×ˢ W_b ∧
      DifferentiableOn ℂ ψ U_ψ ∧
      (∀ p ∈ U_ψ, MvPolynomial.eval (L₁ (p, ψ p)) U = 1) ∧
      (∀ p ∈ U_ψ, ∀ b ∈ W_b, MvPolynomial.eval (L₁ (p, b)) U = 1 ↔ ψ p = b) := by
    intro ⟨y₀, hy₀_X, hb_ne⟩
    let p₀ := L₁.symm y₀
    have hLp₀ : L₁ p₀ = y₀ := L₁.apply_symm_apply y₀
    have hΦ₁_cd : ContDiffAt ℂ ω Φ₁ p₀ :=
      (mvPolynomial_eval_contDiffAt L₁.toContinuousLinearMap U p₀).sub contDiffAt_const
    have hΦ₁_fderiv : HasFDerivAt Φ₁ (evalCompCLM L₁.toContinuousLinearMap U p₀) p₀ :=
      (mvPolynomial_eval_comp_fderiv L₁.toContinuousLinearMap U p₀).sub_const 1
    let e_b : ℂ ≃L[ℂ] ℂ := cramer1CLE (MvPolynomial.eval y₀ (pderiv (e (Fin.natAdd mm 1)) U)) hb_ne
    have hinr_eq : fderiv ℂ Φ₁ p₀ ∘L ContinuousLinearMap.inr ℂ ((Fin mm → ℂ) × ℂ) ℂ =
        (e_b : ℂ →L[ℂ] ℂ) := by
      rw [hΦ₁_fderiv.fderiv]
      refine ContinuousLinearMap.ext fun b => ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, evalCompCLM,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      have hcomp := (Fintype.sum_equiv e
        (fun k => MvPolynomial.eval (L₁ p₀) (pderiv (e k) U) * L₁ (0, b) (e k))
        (fun i => MvPolynomial.eval (L₁ p₀) (pderiv i U) * L₁ (0, b) i)
        (fun _ => rfl)).symm
      change (∑ i : Fin n, MvPolynomial.eval (L₁ p₀) (pderiv i U) * L₁ (0, b) i) = _
      rw [hcomp, Fin.sum_univ_add, Fin.sum_univ_two]
      have hleft : (∑ k : Fin (n - 2), MvPolynomial.eval (L₁ p₀) (pderiv (e (Fin.castAdd 2 k)) U) *
          L₁ (0, b) (e (Fin.castAdd 2 k))) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        change MvPolynomial.eval (L₁ p₀) _ *
          (Fin.append (0 : Fin mm → ℂ) ![(0 : ℂ), b]) (e.symm (e (Fin.castAdd 2 k))) = 0
        rw [e.symm_apply_apply, Fin.append_left]
        simp
      have hr0 : L₁ (0, b) (e (Fin.natAdd mm 0)) = 0 := by
        change (Fin.append (0 : Fin mm → ℂ) ![(0 : ℂ), b]) (e.symm (e (Fin.natAdd (n - 2) 0))) = 0
        rw [e.symm_apply_apply, Fin.append_right]
        simp
      have hr1 : L₁ (0, b) (e (Fin.natAdd mm 1)) = b := by
        change (Fin.append (0 : Fin mm → ℂ) ![(0 : ℂ), b]) (e.symm (e (Fin.natAdd (n - 2) 1))) = b
        rw [e.symm_apply_apply, Fin.append_right]
        simp
      rw [hleft, zero_add, hr0, mul_zero, zero_add, hr1, hLp₀]
      dsimp [e_b, cramer1CLE]
    have hinv : (fderiv ℂ Φ₁ p₀ ∘L ContinuousLinearMap.inr ℂ ((Fin mm → ℂ) × ℂ) ℂ).IsInvertible :=
      ⟨e_b, hinr_eq.symm⟩
    let ψ := hΦ₁_cd.implicitFunction omega_ne_zero' hinv
    have hψ_cd : ContDiffAt ℂ ω ψ p₀.1 := hΦ₁_cd.contDiffAt_implicitFunction omega_ne_zero' hinv
    have hψ_cd1 : ContDiffAt ℂ 1 ψ p₀.1 := hψ_cd.of_le (by simp : (1 : ℕ∞ω) ≤ ω)
    have hψ_diff : ∀ᶠ p in 𝓝 p₀.1, DifferentiableAt ℂ ψ p :=
      (hψ_cd1.eventually (by simp)).mono fun _ h =>
        h.differentiableAt (by simp : (1 : ℕ∞ω) ≠ 0)
    have hΦ₁_p₀ : Φ₁ p₀ = 0 := by
      dsimp [Φ₁, U]
      rw [hLp₀]
      exact sub_eq_zero.mpr hy₀_X.1
    have hev_eq : ∀ᶠ q in 𝓝 p₀, Φ₁ q = 0 ↔ ψ q.1 = q.2 := by
      simpa [hΦ₁_p₀] using hΦ₁_cd.eventually_apply_eq_iff_implicitFunction omega_ne_zero' hinv
    have hev_app : ∀ᶠ p in 𝓝 p₀.1, Φ₁ (p, ψ p) = 0 := by
      simpa [hΦ₁_p₀] using hΦ₁_cd.eventually_apply_implicitFunction omega_ne_zero' hinv
    rcases Metric.mem_nhds_iff.mp (hψ_diff.and hev_app) with ⟨r₁, hr₁_pos, hr₁_sub⟩
    rcases Metric.mem_nhds_iff.mp hev_eq with ⟨r₂, hr₂_pos, hr₂_sub⟩
    let r_p := min r₁ r₂
    have hr_p_pos : 0 < r_p := lt_min hr₁_pos hr₂_pos
    refine ⟨ball p₀.1 r_p, ball p₀.2 r₂, ψ, isOpen_ball, isOpen_ball,
      ⟨mem_ball_self hr_p_pos, mem_ball_self hr₂_pos⟩, ?_, ?_, ?_⟩
    · intro p hp
      exact (hr₁_sub ((mem_ball.mp hp).trans_le (min_le_left _ _))).1.differentiableWithinAt
    · intro p hp
      have hΦp : Φ₁ (p, ψ p) = 0 := (hr₁_sub ((mem_ball.mp hp).trans_le (min_le_left _ _))).2
      exact sub_eq_zero.mp hΦp
    · intro p hp b hb
      have hq : (p, b) ∈ ball p₀ r₂ := by
        rw [mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨(mem_ball.mp hp).trans_le (min_le_right _ _), mem_ball.mp hb⟩
      simpa [Φ₁, sub_eq_zero] using hr₂_sub hq
  choose U_at W_at ψ_at hU_open hW_open hp₀_mem hψ_diff hψ_sat hψ_iff using hchart_at
  let V_at : S₁ → Set (Fin n → ℂ) := fun y₀ => L₁.symm ⁻¹' (U_at y₀ ×ˢ W_at y₀)
  have hV_open : ∀ y₀ : S₁, IsOpen (V_at y₀) := fun y₀ =>
    ((hU_open y₀).prod (hW_open y₀)).preimage L₁.symm.continuous
  obtain ⟨T, hT_count, hT_eq⟩ := TopologicalSpace.isOpen_iUnion_countable V_at hV_open
  have : Countable T := hT_count.to_subtype
  refine ⟨T, inferInstance, fun j => U_at j.1, fun j => W_at j.1, fun j => ψ_at j.1,
    fun j => hU_open j.1, fun j => hW_open j.1,
    fun j => hψ_diff j.1, fun j => hψ_sat j.1, fun j => hψ_iff j.1, ?_⟩
  intro y hyS₁
  have hy_un : y ∈ ⋃ y₀ : S₁, V_at y₀ := Set.mem_iUnion.mpr ⟨⟨y, hyS₁⟩, hp₀_mem ⟨y, hyS₁⟩⟩
  rw [← hT_eq] at hy_un
  rcases Set.mem_iUnion₂.mp hy_un with ⟨y₀, hy₀_T, hy_V⟩
  exact Set.mem_iUnion.mpr ⟨⟨y₀, hy₀_T⟩, hy_V⟩

lemma exists_ball_ne_zero_on_sphere {m : ℕ} {P : (Fin m → ℂ) → ℂ → ℂ}
    {z₀ : Fin m → ℂ} {c_r : ℂ} {ε_r ρ₀ : ℝ} {W_r : Set ℂ}
    (hρ₀_pos : 0 < ρ₀) (hε_pos : 0 < ε_r)
    (hP_an : AnalyticOnNhd ℂ (Function.uncurry P) (ball z₀ ρ₀ ×ˢ W_r))
    (hcl_sub : closedBall c_r ε_r ⊆ W_r)
    (hsphere_ne : ∀ r ∈ sphere c_r ε_r, P z₀ r ≠ 0) :
    ∃ δ₀ > 0, δ₀ ≤ ρ₀ ∧ ∀ z ∈ ball z₀ δ₀, ∀ r ∈ sphere c_r ε_r, P z r ≠ 0 := by
  have hsph_compact : IsCompact (sphere c_r ε_r) := isCompact_sphere c_r ε_r
  have hcont_un : ∀ r ∈ sphere c_r ε_r, ContinuousAt (Function.uncurry P) (z₀, r) := fun r hr =>
    (hP_an (z₀, r) ⟨mem_ball_self hρ₀_pos, hcl_sub (sphere_subset_closedBall hr)⟩).continuousAt
  have hnhd_r : ∀ r : sphere c_r ε_r, ∃ δ_r > 0, ∃ η_r > 0,
      ∀ z ∈ ball z₀ δ_r, ∀ r' ∈ ball r.1 η_r, P z r' ≠ 0 := by
    intro r
    have hne_nhds : ∀ᶠ q in 𝓝 (z₀, r.1), Function.uncurry P q ≠ 0 :=
      (hcont_un r.1 r.2).eventually_ne (hsphere_ne r.1 r.2)
    rcases Metric.mem_nhds_iff.mp hne_nhds with ⟨δ_r, hδ_r_pos, hδ_r_sub⟩
    refine ⟨δ_r, hδ_r_pos, δ_r, hδ_r_pos, fun z hz r' hr' => ?_⟩
    have hmem : (z, r') ∈ ball (z₀, r.1) δ_r := by
      simp only [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨mem_ball.mp hz, mem_ball.mp hr'⟩
    exact hδ_r_sub hmem
  choose δ_r hδ_r_pos η_r hη_r_pos hne_r using hnhd_r
  have hcov_sph : sphere c_r ε_r ⊆ ⋃ r : sphere c_r ε_r, ball r.1 (η_r r) := fun r hr =>
    Set.mem_iUnion.mpr ⟨⟨r, hr⟩, mem_ball_self (hη_r_pos ⟨r, hr⟩)⟩
  rcases hsph_compact.elim_finite_subcover (fun r : sphere c_r ε_r => ball r.1 (η_r r))
      (fun _ => isOpen_ball) hcov_sph with ⟨F_s, hF_cov⟩
  by_cases hFs_ne : F_s.Nonempty
  · let δ_min := min ρ₀ (F_s.inf' hFs_ne δ_r)
    have hδ_min_pos : 0 < δ_min :=
      lt_min hρ₀_pos ((Finset.lt_inf'_iff hFs_ne).mpr fun r _ => hδ_r_pos r)
    refine ⟨δ_min, hδ_min_pos, min_le_left _ _, fun z hz r hr => ?_⟩
    rcases Set.mem_iUnion₂.mp (hF_cov hr) with ⟨r₁, hr₁_Fs, hr₁_ball⟩
    have hz_lt : z ∈ ball z₀ (δ_r r₁) :=
      mem_ball.mpr ((mem_ball.mp hz).trans_le ((min_le_right _ _).trans (Finset.inf'_le δ_r hr₁_Fs)))
    exact hne_r r₁ z hz_lt r hr₁_ball
  · exfalso
    have hmem_sph : c_r + (ε_r : ℂ) ∈ sphere c_r ε_r := by
      simp [abs_of_pos hε_pos]
    have hF_emp : F_s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hFs_ne
    have hmt := hF_cov hmem_sph
    simp [hF_emp] at hmt

def indepChartSet {n : ℕ} (hn : 3 ≤ n) (u : MvPolynomial (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) (U_ψ : Set ((Fin (n - 2) → ℂ) × ℂ))
    (ψ : ((Fin (n - 2) → ℂ) × ℂ) → ℂ)
    (z_q : Fin (n - 2) → ℚ × ℚ) (δ_q : ℚ) (c_q : ℚ × ℚ) (ε_q r_W_q : ℚ) (d : ℕ) :
    Set (Fin n → ℂ) :=
  let hm : n - 2 + 2 = n := by omega
  let e := (finCongr hm).trans σ
  let L₁ := assemble1CLE hm σ
  let G := gradSq (ofRealPoly u)
  let z_c : Fin (n - 2) → ℂ := fun k => ⟨((z_q k).1 : ℝ), ((z_q k).2 : ℝ)⟩
  let δ_z : ℝ := (δ_q : ℝ)
  let c_r : ℂ := ⟨(c_q.1 : ℝ), (c_q.2 : ℝ)⟩
  let ε_r : ℝ := (ε_q : ℝ)
  let r_W : ℝ := (r_W_q : ℝ)
  let U_z := ball z_c δ_z
  let W_r := ball c_r r_W
  let A : (Fin (n - 2) → ℂ) → ℂ → (Fin n → ℂ) := fun z r => L₁ ((z, r), ψ (z, r))
  let P : (Fin (n - 2) → ℂ) → ℂ → ℂ := fun z r => MvPolynomial.eval (A z r) G
  {a : Fin n → ℂ |
    ∃ (_ : 0 < δ_z) (_ : 0 < ε_r) (_ : ε_r < r_W) (_ : 1 ≤ d)
      (_ : U_z ×ˢ W_r ⊆ U_ψ)
      (_ : ∀ z ∈ U_z, ∀ r ∈ sphere c_r ε_r, P z r ≠ 0)
      (_ : ∃ z_w ∈ U_z, rootCount P c_r ε_r z_w = (d : ℂ)),
      let f : (Fin (n - 2) → ℂ) → (Fin 2 → ℂ) :=
        fun z => ![rootMean P c_r ε_r d z, ψ (z, rootMean P c_r ε_r d z)]
      ∃ z ∈ U_z, ∃ c₂ : Fin 2 → ℂ, (z, c₂) ∈ CurvedGraphValidSet U_z f ∧
        ∃ t : ℂ, centerMap f z c₂ t = fun i => a (e i)}

lemma indepChartSet_measure_zero {n : ℕ} (hn : 3 ≤ n) (u : MvPolynomial (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) (U_ψ : Set ((Fin (n - 2) → ℂ) × ℂ))
    (ψ : ((Fin (n - 2) → ℂ) × ℂ) → ℂ) (hψ_diff : DifferentiableOn ℂ ψ U_ψ)
    (z_q : Fin (n - 2) → ℚ × ℚ) (δ_q : ℚ) (c_q : ℚ × ℚ) (ε_q r_W_q : ℚ) (d : ℕ) :
    volume (indepChartSet hn u σ U_ψ ψ z_q δ_q c_q ε_q r_W_q d) = 0 := by
  let hm : n - 2 + 2 = n := by omega
  let e := (finCongr hm).trans σ
  let L₁ := assemble1CLE hm σ
  let G := gradSq (ofRealPoly u)
  let z_c : Fin (n - 2) → ℂ := fun k => ⟨((z_q k).1 : ℝ), ((z_q k).2 : ℝ)⟩
  let δ_z : ℝ := (δ_q : ℝ)
  let c_r : ℂ := ⟨(c_q.1 : ℝ), (c_q.2 : ℝ)⟩
  let ε_r : ℝ := (ε_q : ℝ)
  let r_W : ℝ := (r_W_q : ℝ)
  let U_z := ball z_c δ_z
  let W_r := ball c_r r_W
  let A : (Fin (n - 2) → ℂ) → ℂ → (Fin n → ℂ) := fun z r => L₁ ((z, r), ψ (z, r))
  let P : (Fin (n - 2) → ℂ) → ℂ → ℂ := fun z r => MvPolynomial.eval (A z r) G
  by_cases hvalid :
      0 < δ_z ∧ 0 < ε_r ∧ ε_r < r_W ∧ 1 ≤ d ∧ U_z ×ˢ W_r ⊆ U_ψ ∧
      (∀ z ∈ U_z, ∀ r ∈ sphere c_r ε_r, P z r ≠ 0) ∧
      (∃ z_w ∈ U_z, rootCount P c_r ε_r z_w = (d : ℂ))
  · rcases hvalid with ⟨hδ_pos, hε_pos, hεW, hd_pos, hsub_U, hP_sph, z_w, hz_w, hcnt_w⟩
    have hcl : closedBall c_r ε_r ⊆ W_r := closedBall_subset_ball hεW
    have hψ_prod_an : AnalyticOnNhd ℂ (Function.uncurry fun z r => ψ (z, r)) (U_z ×ˢ W_r) :=
      differentiableOn_analyticOnNhd_fin_prod isOpen_ball isOpen_ball (hψ_diff.mono hsub_U)
    have hP_an : AnalyticOnNhd ℂ (Function.uncurry P) (U_z ×ˢ W_r) := by
      intro p hp
      have hψp : AnalyticAt ℂ (fun q : (Fin (n - 2) → ℂ) × ℂ => ψ q) p := hψ_prod_an p hp
      have hAp : AnalyticAt ℂ (fun q : (Fin (n - 2) → ℂ) × ℂ => A q.1 q.2) p :=
        (L₁.toContinuousLinearMap.analyticAt _).comp (analyticAt_prodMk analyticAt_id hψp)
      exact (analyticAt_mvPolynomial_eval G _).comp hAp
    have hcnt_all : ∀ z ∈ U_z, rootCount P c_r ε_r z = (d : ℂ) :=
      rootCount_eq_const isOpen_ball (convex_ball _ _).isPreconnected isOpen_ball hP_an
        hε_pos hcl hP_sph hz_w hcnt_w
    have hR_an : AnalyticOnNhd ℂ (rootMean P c_r ε_r d) U_z :=
      analyticOnNhd_rootMean isOpen_ball isOpen_ball hP_an hε_pos hcl hP_sph d
    have hf_an : AnalyticOnNhd ℂ
        (fun z => ![rootMean P c_r ε_r d z, ψ (z, rootMean P c_r ε_r d z)]) U_z := by
      intro z hz
      have hR_mem : rootMean P c_r ε_r d z ∈ W_r :=
        ball_subset_ball hεW.le (rootMean_mem_ball isOpen_ball hP_an hε_pos hcl hP_sph hz hd_pos (hcnt_all z hz))
      have hψ_at : AnalyticAt ℂ (fun z' => ψ (z', rootMean P c_r ε_r d z')) z :=
        analyticAt_comp_prodMk (Function.uncurry fun z r => ψ (z, r))
          (hψ_prod_an (z, rootMean P c_r ε_r d z) ⟨hz, hR_mem⟩) analyticAt_id (hR_an z hz)
      have hsum : (fun z' => ![rootMean P c_r ε_r d z', ψ (z', rootMean P c_r ε_r d z')]) =
          fun z' => rootMean P c_r ε_r d z' • (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) +
            ψ (z', rootMean P c_r ε_r d z') • (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) := by
        ext z' k; fin_cases k <;> simp
      rw [hsum]
      exact ((hR_an z hz).smul analyticAt_const).add (hψ_at.smul analyticAt_const)
    have hsub_zero : indepChartSet hn u σ U_ψ ψ z_q δ_q c_q ε_q r_W_q d ⊆
        {a : Fin n → ℂ | ∃ z ∈ U_z, ∃ c₂ : Fin 2 → ℂ,
          (z, c₂) ∈ CurvedGraphValidSet U_z
            (fun z => ![rootMean P c_r ε_r d z, ψ (z, rootMean P c_r ε_r d z)]) ∧
          ∃ t : ℂ, centerMap
            (fun z => ![rootMean P c_r ε_r d z, ψ (z, rootMean P c_r ε_r d z)]) z c₂ t =
            fun i => a (e i)} := by
      intro a ha
      rcases ha with ⟨_, _, _, _, _, _, _, hrest⟩
      exact hrest
    exact measure_mono_null hsub_zero
      (curvedGraph_centers_perm_measure_zero (by omega : 2 ≤ n) σ isOpen_ball hf_an)
  · have hempty : indepChartSet hn u σ U_ψ ψ z_q δ_q c_q ε_q r_W_q d = ∅ := by
      ext a
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, h3, h4, h5, h6, h7, _⟩
      exact hvalid ⟨h1, h2, h3, h4, h5, h6, h7⟩
    rw [hempty, measure_empty]

lemma indep_chart_no_line_germ {n mm : ℕ} {u : MvPolynomial (Fin n) ℝ}
    (e : Fin (mm + 2) ≃ Fin n)
    {A : (Fin mm → ℂ) → ℂ → (Fin n → ℂ)}
    {P : (Fin mm → ℂ) → ℂ → ℂ}
    {f : (Fin mm → ℂ) → (Fin 2 → ℂ)}
    {z₀ : Fin mm → ℂ} {r₀ c_r : ℂ} {ε_r : ℝ} {U_z : Set (Fin mm → ℂ)} {W_r : Set ℂ}
    {d : ℕ} {a x₀ : Fin n → ℂ} {c₂ : Fin 2 → ℂ} {η_e : Fin (mm + 2) → ℂ}
    (hmin : ∀ z ∈ levelNullSet u, rho (x₀ - a) ≤ rho (z - a))
    (hw : ¬ IsRealRay (x₀ - a))
    (hno_min : ∀ z ∈ levelNullSet u, rho (z - a) ≤ rho (x₀ - a) → ¬ IsRealRay (z - a))
    (hP_an : AnalyticOnNhd ℂ (Function.uncurry P) (U_z ×ˢ W_r))
    (hA_an : ∀ idx : Fin n, AnalyticOnNhd ℂ (fun p : (Fin mm → ℂ) × ℂ => A p.1 p.2 idx) (U_z ×ˢ W_r))
    (hε_pos : 0 < ε_r) (hcl_sub : closedBall c_r ε_r ⊆ W_r)
    (hP_sph : ∀ z ∈ U_z, ∀ r ∈ sphere c_r ε_r, P z r ≠ 0)
    (hAX : ∀ z ∈ U_z, ∀ r ∈ ball c_r ε_r, P z r = 0 → A z r ∈ levelNullSet u)
    (hz₀_ball : z₀ ∈ U_z) (hr₀_ball : r₀ ∈ ball c_r ε_r)
    (hr₀_uniq : ∀ r ∈ ball c_r ε_r, P z₀ r = 0 → r = r₀)
    (hAx₀ : A z₀ r₀ = x₀)
    (htransv : cdotC (eta_fn (x₀ - a)) (fun idx => deriv (fun r => A z₀ r idx) r₀) ≠ 0)
    (hd_pos : 1 ≤ d) (hcnt_z₀ : rootCount P c_r ε_r z₀ = (d : ℂ))
    (hU_z_open : IsOpen U_z) (hU_z_pre : IsPreconnected U_z) (hW_r_open : IsOpen W_r)
    (hA_graph : ∀ z, A z (rootMean P c_r ε_r d z) = fun i => graphMap f z (e.symm i))
    (hx₀_graph : graphMap f z₀ = fun k => x₀ (e k))
    (heta_eq : η_e = etaGraph f z₀ c₂)
    (hη_e : ∀ k, η_e k = eta_fn (x₀ - a) (e k)) :
    ¬ ∀ᶠ s in 𝓝 (0 : ℂ),
      graphMap f z₀ + s • etaGraph f z₀ c₂ ∈ graphMap f '' U_z := by
  intro hgerm
  let b_dir : Fin mm → ℂ := fun m' => η_e (Fin.castAdd 2 m')
  let z_line : ℂ → (Fin mm → ℂ) := fun s => z₀ + s • b_dir
  have hz_line_an : AnalyticAt ℂ z_line 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hmatch : ∀ᶠ s in 𝓝 (0 : ℂ),
      A (z_line s) (rootMean P c_r ε_r d (z_line s)) = x₀ + s • eta_fn (x₀ - a) := by
    filter_upwards [hgerm] with s ⟨z', _, hz'_eq⟩
    have hz'_eq_line : z' = z_line s := by
      ext m'
      have hi := congr_fun hz'_eq (Fin.castAdd 2 m')
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, graphMap, Fin.append_left,
        ← heta_eq] at hi
      exact hi
    subst hz'_eq_line
    ext idx
    have hi := congr_fun hz'_eq (e.symm idx)
    change graphMap f (z_line s) (e.symm idx) =
      graphMap f z₀ (e.symm idx) + s * etaGraph f z₀ c₂ (e.symm idx) at hi
    rw [hx₀_graph, ← heta_eq] at hi
    have he1 : A (z_line s) (rootMean P c_r ε_r d (z_line s)) idx = graphMap f (z_line s) (e.symm idx) :=
      congr_fun (hA_graph (z_line s)) idx
    rw [he1, hi]
    simp [hη_e]
  have h_all_k : ∀ k : ℕ, 1 ≤ k → ∃ (lam : ℂ → ℂ) (M_δ : ℝ),
      ContinuousAt lam 0 ∧ lam 0 = 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ),
        normSqC (fun idx => A (z_line s) (rootMean P c_r ε_r d (z_line s)) idx - x₀ idx - lam s * eta_fn (x₀ - a) idx) ≤
          M_δ * ‖s‖ ^ (2 * k) := by
    intro k _
    refine ⟨id, 0, continuousAt_id, rfl, ?_⟩
    filter_upwards [hmatch] with s hs
    have hnsq0 : normSqC (fun idx => A (z_line s) (rootMean P c_r ε_r d (z_line s)) idx - x₀ idx - id s * eta_fn (x₀ - a) idx) = 0 := by
      simp only [normSqC, id_eq]
      refine Finset.sum_eq_zero fun idx _ => ?_
      rw [congr_fun hs idx]
      simp
    rw [hnsq0, zero_mul]
  have hline : ∀ᶠ s in 𝓝 (0 : ℂ), A (z_line s) (rootMean P c_r ε_r d (z_line s)) ∈ levelNullSet u :=
    lemma_roots_line_germ_of_disc_min hmin hw
      hU_z_open hU_z_pre hW_r_open hP_an hA_an
      hε_pos hcl_sub hP_sph hAX hz₀_ball hr₀_ball hr₀_uniq hAx₀ htransv hd_pos hcnt_z₀
      hz_line_an (by simp [z_line]) h_all_k
  have hline_x₀ : ∀ᶠ s in 𝓝 (0 : ℂ), x₀ + s • eta_fn (x₀ - a) ∈ levelNullSet u :=
    (hline.and hmatch).mono fun s ⟨hs1, hs2⟩ => hs2 ▸ hs1
  exact no_line_germ_in_levelNullSet hw hno_min hline_x₀

lemma indep_chart_point_valid {n m : ℕ} (hn : 3 ≤ n) (hm_deg : 2 ≤ m)
    {u : MvPolynomial (Fin n) ℝ} (hu : u.IsHomogeneous m) (hdvd : gradSq u ∣ infLap u)
    (σ : Equiv.Perm (Fin n)) (U_ψ : Set ((Fin (n - 2) → ℂ) × ℂ))
    (ψ : ((Fin (n - 2) → ℂ) × ℂ) → ℂ)
    (hU_ψ_open : IsOpen U_ψ) (hψ_diff : DifferentiableOn ℂ ψ U_ψ)
    (hψ_sat : ∀ p ∈ U_ψ,
      MvPolynomial.eval (assemble1CLE (by omega : n - 2 + 2 = n) σ (p, ψ p)) (ofRealPoly u) = 1)
    {a x₀ : Fin n → ℂ} (hx₀ : x₀ ∈ levelNullSet u)
    (hmin : ∀ z ∈ levelNullSet u, rho (x₀ - a) ≤ rho (z - a))
    (hw : ¬ IsRealRay (x₀ - a))
    (hno_min : ∀ z ∈ levelNullSet u, rho (z - a) ≤ rho (x₀ - a) → ¬ IsRealRay (z - a))
    {i_r i_b : Fin n}
    (hdet_rb : eta_fn (x₀ - a) i_r * MvPolynomial.eval x₀ (pderiv i_b (ofRealPoly u)) -
      eta_fn (x₀ - a) i_b * MvPolynomial.eval x₀ (pderiv i_r (ofRealPoly u)) ≠ 0)
    (hσ0 : ((finCongr (by omega : n - 2 + 2 = n)).trans σ) (Fin.natAdd (n - 2) 0) = i_r)
    (hσ1 : ((finCongr (by omega : n - 2 + 2 = n)).trans σ) (Fin.natAdd (n - 2) 1) = i_b)
    (hp₀_U : ((assemble1CLE (by omega : n - 2 + 2 = n) σ).symm x₀).1 ∈ U_ψ)
    (hψ_p₀ : ψ ((assemble1CLE (by omega : n - 2 + 2 = n) σ).symm x₀).1 =
      ((assemble1CLE (by omega : n - 2 + 2 = n) σ).symm x₀).2) :
    ∃ (z_q : Fin (n - 2) → ℚ × ℚ) (δ_q : ℚ) (c_q : ℚ × ℚ) (ε_q r_W_q : ℚ) (d : ℕ),
      a ∈ indepChartSet hn u σ U_ψ ψ z_q δ_q c_q ε_q r_W_q d := by
  let hm : n - 2 + 2 = n := by omega
  let mm := n - 2
  let U := ofRealPoly u
  let G := gradSq U
  let gU : Fin n → ℂ := fun i => MvPolynomial.eval x₀ (pderiv i U)
  let e := (finCongr hm).trans σ
  let L₁ := assemble1CLE hm σ
  let p₀ := L₁.symm x₀
  have hx₀_L₁ : L₁ p₀ = x₀ := L₁.apply_symm_apply x₀
  let z₀ : Fin mm → ℂ := p₀.1.1
  let r₀ : ℂ := p₀.1.2
  have hp₀1_eq : (z₀, r₀) = p₀.1 := rfl
  let A : (Fin mm → ℂ) → ℂ → (Fin n → ℂ) := fun z r => L₁ ((z, r), ψ (z, r))
  let P : (Fin mm → ℂ) → ℂ → ℂ := fun z r => MvPolynomial.eval (A z r) G
  have hAx₀ : A z₀ r₀ = x₀ := by
    dsimp [A, hp₀1_eq]
    rw [show ψ p₀.1 = p₀.2 from hψ_p₀]
    exact hx₀_L₁
  rcases Metric.isOpen_iff.mp hU_ψ_open p₀.1 hp₀_U with ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩
  have hψ_an_ρ₀ : AnalyticOnNhd ℂ (Function.uncurry fun z r => ψ (z, r))
      (ball z₀ ρ₀ ×ˢ ball r₀ ρ₀) := by
    refine differentiableOn_analyticOnNhd_fin_prod isOpen_ball isOpen_ball
      (hψ_diff.mono fun p hp => hρ₀_sub ?_)
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact hp
  have hA_an_ρ₀ : ∀ idx : Fin n, AnalyticOnNhd ℂ
      (fun p : (Fin mm → ℂ) × ℂ => A p.1 p.2 idx) (ball z₀ ρ₀ ×ˢ ball r₀ ρ₀) := by
    intro idx p hp
    have hψp := hψ_an_ρ₀ p hp
    have hAp : AnalyticAt ℂ (fun q : (Fin mm → ℂ) × ℂ => A q.1 q.2) p :=
      (L₁.toContinuousLinearMap.analyticAt _).comp (analyticAt_prodMk analyticAt_id hψp)
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) idx).analyticAt _).comp hAp
  have htransv : cdotC (eta_fn (x₀ - a)) (fun idx => deriv (fun r => A z₀ r idx) r₀) ≠ 0 := by
    have hψ_diff_r : DifferentiableAt ℂ (fun r => ψ (z₀, r)) r₀ :=
      ((hψ_an_ρ₀ (z₀, r₀) ⟨mem_ball_self hρ₀_pos, mem_ball_self hρ₀_pos⟩).comp
        (analyticAt_prodMk analyticAt_const analyticAt_id)).differentiableAt
    let dr_ψ : ℂ := deriv (fun r => ψ (z₀, r)) r₀
    have hdr_A : (fun idx => deriv (fun r => A z₀ r idx) r₀) = L₁ ((0, 1), dr_ψ) := by
      ext idx
      have hcomp : HasDerivAt (fun r => A z₀ r) (L₁ ((0, 1), dr_ψ)) r₀ := by
        have hp_r : HasDerivAt (fun r => ((z₀, r), ψ (z₀, r))) ((0, 1), dr_ψ) r₀ :=
          ((hasDerivAt_const r₀ z₀).prodMk (hasDerivAt_id r₀)).prodMk hψ_diff_r.hasDerivAt
        exact L₁.hasFDerivAt.comp_hasDerivAt r₀ hp_r
      exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) idx).hasFDerivAt.comp_hasDerivAt
        r₀ hcomp).deriv
    have hU_const_r : ∀ᶠ r in 𝓝 r₀, MvPolynomial.eval (A z₀ r) U = 1 := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ₀_pos)] with r hr
      exact hψ_sat (z₀, r) (hρ₀_sub (by
        rw [mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨by simpa [z₀] using hρ₀_pos, by simpa [r₀] using mem_ball.mp hr⟩))
    have hgU_orth_dr : cdotC gU (L₁ ((0, 1), dr_ψ)) = 0 := by
      have hp_r : HasDerivAt (fun r => A z₀ r) (L₁ ((0, 1), dr_ψ)) r₀ := by
        have h0 : HasDerivAt (fun r => ((z₀, r), ψ (z₀, r))) ((0, 1), dr_ψ) r₀ :=
          ((hasDerivAt_const r₀ z₀).prodMk (hasDerivAt_id r₀)).prodMk hψ_diff_r.hasDerivAt
        exact L₁.hasFDerivAt.comp_hasDerivAt r₀ h0
      have hev_U := (hasFDerivAt_mvPolynomial_eval U (A z₀ r₀)).comp_hasDerivAt r₀ hp_r
      have h0' : HasDerivAt (fun r => MvPolynomial.eval (A z₀ r) U) 0 r₀ :=
        (hasDerivAt_const r₀ (1 : ℂ)).congr_of_eventuallyEq hU_const_r
      have huniq := hev_U.unique h0'
      simpa [hAx₀, gU, cdotC] using huniq
    have hsum_dr : ∀ v : Fin n → ℂ,
        cdotC v (L₁ ((0, 1), dr_ψ)) = v i_r + v i_b * dr_ψ := by
      intro v
      have hcomp := (Fintype.sum_equiv e
        (fun k => v (e k) * L₁ ((0, 1), dr_ψ) (e k))
        (fun i => v i * L₁ ((0, 1), dr_ψ) i)
        (fun _ => rfl)).symm
      change ∑ i : Fin n, v i * L₁ ((0, 1), dr_ψ) i = _
      rw [hcomp, Fin.sum_univ_add, Fin.sum_univ_two]
      have hleft : (∑ k : Fin (n - 2), v (e (Fin.castAdd 2 k)) *
          L₁ ((0, 1), dr_ψ) (e (Fin.castAdd 2 k))) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        change _ * (Fin.append (0 : Fin mm → ℂ) ![(1 : ℂ), dr_ψ]) (e.symm (e (Fin.castAdd 2 k))) = 0
        rw [e.symm_apply_apply, Fin.append_left]
        simp
      have hr0 : L₁ ((0, 1), dr_ψ) (e (Fin.natAdd mm 0)) = 1 := by
        change (Fin.append (0 : Fin mm → ℂ) ![(1 : ℂ), dr_ψ]) (e.symm (e (Fin.natAdd (n - 2) 0))) = 1
        rw [e.symm_apply_apply, Fin.append_right]
        simp
      have hr1 : L₁ ((0, 1), dr_ψ) (e (Fin.natAdd mm 1)) = dr_ψ := by
        change (Fin.append (0 : Fin mm → ℂ) ![(1 : ℂ), dr_ψ]) (e.symm (e (Fin.natAdd (n - 2) 1))) = dr_ψ
        rw [e.symm_apply_apply, Fin.append_right]
        simp
      have hσ0' : e (Fin.natAdd mm 0) = i_r := hσ0
      have hσ1' : e (Fin.natAdd mm 1) = i_b := hσ1
      rw [hleft, zero_add, hr0, hr1, hσ0', hσ1', mul_one]
    rw [hdr_A, hsum_dr]
    rw [hsum_dr] at hgU_orth_dr
    intro h0
    have hlin : gU i_b * (eta_fn (x₀ - a) i_r + eta_fn (x₀ - a) i_b * dr_ψ) -
        eta_fn (x₀ - a) i_b * (gU i_r + gU i_b * dr_ψ) =
        eta_fn (x₀ - a) i_r * gU i_b - eta_fn (x₀ - a) i_b * gU i_r := by ring
    rw [h0, hgU_orth_dr, mul_zero, mul_zero, sub_self] at hlin
    exact hdet_rb hlin.symm
  have hP_an_z₀ : AnalyticAt ℂ (P z₀) r₀ := by
    have hA_at : AnalyticAt ℂ (fun r => A z₀ r) r₀ := by
      have hψ_at : AnalyticAt ℂ (fun r => ψ (z₀, r)) r₀ :=
        (hψ_an_ρ₀ (z₀, r₀) ⟨mem_ball_self hρ₀_pos, mem_ball_self hρ₀_pos⟩).comp
          (analyticAt_prodMk analyticAt_const analyticAt_id)
      exact (L₁.toContinuousLinearMap.analyticAt _).comp
        (analyticAt_prodMk (analyticAt_prodMk analyticAt_const analyticAt_id) hψ_at)
    exact (analyticAt_mvPolynomial_eval G _).comp hA_at
  have hP_ne_top : analyticOrderAt (P z₀) r₀ ≠ ⊤ := by
    intro htop
    have hev0 := analyticOrderAt_eq_top.mp htop
    let y_cur : ℂ → (Fin n → ℂ) := fun s => A z₀ (r₀ + s)
    have hy_cur_an : AnalyticAt ℂ y_cur 0 := by
      have hlin : AnalyticAt ℂ (fun s : ℂ => (z₀, r₀ + s)) 0 :=
        analyticAt_prodMk analyticAt_const (analyticAt_const.add analyticAt_id)
      have hψ_at : AnalyticAt ℂ (fun s => ψ (z₀, r₀ + s)) 0 :=
        (hψ_an_ρ₀ (z₀, r₀) ⟨mem_ball_self hρ₀_pos, mem_ball_self hρ₀_pos⟩).comp_of_eq hlin (by simp)
      exact (L₁.toContinuousLinearMap.analyticAt _).comp (analyticAt_prodMk hlin hψ_at)
    have hy_cur_X : ∀ᶠ s in 𝓝 (0 : ℂ), y_cur s ∈ levelNullSet u := by
      have h_add : Tendsto (fun s : ℂ => r₀ + s) (𝓝 (0 : ℂ)) (𝓝 r₀) := by
        have h0 : ContinuousAt (fun s : ℂ => r₀ + s) 0 := continuousAt_const.add continuousAt_id
        simpa only [add_zero] using h0.tendsto
      filter_upwards [h_add.eventually hev0,
        h_add.eventually (isOpen_ball.mem_nhds (mem_ball_self hρ₀_pos))] with s hGs hrs
      have hUs : MvPolynomial.eval (y_cur s) U = 1 := hψ_sat (z₀, r₀ + s) (hρ₀_sub (by
        rw [mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨by simpa [z₀] using hρ₀_pos, by simpa [r₀] using hrs⟩))
      exact ⟨hUs, hGs⟩
    have hη_cdot_an : AnalyticAt ℂ (fun s => cdotC (eta_fn (x₀ - a)) (fun idx => y_cur s idx - x₀ idx)) 0 := by
      dsimp [cdotC]
      exact Finset.analyticAt_fun_sum Finset.univ fun idx _ =>
        analyticAt_const.mul ((((ContinuousLinearMap.proj idx).analyticAt _).comp hy_cur_an).sub analyticAt_const)
    obtain ⟨M_c, happrox⟩ := normSqC_sub_zero_mul_le_of_analyticAt (x₀ := x₀) (η := eta_fn (x₀ - a))
      hy_cur_an (by simp [y_cur, hAx₀])
    have hord := contact_order_of_disc_min hmin hw (hk := le_rfl) hy_cur_X (by simp [y_cur, hAx₀])
      continuousAt_const rfl happrox hη_cdot_an
    have hderiv0 : HasDerivAt (fun s => cdotC (eta_fn (x₀ - a)) (fun idx => y_cur s idx - x₀ idx))
        (cdotC (eta_fn (x₀ - a)) (fun idx => deriv (fun r => A z₀ r idx) r₀)) 0 := by
      have hpt : ∀ idx : Fin n, HasDerivAt (fun s => y_cur s idx - x₀ idx)
          (deriv (fun r => A z₀ r idx) r₀) 0 := by
        intro idx
        have hA_r : AnalyticAt ℂ (fun r => A z₀ r idx) r₀ :=
          (hA_an_ρ₀ idx (z₀, r₀) ⟨mem_ball_self hρ₀_pos, mem_ball_self hρ₀_pos⟩).comp
            (analyticAt_prodMk analyticAt_const analyticAt_id)
        have hd_r : HasDerivAt (fun r => A z₀ r idx) (deriv (fun r => A z₀ r idx) r₀) (r₀ + 0) := by
          simpa using hA_r.differentiableAt.hasDerivAt
        have hd_s : HasDerivAt (fun s : ℂ => r₀ + s) 1 0 := (hasDerivAt_id 0).const_add r₀
        have hcomp : HasDerivAt (fun s => y_cur s idx) (deriv (fun r => A z₀ r idx) r₀ * 1) 0 :=
          hd_r.comp 0 hd_s
        rw [mul_one] at hcomp
        exact hcomp.sub_const _
      exact hasDerivAt_cdotC_const (eta_fn (x₀ - a)) hpt
    have h1_le := analyticOrderAt_le_one_of_hasDerivAt_ne_zero hη_cdot_an hderiv0 htransv
    exact absurd (hord.trans h1_le) (by decide)
  let d := analyticOrderNatAt (P z₀) r₀
  have hPr₀ : P z₀ r₀ = 0 := by
    dsimp [P, G, U]
    rw [hAx₀]
    exact hx₀.2
  obtain ⟨hd_pos, ε₁, hε₁_pos, hε₁_uniq⟩ := isolated_zero_of_analyticAt hP_an_z₀ hPr₀ hP_ne_top
  let ε₀ := min ρ₀ ε₁
  have hε₀_pos : 0 < ε₀ := lt_min hρ₀_pos hε₁_pos
  obtain ⟨c_q, ε_q, r_W_q, hε_pos, hεW, hr₀_ball, hcl_sub, hW_sub⟩ :=
    exists_rat_disc_in_ball r₀ hε₀_pos
  let c_r : ℂ := ⟨(c_q.1 : ℝ), (c_q.2 : ℝ)⟩
  let ε_r : ℝ := (ε_q : ℝ)
  let r_W : ℝ := (r_W_q : ℝ)
  let W_r := ball c_r r_W
  have hW_sub_ρ₀ : W_r ⊆ ball r₀ ρ₀ := fun r hr =>
    mem_ball.mpr ((mem_ball.mp (hW_sub hr)).trans_le (min_le_left _ _))
  have hP_an_prod : AnalyticOnNhd ℂ (Function.uncurry P) (ball z₀ ρ₀ ×ˢ W_r) := by
    intro p hp
    have hψp := hψ_an_ρ₀ p ⟨hp.1, hW_sub_ρ₀ hp.2⟩
    have hAp : AnalyticAt ℂ (fun q : (Fin mm → ℂ) × ℂ => A q.1 q.2) p :=
      (L₁.toContinuousLinearMap.analyticAt _).comp (analyticAt_prodMk analyticAt_id hψp)
    exact (analyticAt_mvPolynomial_eval G _).comp hAp
  have hsphere_ne : ∀ r ∈ sphere c_r ε_r, P z₀ r ≠ 0 := by
    intro r hr hPr
    have hr_W : r ∈ W_r := hcl_sub (sphere_subset_closedBall hr)
    have hr_ε₁ : r ∈ ball r₀ ε₁ :=
      mem_ball.mpr ((mem_ball.mp (hW_sub hr_W)).trans_le (min_le_right _ _))
    have heq : r = r₀ := hε₁_uniq r hr_ε₁ hPr
    rw [heq] at hr
    have h1 : dist r₀ c_r = ε_r := mem_sphere.mp hr
    have h2 : dist r₀ c_r < ε_r := mem_ball.mp hr₀_ball
    linarith
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le, hP_sph₀⟩ :=
    exists_ball_ne_zero_on_sphere hρ₀_pos hε_pos hP_an_prod hcl_sub hsphere_ne
  obtain ⟨z_q, δ_q, hδ_pos, hz₀_ball, hU_sub₀⟩ := exists_rat_pi_ball_in_ball z₀ hδ₀_pos
  let z_c : Fin mm → ℂ := fun k => ⟨((z_q k).1 : ℝ), ((z_q k).2 : ℝ)⟩
  let δ_z : ℝ := (δ_q : ℝ)
  let U_z := ball z_c δ_z
  have hU_sub_ρ₀ : U_z ⊆ ball z₀ ρ₀ := fun z hz =>
    ball_subset_ball hδ₀_le (hU_sub₀ hz)
  have hsub_Uψ : U_z ×ˢ W_r ⊆ U_ψ := fun p hp =>
    hρ₀_sub (by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [z₀] using hU_sub_ρ₀ hp.1, by simpa [r₀] using hW_sub_ρ₀ hp.2⟩)
  have hP_sph : ∀ z ∈ U_z, ∀ r ∈ sphere c_r ε_r, P z r ≠ 0 := fun z hz r hr =>
    hP_sph₀ z (hU_sub₀ hz) r hr
  have hP_an : AnalyticOnNhd ℂ (Function.uncurry P) (U_z ×ˢ W_r) :=
    hP_an_prod.mono (Set.prod_mono hU_sub_ρ₀ subset_rfl)
  have hr₀_uniq : ∀ r ∈ ball c_r ε_r, P z₀ r = 0 → r = r₀ := fun r hr hPr =>
    hε₁_uniq r (mem_ball.mpr ((mem_ball.mp (hW_sub (ball_subset_ball hεW.le hr))).trans_le (min_le_right _ _))) hPr
  have hcnt_z₀ : rootCount P c_r ε_r z₀ = (d : ℂ) := by
    have hz₀_W : AnalyticOnNhd ℂ (P z₀) W_r := fun r hr => by
      have hp_an := hP_an (z₀, r) ⟨hz₀_ball, hr⟩
      exact hp_an.comp (analyticAt_prodMk analyticAt_const analyticAt_id)
    obtain ⟨Z, hZ_eq, hZ_sum⟩ := rootCount_eq_nat_sum isOpen_ball hε_pos hcl_sub hz₀_W (hP_sph z₀ hz₀_ball)
    have hZ_sing : Z = {r₀} := by
      ext r
      rw [Finset.mem_singleton, ← Finset.mem_coe, hZ_eq]
      exact ⟨fun ⟨hr_b, hPr⟩ => hr₀_uniq r hr_b hPr, fun hr_r => hr_r ▸ ⟨hr₀_ball, hPr₀⟩⟩
    rw [hZ_sum, hZ_sing, Finset.sum_singleton]
  refine ⟨z_q, δ_q, c_q, ε_q, r_W_q, d, hδ_pos, hε_pos, hεW, hd_pos, hsub_Uψ, hP_sph, ⟨z₀, hz₀_ball, hcnt_z₀⟩, ?_⟩
  let R_avg := rootMean P c_r ε_r d
  let f : (Fin mm → ℂ) → (Fin 2 → ℂ) := fun z => ![R_avg z, ψ (z, R_avg z)]
  have hcnt_all : ∀ z ∈ U_z, rootCount P c_r ε_r z = (d : ℂ) :=
    rootCount_eq_const isOpen_ball (convex_ball _ _).isPreconnected isOpen_ball hP_an
      hε_pos hcl_sub hP_sph hz₀_ball hcnt_z₀
  have hR_an : AnalyticOnNhd ℂ R_avg U_z :=
    analyticOnNhd_rootMean isOpen_ball isOpen_ball hP_an hε_pos hcl_sub hP_sph d
  have hψ_prod_an : AnalyticOnNhd ℂ (Function.uncurry fun z r => ψ (z, r)) (U_z ×ˢ W_r) :=
    differentiableOn_analyticOnNhd_fin_prod isOpen_ball isOpen_ball (hψ_diff.mono hsub_Uψ)
  have hf_an : AnalyticOnNhd ℂ f U_z := by
    intro z hz
    have hR_mem : R_avg z ∈ W_r :=
      ball_subset_ball hεW.le (rootMean_mem_ball isOpen_ball hP_an hε_pos hcl_sub hP_sph hz hd_pos (hcnt_all z hz))
    have hψ_at : AnalyticAt ℂ (fun z' => ψ (z', R_avg z')) z :=
      analyticAt_comp_prodMk (Function.uncurry fun z r => ψ (z, r))
        (hψ_prod_an (z, R_avg z) ⟨hz, hR_mem⟩) analyticAt_id (hR_an z hz)
    have hsum : f = fun z' => R_avg z' • (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) +
        ψ (z', R_avg z') • (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) := by
      ext z' k; fin_cases k <;> simp [f]
    rw [hsum]
    exact ((hR_an z hz).smul analyticAt_const).add (hψ_at.smul analyticAt_const)
  have hR_z₀ : R_avg z₀ = r₀ :=
    (rootMean_eq_of_unique_zero isOpen_ball hP_an hε_pos hcl_sub hP_sph hz₀_ball hr₀_uniq hd_pos hcnt_z₀).1
  have hx₀_graph : graphMap f z₀ = fun k => x₀ (e k) := by
    ext k
    have hA_z₀ : A z₀ (R_avg z₀) = x₀ := by rw [hR_z₀, hAx₀]
    have hL_f : L₁ ((z₀, R_avg z₀), ψ (z₀, R_avg z₀)) = x₀ := hA_z₀
    induction k using Fin.addCases with
    | left l =>
        have hi := congr_fun hL_f (e (Fin.castAdd 2 l))
        change (Fin.append z₀ _) (e.symm (e (Fin.castAdd 2 l))) = x₀ (e (Fin.castAdd 2 l)) at hi
        rw [e.symm_apply_apply] at hi
        simpa [graphMap, f] using hi
    | right a' =>
        have hi := congr_fun hL_f (e (Fin.natAdd mm a'))
        change (Fin.append z₀ ![R_avg z₀, ψ (z₀, R_avg z₀)]) (e.symm (e (Fin.natAdd (n - 2) a'))) =
          x₀ (e (Fin.natAdd mm a')) at hi
        rw [e.symm_apply_apply, Fin.append_right] at hi
        simpa [graphMap, f] using hi
  have hA_graph : ∀ z, A z (R_avg z) = fun i => graphMap f z (e.symm i) := by
    intro z
    ext i
    rfl
  have hA_an : ∀ idx : Fin n,
      AnalyticOnNhd ℂ (fun p : (Fin mm → ℂ) × ℂ => A p.1 p.2 idx) (U_z ×ˢ W_r) := by
    intro idx p hp
    exact hA_an_ρ₀ idx p ⟨hU_sub_ρ₀ hp.1, hW_sub_ρ₀ hp.2⟩
  have hAX : ∀ z ∈ U_z, ∀ r ∈ ball c_r ε_r, P z r = 0 → A z r ∈ levelNullSet u := by
    intro z hz r hr hPzr
    exact ⟨hψ_sat (z, r) (hsub_Uψ ⟨hz, ball_subset_ball hεW.le hr⟩), hPzr⟩
  let c₂ : Fin 2 → ℂ := fun k => eta_fn (x₀ - a) (e (Fin.natAdd mm k))
  let η_e : Fin (mm + 2) → ℂ := fun k => eta_fn (x₀ - a) (e k)
  have horth_f : ∀ b : Fin mm → ℂ,
      cdotC η_e (Fin.append b (fderiv ℂ f z₀ b)) = 0 := by
    intro b
    let z_arc : ℂ → (Fin mm → ℂ) := fun s => z₀ + s • b
    have hz_arc_an : AnalyticAt ℂ z_arc 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have hAR_an : AnalyticAt ℂ (fun s => A (z_arc s) (R_avg (z_arc s))) 0 := by
      have hcomp : AnalyticAt ℂ (fun s => graphMap f (z_arc s)) 0 := by
        have hf0 := (hf_an z₀ hz₀_ball).comp_of_eq hz_arc_an (by simp [z_arc])
        exact ((joinCLE mm).analyticAt _).comp (analyticAt_prodMk hz_arc_an hf0)
      change AnalyticAt ℂ (fun s => fun i => graphMap f (z_arc s) (e.symm i)) 0
      have hsum : (fun s => fun i : Fin n => graphMap f (z_arc s) (e.symm i)) =
          fun s => ∑ i : Fin n, graphMap f (z_arc s) (e.symm i) • (Pi.single i (1 : ℂ) : Fin n → ℂ) := by
        ext s i; simp [Finset.sum_apply, Pi.single_apply]
      rw [hsum]
      refine Finset.analyticAt_fun_sum Finset.univ fun i _ => ?_
      exact (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (mm + 2) => ℂ) (e.symm i)).analyticAt _).comp hcomp).smul analyticAt_const
    obtain ⟨M_c1, happrox1⟩ := normSqC_sub_zero_mul_le_of_analyticAt (x₀ := x₀) (η := eta_fn (x₀ - a))
      hAR_an (by simp [z_arc, hR_z₀, hAx₀])
    have hord1 := lemma_roots_contact_order_of_disc_min hmin hw
      isOpen_ball (convex_ball _ _).isPreconnected isOpen_ball hP_an hA_an
      hε_pos hcl_sub hP_sph hAX hz₀_ball hr₀_ball hr₀_uniq hAx₀ htransv hd_pos hcnt_z₀
      hz_arc_an (by simp [z_arc]) (k := 1) le_rfl continuousAt_const rfl happrox1
    have hφ_an : AnalyticAt ℂ (fun s => cdotC (eta_fn (x₀ - a))
        (fun idx => A (z_arc s) (R_avg (z_arc s)) idx - x₀ idx)) 0 := by
      dsimp [cdotC]
      exact Finset.analyticAt_fun_sum Finset.univ fun idx _ =>
        analyticAt_const.mul ((((ContinuousLinearMap.proj idx).analyticAt _).comp hAR_an).sub analyticAt_const)
    have hφ_deriv : HasDerivAt (fun s => cdotC (eta_fn (x₀ - a))
        (fun idx => A (z_arc s) (R_avg (z_arc s)) idx - x₀ idx))
        (cdotC η_e (Fin.append b (fderiv ℂ f z₀ b))) 0 := by
      have hcomp_deriv : HasDerivAt (fun s => graphMap f (z_arc s)) (Fin.append b (fderiv ℂ f z₀ b)) 0 := by
        have hz_d : HasDerivAt z_arc b 0 :=
          ((hasDerivAt_id (0 : ℂ)).smul_const b).const_add z₀ |>.congr_deriv (by simp)
        have hf_d : HasDerivAt (fun s => f (z_arc s)) (fderiv ℂ f z₀ b) 0 := by
          have hz0_eq : z_arc 0 = z₀ := by simp [z_arc]
          have hfa := (hf_an z₀ hz₀_ball).differentiableAt.hasFDerivAt
          rw [← hz0_eq] at hfa
          change HasDerivAt (f ∘ z_arc) _ 0
          convert hfa.comp_hasDerivAt 0 hz_d using 1
          simp [hz0_eq]
        have hj_d := (joinCLE mm).hasFDerivAt.comp_hasDerivAt 0 (hz_d.prodMk hf_d)
        change HasDerivAt (fun s => graphMap f (z_arc s)) (Fin.append b (fderiv ℂ f z₀ b)) 0 at hj_d
        exact hj_d
      have hpt : ∀ idx : Fin n, HasDerivAt (fun s => A (z_arc s) (R_avg (z_arc s)) idx - x₀ idx)
          (Fin.append b (fderiv ℂ f z₀ b) (e.symm idx)) 0 := by
        intro idx
        have h1 := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (mm + 2) => ℂ) (e.symm idx)).hasFDerivAt.comp_hasDerivAt
          0 hcomp_deriv).sub_const (x₀ idx)
        simpa [hA_graph] using h1
      have hs_deriv := hasDerivAt_cdotC_const (eta_fn (x₀ - a)) hpt
      convert hs_deriv using 1
      rw [← cdotC_comp_equiv e]
      dsimp [cdotC, η_e]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [e.symm_apply_apply]
    by_contra hne
    have h1_le := analyticOrderAt_le_one_of_hasDerivAt_ne_zero hφ_an hφ_deriv hne
    exact absurd (hord1.trans h1_le) (by decide)
  have heta_eq : η_e = etaGraph f z₀ c₂ := eq_etaGraph_of_orthog f z₀ η_e horth_f
  have hη_ne : eta_fn (x₀ - a) ≠ 0 := by
    intro h0
    have h0' := congr_fun h0
    have hB0 : normSqC (eta_fn (x₀ - a)) = 0 := by
      simp only [normSqC]
      exact Finset.sum_eq_zero fun i _ => by simp [h0' i]
    rw [normSqC_eta hw] at hB0
    linarith [rho_pos_of_not_isRealRay hw]
  have heta_graph_ne : etaGraph f z₀ c₂ ≠ 0 := by
    intro h0
    apply hη_ne
    ext i
    have hi := congr_fun h0 (e.symm i)
    rw [← heta_eq] at hi
    simpa [η_e] using hi
  have htan : fderiv ℂ f z₀ (normalVec f z₀ c₂) = c₂ := by
    obtain ⟨_, hortho_x₀, _⟩ := gradFlow_full hm_deg hu hdvd hx₀ hmin hw hno_min
    let b := normalVec f z₀ c₂
    have heta_app : Fin.append b c₂ = etaGraph f z₀ c₂ := rfl
    have hc2_δ : cdotC c₂ (fderiv ℂ f z₀ b - c₂) = 0 := by
      have hsub_app : Fin.append (0 : Fin mm → ℂ) (fderiv ℂ f z₀ b - c₂) =
          Fin.append b (fderiv ℂ f z₀ b) - Fin.append b c₂ := by
        ext k; induction k using Fin.addCases <;> simp
      have hη_null_e : cdotC η_e η_e = 0 := by
        dsimp [η_e]; rw [cdotC_comp_equiv e]; exact eta_null hw
      have h1 : cdotC η_e (Fin.append (0 : Fin mm → ℂ) (fderiv ℂ f z₀ b - c₂)) = 0 := by
        rw [hsub_app, cdotC_sub_right, horth_f b, heta_app, ← heta_eq, hη_null_e, sub_zero]
      have heq_app : η_e = Fin.append b c₂ := by rw [heta_eq]; rfl
      rw [heq_app, cdotC_append, cdotC_zero_right, zero_add] at h1
      exact h1
    have hgU_δ : gU i_r * (fderiv ℂ f z₀ b - c₂) 0 + gU i_b * (fderiv ℂ f z₀ b - c₂) 1 = 0 := by
      have hL₁_an : ∀ z ∈ U_z, MvPolynomial.eval (A z (R_avg z)) U = 1 := fun z hz => by
        have hR_mem : R_avg z ∈ W_r :=
          ball_subset_ball hεW.le (rootMean_mem_ball isOpen_ball hP_an hε_pos hcl_sub hP_sph hz hd_pos (hcnt_all z hz))
        exact hψ_sat (z, R_avg z) (hsub_Uψ ⟨hz, hR_mem⟩)
      have hfd1 : HasFDerivAt (fun z' => (z', f z'))
          ((ContinuousLinearMap.id ℂ (Fin mm → ℂ)).prod (fderiv ℂ f z₀)) z₀ :=
        (ContinuousLinearMap.id ℂ (Fin mm → ℂ)).hasFDerivAt.prodMk (hf_an z₀ hz₀_ball).differentiableAt.hasFDerivAt
      have hL₂_map : (fun z' => MvPolynomial.eval (assemble2CLE hm σ (z', f z')) U) =
          fun z' => MvPolynomial.eval (A z' (R_avg z')) U := by
        ext z'; rfl
      have hfd2 : HasFDerivAt (fun z' => MvPolynomial.eval (A z' (R_avg z')) U)
          ((evalCompCLM (assemble2CLE hm σ).toContinuousLinearMap U (z₀, f z₀)).comp
            ((ContinuousLinearMap.id ℂ (Fin mm → ℂ)).prod (fderiv ℂ f z₀))) z₀ := by
        rw [← hL₂_map]
        change HasFDerivAt ((fun q => MvPolynomial.eval ((assemble2CLE hm σ) q) U) ∘ fun z' => (z', f z')) _ z₀
        exact (mvPolynomial_eval_comp_fderiv (assemble2CLE hm σ).toContinuousLinearMap U (z₀, f z₀)).comp z₀ hfd1
      have hev_const : (fun z' => MvPolynomial.eval (A z' (R_avg z')) U) =ᶠ[𝓝 z₀] fun _ => (1 : ℂ) := by
        filter_upwards [isOpen_ball.mem_nhds hz₀_ball] with z' hz'
        exact hL₁_an z' hz'
      have hfd0 : HasFDerivAt (fun z' => MvPolynomial.eval (A z' (R_avg z')) U)
          (0 : (Fin mm → ℂ) →L[ℂ] ℂ) z₀ :=
        (hasFDerivAt_const (𝕜 := ℂ) (1 : ℂ) z₀).congr_of_eventuallyEq hev_const
      have hzero_b := congr_arg (fun T : (Fin mm → ℂ) →L[ℂ] ℂ => T b) (hfd2.unique hfd0)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, zero_apply, evalCompCLM,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk] at hzero_b
      have hL_x₀ : (assemble2CLE hm σ) (z₀, f z₀) = x₀ := by
        ext i
        have hi := congr_fun hx₀_graph (e.symm i)
        change (Fin.append z₀ (f z₀)) (e.symm i) = x₀ (e (e.symm i)) at hi
        rw [e.apply_symm_apply] at hi
        exact hi
      change (∑ i : Fin n, MvPolynomial.eval ((assemble2CLE hm σ) (z₀, f z₀)) (pderiv i U) *
        (assemble2CLE hm σ) (b, fderiv ℂ f z₀ b) i) = 0 at hzero_b
      rw [hL_x₀] at hzero_b
      have horth_Ub : cdotC (fun k => gU (e k)) (Fin.append b (fderiv ℂ f z₀ b)) = 0 := by
        have hcomp := (Fintype.sum_equiv e
          (fun k => gU (e k) * (assemble2CLE hm σ) (b, fderiv ℂ f z₀ b) (e k))
          (fun i => gU i * (assemble2CLE hm σ) (b, fderiv ℂ f z₀ b) i)
          (fun _ => rfl)).symm
        rw [hcomp] at hzero_b
        convert hzero_b using 1
        dsimp [cdotC, gU]
        refine Finset.sum_congr rfl fun k _ => ?_
        change _ * (Fin.append b (fderiv ℂ f z₀ b)) k =
          _ * (Fin.append b (fderiv ℂ f z₀ b)) (e.symm (e k))
        rw [e.symm_apply_apply]
      have hsub_app : Fin.append (0 : Fin mm → ℂ) (fderiv ℂ f z₀ b - c₂) =
          Fin.append b (fderiv ℂ f z₀ b) - Fin.append b c₂ := by
        ext k; induction k using Fin.addCases <;> simp
      have h2 : cdotC (fun k => gU (e k)) (Fin.append b c₂) = 0 := by
        rw [heta_app, ← heta_eq, cdotC_comm]
        dsimp [η_e]
        rw [cdotC_comp_equiv e (eta_fn (x₀ - a)) gU]
        exact hortho_x₀
      have hdot0 : cdotC (fun k => gU (e k)) (Fin.append (0 : Fin mm → ℂ) (fderiv ℂ f z₀ b - c₂)) = 0 := by
        rw [hsub_app, cdotC_sub_right, horth_Ub, h2, sub_zero]
      dsimp [cdotC] at hdot0
      rw [Fin.sum_univ_add, Fin.sum_univ_two] at hdot0
      simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero, zero_add] at hdot0
      rwa [hσ0, hσ1] at hdot0
    have hc2_0 : c₂ 0 = eta_fn (x₀ - a) i_r := by dsimp [c₂]; rw [hσ0]
    have hc2_1 : c₂ 1 = eta_fn (x₀ - a) i_b := by dsimp [c₂]; rw [hσ1]
    have hc2_eq : c₂ 0 * (fderiv ℂ f z₀ b - c₂) 0 + c₂ 1 * (fderiv ℂ f z₀ b - c₂) 1 = 0 := by
      simpa [cdotC, Fin.sum_univ_two] using hc2_δ
    have hc2_eq' : eta_fn (x₀ - a) i_r * (fderiv ℂ f z₀ b - c₂) 0 +
        eta_fn (x₀ - a) i_b * (fderiv ℂ f z₀ b - c₂) 1 = 0 := by
      rw [← hc2_0, ← hc2_1]; exact hc2_eq
    let e_rb := cramer2CLE (eta_fn (x₀ - a) i_r) (eta_fn (x₀ - a) i_b) (gU i_r) (gU i_b) hdet_rb
    have hδ0 : e_rb (fderiv ℂ f z₀ b - c₂) = 0 := by
      ext j; fin_cases j
      · exact hc2_eq'
      · exact hgU_δ
    exact sub_eq_zero.mp (e_rb.injective (by rw [map_zero]; exact hδ0))
  have hcont : GraphContactAt f z₀ c₂ := by
    intro k hk zArc lam M_δ hzArc hzArc0 hlam_an hlam0 happrox
    have happrox_A : ∀ᶠ s in 𝓝 (0 : ℂ),
        normSqC (fun idx => A (zArc s) (R_avg (zArc s)) idx - x₀ idx - lam s * eta_fn (x₀ - a) idx) ≤
          M_δ * ‖s‖ ^ (2 * k) := by
      filter_upwards [happrox] with s hs
      have hcomp : normSqC (fun idx => A (zArc s) (R_avg (zArc s)) idx - x₀ idx - lam s * eta_fn (x₀ - a) idx) =
          normSqC (fun m' => graphMap f (zArc s) m' - graphMap f z₀ m' - lam s * etaGraph f z₀ c₂ m') := by
        rw [← normSqC_comp_equiv e]
        congr 1; ext m'
        simp [hA_graph, hx₀_graph, ← heta_eq, η_e]
      rwa [hcomp]
    have hord_A := lemma_roots_contact_order_of_disc_min hmin hw
      isOpen_ball (convex_ball _ _).isPreconnected isOpen_ball hP_an hA_an
      hε_pos hcl_sub hP_sph hAX hz₀_ball hr₀_ball hr₀_uniq hAx₀ htransv hd_pos hcnt_z₀
      hzArc hzArc0 hk hlam_an.continuousAt hlam0 happrox_A
    have hfn_eq : (fun s => cdotC (etaGraph f z₀ c₂) (fun m' => graphMap f (zArc s) m' - graphMap f z₀ m')) =
        (fun s => cdotC (eta_fn (x₀ - a)) (fun idx => A (zArc s) (R_avg (zArc s)) idx - x₀ idx)) := by
      ext s
      rw [← cdotC_comp_equiv e]
      dsimp [cdotC]
      refine Finset.sum_congr rfl fun m' _ => ?_
      simp [← heta_eq, η_e, hA_graph, hx₀_graph]
    rwa [hfn_eq]
  have hnoline : ¬ ∀ᶠ s in 𝓝 (0 : ℂ),
      graphMap f z₀ + s • etaGraph f z₀ c₂ ∈ graphMap f '' U_z :=
    indep_chart_no_line_germ e hmin hw hno_min hP_an hA_an hε_pos hcl_sub hP_sph hAX
      hz₀_ball hr₀_ball hr₀_uniq hAx₀ htransv hd_pos hcnt_z₀
      isOpen_ball (convex_ball _ _).isPreconnected isOpen_ball
      hA_graph hx₀_graph heta_eq (fun _ => rfl)
  refine ⟨z₀, hz₀_ball, c₂, ⟨hz₀_ball, heta_graph_ne, htan, hcont, hnoline⟩, t_fn (x₀ - a), ?_⟩
  ext k
  have hw_k := w_decomp hw (e k)
  change x₀ (e k) - a (e k) = star (eta_fn (x₀ - a) (e k)) / 2 + t_fn (x₀ - a) * eta_fn (x₀ - a) (e k) at hw_k
  have hη_k := congr_fun heta_eq k
  have hg_k := congr_fun hx₀_graph k
  simp only [centerMap, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hg_k, ← hη_k]
  linear_combination hw_k

lemma rat_indep_chart_null {n m : ℕ} (hn : 3 ≤ n) (hm_deg : 2 ≤ m)
    {u : MvPolynomial (Fin n) ℝ} (hu : u.IsHomogeneous m) (hdvd : gradSq u ∣ infLap u) :
    let U := ofRealPoly u
    volume {a : Fin n → ℂ | ∃ y ∈ levelNullSet u,
      (∀ z ∈ levelNullSet u, rho (y - a) ≤ rho (z - a)) ∧
      ¬ IsRealRay (y - a) ∧
      (∀ z ∈ levelNullSet u, rho (z - a) ≤ rho (y - a) → ¬ IsRealRay (z - a)) ∧
      (¬ ∃ c : ℂ, eta_fn (y - a) = c • fun i => MvPolynomial.eval y (pderiv i U))} = 0 := by
  intro U
  let hm : n - 2 + 2 = n := by omega
  let mm := n - 2
  let cover_for : ∀ (σ : Equiv.Perm (Fin n)),
      ∃ (ι : Type) (_ : Countable ι)
        (U_ψ : ι → Set ((Fin mm → ℂ) × ℂ)) (W_b : ι → Set ℂ)
        (ψ : ι → ((Fin mm → ℂ) × ℂ) → ℂ),
        (∀ j, IsOpen (U_ψ j)) ∧
        (∀ j, IsOpen (W_b j)) ∧
        (∀ j, DifferentiableOn ℂ (ψ j) (U_ψ j)) ∧
        (∀ j, ∀ p ∈ U_ψ j, MvPolynomial.eval (assemble1CLE hm σ (p, ψ j p)) U = 1) ∧
        (∀ j, ∀ p ∈ U_ψ j, ∀ b ∈ W_b j, MvPolynomial.eval (assemble1CLE hm σ (p, b)) U = 1 ↔ ψ j p = b) ∧
        {y | y ∈ levelNullSet u ∧
          MvPolynomial.eval y (pderiv (((finCongr hm).trans σ) (Fin.natAdd mm 1)) U) ≠ 0} ⊆
          ⋃ j : ι, (assemble1CLE hm σ).symm ⁻¹' (U_ψ j ×ˢ W_b j) :=
    fun σ => codim1_psi_cover hn u σ
  choose ι_s hι_count U_ψ_s W_b_s ψ_s hU_ψ_open _ hψ_diff hψ_sat hψ_iff hS₁_cov using cover_for
  have hcov : {a : Fin n → ℂ | ∃ y ∈ levelNullSet u,
      (∀ z ∈ levelNullSet u, rho (y - a) ≤ rho (z - a)) ∧
      ¬ IsRealRay (y - a) ∧
      (∀ z ∈ levelNullSet u, rho (z - a) ≤ rho (y - a) → ¬ IsRealRay (z - a)) ∧
      (¬ ∃ c : ℂ, eta_fn (y - a) = c • fun i => MvPolynomial.eval y (pderiv i U))} ⊆
      ⋃ (σ : Equiv.Perm (Fin n)) (j : ι_s σ) (z_q : Fin mm → ℚ × ℚ) (δ_q : ℚ)
        (c_q : ℚ × ℚ) (ε_q : ℚ) (r_W_q : ℚ) (d : ℕ),
        indepChartSet hn u σ (U_ψ_s σ j) (ψ_s σ j) z_q δ_q c_q ε_q r_W_q d := by
    intro a ⟨x₀, hx₀, hmin, hw, hno_min, hnot_par⟩
    let gU : Fin n → ℂ := fun i => MvPolynomial.eval x₀ (pderiv i U)
    have hgU_ne : gU ≠ 0 := grad_ne_zero_on_X (by omega) hu hx₀
    obtain ⟨i_r, i_b, hrb_ne, hib_ne, hdet_rb⟩ := exists_indep_pair hgU_ne hnot_par
    obtain ⟨σ, hσ0, hσ1⟩ := two_indices_perm (by omega : 2 ≤ n) hrb_ne
    let e := (finCongr hm).trans σ
    let L₁ := assemble1CLE hm σ
    have hx₀_S₁ : x₀ ∈ {y | y ∈ levelNullSet u ∧
        MvPolynomial.eval y (pderiv (e (Fin.natAdd mm 1)) U) ≠ 0} := by
      refine ⟨hx₀, ?_⟩
      change MvPolynomial.eval x₀ (pderiv (e (Fin.natAdd (n - 2) 1)) U) ≠ 0
      rw [hσ1]
      exact hib_ne
    rcases Set.mem_iUnion.mp (hS₁_cov σ hx₀_S₁) with ⟨j, hj_mem⟩
    let p₀ := L₁.symm x₀
    have hp₀_U : p₀.1 ∈ U_ψ_s σ j := hj_mem.1
    have hp₀_W : p₀.2 ∈ W_b_s σ j := hj_mem.2
    have hx₀_L₁ : L₁ p₀ = x₀ := L₁.apply_symm_apply x₀
    have hψ_p₀ : ψ_s σ j p₀.1 = p₀.2 :=
      (hψ_iff σ j p₀.1 hp₀_U p₀.2 hp₀_W).mp (by rw [hx₀_L₁]; exact hx₀.1)
    obtain ⟨z_q, δ_q, c_q, ε_q, r_W_q, d, ha_mem⟩ :=
      indep_chart_point_valid hn hm_deg hu hdvd σ (U_ψ_s σ j) (ψ_s σ j)
        (hU_ψ_open σ j) (hψ_diff σ j) (hψ_sat σ j) hx₀ hmin hw hno_min
        hdet_rb hσ0 hσ1 hp₀_U hψ_p₀
    exact Set.mem_iUnion.mpr ⟨σ, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨z_q,
      Set.mem_iUnion.mpr ⟨δ_q, Set.mem_iUnion.mpr ⟨c_q, Set.mem_iUnion.mpr ⟨ε_q,
      Set.mem_iUnion.mpr ⟨r_W_q, Set.mem_iUnion.mpr ⟨d, ha_mem⟩⟩⟩⟩⟩⟩⟩⟩
  refine measure_mono_null hcov (measure_iUnion_null fun σ => ?_)
  have : Countable (ι_s σ) := hι_count σ
  refine measure_iUnion_null fun j => measure_iUnion_null fun z_q =>
    measure_iUnion_null fun δ_q => measure_iUnion_null fun c_q =>
    measure_iUnion_null fun ε_q => measure_iUnion_null fun r_W_q =>
    measure_iUnion_null fun d =>
      indepChartSet_measure_zero hn u σ (U_ψ_s σ j) (ψ_s σ j) (hψ_diff σ j) z_q δ_q c_q ε_q r_W_q d

end IndepCharts

lemma emptySlice_dim_ge_three {n m : ℕ} (hn : 3 ≤ n) (hm : 2 ≤ m)
    {u : MvPolynomial (Fin n) ℝ} (hu : u.IsHomogeneous m) (hdvd : gradSq u ∣ infLap u) :
    EmptySlice u := by
  intro x hx_u hx_G
  have hx : x ∈ levelNullSet u := ⟨hx_u, hx_G⟩
  obtain ⟨δ_a, hδ_pos, _, hmin_a⟩ := exists_ball_centers_minimizers (by omega : 1 ≤ m) hu hx
  let U := ofRealPoly u
  let G := gradSq U
  let ParSet : Equiv.Perm (Fin n) → Set (Fin n → ℂ) := fun σ =>
    let hm' : n - 2 + 2 = n := by omega
    let e := (finCongr hm').trans σ
    let S_σ : Set (Fin n → ℂ) :=
      {y | y ∈ levelNullSet u ∧
        MvPolynomial.eval y (pderiv (e (Fin.natAdd (n - 2) 0)) U) *
            MvPolynomial.eval y (pderiv (e (Fin.natAdd (n - 2) 1)) G) -
          MvPolynomial.eval y (pderiv (e (Fin.natAdd (n - 2) 1)) U) *
            MvPolynomial.eval y (pderiv (e (Fin.natAdd (n - 2) 0)) G) ≠ 0}
    {a : Fin n → ℂ | ∃ y ∈ S_σ,
      (∀ z ∈ levelNullSet u, rho (y - a) ≤ rho (z - a)) ∧
      ¬ IsRealRay (y - a) ∧
      (∀ z ∈ levelNullSet u, rho (z - a) ≤ rho (y - a) → ¬ IsRealRay (z - a)) ∧
      (∃ c : ℂ, eta_fn (y - a) = c • fun i => MvPolynomial.eval y (pderiv i U))}
  let IndepSet : Set (Fin n → ℂ) :=
    {a : Fin n → ℂ | ∃ y ∈ levelNullSet u,
      (∀ z ∈ levelNullSet u, rho (y - a) ≤ rho (z - a)) ∧
      ¬ IsRealRay (y - a) ∧
      (∀ z ∈ levelNullSet u, rho (z - a) ≤ rho (y - a) → ¬ IsRealRay (z - a)) ∧
      (¬ ∃ c : ℂ, eta_fn (y - a) = c • fun i => MvPolynomial.eval y (pderiv i U))}
  have hball_sub : ball (0 : Fin n → ℂ) δ_a ⊆ IndepSet ∪ ⋃ σ : Equiv.Perm (Fin n), ParSet σ := by
    intro a ha
    obtain ⟨y, hy, hmin, hw, hno_min⟩ := hmin_a a ha
    by_cases hc : ∃ c : ℂ, eta_fn (y - a) = c • fun i => MvPolynomial.eval y (pderiv i U)
    · right
      rcases hc with ⟨c, hc_eq⟩
      obtain ⟨_, _, hindep⟩ := gradFlow_full hm hu hdvd hy hmin hw hno_min
      have hindep' := hindep c hc_eq
      have hgU_ne : (fun i => MvPolynomial.eval y (pderiv i U)) ≠ 0 :=
        grad_ne_zero_on_X (by omega) hu hy
      obtain ⟨i₀, i₁, hi_ne, hdet_ne⟩ := exists_two_minor_ne_zero hgU_ne hindep'
      obtain ⟨σ, hσ0, hσ1⟩ := two_indices_perm (by omega : 2 ≤ n) hi_ne
      refine Set.mem_iUnion.mpr ⟨σ, y, ⟨hy, ?_⟩, hmin, hw, hno_min, ⟨c, hc_eq⟩⟩
      change MvPolynomial.eval y (pderiv (((finCongr (by omega : n - 2 + 2 = n)).trans σ) (Fin.natAdd (n - 2) 0)) U) *
          MvPolynomial.eval y (pderiv (((finCongr (by omega : n - 2 + 2 = n)).trans σ) (Fin.natAdd (n - 2) 1)) G) -
        MvPolynomial.eval y (pderiv (((finCongr (by omega : n - 2 + 2 = n)).trans σ) (Fin.natAdd (n - 2) 1)) U) *
          MvPolynomial.eval y (pderiv (((finCongr (by omega : n - 2 + 2 = n)).trans σ) (Fin.natAdd (n - 2) 0)) G) ≠ 0
      rw [hσ0, hσ1]
      exact hdet_ne
    · left
      exact ⟨y, hy, hmin, hw, hno_min, hc⟩
  have hzero : volume (ball (0 : Fin n → ℂ) δ_a) = 0 := by
    refine measure_mono_null hball_sub (measure_union_null ?_ ?_)
    · exact rat_indep_chart_null hn hm hu hdvd
    · exact measure_iUnion_null fun σ => codim2_parallel_chart_null hn hm hu hdvd σ
  have hpos : 0 < volume (ball (0 : Fin n → ℂ) δ_a) :=
    isOpen_ball.measure_pos volume ⟨0, mem_ball_self hδ_pos⟩
  exact hpos.ne' hzero

end DimGeThree

section MainProposition

/-- **Proposition 5.1 (`prop:empty`)**: If `u ∈ ℝ[x₁, ..., xₙ]` is homogeneous of degree
`m ≥ 2` and `|∇u|² ∣ Δ_∞ u`, then the complex locus `{x ∈ ℂⁿ | u(x) = 1, |∇u(x)|² = 0}` is empty. -/
theorem emptySlice_of_gradSq_dvd_infLap {n m : ℕ} {u : MvPolynomial (Fin n) ℝ}
    (hm : 2 ≤ m) (hu : u.IsHomogeneous m) (hdvd : gradSq u ∣ infLap u) :
    EmptySlice u := by
  by_cases hn0 : n = 0
  · subst hn0
    intro x hx_u _
    have hx : x ∈ levelNullSet u := ⟨hx_u, by simp [gradSq]⟩
    exact disjoint_levelNullSet_isRealRay (by omega) hu hx ⟨1, Fin.elim0, fun i => Fin.elim0 i⟩
  · by_cases hn1 : n = 1
    · subst hn1
      intro x hx_u hx_G
      have hx : x ∈ levelNullSet u := ⟨hx_u, hx_G⟩
      have hg_ne : (fun i : Fin 1 => MvPolynomial.eval x (pderiv i (ofRealPoly u))) ≠ 0 :=
        grad_ne_zero_on_X (by omega) hu hx
      have hG0 : MvPolynomial.eval x (pderiv 0 (ofRealPoly u)) ^ 2 = 0 := by
        simpa [gradSq, Fin.sum_univ_one] using hx_G
      have h0 : MvPolynomial.eval x (pderiv 0 (ofRealPoly u)) = 0 := sq_eq_zero_iff.mp hG0
      exact hg_ne (by ext i; fin_cases i; exact h0)
    · by_cases hn2 : n = 2
      · subst hn2
        exact emptySlice_dim_two hm hu hdvd
      · have hn3 : 3 ≤ n := by omega
        exact emptySlice_dim_ge_three hn3 hm hu hdvd

end MainProposition

end LewisContact
