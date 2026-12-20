import LewisContact
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Section 4: First Nonzero Taylor Term (`Corollary 4.1`) and Eikonal Polynomials (`Example 4.2`)

This module formalizes Section 4 of `AVY_Dec20.tex` (lines 1481–1590):
* Pointwise analytic differential operators `gradFn`, `hessFn`, `gradSqFn`, `infLapFn`, and the
  normalized infinity Laplacian `normInfLap`, together with their identification with the
  polynomial operators `pderiv`, `gradSq`, `infLap` on polynomial functions;
* **Corollary 4.1 (`corollary_taylor`)**: If `u` is `C^m` near `x₀` (`m ≥ 2`), its Taylor expansion
  of `u(x₀ + x) - u(x₀)` has first nonzero term `P_m` (homogeneous of degree `m`), and
  `Δ_∞^N u(x₀ + x) = T(x) + o(|x|^{m-2})` as `x → 0` through `{∇u(x₀ + x) ≠ 0}` for a real
  polynomial `T` of degree `≤ m - 2`, then `q(P_m) = T G(P_m)` and `P_m` has one of the two
  normal forms of `LewisContact.main_classification`;
* **Example 4.2, Part 1 (`example_eikonal_classification`, `example_eikonal_converse`)**:
  For homogeneous eikonal polynomials `G(P) = m² |x|^{2m-2}` in `ℝⁿ` (`n, m ≥ 2`),
  `Δ_∞^N P(x) = m(m - 1) P(x) / |x|²` off `0`, and `Δ_∞^N P` admits the polynomial approximation
  of Corollary 4.1 at `0` if and only if `m` is even and `P(x) = ± |x|^m`;
* **Example 4.2, Part 2 (`example_eikonal_sharpness`)**:
  For `n = 2` and `m ≥ 3`, `P_m(x, y) = Re((x + i y)^m)` satisfies the eikonal equation, its
  zero-extended normalized infinity Laplacian belongs to `C^{m-3, 1}(ℝ²)`, yet `G(P_m) ∤ q(P_m)`
  and the polynomial approximation of Corollary 4.1 fails.
-/

noncomputable section

open scoped BigOperators Matrix Topology ContDiff NNReal
open Set Filter Asymptotics MvPolynomial LewisContact

namespace PHarmonicPoly.TaylorEikonal

/-! ### 1. Pointwise differential operators and polynomial evaluation -/

section Operators

/-- Pointwise partial derivative `(∇u)(x)_i = D u(x)(e_i)`. -/
def gradFn {n : ℕ} (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  fderiv ℝ u x (Pi.single i 1)

/-- Pointwise Hessian entry `(D²u)(x)_{i,j} = ∂_i (∂_j u)(x)`. -/
def hessFn {n : ℕ} (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i j : Fin n) : ℝ :=
  fderiv ℝ (fun y => gradFn u y j) x (Pi.single i 1)

/-- Pointwise squared gradient `|∇u(x)|²`. -/
def gradSqFn {n : ℕ} (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (gradFn u x i) ^ 2

/-- Pointwise infinity Laplacian numerator `∇u(x)ᵀ D²u(x) ∇u(x)`. -/
def infLapFn {n : ℕ} (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, gradFn u x i * gradFn u x j * hessFn u x i j

/-- Pointwise normalized infinity Laplacian `Δ_∞^N u(x) = (∇uᵀ D²u ∇u) / |∇u|²`. -/
def normInfLap {n : ℕ} (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  infLapFn u x / gradSqFn u x

lemma eval_contDiff {n : ℕ} {N : WithTop ℕ∞} (P : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ N (fun x : Fin n → ℝ => MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C r =>
      simpa using (contDiff_const (c := r) : ContDiff ℝ N (fun _ : Fin n → ℝ => r))
  | add p q hp hq =>
      simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
      simpa only [map_mul, eval_X] using hp.mul (contDiff_apply ℝ (fun _ : Fin n => ℝ) i)

lemma hasFDerivAt_eval {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ => MvPolynomial.eval y P)
      (∑ i : Fin n, MvPolynomial.eval x (pderiv i P) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) x := by
  classical
  induction P using MvPolynomial.induction_on with
  | C r =>
      have h0 : (∑ i : Fin n, MvPolynomial.eval x (pderiv i (C r)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) = 0 := by
        simp
      rw [h0]
      simpa using hasFDerivAt_const (𝕜 := ℝ) r x
  | add p q hp hq =>
      have hsum : (∑ i : Fin n, MvPolynomial.eval x (pderiv i (p + q)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) =
          (∑ i : Fin n, MvPolynomial.eval x (pderiv i p) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) +
          (∑ i : Fin n, MvPolynomial.eval x (pderiv i q) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) := by
        simp only [map_add, add_smul, Finset.sum_add_distrib]
      rw [hsum]
      simpa only [map_add] using hp.fun_add hq
  | mul_X p j hp =>
      have hX : HasFDerivAt (fun y : Fin n → ℝ => y j)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).hasFDerivAt
      have hmul := hp.fun_mul hX
      have hder : (∑ i : Fin n, MvPolynomial.eval x (pderiv i (p * X j)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) =
          MvPolynomial.eval x p • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j +
          x j • (∑ i : Fin n, MvPolynomial.eval x (pderiv i p) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) := by
        ext v
        simp only [FunLike.coe_sum, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
          Finset.sum_apply, smul_eq_mul, pderiv_mul, pderiv_X, Pi.single_apply, map_add,
          map_mul, eval_X]
        have h1 : ∑ i : Fin n,
            (MvPolynomial.eval x (pderiv i p) * x j +
              MvPolynomial.eval x p * MvPolynomial.eval x (if j = i then (1 : MvPolynomial (Fin n) ℝ) else 0)) *
              v i =
            (∑ i : Fin n, MvPolynomial.eval x (pderiv i p) * x j * v i) +
              (∑ i : Fin n,
                MvPolynomial.eval x p * MvPolynomial.eval x (if j = i then (1 : MvPolynomial (Fin n) ℝ) else 0) *
                  v i) := by
          simp_rw [add_mul]
          exact Finset.sum_add_distrib
        rw [h1, Finset.mul_sum]
        have h2 : (∑ i : Fin n,
            MvPolynomial.eval x p * MvPolynomial.eval x (if j = i then (1 : MvPolynomial (Fin n) ℝ) else 0) *
              v i) = MvPolynomial.eval x p * v j := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hi
            simp [Ne.symm hi]
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ j))
        rw [h2, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hder]
      simpa only [map_mul, eval_X] using hmul

@[simp]
lemma gradFn_eval {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin n) :
    gradFn (fun y => MvPolynomial.eval y P) x i = MvPolynomial.eval x (pderiv i P) := by
  classical
  rw [gradFn, (hasFDerivAt_eval P x).fderiv]
  simp only [FunLike.coe_sum, smul_apply, ContinuousLinearMap.proj_apply,
    Finset.sum_apply, smul_eq_mul, Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ i))

@[simp]
lemma hessFn_eval {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    hessFn (fun y => MvPolynomial.eval y P) x i j = MvPolynomial.eval x (pderiv i (pderiv j P)) := by
  simp only [hessFn, gradFn_eval]
  exact gradFn_eval (pderiv j P) x i

@[simp]
lemma gradSqFn_eval {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    gradSqFn (fun y => MvPolynomial.eval y P) x = MvPolynomial.eval x (gradSq P) := by
  simp only [gradSqFn, gradFn_eval, gradSq, map_sum, map_pow]

@[simp]
lemma infLapFn_eval {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    infLapFn (fun y => MvPolynomial.eval y P) x = MvPolynomial.eval x (infLap P) := by
  simp only [infLapFn, gradFn_eval, hessFn_eval, infLap, map_sum, map_mul]

@[simp]
lemma normInfLap_eval {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    normInfLap (fun y => MvPolynomial.eval y P) x =
      MvPolynomial.eval x (infLap P) / MvPolynomial.eval x (gradSq P) := by
  simp only [normInfLap, infLapFn_eval, gradSqFn_eval]

lemma eval_smul_of_isHomogeneous {n d : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (hP : P.IsHomogeneous d) (t : ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval (t • x) P = t ^ d * MvPolynomial.eval x P :=
  hP.eval_smul t x

lemma eval_zero_of_isHomogeneous {n d : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (hP : P.IsHomogeneous d) (hd : 1 ≤ d) :
    MvPolynomial.eval (0 : Fin n → ℝ) P = 0 := by
  have h := eval_smul_of_isHomogeneous hP 0 (0 : Fin n → ℝ)
  simpa [zero_pow (by omega : d ≠ 0)] using h

private def smulCLE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (ht : t ≠ 0) : E ≃L[ℝ] E where
  toFun x := t • x
  invFun x := t⁻¹ • x
  map_add' x y := smul_add t x y
  map_smul' c x := smul_comm t c x
  left_inv x := by simp [smul_smul, inv_mul_cancel₀ ht]
  right_inv x := by simp [smul_smul, mul_inv_cancel₀ ht]
  continuous_toFun := continuous_const_smul t
  continuous_invFun := continuous_const_smul t⁻¹

lemma isHomogeneous_pderiv {n d : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (hP : P.IsHomogeneous d) (i : Fin n) :
    (pderiv i P).IsHomogeneous (d - 1) := by
  intro s hs
  rw [MvPolynomial.coeff_pderiv] at hs
  have hne : P.coeff (s + Finsupp.single i 1) ≠ 0 := left_ne_zero_of_mul hs
  have hdeg : Finsupp.weight (1 : Fin n → ℕ) (s + Finsupp.single i 1) = d := hP hne
  have hadd : Finsupp.weight (1 : Fin n → ℕ) (s + Finsupp.single i 1) =
      Finsupp.weight (1 : Fin n → ℕ) s + 1 := by
    rw [map_add, Finsupp.weight_single, Pi.one_apply, smul_eq_mul, mul_one]
  change Finsupp.weight (1 : Fin n → ℕ) s = d - 1
  omega

lemma eq_zero_of_eval_real_eq_zero {n : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (h : ∀ x : Fin n → ℝ, MvPolynomial.eval x P = 0) : P = 0 := by
  by_contra hne
  have hC : ofRealPoly P ≠ 0 := by
    intro h0
    apply hne
    ext d
    have hd := congr_arg (fun Q => Q.coeff d) h0
    rw [ofRealPoly, MvPolynomial.coeff_map] at hd
    exact Complex.ofReal_eq_zero.mp hd
  obtain ⟨x, hx⟩ := exists_eval_real_ne_zero hC
  apply hx
  have hev : ∀ Q : MvPolynomial (Fin n) ℝ,
      MvPolynomial.eval (fun i => (x i : ℂ)) (ofRealPoly Q) =
        ((MvPolynomial.eval x Q : ℝ) : ℂ) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp => simp [map_mul, hp]
  rw [hev P, h x, Complex.ofReal_zero]

lemma gradSq_ne_zero_of_isHomogeneous {n m : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (hP_ne : P ≠ 0) (hm : 1 ≤ m) (hP_hom : P.IsHomogeneous m) :
    gradSq P ≠ 0 := by
  have heuler := euler_homogeneous P hP_hom
  have hne_rhs : C (m : ℝ) * P ≠ 0 :=
    mul_ne_zero (by simp [Nat.cast_ne_zero.mpr (by omega : m ≠ 0)]) hP_ne
  have hex : ∃ i : Fin n, pderiv i P ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne_rhs
    rw [← heuler]
    exact Finset.sum_eq_zero fun i _ => by simp [hall i]
  obtain ⟨i, hi⟩ := hex
  have hex_x : ∃ x : Fin n → ℝ, MvPolynomial.eval x (pderiv i P) ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hi (eq_zero_of_eval_real_eq_zero h0)
  obtain ⟨x, hx⟩ := hex_x
  intro hgs
  have hev := congr_arg (MvPolynomial.eval x) hgs
  rw [gradSq, map_sum, map_zero] at hev
  have hterm : MvPolynomial.eval x (pderiv i P ^ 2) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by
      rw [map_pow]; exact sq_nonneg _).mp hev i (Finset.mem_univ i)
  rw [map_pow] at hterm
  exact hx (sq_eq_zero_iff.mp hterm)

end Operators

/-! ### 2. Higher-order symmetry, polarization, and ray Taylor expansions -/

section SymmetryAndTaylor

private lemma iteratedFDeriv_swap_zero_one {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {f : E → F} {x : E} (hf : ContDiffAt ℝ (n + 2 : ℕ) f x)
    (v : Fin (n + 2) → E) :
    iteratedFDeriv ℝ (n + 2) f x (v ∘ Equiv.swap (0 : Fin (n + 2)) 1) =
      iteratedFDeriv ℝ (n + 2) f x v := by
  let g := iteratedFDeriv ℝ n f
  have hg : ContDiffAt ℝ 2 g x := by
    have hle : ((2 : ℕ) : WithTop ℕ∞) + (n : ℕ) ≤ ((n + 2 : ℕ) : WithTop ℕ∞) := by
      norm_cast; omega
    exact hf.iteratedFDeriv_right hle
  have hsym : IsSymmSndFDerivAt ℝ g x := by
    apply hg.isSymmSndFDerivAt
    have hrc : IsRCLikeNormedField ℝ := inferInstance
    simp [minSmoothness, hrc]
  have hfderiv_g_diff : DifferentiableAt ℝ (fderiv ℝ g) x := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ g) x := hg.fderiv_right (by norm_cast)
    exact h1.differentiableAt one_ne_zero
  have hdiff_it : DifferentiableAt ℝ (iteratedFDeriv ℝ (n + 1) f) x := by
    have h1 : ContDiffAt ℝ 1 (iteratedFDeriv ℝ (n + 1) f) x := by
      have hle : ((1 : ℕ) : WithTop ℕ∞) + ((n + 1 : ℕ) : ℕ) ≤
          ((n + 2 : ℕ) : WithTop ℕ∞) := by
        norm_cast; omega
      exact hf.iteratedFDeriv_right hle
    exact h1.differentiableAt one_ne_zero
  have happly : ∀ w : Fin (n + 2) → E,
      iteratedFDeriv ℝ (n + 2) f x w =
        fderiv ℝ (fderiv ℝ g) x (w 0) (w 1) (Fin.tail (Fin.tail w)) := by
    intro w
    rw [hdiff_it.iteratedFDeriv_succ_apply_left']
    have htail0 : Fin.tail w 0 = w 1 := by simp [Fin.tail]
    have hfun : (fun y => iteratedFDeriv ℝ (n + 1) f y (Fin.tail w)) =
        fun y => (fderiv ℝ g y (w 1)) (Fin.tail (Fin.tail w)) := by
      ext y
      rw [iteratedFDeriv_succ_apply_left (Fin.tail w), htail0]
    rw [hfun]
    have hc : DifferentiableAt ℝ (fun y => fderiv ℝ g y (w 1)) x :=
      hfderiv_g_diff.clm_apply (differentiableAt_const (w 1))
    rw [fderiv_continuousMultilinear_apply_const_apply hc (Fin.tail (Fin.tail w)) (w 0)]
    rw [fderiv_clm_apply hfderiv_g_diff (differentiableAt_const (w 1))]
    simp
  rw [happly, happly]
  have h0 : (v ∘ Equiv.swap (0 : Fin (n + 2)) 1) 0 = v 1 := by simp
  have h1 : (v ∘ Equiv.swap (0 : Fin (n + 2)) 1) 1 = v 0 := by simp
  have htail : Fin.tail (Fin.tail (v ∘ Equiv.swap (0 : Fin (n + 2)) 1)) =
      Fin.tail (Fin.tail v) := by
    ext i
    simp only [Fin.tail, Function.comp_apply]
    have hne0 : i.succ.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
    have hne1 : i.succ.succ ≠ (1 : Fin (n + 2)) := by
      intro h
      have hv := congr_arg Fin.val h
      simp at hv
    rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
  rw [h0, h1, htail, hsym (v 1) (v 0)]

private lemma iteratedFDeriv_perm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∀ {k : ℕ} {f : E → F} {x : E}, ContDiffAt ℝ (k : ℕ) f x →
      ∀ (σ : Equiv.Perm (Fin k)) (v : Fin k → E),
        iteratedFDeriv ℝ k f x (v ∘ σ) = iteratedFDeriv ℝ k f x v
  | 0, _, _, _, σ, v => by
      have h : v ∘ σ = v := funext fun i => Fin.elim0 i
      rw [h]
  | 1, _, _, _, σ, v => by
      have h : v ∘ σ = v := funext fun i => by
        have hi : σ i = i := Subsingleton.elim _ _
        simp [hi]
      rw [h]
  | n + 2, f, x, hf, σ, v => by
      have hfix : ∀ (τ : Equiv.Perm (Fin (n + 2))), τ 0 = 0 →
          ∀ w : Fin (n + 2) → E,
            iteratedFDeriv ℝ (n + 2) f x (w ∘ τ) = iteratedFDeriv ℝ (n + 2) f x w := by
        intro τ hτ0 w
        have hτ_succ : ∀ i : Fin (n + 1), τ i.succ ≠ 0 := by
          intro i h
          have := τ.injective (h.trans hτ0.symm)
          exact Fin.succ_ne_zero i this
        let τ'fun : Fin (n + 1) → Fin (n + 1) := fun i => (τ i.succ).pred (hτ_succ i)
        have hτ'_inj : Function.Injective τ'fun := by
          intro a b hab
          have h1 : τ a.succ = τ b.succ := by
            have := congr_arg Fin.succ hab
            simpa [τ'fun] using this
          exact Fin.succ_injective _ (τ.injective h1)
        let τ' : Equiv.Perm (Fin (n + 1)) :=
          Equiv.ofBijective τ'fun (Finite.injective_iff_bijective.mp hτ'_inj)
        have htail_eq : Fin.tail (w ∘ τ) = (Fin.tail w) ∘ τ' := by
          ext i
          simp [Fin.tail, τ', τ'fun]
        have hdiff_it : DifferentiableAt ℝ (iteratedFDeriv ℝ (n + 1) f) x := by
          have h1 : ContDiffAt ℝ 1 (iteratedFDeriv ℝ (n + 1) f) x := by
            have hle : ((1 : ℕ) : WithTop ℕ∞) + ((n + 1 : ℕ) : ℕ) ≤
                ((n + 2 : ℕ) : WithTop ℕ∞) := by
              norm_cast; omega
            exact hf.iteratedFDeriv_right hle
          exact h1.differentiableAt one_ne_zero
        have hev_cd : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (n + 1 : ℕ) f y := by
          have hne_inf : ∀ k : ℕ, ((k : ℕ) : WithTop ℕ∞) ≠ ∞ := fun k => by simp
          obtain ⟨u, hu_mem, hu_cd⟩ :=
            hf.contDiffOn (m := ((n + 2 : ℕ) : WithTop ℕ∞)) le_rfl
              (fun h => absurd h (hne_inf (n + 2)))
          rcases mem_nhds_iff.mp hu_mem with ⟨V, hVu, hVopen, hxV⟩
          filter_upwards [hVopen.mem_nhds hxV] with y hy
          exact ((hu_cd.mono hVu).contDiffAt (hVopen.mem_nhds hy)).of_le
            (by norm_cast; omega)
        have hev_eq : (fun y => iteratedFDeriv ℝ (n + 1) f y (Fin.tail (w ∘ τ))) =ᶠ[𝓝 x]
            (fun y => iteratedFDeriv ℝ (n + 1) f y (Fin.tail w)) := by
          filter_upwards [hev_cd] with y hy
          rw [htail_eq]
          exact iteratedFDeriv_perm hy τ' (Fin.tail w)
        rw [hdiff_it.iteratedFDeriv_succ_apply_left', hdiff_it.iteratedFDeriv_succ_apply_left']
        have h0 : (w ∘ τ) 0 = w 0 := by simp [hτ0]
        rw [h0, hev_eq.fderiv_eq]
      by_cases hσ0 : σ 0 = 0
      · exact hfix σ hσ0 v
      · let α : Equiv.Perm (Fin (n + 2)) := Equiv.swap (1 : Fin (n + 2)) (σ 0)
        let β : Equiv.Perm (Fin (n + 2)) := Equiv.swap (0 : Fin (n + 2)) 1
        let γ : Equiv.Perm (Fin (n + 2)) := β * (α * σ)
        have hα0 : α 0 = 0 := by
          have h01 : (0 : Fin (n + 2)) ≠ 1 := Fin.zero_ne_one
          exact Equiv.swap_apply_of_ne_of_ne h01 (Ne.symm hσ0)
        have hγ0 : γ 0 = 0 := by
          simp [γ, α, β]
        have hcomp : v ∘ σ = ((v ∘ α) ∘ β) ∘ γ := by
          ext i
          simp [γ, α, β]
        rw [hcomp, hfix γ hγ0, iteratedFDeriv_swap_zero_one hf, hfix α hα0]

private lemma symmetric_multilinear_eq_zero_of_diag {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) ℝ)
    (hsym : ∀ (σ : Equiv.Perm (Fin m)) (v : Fin m → E), M (v ∘ σ) = M v)
    (hdiag : ∀ x : E, M (fun _ => x) = 0) :
    M = 0 := by
  classical
  ext v
  simp only [zero_apply]
  have hS0 : ∑ s : Finset (Fin m), (-1 : ℝ) ^ (m - s.card) * M (fun _ => ∑ j ∈ s, v j) = 0 :=
    Finset.sum_eq_zero fun s _ => by rw [hdiag, mul_zero]
  have hexpand : ∀ s : Finset (Fin m),
      M (fun _ => ∑ j ∈ s, v j) =
        ∑ r : Fin m → Fin m, if (∀ i, r i ∈ s) then M (v ∘ r) else 0 := by
    intro s
    change M.toMultilinearMap (fun _ : Fin m => ∑ j ∈ s, v j) = _
    rw [M.toMultilinearMap.map_sum_finset]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun r _ => rfl
    ext r
    simp [Fintype.mem_piFinset]
  have hswap : (∑ s : Finset (Fin m), (-1 : ℝ) ^ (m - s.card) * M (fun _ => ∑ j ∈ s, v j)) =
      ∑ r : Fin m → Fin m,
        (∑ s : Finset (Fin m), if (∀ i, r i ∈ s) then (-1 : ℝ) ^ (m - s.card) else 0) *
          M (v ∘ r) := by
    simp_rw [hexpand, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
  rw [hswap] at hS0
  have hinner_not_surj : ∀ r : Fin m → Fin m, ¬ Function.Surjective r →
      (∑ s : Finset (Fin m), if (∀ i, r i ∈ s) then (-1 : ℝ) ^ (m - s.card) else 0) = 0 := by
    intro r hnsurj
    rw [Function.Surjective] at hnsurj
    push Not at hnsurj
    obtain ⟨j, hj⟩ := hnsurj
    let T0 : Finset (Finset (Fin m)) :=
      Finset.univ.filter (fun s => (∀ i, r i ∈ s) ∧ j ∉ s)
    let T1 : Finset (Finset (Fin m)) :=
      Finset.univ.filter (fun s => (∀ i, r i ∈ s) ∧ j ∈ s)
    have hsplit : (∑ s : Finset (Fin m), if (∀ i, r i ∈ s) then (-1 : ℝ) ^ (m - s.card) else 0) =
        (∑ s ∈ T0, (-1 : ℝ) ^ (m - s.card)) + (∑ s ∈ T1, (-1 : ℝ) ^ (m - s.card)) := by
      rw [← Finset.sum_filter]
      have hunion : Finset.univ.filter (fun s : Finset (Fin m) => ∀ i, r i ∈ s) = T0 ∪ T1 := by
        ext s
        simp only [T0, T1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      have hdisj : Disjoint T0 T1 := by
        rw [Finset.disjoint_left]
        intro s hs0 hs1
        exact (Finset.mem_filter.mp hs0).2.2 (Finset.mem_filter.mp hs1).2.2
      rw [hunion, Finset.sum_union hdisj]
    rw [hsplit]
    have hT1 : ∑ s ∈ T1, (-1 : ℝ) ^ (m - s.card) = ∑ s ∈ T0, (-1 : ℝ) ^ (m - (insert j s).card) := by
      refine (Finset.sum_nbij (fun s => insert j s) ?_ ?_ ?_ ?_).symm
      · intro s hs
        rcases Finset.mem_filter.mp hs with ⟨_, hr, _⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun i => Finset.mem_insert_of_mem (hr i), Finset.mem_insert_self j s⟩
      · intro s₁ hs₁ s₂ hs₂ hins
        have hj₁ : j ∉ s₁ := (Finset.mem_filter.mp hs₁).2.2
        have hj₂ : j ∉ s₂ := (Finset.mem_filter.mp hs₂).2.2
        ext x
        by_cases hxj : x = j
        · subst hxj; simp [hj₁, hj₂]
        · have := Finset.ext_iff.mp hins x
          simpa [Finset.mem_insert, hxj] using this
      · intro t ht
        rcases Finset.mem_filter.mp ht with ⟨_, hr, hjt⟩
        refine ⟨t.erase j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Finset.notMem_erase j t⟩,
          Finset.insert_erase hjt⟩
        intro i
        exact Finset.mem_erase.mpr ⟨hj i, hr i⟩
      · intro _ _; rfl
    rw [hT1, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun s hs => ?_
    have hjs : j ∉ s := (Finset.mem_filter.mp hs).2.2
    have hcard_lt : s.card < m := by
      have hsub : s ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr (fun h => hjs (h ▸ Finset.mem_univ j))
      simpa [Fintype.card_fin] using Finset.card_lt_card hsub
    rw [Finset.card_insert_of_notMem hjs]
    have hexp : m - s.card = (m - (s.card + 1)) + 1 := by omega
    rw [hexp, pow_succ]
    ring
  have hinner_surj : ∀ r : Fin m → Fin m, Function.Surjective r →
      (∑ s : Finset (Fin m), if (∀ i, r i ∈ s) then (-1 : ℝ) ^ (m - s.card) else 0) = 1 := by
    intro r hsurj
    rw [Finset.sum_eq_single Finset.univ]
    · simp
    · intro s _ hsne
      have hnot : ¬ (∀ i, r i ∈ s) := by
        intro hall
        apply hsne
        ext y
        obtain ⟨i, rfl⟩ := hsurj y
        simp [hall i]
      simp [hnot]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  have hred : (∑ r : Fin m → Fin m,
        (∑ s : Finset (Fin m), if (∀ i, r i ∈ s) then (-1 : ℝ) ^ (m - s.card) else 0) *
          M (v ∘ r)) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin m → Fin m => Function.Surjective r), M v := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun r : Fin m → Fin m => Function.Surjective r)]
    have hzero : ∑ r ∈ Finset.univ.filter (fun r : Fin m → Fin m => ¬ Function.Surjective r),
        (∑ s : Finset (Fin m), if (∀ i, r i ∈ s) then (-1 : ℝ) ^ (m - s.card) else 0) *
          M (v ∘ r) = 0 :=
      Finset.sum_eq_zero fun r hr => by rw [hinner_not_surj r (Finset.mem_filter.mp hr).2, zero_mul]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hsurj : Function.Surjective r := (Finset.mem_filter.mp hr).2
    rw [hinner_surj r hsurj, one_mul]
    let σ : Equiv.Perm (Fin m) := Equiv.ofBijective r (Finite.surjective_iff_bijective.mp hsurj)
    exact hsym σ v
  rw [hred, Finset.sum_const, nsmul_eq_mul] at hS0
  have hcard_pos : 0 < (Finset.univ.filter (fun r : Fin m → Fin m => Function.Surjective r)).card := by
    refine Finset.card_pos.mpr ⟨id, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Function.surjective_id⟩⟩
  have hcard_ne : ((Finset.univ.filter (fun r : Fin m → Fin m => Function.Surjective r)).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hcard_pos)
  exact (mul_eq_zero.mp hS0).resolve_left hcard_ne

private lemma iteratedDeriv_comp_smul_eq_iteratedFDeriv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {f : E → F} (hf : ContDiffAt ℝ (k : ℕ) f 0) (v : E) :
    iteratedDeriv k (fun t : ℝ => f (t • v)) 0 = iteratedFDeriv ℝ k f 0 (fun _ => v) := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  obtain ⟨u, hu_mem, hu_cd⟩ := hf.contDiffOn (m := (k : WithTop ℕ∞)) le_rfl (by simp)
  rcases mem_nhds_iff.mp hu_mem with ⟨U, hUu, hUopen, h0U⟩
  have hUcd : ContDiffOn ℝ (k : ℕ) f U := hu_cd.mono hUu
  have hpre_open : IsOpen (L ⁻¹' U) := hUopen.preimage L.continuous
  have h0pre : (0 : ℝ) ∈ L ⁻¹' U := by simpa [L] using h0U
  have hcomp := L.iteratedFDerivWithin_comp_right hUcd hUopen.uniqueDiffOn
    hpre_open.uniqueDiffOn (x := (0 : ℝ)) (by simpa [L] using h0U) (i := k) le_rfl
  rw [iteratedFDerivWithin_of_isOpen k hpre_open h0pre,
    iteratedFDerivWithin_of_isOpen k hUopen (by simpa [L] using h0U)] at hcomp
  rw [iteratedDeriv_eq_iteratedFDeriv]
  have hfun : (fun t : ℝ => f (t • v)) = f ∘ L := rfl
  rw [hfun, hcomp]
  simp [L]

private lemma ray_isLittleO_of_iteratedFDeriv_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {d : ℕ} {g : E → F} (hg : ContDiffAt ℝ (d : ℕ) g 0)
    (hvan : ∀ k ≤ d, iteratedFDeriv ℝ k g 0 = 0) (y : E) :
    (fun t : ℝ => g (t • y)) =o[𝓝 (0 : ℝ)] (fun t : ℝ => t ^ d) := by
  let φ : ℝ → F := fun t => g (t • y)
  have hφ_cd : ContDiffAt ℝ (d : ℕ) φ 0 := by
    have hL : ContDiffAt ℝ (d : ℕ) (fun t : ℝ => t • y) 0 :=
      ((ContinuousLinearMap.id ℝ ℝ).smulRight y).contDiff.contDiffAt
    exact (by simpa only [zero_smul ℝ] using hg : ContDiffAt ℝ (d : ℕ) g ((0 : ℝ) • y)).comp 0 hL
  obtain ⟨s, hs_mem, hs_cd⟩ := hφ_cd.contDiffOn (m := (d : WithTop ℕ∞)) le_rfl (by simp)
  rcases Metric.mem_nhds_iff.mp hs_mem with ⟨ε, hε, hball⟩
  have hIcc_sub : Icc (-(ε / 2)) (ε / 2) ⊆ s := by
    intro t ht
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hIcc_cd : ContDiffOn ℝ (d : ℕ) φ (Icc (-(ε / 2)) (ε / 2)) := hs_cd.mono hIcc_sub
  have h0_mem : (0 : ℝ) ∈ Icc (-(ε / 2)) (ε / 2) := ⟨by linarith, by linarith⟩
  have hIcc_nhds : Icc (-(ε / 2)) (ε / 2) ∈ 𝓝 (0 : ℝ) :=
    Icc_mem_nhds (by linarith) (by linarith)
  have htay := taylor_isLittleO (convex_Icc (-(ε / 2)) (ε / 2)) h0_mem hIcc_cd
  rw [nhdsWithin_eq_nhds.mpr hIcc_nhds] at htay
  have htay_zero : ∀ t : ℝ, taylorWithinEval φ d (Icc (-(ε / 2)) (ε / 2)) 0 t = 0 := by
    intro t
    rw [taylor_within_apply]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hwithin : iteratedDerivWithin k φ (Icc (-(ε / 2)) (ε / 2)) 0 = iteratedDeriv k φ 0 := by
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv]
      rw [← iteratedFDerivWithin_univ]
      have hset : Icc (-(ε / 2)) (ε / 2) =ᶠ[𝓝 (0 : ℝ)] (univ : Set ℝ) :=
        Filter.eventuallyEqSet_univ.mpr hIcc_nhds
      rw [iteratedFDerivWithin_congr_set hset k]
    rw [hwithin, iteratedDeriv_comp_smul_eq_iteratedFDeriv (hg.of_le (by norm_cast)) y,
      hvan k hk_le]
    simp
  simpa only [htay_zero, sub_zero] using htay

private lemma iteratedFDeriv_eq_zero_of_isLittleO {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {r : E → ℝ} (hr : ContDiffAt ℝ (m : ℕ) r 0)
    (hr0 : r 0 = 0) (hvan : ∀ k : ℕ, 1 ≤ k → k < m → iteratedFDeriv ℝ k r 0 = 0)
    (hlittleO : r =o[𝓝 (0 : E)] (fun x => ‖x‖ ^ m)) :
    iteratedFDeriv ℝ m r 0 = 0 := by
  refine symmetric_multilinear_eq_zero_of_diag (iteratedFDeriv ℝ m r 0)
    (iteratedFDeriv_perm hr) fun v => ?_
  let φ : ℝ → ℝ := fun t => r (t • v)
  have hφ_cd : ContDiffAt ℝ (m : ℕ) φ 0 := by
    have hL : ContDiffAt ℝ (m : ℕ) (fun t : ℝ => t • v) 0 :=
      ((ContinuousLinearMap.id ℝ ℝ).smulRight v).contDiff.contDiffAt
    exact (by simpa only [zero_smul ℝ] using hr : ContDiffAt ℝ (m : ℕ) r ((0 : ℝ) • v)).comp 0 hL
  obtain ⟨s, hs_mem, hs_cd⟩ := hφ_cd.contDiffOn (m := (m : WithTop ℕ∞)) le_rfl (by simp)
  rcases Metric.mem_nhds_iff.mp hs_mem with ⟨ε, hε, hball⟩
  have hIcc_sub : Icc (-(ε / 2)) (ε / 2) ⊆ s := by
    intro t ht
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hIcc_cd : ContDiffOn ℝ (m : ℕ) φ (Icc (-(ε / 2)) (ε / 2)) := hs_cd.mono hIcc_sub
  have h0_mem : (0 : ℝ) ∈ Icc (-(ε / 2)) (ε / 2) := ⟨by linarith, by linarith⟩
  have hIcc_nhds : Icc (-(ε / 2)) (ε / 2) ∈ 𝓝 (0 : ℝ) :=
    Icc_mem_nhds (by linarith) (by linarith)
  have htay := taylor_isLittleO (convex_Icc (-(ε / 2)) (ε / 2)) h0_mem hIcc_cd
  rw [nhdsWithin_eq_nhds.mpr hIcc_nhds] at htay
  have hwithin : ∀ k : ℕ, iteratedDerivWithin k φ (Icc (-(ε / 2)) (ε / 2)) 0 = iteratedDeriv k φ 0 := by
    intro k
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
      ← iteratedFDerivWithin_univ,
      iteratedFDerivWithin_congr_set (Filter.eventuallyEqSet_univ.mpr hIcc_nhds) k]
  have htay_eval : ∀ t : ℝ, taylorWithinEval φ m (Icc (-(ε / 2)) (ε / 2)) 0 t =
      ((m.factorial : ℝ)⁻¹ * t ^ m) * iteratedFDeriv ℝ m r 0 (fun _ => v) := by
    intro t
    rw [taylor_within_apply, Finset.sum_range_succ]
    have hlow : ∑ k ∈ Finset.range m,
        ((k.factorial : ℝ)⁻¹ * (t - 0) ^ k) • iteratedDerivWithin k φ (Icc (-(ε / 2)) (ε / 2)) 0 = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [hwithin k]
      have hk_lt : k < m := Finset.mem_range.mp hk
      by_cases hk0 : k = 0
      · subst hk0
        simp [φ, hr0]
      · rw [iteratedDeriv_comp_smul_eq_iteratedFDeriv (hr.of_le (by norm_cast; omega)) v,
          hvan k (by omega) hk_lt]
        simp
    rw [hlow, zero_add, sub_zero, hwithin m, iteratedDeriv_comp_smul_eq_iteratedFDeriv hr v,
      smul_eq_mul]
  have hφ_o : φ =o[𝓝 (0 : ℝ)] (fun t : ℝ => t ^ m) := by
    have hcont : Tendsto (fun t : ℝ => t • v) (𝓝 (0 : ℝ)) (𝓝 (0 : E)) := by
      simpa only [id_eq, zero_smul ℝ] using
        (tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 (0 : ℝ)) (𝓝 0)).smul_const v
    have h1 : φ =o[𝓝 (0 : ℝ)] (fun t : ℝ => ‖t • v‖ ^ m) := hlittleO.comp_tendsto hcont
    have h2 : (fun t : ℝ => ‖t • v‖ ^ m) =O[𝓝 (0 : ℝ)] (fun t : ℝ => t ^ m) := by
      refine IsBigO.of_bound (‖v‖ ^ m) (Filter.Eventually.of_forall fun t => ?_)
      rw [norm_smul, mul_pow, norm_pow, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg t) m) (pow_nonneg (norm_nonneg v) m)),
        mul_comm]
    exact h1.trans_isBigO h2
  have htay' : (fun x => φ x - taylorWithinEval φ m (Icc (-(ε / 2)) (ε / 2)) 0 x) =o[𝓝 (0 : ℝ)]
      (fun t : ℝ => t ^ m) := by
    simpa only [sub_zero] using htay
  have hmon_o : (fun t : ℝ => ((m.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ m r 0 (fun _ => v)) * t ^ m) =o[𝓝 (0 : ℝ)]
      (fun t : ℝ => t ^ m) := by
    have hsub := hφ_o.sub htay'
    refine hsub.congr' (Filter.Eventually.of_forall fun t => ?_) (Filter.Eventually.of_forall fun t => ?_)
    · dsimp only
      rw [htay_eval t]
      ring
    · simp
  have hc_zero : (m.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ m r 0 (fun _ => v) = 0 := by
    have hlim : Tendsto (fun t : ℝ =>
        (((m.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ m r 0 (fun _ => v)) * t ^ m) / t ^ m)
        (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
      (hmon_o.mono nhdsWithin_le_nhds).tendsto_div_nhds_zero
    have hconst : (fun t : ℝ =>
        (((m.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ m r 0 (fun _ => v)) * t ^ m) / t ^ m) =ᶠ[𝓝[≠] (0 : ℝ)]
        fun _ => (m.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ m r 0 (fun _ => v) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_div_cancel_right₀ _ (pow_ne_zero m ht)
    exact tendsto_nhds_unique tendsto_const_nhds (hlim.congr' hconst)
  have hfact : ((m.factorial : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  exact (mul_eq_zero.mp hc_zero).resolve_left hfact

private lemma iteratedFDeriv_eq_zero_of_isLittleO_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {r : E → ℝ} (hr : ContDiffAt ℝ (m : ℕ) r 0)
    (hr0 : r 0 = 0)
    (hlittleO : r =o[𝓝 (0 : E)] (fun x => ‖x‖ ^ m)) :
    ∀ k : ℕ, 1 ≤ k → k ≤ m → iteratedFDeriv ℝ k r 0 = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro hk1 hkm
      have hO : (fun x : E => ‖x‖ ^ m) =O[𝓝 (0 : E)] (fun x : E => ‖x‖ ^ k) := by
        refine IsBigO.of_bound 1 ?_
        filter_upwards [Metric.closedBall_mem_nhds (0 : E) zero_lt_one] with x hx
        rw [Metric.mem_closedBall, dist_zero_right] at hx
        rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (pow_nonneg (norm_nonneg x) m),
          abs_of_nonneg (pow_nonneg (norm_nonneg x) k)]
        have hpow : ‖x‖ ^ m = ‖x‖ ^ (m - k) * ‖x‖ ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hkm]
        rw [hpow]
        calc
          ‖x‖ ^ (m - k) * ‖x‖ ^ k ≤ 1 * ‖x‖ ^ k :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg x) hx) (pow_nonneg (norm_nonneg x) k)
          _ = ‖x‖ ^ k := one_mul _
      exact iteratedFDeriv_eq_zero_of_isLittleO (hr.of_le (by norm_cast)) hr0
        (fun j hj1 hjk => ih j hjk hj1 (by omega)) (hlittleO.trans_isBigO hO)

private lemma ray_gradFn_tendsto {n m : ℕ} (hm : 2 ≤ m)
    {x₀ : Fin n → ℝ} {u : (Fin n → ℝ) → ℝ} (hu : ContDiffAt ℝ (m : ℕ) u x₀)
    {P_m : MvPolynomial (Fin n) ℝ} (hP_hom : P_m.IsHomogeneous m)
    (htaylor : (fun x => u (x₀ + x) - u x₀ - MvPolynomial.eval x P_m) =o[𝓝 0]
      (fun x => ‖x‖ ^ m))
    (y : Fin n → ℝ) (i : Fin n) :
    Tendsto (fun t : ℝ => gradFn u (x₀ + t • y) i / t ^ (m - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (MvPolynomial.eval y (pderiv i P_m))) := by
  let r : (Fin n → ℝ) → ℝ := fun x => u (x₀ + x) - u x₀ - MvPolynomial.eval x P_m
  have hu_shift : ContDiffAt ℝ (m : ℕ) (fun x => u (x₀ + x)) 0 :=
    (by simpa only [add_zero] using hu : ContDiffAt ℝ (m : ℕ) u (x₀ + 0)).comp 0
      (contDiffAt_const.add contDiffAt_id)
  have hr_cd : ContDiffAt ℝ (m : ℕ) r 0 :=
    (hu_shift.sub contDiffAt_const).sub (eval_contDiff P_m).contDiffAt
  have hr0 : r 0 = 0 := by
    dsimp only [r]
    rw [add_zero, sub_self, eval_zero_of_isHomogeneous hP_hom (by omega), sub_zero]
  have hr_van_all : ∀ k : ℕ, 1 ≤ k → k ≤ m → iteratedFDeriv ℝ k r 0 = 0 :=
    iteratedFDeriv_eq_zero_of_isLittleO_le hr_cd hr0 htaylor
  let ev_i : ((Fin n → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)
  have hgr_cd : ContDiffAt ℝ ((m - 1 : ℕ) : WithTop ℕ∞) (fun z => gradFn r z i) 0 := by
    have hf_cd : ContDiffAt ℝ ((m - 1 : ℕ) : WithTop ℕ∞) (fderiv ℝ r) 0 :=
      hr_cd.fderiv_right (by norm_cast; omega)
    exact ev_i.contDiff.contDiffAt.comp 0 hf_cd
  have hgr_van : ∀ k ≤ m - 1, iteratedFDeriv ℝ k (fun z => gradFn r z i) 0 = 0 := by
    intro k hk
    have hf_cd : ContDiffAt ℝ (k : ℕ) (fderiv ℝ r) 0 :=
      hr_cd.fderiv_right (by norm_cast; omega)
    change iteratedFDeriv ℝ k (ev_i ∘ fderiv ℝ r) 0 = 0
    rw [ev_i.iteratedFDeriv_comp_left hf_cd le_rfl]
    have hnorm : ‖iteratedFDeriv ℝ k (fderiv ℝ r) 0‖ = 0 := by
      rw [norm_iteratedFDeriv_fderiv, hr_van_all (k + 1) (by omega) (by omega), norm_zero]
    rw [norm_eq_zero.mp hnorm]
    ext v; simp
  have hgr_o : (fun t : ℝ => gradFn r (t • y) i) =o[𝓝 (0 : ℝ)] (fun t : ℝ => t ^ (m - 1)) :=
    ray_isLittleO_of_iteratedFDeriv_zero hgr_cd hgr_van y
  have hgr_lim : Tendsto (fun t : ℝ => gradFn r (t • y) i / t ^ (m - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (hgr_o.mono nhdsWithin_le_nhds).tendsto_div_nhds_zero
  have hdiff_ev : ∀ᶠ z in 𝓝 (0 : Fin n → ℝ),
      gradFn u (x₀ + z) i = MvPolynomial.eval z (pderiv i P_m) + gradFn r z i := by
    obtain ⟨U, hU_mem, hU_cd⟩ := hu_shift.contDiffOn (m := (m : WithTop ℕ∞)) le_rfl (by simp)
    rcases mem_nhds_iff.mp hU_mem with ⟨V, hVU, hVopen, h0V⟩
    filter_upwards [hVopen.mem_nhds h0V] with z hz
    have hdu : DifferentiableAt ℝ (fun w => u (x₀ + w)) z :=
      ((hU_cd.mono hVU).contDiffAt (hVopen.mem_nhds hz)).differentiableAt
        (by exact_mod_cast (by omega : m ≠ 0))
    have hdP : DifferentiableAt ℝ (fun w => MvPolynomial.eval w P_m) z :=
      (eval_contDiff (N := 1) P_m).contDiffAt.differentiableAt one_ne_zero
    have hgrad_shift : gradFn u (x₀ + z) i = gradFn (fun w => u (x₀ + w)) z i := by
      rw [gradFn, gradFn, fderiv_comp_add_left]
    have hgrad_r : gradFn r z i =
        gradFn (fun w => u (x₀ + w)) z i - MvPolynomial.eval z (pderiv i P_m) := by
      have hr_fderiv : fderiv ℝ r z =
          fderiv ℝ (fun w => u (x₀ + w)) z - fderiv ℝ (fun w => MvPolynomial.eval w P_m) z := by
        have h1 : HasFDerivAt (fun w => u (x₀ + w) - u x₀) (fderiv ℝ (fun w => u (x₀ + w)) z) z := by
          simpa only [sub_zero] using hdu.hasFDerivAt.fun_sub (hasFDerivAt_const (𝕜 := ℝ) (u x₀) z)
        exact (h1.fun_sub hdP.hasFDerivAt).fderiv
      change fderiv ℝ r z (Pi.single i 1) =
        fderiv ℝ (fun w => u (x₀ + w)) z (Pi.single i 1) - MvPolynomial.eval z (pderiv i P_m)
      rw [hr_fderiv, sub_apply]
      congr 1
      exact gradFn_eval P_m z i
    linarith
  have hev_ray : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      gradFn u (x₀ + t • y) i / t ^ (m - 1) =
        MvPolynomial.eval y (pderiv i P_m) + gradFn r (t • y) i / t ^ (m - 1) := by
    have hcont : Tendsto (fun t : ℝ => t • y) (𝓝[>] (0 : ℝ)) (𝓝 (0 : Fin n → ℝ)) := by
      simpa only [id_eq, zero_smul ℝ] using
        ((tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 (0 : ℝ)) (𝓝 0)).smul_const y).mono_left
          nhdsWithin_le_nhds
    filter_upwards [hcont.eventually hdiff_ev, self_mem_nhdsWithin] with t ht ht_pos
    rw [ht, eval_smul_of_isHomogeneous (isHomogeneous_pderiv hP_hom i) t y, add_div,
      mul_div_cancel_left₀ _ (pow_ne_zero (m - 1) (ne_of_gt ht_pos))]
  have hlim_sum : Tendsto (fun t : ℝ =>
      MvPolynomial.eval y (pderiv i P_m) + gradFn r (t • y) i / t ^ (m - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (MvPolynomial.eval y (pderiv i P_m) + 0)) :=
    tendsto_const_nhds.add hgr_lim
  rw [add_zero] at hlim_sum
  exact hlim_sum.congr' (hev_ray.mono fun t ht => ht.symm)

private lemma ray_hessFn_tendsto {n m : ℕ} (hm : 2 ≤ m)
    {x₀ : Fin n → ℝ} {u : (Fin n → ℝ) → ℝ} (hu : ContDiffAt ℝ (m : ℕ) u x₀)
    {P_m : MvPolynomial (Fin n) ℝ} (hP_hom : P_m.IsHomogeneous m)
    (htaylor : (fun x => u (x₀ + x) - u x₀ - MvPolynomial.eval x P_m) =o[𝓝 0]
      (fun x => ‖x‖ ^ m))
    (y : Fin n → ℝ) (i j : Fin n) :
    Tendsto (fun t : ℝ => hessFn u (x₀ + t • y) i j / t ^ (m - 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (MvPolynomial.eval y (pderiv i (pderiv j P_m)))) := by
  let r : (Fin n → ℝ) → ℝ := fun x => u (x₀ + x) - u x₀ - MvPolynomial.eval x P_m
  have hu_shift : ContDiffAt ℝ (m : ℕ) (fun x => u (x₀ + x)) 0 :=
    (by simpa only [add_zero] using hu : ContDiffAt ℝ (m : ℕ) u (x₀ + 0)).comp 0
      (contDiffAt_const.add contDiffAt_id)
  have hr_cd : ContDiffAt ℝ (m : ℕ) r 0 :=
    (hu_shift.sub contDiffAt_const).sub (eval_contDiff P_m).contDiffAt
  have hr0 : r 0 = 0 := by
    dsimp only [r]
    rw [add_zero, sub_self, eval_zero_of_isHomogeneous hP_hom (by omega), sub_zero]
  have hr_van_all : ∀ k : ℕ, 1 ≤ k → k ≤ m → iteratedFDeriv ℝ k r 0 = 0 :=
    iteratedFDeriv_eq_zero_of_isLittleO_le hr_cd hr0 htaylor
  let ev_i : ((Fin n → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)
  let ev_j : ((Fin n → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)
  have hgj_cd : ContDiffAt ℝ ((m - 1 : ℕ) : WithTop ℕ∞) (fun z => gradFn r z j) 0 := by
    have hf_cd : ContDiffAt ℝ ((m - 1 : ℕ) : WithTop ℕ∞) (fderiv ℝ r) 0 :=
      hr_cd.fderiv_right (by norm_cast; omega)
    exact ev_j.contDiff.contDiffAt.comp 0 hf_cd
  have hhr_cd : ContDiffAt ℝ ((m - 2 : ℕ) : WithTop ℕ∞) (fun z => hessFn r z i j) 0 := by
    have hfj_cd : ContDiffAt ℝ ((m - 2 : ℕ) : WithTop ℕ∞) (fderiv ℝ (fun z => gradFn r z j)) 0 :=
      hgj_cd.fderiv_right (by norm_cast; omega)
    exact ev_i.contDiff.contDiffAt.comp 0 hfj_cd
  have hhr_van : ∀ k ≤ m - 2, iteratedFDeriv ℝ k (fun z => hessFn r z i j) 0 = 0 := by
    intro k hk
    have hfj_cd : ContDiffAt ℝ (k : ℕ) (fderiv ℝ (fun z => gradFn r z j)) 0 :=
      hgj_cd.fderiv_right (by norm_cast; omega)
    change iteratedFDeriv ℝ k (ev_i ∘ fderiv ℝ (fun z => gradFn r z j)) 0 = 0
    rw [ev_i.iteratedFDeriv_comp_left hfj_cd le_rfl]
    have hnorm1 : ‖iteratedFDeriv ℝ k (fderiv ℝ (fun z => gradFn r z j)) 0‖ =
        ‖iteratedFDeriv ℝ (k + 1) (fun z => gradFn r z j) 0‖ :=
      norm_iteratedFDeriv_fderiv
    have hf_cd : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fderiv ℝ r) 0 :=
      hr_cd.fderiv_right (by norm_cast; omega)
    have hgj_zero : iteratedFDeriv ℝ (k + 1) (fun z => gradFn r z j) 0 = 0 := by
      change iteratedFDeriv ℝ (k + 1) (ev_j ∘ fderiv ℝ r) 0 = 0
      rw [ev_j.iteratedFDeriv_comp_left hf_cd le_rfl]
      have hnorm2 : ‖iteratedFDeriv ℝ (k + 1) (fderiv ℝ r) 0‖ = 0 := by
        rw [norm_iteratedFDeriv_fderiv, hr_van_all (k + 2) (by omega) (by omega), norm_zero]
      rw [norm_eq_zero.mp hnorm2]
      ext v; simp
    rw [hgj_zero, norm_zero] at hnorm1
    rw [norm_eq_zero.mp hnorm1]
    ext v; simp
  have hhr_o : (fun t : ℝ => hessFn r (t • y) i j) =o[𝓝 (0 : ℝ)] (fun t : ℝ => t ^ (m - 2)) :=
    ray_isLittleO_of_iteratedFDeriv_zero hhr_cd hhr_van y
  have hhr_lim : Tendsto (fun t : ℝ => hessFn r (t • y) i j / t ^ (m - 2))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (hhr_o.mono nhdsWithin_le_nhds).tendsto_div_nhds_zero
  have hdiff_ev : ∀ᶠ z in 𝓝 (0 : Fin n → ℝ),
      hessFn u (x₀ + z) i j = MvPolynomial.eval z (pderiv i (pderiv j P_m)) + hessFn r z i j := by
    obtain ⟨U, hU_mem, hU_cd⟩ := hu_shift.contDiffOn (m := (m : WithTop ℕ∞)) le_rfl (by simp)
    rcases mem_nhds_iff.mp hU_mem with ⟨V, hVU, hVopen, h0V⟩
    filter_upwards [hVopen.mem_nhds h0V] with z hz
    have hcd_z : ContDiffAt ℝ (m : ℕ) (fun w => u (x₀ + w)) z :=
      (hU_cd.mono hVU).contDiffAt (hVopen.mem_nhds hz)
    have hgrad_shift : (fun w => gradFn u (x₀ + w) j) = (fun w => gradFn (fun q => u (x₀ + q)) w j) := by
      ext w
      rw [gradFn, gradFn, fderiv_comp_add_left]
    have hhess_shift : hessFn u (x₀ + z) i j = hessFn (fun w => u (x₀ + w)) z i j := by
      simp only [hessFn]
      have h1 : fderiv ℝ (fun y => gradFn u y j) (x₀ + z) =
          fderiv ℝ (fun w => gradFn u (x₀ + w) j) z :=
        (fderiv_comp_add_left (f := fun y => gradFn u y j) x₀).symm
      rw [h1, hgrad_shift]
    have hgrad_r_ev : (fun w => gradFn r w j) =ᶠ[𝓝 z]
        (fun w => gradFn (fun q => u (x₀ + q)) w j - MvPolynomial.eval w (pderiv j P_m)) := by
      filter_upwards [hVopen.mem_nhds hz] with w hw
      have hdu : DifferentiableAt ℝ (fun q => u (x₀ + q)) w :=
        ((hU_cd.mono hVU).contDiffAt (hVopen.mem_nhds hw)).differentiableAt
          (by exact_mod_cast (by omega : m ≠ 0))
      have hdP : DifferentiableAt ℝ (fun q => MvPolynomial.eval q P_m) w :=
        (eval_contDiff (N := 1) P_m).contDiffAt.differentiableAt one_ne_zero
      have hr_fd : fderiv ℝ r w =
          fderiv ℝ (fun q => u (x₀ + q)) w - fderiv ℝ (fun q => MvPolynomial.eval q P_m) w := by
        have h1 : HasFDerivAt (fun q => u (x₀ + q) - u x₀) (fderiv ℝ (fun q => u (x₀ + q)) w) w := by
          simpa only [sub_zero] using hdu.hasFDerivAt.fun_sub (hasFDerivAt_const (𝕜 := ℝ) (u x₀) w)
        exact (h1.fun_sub hdP.hasFDerivAt).fderiv
      change fderiv ℝ r w (Pi.single j 1) =
        fderiv ℝ (fun q => u (x₀ + q)) w (Pi.single j 1) - MvPolynomial.eval w (pderiv j P_m)
      rw [hr_fd, sub_apply]
      congr 1
      exact gradFn_eval P_m w j
    have hdg_u : DifferentiableAt ℝ (fun w => gradFn (fun q => u (x₀ + q)) w j) z := by
      have hf1 : ContDiffAt ℝ 1 (fderiv ℝ (fun q => u (x₀ + q))) z :=
        hcd_z.fderiv_right (by norm_cast)
      exact (ev_j.contDiff.contDiffAt.comp z hf1).differentiableAt one_ne_zero
    have hdg_P : DifferentiableAt ℝ (fun w => MvPolynomial.eval w (pderiv j P_m)) z :=
      (eval_contDiff (N := 1) (pderiv j P_m)).contDiffAt.differentiableAt one_ne_zero
    have hhess_r : hessFn r z i j =
        hessFn (fun w => u (x₀ + w)) z i j - MvPolynomial.eval z (pderiv i (pderiv j P_m)) := by
      change fderiv ℝ (fun w => gradFn r w j) z (Pi.single i 1) =
        fderiv ℝ (fun w => gradFn (fun q => u (x₀ + q)) w j) z (Pi.single i 1) -
          MvPolynomial.eval z (pderiv i (pderiv j P_m))
      rw [hgrad_r_ev.fderiv_eq, (hdg_u.hasFDerivAt.fun_sub hdg_P.hasFDerivAt).fderiv, sub_apply]
      congr 1
      exact gradFn_eval (pderiv j P_m) z i
    linarith
  have hev_ray : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      hessFn u (x₀ + t • y) i j / t ^ (m - 2) =
        MvPolynomial.eval y (pderiv i (pderiv j P_m)) + hessFn r (t • y) i j / t ^ (m - 2) := by
    have hcont : Tendsto (fun t : ℝ => t • y) (𝓝[>] (0 : ℝ)) (𝓝 (0 : Fin n → ℝ)) := by
      simpa only [id_eq, zero_smul ℝ] using
        ((tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 (0 : ℝ)) (𝓝 0)).smul_const y).mono_left
          nhdsWithin_le_nhds
    filter_upwards [hcont.eventually hdiff_ev, self_mem_nhdsWithin] with t ht ht_pos
    have hhom2 : (pderiv i (pderiv j P_m)).IsHomogeneous (m - 2) := by
      have := isHomogeneous_pderiv (isHomogeneous_pderiv hP_hom j) i
      have hsub : m - 1 - 1 = m - 2 := by omega
      rwa [hsub] at this
    rw [ht, eval_smul_of_isHomogeneous hhom2 t y, add_div,
      mul_div_cancel_left₀ _ (pow_ne_zero (m - 2) (ne_of_gt ht_pos))]
  have hlim_sum : Tendsto (fun t : ℝ =>
      MvPolynomial.eval y (pderiv i (pderiv j P_m)) + hessFn r (t • y) i j / t ^ (m - 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (MvPolynomial.eval y (pderiv i (pderiv j P_m)) + 0)) :=
    tendsto_const_nhds.add hhr_lim
  rw [add_zero] at hlim_sum
  exact hlim_sum.congr' (hev_ray.mono fun t ht => ht.symm)

private lemma poly_ray_limit_vanish {d : ℕ} {c : ℕ → ℝ} {L : ℝ}
    (hlim : Tendsto (fun t : ℝ => (∑ j ∈ Finset.range (d + 1), c j * t ^ j) / t ^ d)
      (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    (∀ j < d, c j = 0) ∧ c d = L := by
  have hvan : ∀ j < d, c j = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
        intro hjd
        have hmul0 : Tendsto (fun t : ℝ =>
            ((∑ k ∈ Finset.range (d + 1), c k * t ^ k) / t ^ d) * t ^ (d - j))
            (𝓝[>] (0 : ℝ)) (𝓝 (L * 0)) := by
          refine hlim.mul ?_
          have hpow : Tendsto (fun t : ℝ => t ^ (d - j)) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ (d - j))) :=
            (continuous_pow (d - j)).tendsto 0
          rw [zero_pow (by omega : d - j ≠ 0)] at hpow
          exact hpow.mono_left nhdsWithin_le_nhds
        rw [mul_zero] at hmul0
        have heq_ev : (fun t : ℝ =>
            ((∑ k ∈ Finset.range (d + 1), c k * t ^ k) / t ^ d) * t ^ (d - j)) =ᶠ[𝓝[>] (0 : ℝ)]
            fun t : ℝ => c j + ∑ k ∈ Finset.range (d + 1),
              if j < k then c k * t ^ (k - j) else 0 := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          have htne : t ≠ 0 := ne_of_gt ht
          have hsum_eq : ∑ k ∈ Finset.range (d + 1), c k * t ^ k =
              c j * t ^ j + ∑ k ∈ Finset.range (d + 1), if j < k then c k * t ^ k else 0 := by
            have hmem : j ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
            rw [← Finset.add_sum_erase _ _ hmem]
            congr 1
            rw [← Finset.sum_filter]
            have hsub : (Finset.range (d + 1)).filter (fun k => j < k) ⊆
                (Finset.range (d + 1)).erase j := by
              intro k hk
              rcases Finset.mem_filter.mp hk with ⟨hk1, hk2⟩
              exact Finset.mem_erase.mpr ⟨by omega, hk1⟩
            refine (Finset.sum_subset hsub ?_).symm
            intro k hk hnot
            rw [Finset.mem_erase] at hk
            have hk_lt : k < j := by
              by_contra hge
              apply hnot
              exact Finset.mem_filter.mpr ⟨hk.2, by omega⟩
            rw [ih k hk_lt (by omega), zero_mul]
          rw [hsum_eq, add_div, add_mul]
          congr 1
          · have hpow : t ^ d = t ^ j * t ^ (d - j) := by
              rw [← pow_add, Nat.add_sub_of_le (le_of_lt hjd)]
            rw [hpow]
            field_simp [pow_ne_zero _ htne]
          · rw [Finset.sum_div, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            split_ifs with hjk
            · have hpow : t ^ k * t ^ (d - j) = t ^ d * t ^ (k - j) := by
                rw [← pow_add, ← pow_add]; congr 1; omega
              field_simp [pow_ne_zero _ htne]
              linear_combination c k * hpow
            · simp
        have hlim_rhs : Tendsto (fun t : ℝ =>
            c j + ∑ k ∈ Finset.range (d + 1), if j < k then c k * t ^ (k - j) else 0)
            (𝓝[>] (0 : ℝ)) (𝓝 (c j + ∑ k ∈ Finset.range (d + 1), (0 : ℝ))) := by
          refine tendsto_const_nhds.add (tendsto_finsetSum _ fun k _ => ?_)
          split_ifs with hjk
          · have hpow : Tendsto (fun t : ℝ => t ^ (k - j)) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ (k - j))) :=
              (continuous_pow (k - j)).tendsto 0
            rw [zero_pow (by omega : k - j ≠ 0)] at hpow
            simpa using (tendsto_const_nhds (x := c k).mul (hpow.mono_left nhdsWithin_le_nhds))
          · exact tendsto_const_nhds
        simp only [Finset.sum_const_zero, add_zero] at hlim_rhs
        exact tendsto_nhds_unique hlim_rhs (hmul0.congr' heq_ev)
  refine ⟨hvan, ?_⟩
  have hconst : (fun t : ℝ => (∑ j ∈ Finset.range (d + 1), c j * t ^ j) / t ^ d) =ᶠ[𝓝[>] (0 : ℝ)]
      fun _ => c d := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Finset.sum_range_succ]
    have hlow : ∑ j ∈ Finset.range d, c j * t ^ j = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hvan j (Finset.mem_range.mp hj), zero_mul]
    rw [hlow, zero_add, mul_div_cancel_right₀ _ (pow_ne_zero d (ne_of_gt ht))]
  exact tendsto_nhds_unique tendsto_const_nhds (hlim.congr' hconst)

private lemma eval_smul_eq_sum_homogeneousComponent {n d : ℕ}
    {T : MvPolynomial (Fin n) ℝ} (hT_deg : T.totalDegree ≤ d)
    (y : Fin n → ℝ) (t : ℝ) :
    MvPolynomial.eval (t • y) T =
      ∑ j ∈ Finset.range (d + 1), MvPolynomial.eval y (homogeneousComponent j T) * t ^ j := by
  have hsumT : T = ∑ j ∈ Finset.range (d + 1), homogeneousComponent j T := by
    conv_lhs => rw [← sum_homogeneousComponent T]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
    rw [Finset.mem_range] at hj
    exact homogeneousComponent_eq_zero j T (by omega)
  conv_lhs => rw [hsumT]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_smul_of_isHomogeneous (homogeneousComponent_isHomogeneous j T) t y, mul_comm]

end SymmetryAndTaylor

/-! ### 3. Corollary 4.1 (`corollary_taylor`) -/

section CorollaryTaylor

/-- **Corollary 4.1 (`cor:taylor`)**: Let `m ≥ 2` and let `u` be `C^m` at `x₀ ∈ ℝⁿ`. Suppose the
first nonzero term in the Taylor expansion of `u(x₀ + x) - u(x₀)` is a nonzero homogeneous
polynomial `P_m` of degree `m`. If there is a real polynomial `T` of degree at most `m - 2` such
that `Δ_∞^N u(x₀ + x) = T(x) + o(‖x‖^{m-2})` as `x → 0` through points with `∇u(x₀ + x) ≠ 0`,
then `infLap P_m = T * gradSq P_m`, and after an orthogonal change of coordinates `P_m` has one of
the two forms in `LewisContact.main_classification`. -/
theorem corollary_taylor {n m : ℕ} [NeZero n] (hm : 2 ≤ m)
    {x₀ : Fin n → ℝ} {u : (Fin n → ℝ) → ℝ} (hu : ContDiffAt ℝ (m : ℕ) u x₀)
    {P_m : MvPolynomial (Fin n) ℝ} (hP_ne : P_m ≠ 0) (hP_hom : P_m.IsHomogeneous m)
    (htaylor : (fun x => u (x₀ + x) - u x₀ - MvPolynomial.eval x P_m) =o[𝓝 0]
      (fun x => ‖x‖ ^ m))
    {T : MvPolynomial (Fin n) ℝ} (hT_deg : T.totalDegree ≤ m - 2)
    (happrox : (fun x => normInfLap u (x₀ + x) - MvPolynomial.eval x T)
      =o[𝓝[{x : Fin n → ℝ | gradFn u (x₀ + x) ≠ 0}] 0] (fun x => ‖x‖ ^ (m - 2))) :
    infLap P_m = T * gradSq P_m ∧
    ((∃ (Q : Matrix (Fin n) (Fin n) ℝ) (A : ℝ), Q * Qᵀ = 1 ∧ A ≠ 0 ∧
        orthSubst Q P_m = planeModel A m) ∨
     (∃ (Q : Matrix (Fin n) (Fin n) ℝ) (r k : ℕ) (A : ℝ),
        Q * Qᵀ = 1 ∧ 2 ≤ r ∧ r ≤ n ∧ m = 2 * k ∧ A ≠ 0 ∧
        orthSubst Q P_m = radialModel r A k)) := by
  have hpoint : ∀ y : Fin n → ℝ, MvPolynomial.eval y (gradSq P_m) ≠ 0 →
      MvPolynomial.eval y (infLap P_m) = MvPolynomial.eval y (T * gradSq P_m) := by
    intro y hy_gs
    have hgrad_lim : ∀ i : Fin n,
        Tendsto (fun t : ℝ => gradFn u (x₀ + t • y) i / t ^ (m - 1))
          (𝓝[>] (0 : ℝ)) (𝓝 (MvPolynomial.eval y (pderiv i P_m))) :=
      fun i => ray_gradFn_tendsto hm hu hP_hom htaylor y i
    have hhess_lim : ∀ i j : Fin n,
        Tendsto (fun t : ℝ => hessFn u (x₀ + t • y) i j / t ^ (m - 2))
          (𝓝[>] (0 : ℝ)) (𝓝 (MvPolynomial.eval y (pderiv i (pderiv j P_m)))) :=
      fun i j => ray_hessFn_tendsto hm hu hP_hom htaylor y i j
    have hgs_lim : Tendsto (fun t : ℝ => gradSqFn u (x₀ + t • y) / t ^ (2 * m - 2))
        (𝓝[>] (0 : ℝ)) (𝓝 (MvPolynomial.eval y (gradSq P_m))) := by
      have hsum : Tendsto (fun t : ℝ => ∑ i : Fin n, (gradFn u (x₀ + t • y) i / t ^ (m - 1)) ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 (∑ i : Fin n, (MvPolynomial.eval y (pderiv i P_m)) ^ 2)) :=
        tendsto_finsetSum _ fun i _ => (hgrad_lim i).pow 2
      have hsum_eq : ∑ i : Fin n, (MvPolynomial.eval y (pderiv i P_m)) ^ 2 =
          MvPolynomial.eval y (gradSq P_m) := by
        simp [gradSq, map_sum, map_pow]
      rw [hsum_eq] at hsum
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      simp only [gradSqFn, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_pow, ← pow_mul]
      have hexp : (m - 1) * 2 = 2 * m - 2 := by omega
      rw [hexp]
    have hinf_lim : Tendsto (fun t : ℝ => infLapFn u (x₀ + t • y) / t ^ (3 * m - 4))
        (𝓝[>] (0 : ℝ)) (𝓝 (MvPolynomial.eval y (infLap P_m))) := by
      have hsum : Tendsto (fun t : ℝ =>
          ∑ i : Fin n, ∑ j : Fin n,
            (gradFn u (x₀ + t • y) i / t ^ (m - 1)) *
              (gradFn u (x₀ + t • y) j / t ^ (m - 1)) *
              (hessFn u (x₀ + t • y) i j / t ^ (m - 2)))
          (𝓝[>] (0 : ℝ))
          (𝓝 (∑ i : Fin n, ∑ j : Fin n,
            MvPolynomial.eval y (pderiv i P_m) * MvPolynomial.eval y (pderiv j P_m) *
              MvPolynomial.eval y (pderiv i (pderiv j P_m)))) :=
        tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
          ((hgrad_lim i).mul (hgrad_lim j)).mul (hhess_lim i j)
      have hsum_eq : (∑ i : Fin n, ∑ j : Fin n,
            MvPolynomial.eval y (pderiv i P_m) * MvPolynomial.eval y (pderiv j P_m) *
              MvPolynomial.eval y (pderiv i (pderiv j P_m))) =
          MvPolynomial.eval y (infLap P_m) := by
        simp [infLap, map_sum, map_mul]
      rw [hsum_eq] at hsum
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      simp only [infLapFn, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hexp : (m - 1) + (m - 1) + (m - 2) = 3 * m - 4 := by omega
      rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add, hexp]
    have hgs_pos : 0 < MvPolynomial.eval y (gradSq P_m) := by
      have hnn : 0 ≤ MvPolynomial.eval y (gradSq P_m) := by
        rw [gradSq, map_sum]
        exact Finset.sum_nonneg fun i _ => by rw [map_pow]; exact sq_nonneg _
      exact lt_of_le_of_ne hnn (Ne.symm hy_gs)
    have hgs_pos_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < gradSqFn u (x₀ + t • y) := by
      filter_upwards [hgs_lim.eventually (lt_mem_nhds hgs_pos), self_mem_nhdsWithin] with t ht ht_pos
      exact (div_pos_iff_of_pos_right (pow_pos ht_pos (2 * m - 2))).mp ht
    have hnorm_lim : Tendsto (fun t : ℝ => normInfLap u (x₀ + t • y) / t ^ (m - 2))
        (𝓝[>] (0 : ℝ)) (𝓝 (MvPolynomial.eval y (infLap P_m) / MvPolynomial.eval y (gradSq P_m))) := by
      have hdiv := hinf_lim.div hgs_lim hy_gs
      refine hdiv.congr' ?_
      filter_upwards [hgs_pos_ev, self_mem_nhdsWithin] with t ht_gs ht
      have htne : t ≠ 0 := ne_of_gt ht
      have hgsne : gradSqFn u (x₀ + t • y) ≠ 0 := ne_of_gt ht_gs
      have hpow : t ^ (3 * m - 4) = t ^ (2 * m - 2) * t ^ (m - 2) := by
        rw [← pow_add]; congr 1; omega
      simp only [normInfLap, Pi.div_apply]
      rw [hpow]
      field_simp [pow_ne_zero _ htne, hgsne]
    have hray_in_S : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), gradFn u (x₀ + t • y) ≠ 0 := by
      filter_upwards [hgs_pos_ev] with t ht
      intro h0
      have hgs0 : gradSqFn u (x₀ + t • y) = 0 := by
        simp [gradSqFn, h0]
      rw [hgs0] at ht
      exact lt_irrefl 0 ht
    have hray_tendsto_S : Tendsto (fun t : ℝ => t • y) (𝓝[>] (0 : ℝ))
        (𝓝[{x : Fin n → ℝ | gradFn u (x₀ + x) ≠ 0}] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, hray_in_S⟩
      simpa only [id_eq, zero_smul ℝ] using
        ((tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 (0 : ℝ)) (𝓝 0)).smul_const y).mono_left
          nhdsWithin_le_nhds
    have happrox_ray : (fun t : ℝ => normInfLap u (x₀ + t • y) - MvPolynomial.eval (t • y) T) =o[𝓝[>] (0 : ℝ)]
        (fun t : ℝ => t ^ (m - 2)) := by
      have h1 := happrox.comp_tendsto hray_tendsto_S
      have h2 : (fun t : ℝ => ‖t • y‖ ^ (m - 2)) =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ (m - 2)) := by
        refine IsBigO.of_bound (‖y‖ ^ (m - 2)) (Filter.Eventually.of_forall fun t => ?_)
        rw [norm_smul, mul_pow, norm_pow, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg t) (m - 2))
            (pow_nonneg (norm_nonneg y) (m - 2))),
          mul_comm]
      exact h1.trans_isBigO h2
    have hdiff_lim : Tendsto (fun t : ℝ =>
        (normInfLap u (x₀ + t • y) - MvPolynomial.eval (t • y) T) / t ^ (m - 2))
        (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      happrox_ray.tendsto_div_nhds_zero
    have hT_lim : Tendsto (fun t : ℝ => MvPolynomial.eval (t • y) T / t ^ (m - 2))
        (𝓝[>] (0 : ℝ)) (𝓝 (MvPolynomial.eval y (infLap P_m) / MvPolynomial.eval y (gradSq P_m))) := by
      have hsub := hnorm_lim.sub hdiff_lim
      rw [sub_zero] at hsub
      refine hsub.congr' (Filter.Eventually.of_forall fun t => ?_)
      change normInfLap u (x₀ + t • y) / t ^ (m - 2) -
          (normInfLap u (x₀ + t • y) - MvPolynomial.eval (t • y) T) / t ^ (m - 2) =
        MvPolynomial.eval (t • y) T / t ^ (m - 2)
      rw [← sub_div, sub_sub_cancel]
    have hT_lim' : Tendsto (fun t : ℝ =>
        (∑ j ∈ Finset.range (m - 2 + 1),
          MvPolynomial.eval y (homogeneousComponent j T) * t ^ j) / t ^ (m - 2))
        (𝓝[>] (0 : ℝ)) (𝓝 (MvPolynomial.eval y (infLap P_m) / MvPolynomial.eval y (gradSq P_m))) := by
      simpa only [← eval_smul_eq_sum_homogeneousComponent hT_deg y] using hT_lim
    obtain ⟨hc_van, hc_top⟩ := poly_ray_limit_vanish hT_lim'
    have hTy : MvPolynomial.eval y T = MvPolynomial.eval y (homogeneousComponent (m - 2) T) := by
      have h1 := eval_smul_eq_sum_homogeneousComponent hT_deg y 1
      simp only [one_smul, one_pow, mul_one] at h1
      rw [h1, Finset.sum_range_succ]
      have hlow : ∑ j ∈ Finset.range (m - 2), MvPolynomial.eval y (homogeneousComponent j T) = 0 :=
        Finset.sum_eq_zero fun j hj => hc_van j (Finset.mem_range.mp hj)
      rw [hlow, zero_add]
    rw [map_mul, hTy, hc_top, div_mul_cancel₀ _ hy_gs]
  have hprod_zero : (infLap P_m - T * gradSq P_m) * gradSq P_m = 0 := by
    apply eq_zero_of_eval_real_eq_zero
    intro y
    rw [map_mul, map_sub]
    by_cases hgs : MvPolynomial.eval y (gradSq P_m) = 0
    · rw [hgs, mul_zero]
    · rw [hpoint y hgs, sub_self, zero_mul]
  have hgs_ne : gradSq P_m ≠ 0 := gradSq_ne_zero_of_isHomogeneous hP_ne (by omega) hP_hom
  have heq : infLap P_m = T * gradSq P_m :=
    sub_eq_zero.mp ((mul_eq_zero.mp hprod_zero).resolve_right hgs_ne)
  have hdvd : gradSq P_m ∣ infLap P_m := ⟨T, by rw [heq, mul_comm]⟩
  exact ⟨heq, main_classification hP_ne hm hP_hom hdvd⟩

end CorollaryTaylor

/-! ### 4. Example 4.2, Part 1: Eikonal polynomials (`example_eikonal_classification`) -/

section ExampleEikonalClassification

lemma radialQuad_full_eq (n : ℕ) {R : Type*} [CommRing R] :
    (radialQuad n n : MvPolynomial (Fin n) R) = ∑ i : Fin n, X i ^ 2 := by
  rw [radialQuad]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp

@[simp]
lemma eval_radialQuad_full {n : ℕ} (x : Fin n → ℝ) :
    MvPolynomial.eval x (radialQuad n n) = ∑ i : Fin n, (x i) ^ 2 := by
  rw [radialQuad_full_eq, map_sum]
  simp [map_pow]

lemma orthSubst_radialQuad_full {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q * Qᵀ = 1) :
    orthSubst Q (radialQuad n n) = radialQuad n n := by
  have hQtQ : Qᵀ * Q = 1 := mul_eq_one_comm.mp hQ
  have hcol : ∀ j k : Fin n, (∑ i : Fin n, Q i j * Q i k) = if j = k then 1 else 0 := by
    intro j k
    have h := congr_fun (congr_fun hQtQ j) k
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
  rw [radialQuad_full_eq, map_sum]
  simp only [map_pow, orthSubst_X]
  calc
    ∑ i : Fin n, (∑ j : Fin n, C (Q i j) * X j) ^ 2
        = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, C (Q i j * Q i k) * (X j * X k) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [pow_two, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_mul]; ring
    _ = ∑ j : Fin n, ∑ k : Fin n, ∑ i : Fin n, C (Q i j * Q i k) * (X j * X k) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ j : Fin n, ∑ k : Fin n, C (∑ i : Fin n, Q i j * Q i k) * (X j * X k) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_mul, ← map_sum]
    _ = ∑ j : Fin n, X j ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single j]
          · simp [hcol j j, pow_two]
          · intro k _ hk
            simp [hcol j k, Ne.symm hk]
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ j))

/-- For any homogeneous polynomial `P` of degree `m ≥ 2` satisfying the eikonal equation
`gradSq P = m² |x|^{2m-2}`, we have `infLap P = m³ (m - 1) |x|^{2m-4} P`. -/
lemma eikonal_infLap {n m : ℕ} (hm : 2 ≤ m) {P : MvPolynomial (Fin n) ℝ}
    (hP_hom : P.IsHomogeneous m)
    (heik : gradSq P = C ((m : ℝ) ^ 2) * (radialQuad n n) ^ (m - 1)) :
    infLap P = C ((m : ℝ) ^ 3 * ((m : ℝ) - 1)) * (radialQuad n n) ^ (m - 2) * P := by
  have h2eq : 2 * infLap P =
      2 * (C ((m : ℝ) ^ 3 * ((m : ℝ) - 1)) * (radialQuad n n) ^ (m - 2) * P) := by
    rw [← gradDir_gradSq, gradDir, heik]
    have hpd : ∀ i : Fin n,
        pderiv i (C ((m : ℝ) ^ 2) * (radialQuad n n) ^ (m - 1)) =
          C (2 * (m : ℝ) ^ 2 * ((m : ℝ) - 1)) * (radialQuad n n) ^ (m - 2) * X i := by
      intro i
      rw [MvPolynomial.pderiv_C_mul, LewisContact.pderiv_pow, pderiv_radialQuad]
      simp only [i.isLt, ↓reduceIte]
      have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hm2 : m - 1 - 1 = m - 2 := by omega
      rw [hm1, hm2]
      simp only [map_mul, map_pow, map_sub, map_one, map_ofNat]
      ring
    simp_rw [hpd]
    calc
      ∑ i : Fin n, pderiv i P * (C (2 * (m : ℝ) ^ 2 * ((m : ℝ) - 1)) * (radialQuad n n) ^ (m - 2) * X i)
          = C (2 * (m : ℝ) ^ 2 * ((m : ℝ) - 1)) * (radialQuad n n) ^ (m - 2) *
              ∑ i : Fin n, X i * pderiv i P := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = C (2 * (m : ℝ) ^ 2 * ((m : ℝ) - 1)) * (radialQuad n n) ^ (m - 2) * (C (m : ℝ) * P) := by
            rw [euler_homogeneous P hP_hom]
      _ = 2 * (C ((m : ℝ) ^ 3 * ((m : ℝ) - 1)) * (radialQuad n n) ^ (m - 2) * P) := by
            have h2 : (2 : MvPolynomial (Fin n) ℝ) = C 2 := by rw [map_ofNat]
            rw [h2]
            simp only [map_mul, map_pow, map_sub, map_one, map_ofNat]
            ring
  exact mul_left_cancel₀ (two_ne_zero : (2 : MvPolynomial (Fin n) ℝ) ≠ 0) h2eq

/-- **Example 4.2 (formula)**: For any homogeneous polynomial `P` of degree `m ≥ 2` satisfying
`gradSq P = m² |x|^{2m-2}`, we have `Δ_∞^N P(x) = m(m - 1) P(x) / ∑ (x i)²` for all `x ≠ 0`. -/
theorem eikonal_normInfLap {n m : ℕ} (hm : 2 ≤ m) {P : MvPolynomial (Fin n) ℝ}
    (hP_hom : P.IsHomogeneous m)
    (heik : gradSq P = C ((m : ℝ) ^ 2) * (radialQuad n n) ^ (m - 1))
    {x : Fin n → ℝ} (hx : x ≠ 0) :
    normInfLap (fun y => MvPolynomial.eval y P) x =
      (m : ℝ) * ((m : ℝ) - 1) * MvPolynomial.eval x P / (∑ i : Fin n, (x i) ^ 2) := by
  rw [normInfLap_eval, eikonal_infLap hm hP_hom heik, heik]
  simp only [map_mul, eval_C, map_pow, eval_radialQuad_full]
  set R : ℝ := ∑ i : Fin n, (x i) ^ 2
  have hR_pos : 0 < R := by
    have hex : ∃ i : Fin n, x i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx (funext hall)
    obtain ⟨i, hi⟩ := hex
    have hle : (x i) ^ 2 ≤ R :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi) hle
  have hR_ne : R ≠ 0 := ne_of_gt hR_pos
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : R ^ (m - 1) = R ^ (m - 2) * R := by
    rw [← pow_succ]; congr 1; omega
  rw [hpow]
  field_simp [hm_ne, hR_ne, pow_ne_zero (m - 2) hR_ne]

/-- **Example 4.2, Part 1 (`example_eikonal_classification`)**: Let `n, m ≥ 2` and let `P` be a
homogeneous polynomial of degree `m` satisfying the eikonal equation `G(P) = m² |x|^{2m-2}`.
If `Δ_∞^N P` admits a polynomial approximation of degree `≤ m - 2` at `0` as in Corollary 4.1,
then `m` is even and `P = ± |x|^m` (`radialModel n 1 (m / 2)` or `radialModel n (-1) (m / 2)`). -/
theorem example_eikonal_classification {n m : ℕ} [NeZero n] (hn : 2 ≤ n) (hm : 2 ≤ m)
    {P : MvPolynomial (Fin n) ℝ} (hP_hom : P.IsHomogeneous m)
    (heik : gradSq P = C ((m : ℝ) ^ 2) * (radialQuad n n) ^ (m - 1))
    (happrox_ex : ∃ T : MvPolynomial (Fin n) ℝ, T.totalDegree ≤ m - 2 ∧
      (fun x => normInfLap (fun y => MvPolynomial.eval y P) x - MvPolynomial.eval x T)
        =o[𝓝[{x : Fin n → ℝ | gradFn (fun y => MvPolynomial.eval y P) x ≠ 0}] 0]
        (fun x => ‖x‖ ^ (m - 2))) :
    Even m ∧ (P = radialModel n 1 (m / 2) ∨ P = radialModel n (-1) (m / 2)) := by
  classical
  have hP_ne : P ≠ 0 := by
    intro h0
    subst h0
    have hev := congr_arg (MvPolynomial.eval (Pi.single (0 : Fin n) (1 : ℝ))) heik
    simp only [gradSq, map_zero, map_pow, map_mul, eval_C, eval_radialQuad_full,
      zero_pow two_ne_zero, Finset.sum_const_zero] at hev
    have hsum1 : ∑ i : Fin n, ((Pi.single (0 : Fin n) (1 : ℝ) : Fin n → ℝ) i) ^ 2 = 1 := by
      rw [Finset.sum_eq_single (0 : Fin n)]
      · simp
      · intro j _ hj; simp [hj]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    rw [hsum1, one_pow, mul_one] at hev
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact pow_ne_zero 2 hm_ne hev.symm
  obtain ⟨T, hT_deg, happrox⟩ := happrox_ex
  have hcor := corollary_taylor (x₀ := (0 : Fin n → ℝ)) (u := fun y => MvPolynomial.eval y P)
    hm (eval_contDiff P).contDiffAt hP_ne hP_hom
    (by
      have h0 : (fun x : Fin n → ℝ =>
          MvPolynomial.eval (0 + x) P - MvPolynomial.eval 0 P - MvPolynomial.eval x P) = 0 := by
        ext x
        rw [zero_add, eval_zero_of_isHomogeneous hP_hom (by omega), sub_zero, sub_self]
        rfl
      rw [h0]
      exact isLittleO_zero _ _)
    hT_deg (by simpa only [zero_add] using happrox)
  rcases hcor.2 with ⟨Q, A, hQ, hA, hplane⟩ | ⟨Q, r, k, A, hQ, hr2, hrn, hm2k, hA, hrad⟩
  · -- Plane model is impossible when `n ≥ 2`
    exfalso
    have hgs_eq : C (A ^ 2 * (m : ℝ) ^ 2) * X (0 : Fin n) ^ (2 * m - 2) =
        C ((m : ℝ) ^ 2) * (radialQuad n n) ^ (m - 1) := by
      calc
        C (A ^ 2 * (m : ℝ) ^ 2) * X (0 : Fin n) ^ (2 * m - 2)
            = gradSq (planeModel A m) := (gradSq_planeModel A (by omega)).symm
        _ = gradSq (orthSubst Q P) := by rw [← hplane]
        _ = orthSubst Q (gradSq P) := gradSq_orthSubst hQ P
        _ = orthSubst Q (C ((m : ℝ) ^ 2) * (radialQuad n n) ^ (m - 1)) := by rw [heik]
        _ = C ((m : ℝ) ^ 2) * (radialQuad n n) ^ (m - 1) := by
            rw [map_mul, orthSubst_C, map_pow (orthSubst Q), orthSubst_radialQuad_full hQ]
    let e1 : Fin n → ℝ := Pi.single (⟨1, by omega⟩ : Fin n) 1
    have hev := congr_arg (MvPolynomial.eval e1) hgs_eq
    simp only [map_mul, eval_C, map_pow, eval_X, eval_radialQuad_full] at hev
    have he10 : e1 0 = 0 := by
      have hne : (0 : Fin n) ≠ ⟨1, by omega⟩ := by
        intro h; have := congr_arg Fin.val h; simp at this
      exact Pi.single_eq_of_ne hne 1
    have hsum1 : ∑ i : Fin n, (e1 i) ^ 2 = 1 := by
      rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin n)]
      · simp [e1]
      · intro j _ hj; simp [e1, Pi.single_eq_of_ne hj]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    rw [he10, zero_pow (by omega : 2 * m - 2 ≠ 0), mul_zero, hsum1, one_pow, mul_one] at hev
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact pow_ne_zero 2 hm_ne hev.symm
  · -- Radial model: must have `r = n`, `A = ±1`, and `P = radialModel n A k`
    have hk : 1 ≤ k := by omega
    have hgs_eq : C (4 * A ^ 2 * (k : ℝ) ^ 2) * (radialQuad n r) ^ (2 * k - 1) =
        C ((m : ℝ) ^ 2) * (radialQuad n n) ^ (m - 1) := by
      calc
        C (4 * A ^ 2 * (k : ℝ) ^ 2) * (radialQuad n r) ^ (2 * k - 1)
            = gradSq (radialModel r A k) := (gradSq_radialModel A hk).symm
        _ = gradSq (orthSubst Q P) := by rw [← hrad]
        _ = orthSubst Q (gradSq P) := gradSq_orthSubst hQ P
        _ = orthSubst Q (C ((m : ℝ) ^ 2) * (radialQuad n n) ^ (m - 1)) := by rw [heik]
        _ = C ((m : ℝ) ^ 2) * (radialQuad n n) ^ (m - 1) := by
            rw [map_mul, orthSubst_C, map_pow (orthSubst Q), orthSubst_radialQuad_full hQ]
    have hr_eq : r = n := by
      by_contra hr_ne
      have hr_lt : r < n := lt_of_le_of_ne hrn hr_ne
      let er : Fin n → ℝ := Pi.single (⟨r, hr_lt⟩ : Fin n) 1
      have hev := congr_arg (MvPolynomial.eval er) hgs_eq
      simp only [map_mul, eval_C, map_pow, eval_radialQuad_full] at hev
      have hQr : MvPolynomial.eval er (radialQuad n r) = 0 := by
        rw [radialQuad, map_sum]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hilt : i.val < r := (Finset.mem_filter.mp hi).2
        have hne : i ≠ ⟨r, hr_lt⟩ := fun h => by subst h; exact lt_irrefl r hilt
        simp [er, map_pow, Pi.single_eq_of_ne hne]
      have hsum1 : ∑ i : Fin n, (er i) ^ 2 = 1 := by
        rw [Finset.sum_eq_single (⟨r, hr_lt⟩ : Fin n)]
        · simp [er]
        · intro j _ hj; simp [er, Pi.single_eq_of_ne hj]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      rw [hQr, zero_pow (by omega : 2 * k - 1 ≠ 0), mul_zero, hsum1, one_pow, mul_one] at hev
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact pow_ne_zero 2 hm_ne hev.symm
    subst r
    let e0 : Fin n → ℝ := Pi.single (0 : Fin n) 1
    have hev0 := congr_arg (MvPolynomial.eval e0) hgs_eq
    simp only [map_mul, eval_C, map_pow, eval_radialQuad_full] at hev0
    have hsum0 : ∑ i : Fin n, (e0 i) ^ 2 = 1 := by
      rw [Finset.sum_eq_single (0 : Fin n)]
      · simp [e0]
      · intro j _ hj; simp [e0, hj]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    rw [hsum0, one_pow, one_pow, mul_one, mul_one] at hev0
    have hm_cast : (m : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hm2k
    rw [hm_cast] at hev0
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hA_sq : A ^ 2 = 1 := by
      have h4k : 4 * (k : ℝ) ^ 2 ≠ 0 := by positivity
      have hfac : (A ^ 2 - 1) * (4 * (k : ℝ) ^ 2) = 0 := by
        linear_combination hev0
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right h4k)
    have hA_pm : A = 1 ∨ A = -1 := sq_eq_one_iff.mp hA_sq
    have hQt_orth : Qᵀ * (Qᵀ)ᵀ = 1 := by
      rw [Matrix.transpose_transpose]
      exact mul_eq_one_comm.mp hQ
    have hP_eq : P = radialModel n A k := by
      have hback := congr_arg (orthSubst Qᵀ) hrad
      rw [orthSubst_transpose_orthSubst hQ P, radialModel, map_mul, orthSubst_C, map_pow,
        orthSubst_radialQuad_full hQt_orth] at hback
      exact hback
    have hk_div : k = m / 2 := by omega
    refine ⟨⟨k, by omega⟩, ?_⟩
    rw [← hk_div, hP_eq]
    rcases hA_pm with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- **Example 4.2, Part 1 (converse)**: For `A ∈ {1, -1}` and `k ≥ 1`, the radial polynomial
`P = A |x|^{2k}` (`radialModel n A k`) is homogeneous of degree `2k`, satisfies the eikonal
equation `gradSq P = (2k)² |x|^{4k-2}`, satisfies `gradSq P ∣ infLap P`, and its normalized
infinity Laplacian agrees off `0` with a polynomial `T` of degree `≤ 2k - 2`. -/
theorem example_eikonal_converse {n k : ℕ} (hk : 1 ≤ k) {A : ℝ} (hA : A = 1 ∨ A = -1) :
    let P : MvPolynomial (Fin n) ℝ := radialModel n A k
    P.IsHomogeneous (2 * k) ∧
    gradSq P = C (((2 * k : ℕ) : ℝ) ^ 2) * (radialQuad n n) ^ (2 * k - 1) ∧
    gradSq P ∣ infLap P ∧
    ∃ T : MvPolynomial (Fin n) ℝ, T.totalDegree ≤ 2 * k - 2 ∧
      (∀ x : Fin n → ℝ, x ≠ 0 →
        normInfLap (fun y => MvPolynomial.eval y P) x = MvPolynomial.eval x T) ∧
      (fun x => normInfLap (fun y => MvPolynomial.eval y P) x - MvPolynomial.eval x T)
        =o[𝓝[{x : Fin n → ℝ | gradFn (fun y => MvPolynomial.eval y P) x ≠ 0}] 0]
        (fun x => ‖x‖ ^ (2 * k - 2)) := by
  intro P
  have hA_sq : A ^ 2 = 1 := by rcases hA with rfl | rfl <;> norm_num
  have hQ_hom : (radialQuad n n : MvPolynomial (Fin n) ℝ).IsHomogeneous 2 := by
    rw [radialQuad_full_eq]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
    simpa using (MvPolynomial.isHomogeneous_X ℝ i).pow 2
  have hP_hom : P.IsHomogeneous (2 * k) := by
    dsimp [P, radialModel]
    exact (hQ_hom.pow k).C_mul A
  have heik : gradSq P = C (((2 * k : ℕ) : ℝ) ^ 2) * (radialQuad n n) ^ (2 * k - 1) := by
    dsimp [P]
    rw [gradSq_radialModel A hk, hA_sq]
    have hcoeff : (4 : ℝ) * 1 * (k : ℝ) ^ 2 = ((2 * k : ℕ) : ℝ) ^ 2 := by
      push_cast
      ring
    rw [hcoeff]
  let T : MvPolynomial (Fin n) ℝ :=
    C (2 * A * (k : ℝ) * (2 * (k : ℝ) - 1)) * (radialQuad n n) ^ (k - 1)
  have hinf : infLap P = T * gradSq P := infLap_radialModel A hk
  have hT_hom : T.IsHomogeneous (2 * (k - 1)) := (hQ_hom.pow (k - 1)).C_mul _
  have hT_deg : T.totalDegree ≤ 2 * k - 2 := by
    have hle := hT_hom.totalDegree_le
    omega
  have hagree : ∀ x : Fin n → ℝ, x ≠ 0 →
      normInfLap (fun y => MvPolynomial.eval y P) x = MvPolynomial.eval x T := by
    intro x hx
    rw [normInfLap_eval, hinf, map_mul]
    have hgs_ne : MvPolynomial.eval x (gradSq P) ≠ 0 := by
      rw [heik, map_mul, eval_C, map_pow, eval_radialQuad_full]
      have hR_pos : 0 < ∑ i : Fin n, (x i) ^ 2 := by
        have hex : ∃ i : Fin n, x i ≠ 0 := by
          by_contra hall; push Not at hall; exact hx (funext hall)
        obtain ⟨i, hi⟩ := hex
        exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
          (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))
      have hk_ne : ((2 * k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact mul_ne_zero (pow_ne_zero 2 hk_ne) (pow_ne_zero _ (ne_of_gt hR_pos))
    exact mul_div_cancel_right₀ _ hgs_ne
  have ho : (fun x => normInfLap (fun y => MvPolynomial.eval y P) x - MvPolynomial.eval x T)
      =o[𝓝[{x : Fin n → ℝ | gradFn (fun y => MvPolynomial.eval y P) x ≠ 0}] 0]
      (fun x => ‖x‖ ^ (2 * k - 2)) := by
    have hev0 : (fun x => normInfLap (fun y => MvPolynomial.eval y P) x - MvPolynomial.eval x T)
        =ᶠ[𝓝[{x : Fin n → ℝ | gradFn (fun y => MvPolynomial.eval y P) x ≠ 0}] 0] 0 := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx_ne : x ≠ 0 := by
        intro hx0
        subst hx0
        apply hx
        ext i
        rw [gradFn_eval]
        exact eval_zero_of_isHomogeneous (isHomogeneous_pderiv hP_hom i) (by omega)
      simp [hagree x hx_ne]
    exact (isLittleO_zero _ _).congr' hev0.symm EventuallyEq.rfl
  exact ⟨hP_hom, heik, ⟨T, by rw [hinf, mul_comm]⟩, T, hT_deg, hagree, ho⟩

end ExampleEikonalClassification

/-! ### 5. Regularity `C^{d-1, 1}` of positively homogeneous functions smooth off `0` -/

section HomogeneousRegularity

private lemma norm_sub_le_of_norm_hasDerivAt_le_Ioo {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ γ' : ℝ → F} {a b C : ℝ} (hab : a < b)
    (hcont : ContinuousOn γ (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt γ (γ' t) t)
    (hbound : ∀ t ∈ Ioo a b, ‖γ' t‖ ≤ C) :
    ‖γ b - γ a‖ ≤ C * (b - a) := by
  have hstep : ∀ c ∈ Ioo a b, ‖γ b - γ c‖ ≤ C * (b - c) := by
    intro c hc
    have hcont_cb : ContinuousOn γ (Icc c b) :=
      hcont.mono (Icc_subset_Icc (le_of_lt hc.1) le_rfl)
    have hderiv_cb : ∀ t ∈ Ico c b, HasDerivWithinAt γ (γ' t) (Ici t) t := by
      intro t ht
      exact (hderiv t ⟨lt_of_lt_of_le hc.1 ht.1, ht.2⟩).hasDerivWithinAt
    have hbound_cb : ∀ t ∈ Ico c b, ‖γ' t‖ ≤ C := by
      intro t ht
      exact hbound t ⟨lt_of_lt_of_le hc.1 ht.1, ht.2⟩
    exact norm_image_sub_le_of_norm_deriv_right_le_segment hcont_cb hderiv_cb hbound_cb
      b (right_mem_Icc.mpr (le_of_lt hc.2))
  have hIoo_mem : Ioo a b ∈ 𝓝[>] a := Ioo_mem_nhdsGT hab
  have hγ_lim : Tendsto γ (𝓝[>] a) (𝓝 (γ a)) := by
    have hcont_a : ContinuousWithinAt γ (Icc a b) a := hcont a (left_mem_Icc.mpr (le_of_lt hab))
    have hle : 𝓝[>] a ≤ 𝓝[Icc a b] a :=
      le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (mem_of_superset hIoo_mem Ioo_subset_Icc_self))
    exact hcont_a.tendsto.mono_left hle
  have hlhs_lim : Tendsto (fun c : ℝ => ‖γ b - γ c‖) (𝓝[>] a) (𝓝 ‖γ b - γ a‖) :=
    (tendsto_const_nhds.sub hγ_lim).norm
  have hrhs_lim : Tendsto (fun c : ℝ => C * (b - c)) (𝓝[>] a) (𝓝 (C * (b - a))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds))
  exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (Filter.eventually_of_mem hIoo_mem hstep)

private lemma iteratedFDeriv_homog_punctured {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {h : E → ℝ}
    (hh_hom : ∀ t : ℝ, 0 < t → ∀ x : E, h (t • x) = t ^ d * h x)
    (hh_cd : ContDiffOn ℝ (d : ℕ) h ({0}ᶜ : Set E))
    {j : ℕ} (hj : j ≤ d) {t : ℝ} (ht : 0 < t) {x : E} (hx : x ≠ 0) :
    iteratedFDeriv ℝ j h (t • x) = t ^ (d - j) • iteratedFDeriv ℝ j h x := by
  let g : E ≃L[ℝ] E := smulCLE t (ne_of_gt ht)
  have hfun : h ∘ g = fun y : E => t ^ d • h y := by
    ext y
    exact hh_hom t ht y
  have hlhs : iteratedFDeriv ℝ j (h ∘ g) x = t ^ j • iteratedFDeriv ℝ j h (t • x) := by
    have hc := g.iteratedFDerivWithin_comp_right h uniqueDiffOn_univ (mem_univ (g x)) j
    simp only [Set.preimage_univ, iteratedFDerivWithin_univ] at hc
    rw [hc]
    ext v
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      smul_apply, ContinuousLinearEquiv.coe_coe, g]
    change iteratedFDeriv ℝ j h (t • x) (fun i => t • v i) = _
    rw [ContinuousMultilinearMap.map_smul_univ]
    simp [Finset.prod_const, Fintype.card_fin]
  have hcd_x : ContDiffAt ℝ (j : ℕ) h x :=
    (hh_cd.contDiffAt (isOpen_compl_singleton.mem_nhds hx)).of_le (by norm_cast)
  have hrhs : iteratedFDeriv ℝ j (fun y : E => t ^ d • h y) x = t ^ d • iteratedFDeriv ℝ j h x :=
    iteratedFDeriv_const_smul_apply' hcd_x
  have heq : t ^ j • iteratedFDeriv ℝ j h (t • x) = t ^ d • iteratedFDeriv ℝ j h x := by
    rw [← hlhs, ← hrhs, hfun]
  have hpow : t ^ d = t ^ j * t ^ (d - j) := by
    rw [← pow_add, Nat.add_sub_of_le hj]
  rw [hpow, mul_smul] at heq
  exact smul_right_injective _ (pow_ne_zero j (ne_of_gt ht)) heq

private lemma exists_bound_iteratedFDeriv_homog {n d : ℕ} {h : (Fin n → ℝ) → ℝ}
    (hh_hom : ∀ t : ℝ, 0 < t → ∀ x : Fin n → ℝ, h (t • x) = t ^ d * h x)
    (hh_cd : ContDiffOn ℝ (d : ℕ) h ({0}ᶜ : Set (Fin n → ℝ)))
    {j : ℕ} (hj : j ≤ d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Fin n → ℝ, x ≠ 0 →
      ‖iteratedFDeriv ℝ j h x‖ ≤ M * ‖x‖ ^ (d - j) := by
  have hcont_open : ContinuousOn (fun x => ‖iteratedFDeriv ℝ j h x‖) ({0}ᶜ : Set (Fin n → ℝ)) := by
    have h1 : ContinuousOn (iteratedFDerivWithin ℝ j h ({0}ᶜ)) ({0}ᶜ) :=
      hh_cd.continuousOn_iteratedFDerivWithin (by norm_cast) isOpen_compl_singleton.uniqueDiffOn
    have h2 : ContinuousOn (iteratedFDeriv ℝ j h) ({0}ᶜ) :=
      h1.congr fun x hx => (iteratedFDerivWithin_of_isOpen j isOpen_compl_singleton hx).symm
    exact h2.norm
  let S : Set (Fin n → ℝ) := Metric.sphere 0 1
  have hS_sub : S ⊆ ({0}ᶜ : Set (Fin n → ℝ)) := by
    intro u hu
    rw [mem_compl_iff, mem_singleton_iff]
    intro h0
    subst h0
    simp [S] at hu
  have hS_comp : IsCompact S := isCompact_sphere (0 : Fin n → ℝ) 1
  obtain ⟨M₀, hM₀⟩ := hS_comp.exists_bound_of_continuousOn (hcont_open.mono hS_sub)
  refine ⟨max M₀ 0, le_max_right _ _, fun x hx => ?_⟩
  have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u : Fin n → ℝ := ‖x‖⁻¹ • x
  have hu_mem : u ∈ S := by
    simp [S, u, norm_smul, inv_mul_cancel₀ (ne_of_gt hnx_pos)]
  have hu_ne : u ≠ 0 := hS_sub hu_mem
  have hx_eq : x = ‖x‖ • u := by
    simp [u, smul_smul, mul_inv_cancel₀ (ne_of_gt hnx_pos)]
  rw [hx_eq, iteratedFDeriv_homog_punctured hh_hom hh_cd hj hnx_pos hu_ne, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (le_of_lt hnx_pos) _), mul_comm]
  have hbound_u : ‖iteratedFDeriv ℝ j h u‖ ≤ max M₀ 0 := by
    have := hM₀ u hu_mem
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
    exact this.trans (le_max_left _ _)
  have hnorm_eq : ‖‖x‖ • u‖ = ‖x‖ := by rw [← hx_eq]
  rw [hnorm_eq]
  exact mul_le_mul_of_nonneg_right hbound_u (pow_nonneg (le_of_lt hnx_pos) _)

/-- If `h : ℝⁿ → ℝ` vanishes at `0`, is `C^d` on `ℝⁿ \ {0}`, and is positively homogeneous of
degree `d ≥ 1`, then `h ∈ C^{d - 1, 1}(ℝⁿ)`: `h` is `ContDiff ℝ (d - 1)` globally and
`iteratedFDeriv ℝ (d - 1) h` is globally Lipschitz. -/
theorem contDiff_and_lipschitz_of_homog_punctured {n d : ℕ} (hd : 1 ≤ d)
    {h : (Fin n → ℝ) → ℝ} (hh0 : h 0 = 0)
    (hh_hom : ∀ t : ℝ, 0 < t → ∀ x : Fin n → ℝ, h (t • x) = t ^ d * h x)
    (hh_cd : ContDiffOn ℝ (d : ℕ) h ({0}ᶜ : Set (Fin n → ℝ))) :
    ContDiff ℝ ((d - 1 : ℕ) : WithTop ℕ∞) h ∧
    ∃ C : NNReal, LipschitzWith C (iteratedFDeriv ℝ (d - 1) h) := by
  classical
  let p : (Fin n → ℝ) → FormalMultilinearSeries ℝ (Fin n → ℝ) ℝ :=
    fun x j => if x = 0 then 0 else iteratedFDeriv ℝ j h x
  have hft_open : HasFTaylorSeriesUpToOn (d : ℕ) h (ftaylorSeriesWithin ℝ h ({0}ᶜ)) ({0}ᶜ) :=
    hh_cd.ftaylorSeriesWithin isOpen_compl_singleton.uniqueDiffOn
  have hp_taylor : HasFTaylorSeriesUpTo ((d - 1 : ℕ) : ℕ∞) h p := by
    refine ⟨?_, ?_, ?_⟩
    · intro x
      by_cases hx : x = 0
      · subst hx; simp [p, hh0]
      · simp [p, hx, iteratedFDeriv_zero_apply]
    · intro j hj x
      have hj_lt : j < d - 1 := by exact_mod_cast hj
      by_cases hx : x = 0
      · subst hx
        have hcz : (0 : ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) => Fin n → ℝ) ℝ).curryLeft = 0 := by
          ext v w; rfl
        simp only [p, ↓reduceIte, hcz]
        rw [hasFDerivAt_iff_isLittleO_nhds_zero]
        obtain ⟨M, _, hM⟩ := exists_bound_iteratedFDeriv_homog hh_hom hh_cd (j := j) (by omega)
        have hpow : Tendsto (fun y : Fin n → ℝ => ‖y‖ ^ (d - j - 1)) (𝓝 (0 : Fin n → ℝ)) (𝓝 0) := by
          simpa only [norm_zero, zero_pow (by omega : d - j - 1 ≠ 0)] using
            (continuous_norm.tendsto (0 : Fin n → ℝ)).pow (d - j - 1)
        have hlim : Tendsto (fun y : Fin n → ℝ => M * ‖y‖ ^ (d - j - 1)) (𝓝 0) (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := M).mul hpow)
        rw [isLittleO_iff]
        intro c hc
        filter_upwards [hlim.eventually (gt_mem_nhds hc)] with y hy
        simp only [zero_add, zero_apply, sub_zero]
        by_cases hy0 : y = 0
        · subst hy0; simp
        · simp only [hy0, ↓reduceIte, sub_zero]
          have h1 := hM y hy0
          have hexp : d - j = (d - j - 1) + 1 := by omega
          rw [hexp, pow_succ, ← mul_assoc] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right (le_of_lt hy) (norm_nonneg y))
      · have hopen_nhds : ({0}ᶜ : Set (Fin n → ℝ)) ∈ 𝓝 x := isOpen_compl_singleton.mem_nhds hx
        have hf_within := hft_open.fderivWithin j (by norm_cast; omega) x hx
        have hf_at : HasFDerivAt (iteratedFDerivWithin ℝ j h ({0}ᶜ))
            ((iteratedFDerivWithin ℝ (j + 1) h ({0}ᶜ) x).curryLeft) x :=
          hf_within.hasFDerivAt hopen_nhds
        rw [iteratedFDerivWithin_of_isOpen (j + 1) isOpen_compl_singleton hx] at hf_at
        have hev : (fun y => p y j) =ᶠ[𝓝 x] iteratedFDerivWithin ℝ j h ({0}ᶜ) := by
          filter_upwards [hopen_nhds] with y hy
          have hy' : y ≠ 0 := hy
          simp only [p, hy', ↓reduceIte]
          exact (iteratedFDerivWithin_of_isOpen j isOpen_compl_singleton hy).symm
        simpa only [p, hx, ↓reduceIte] using hf_at.congr_of_eventuallyEq hev
    · intro j hj
      have hj_le : j ≤ d - 1 := by exact_mod_cast hj
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x = 0
      · subst hx
        rw [ContinuousAt]
        simp only [p, ↓reduceIte]
        rw [tendsto_zero_iff_norm_tendsto_zero]
        obtain ⟨M, _, hM⟩ := exists_bound_iteratedFDeriv_homog hh_hom hh_cd (j := j) (by omega)
        have hpow : Tendsto (fun y : Fin n → ℝ => ‖y‖ ^ (d - j)) (𝓝 (0 : Fin n → ℝ)) (𝓝 0) := by
          simpa only [norm_zero, zero_pow (by omega : d - j ≠ 0)] using
            (continuous_norm.tendsto (0 : Fin n → ℝ)).pow (d - j)
        have hlim : Tendsto (fun y : Fin n → ℝ => M * ‖y‖ ^ (d - j)) (𝓝 0) (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := M).mul hpow)
        refine squeeze_zero (fun y => norm_nonneg _) (fun y => ?_) hlim
        by_cases hy : y = 0
        · subst hy; simp [zero_pow (by omega : d - j ≠ 0)]
        · simp only [hy, ↓reduceIte]
          exact hM y hy
      · have hopen_nhds : ({0}ᶜ : Set (Fin n → ℝ)) ∈ 𝓝 x := isOpen_compl_singleton.mem_nhds hx
        have hcont_w := (hft_open.cont j (by norm_cast; omega)).continuousAt hopen_nhds
        have hev : (fun y => p y j) =ᶠ[𝓝 x] iteratedFDerivWithin ℝ j h ({0}ᶜ) := by
          filter_upwards [hopen_nhds] with y hy
          have hy' : y ≠ 0 := hy
          simp only [p, hy', ↓reduceIte]
          exact (iteratedFDerivWithin_of_isOpen j isOpen_compl_singleton hy).symm
        exact hcont_w.congr hev.symm
  have hcd_global : ContDiff ℝ ((d - 1 : ℕ) : WithTop ℕ∞) h := hp_taylor.contDiff
  have hF_eq : ∀ x : Fin n → ℝ, iteratedFDeriv ℝ (d - 1) h x = p x (d - 1) :=
    fun x => (hp_taylor.eq_iteratedFDeriv (by exact_mod_cast le_rfl) x).symm
  have hF_cont : Continuous (iteratedFDeriv ℝ (d - 1) h) := by
    simpa only [funext hF_eq] using hp_taylor.cont (d - 1) (by exact_mod_cast le_rfl)
  obtain ⟨M, hM_nn, hM⟩ := exists_bound_iteratedFDeriv_homog hh_hom hh_cd (j := (d - 1) + 1) (by omega)
  have hF_deriv : ∀ x : Fin n → ℝ, x ≠ 0 →
      HasFDerivAt (iteratedFDeriv ℝ (d - 1) h) ((iteratedFDeriv ℝ ((d - 1) + 1) h x).curryLeft) x := by
    intro x hx
    have hopen_nhds : ({0}ᶜ : Set (Fin n → ℝ)) ∈ 𝓝 x := isOpen_compl_singleton.mem_nhds hx
    have hf_w := hft_open.fderivWithin (d - 1) (by norm_cast; omega) x hx
    have hf_at : HasFDerivAt (iteratedFDerivWithin ℝ (d - 1) h ({0}ᶜ))
        ((iteratedFDerivWithin ℝ ((d - 1) + 1) h ({0}ᶜ) x).curryLeft) x :=
      hf_w.hasFDerivAt hopen_nhds
    rw [iteratedFDerivWithin_of_isOpen ((d - 1) + 1) isOpen_compl_singleton hx] at hf_at
    have hev : iteratedFDeriv ℝ (d - 1) h =ᶠ[𝓝 x] iteratedFDerivWithin ℝ (d - 1) h ({0}ᶜ) := by
      filter_upwards [hopen_nhds] with y hy
      exact (iteratedFDerivWithin_of_isOpen (d - 1) isOpen_compl_singleton hy).symm
    exact hf_at.congr_of_eventuallyEq hev
  have hM_bound : ∀ x : Fin n → ℝ, x ≠ 0 → ‖(iteratedFDeriv ℝ ((d - 1) + 1) h x).curryLeft‖ ≤ M := by
    intro x hx
    rw [ContinuousMultilinearMap.curryLeft_norm]
    have hsub0 : d - ((d - 1) + 1) = 0 := by omega
    simpa [hsub0] using hM x hx
  let K : NNReal := ⟨M, hM_nn⟩
  refine ⟨hcd_global, K, ?_⟩
  rw [lipschitzWith_iff_norm_sub_le]
  intro y x
  change ‖iteratedFDeriv ℝ (d - 1) h y - iteratedFDeriv ℝ (d - 1) h x‖ ≤ M * ‖y - x‖
  by_cases hxy : y = x
  · subst hxy; simp
  let L : ℝ → (Fin n → ℝ) := fun t => x + t • (y - x)
  let γ := fun t : ℝ => iteratedFDeriv ℝ (d - 1) h (L t)
  have hL_deriv : ∀ t : ℝ, HasDerivAt L (y - x) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => x + s • (y - x)) (0 + (1 : ℝ) • (y - x)) t :=
      (hasDerivAt_const t x).fun_add ((hasDerivAt_id' t).smul_const (y - x))
    simpa only [zero_add, one_smul] using h1
  have hγ_cont : Continuous γ :=
    hF_cont.comp (by fun_prop : Continuous L)
  have hγ_deriv : ∀ t : ℝ, L t ≠ 0 →
      HasDerivAt γ ((iteratedFDeriv ℝ ((d - 1) + 1) h (L t)).curryLeft (y - x)) t := by
    intro t ht
    exact (hF_deriv (L t) ht).comp_hasDerivAt t (hL_deriv t)
  have hγ_bound : ∀ t : ℝ, L t ≠ 0 →
      ‖(iteratedFDeriv ℝ ((d - 1) + 1) h (L t)).curryLeft (y - x)‖ ≤ M * ‖y - x‖ := by
    intro t ht
    exact ((iteratedFDeriv ℝ ((d - 1) + 1) h (L t)).curryLeft.le_opNorm (y - x)).trans
      (mul_le_mul_of_nonneg_right (hM_bound (L t) ht) (norm_nonneg _))
  have hL0 : γ 0 = iteratedFDeriv ℝ (d - 1) h x := by simp [γ, L]
  have hL1 : γ 1 = iteratedFDeriv ℝ (d - 1) h y := by simp [γ, L]
  rw [← hL1, ← hL0]
  by_cases hhit : ∃ t₀ ∈ Ioo (0 : ℝ) 1, L t₀ = 0
  · obtain ⟨t₀, ht₀, hLt₀⟩ := hhit
    have hL_ne : ∀ t : ℝ, t ≠ t₀ → L t ≠ 0 := by
      intro t ht h0
      have hsub : (t - t₀) • (y - x) = 0 := by
        calc
          (t - t₀) • (y - x) = (x + t • (y - x)) - (x + t₀ • (y - x)) := by
            rw [sub_smul]; abel
          _ = L t - L t₀ := rfl
          _ = 0 := by rw [h0, hLt₀, sub_self]
      rcases smul_eq_zero.mp hsub with h1 | h2
      · exact ht (sub_eq_zero.mp h1)
      · exact hxy (sub_eq_zero.mp h2)
    have hseg1 : ‖γ t₀ - γ 0‖ ≤ (M * ‖y - x‖) * (t₀ - 0) :=
      norm_sub_le_of_norm_hasDerivAt_le_Ioo ht₀.1 hγ_cont.continuousOn
        (fun t ht => hγ_deriv t (hL_ne t (ne_of_lt ht.2)))
        (fun t ht => hγ_bound t (hL_ne t (ne_of_lt ht.2)))
    have hseg2 : ‖γ 1 - γ t₀‖ ≤ (M * ‖y - x‖) * (1 - t₀) :=
      norm_sub_le_of_norm_hasDerivAt_le_Ioo ht₀.2 hγ_cont.continuousOn
        (fun t ht => hγ_deriv t (hL_ne t (ne_of_gt ht.1)))
        (fun t ht => hγ_bound t (hL_ne t (ne_of_gt ht.1)))
    calc
      ‖γ 1 - γ 0‖ = ‖(γ 1 - γ t₀) + (γ t₀ - γ 0)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖γ 1 - γ t₀‖ + ‖γ t₀ - γ 0‖ := norm_add_le _ _
      _ ≤ (M * ‖y - x‖) * (1 - t₀) + (M * ‖y - x‖) * (t₀ - 0) := add_le_add hseg2 hseg1
      _ = M * ‖y - x‖ := by ring
  · push Not at hhit
    have hseg := norm_sub_le_of_norm_hasDerivAt_le_Ioo (zero_lt_one : (0 : ℝ) < 1)
      hγ_cont.continuousOn
      (fun t ht => hγ_deriv t (hhit t ht))
      (fun t ht => hγ_bound t (hhit t ht))
    simpa only [sub_zero, mul_one] using hseg

end HomogeneousRegularity

/-! ### 6. Example 4.2, Part 2: Sharpness via `Re((x + i y)^m)` (`example_eikonal_sharpness`) -/

section ExampleEikonalSharpness

/-- Simultaneous recursive definition of the real and imaginary parts of `(x + i y)^m` as
real polynomials in `ℝ[x₀, x₁]`. -/
def harmonicPair : ℕ → MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ
  | 0 => (1, 0)
  | k + 1 =>
      let (r, i) := harmonicPair k
      (X 0 * r - X 1 * i, X 0 * i + X 1 * r)

/-- Real harmonic polynomial `P_m(x, y) = Re((x + i y)^m)`. -/
def harmonicRe (m : ℕ) : MvPolynomial (Fin 2) ℝ := (harmonicPair m).1

/-- Conjugate harmonic polynomial `Q_m(x, y) = Im((x + i y)^m)`. -/
def harmonicIm (m : ℕ) : MvPolynomial (Fin 2) ℝ := (harmonicPair m).2

lemma harmonicRe_zero : harmonicRe 0 = 1 := rfl
lemma harmonicIm_zero : harmonicIm 0 = 0 := rfl
lemma harmonicRe_succ (k : ℕ) :
    harmonicRe (k + 1) = X 0 * harmonicRe k - X 1 * harmonicIm k := rfl
lemma harmonicIm_succ (k : ℕ) :
    harmonicIm (k + 1) = X 0 * harmonicIm k + X 1 * harmonicRe k := rfl

lemma eval_harmonicRe_add_I_mul_harmonicIm (m : ℕ) (x : Fin 2 → ℝ) :
    (MvPolynomial.eval x (harmonicRe m) : ℂ) +
      (MvPolynomial.eval x (harmonicIm m) : ℂ) * Complex.I =
      ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I) ^ m := by
  induction m with
  | zero => simp [harmonicRe_zero, harmonicIm_zero]
  | succ k ih =>
      rw [harmonicRe_succ, harmonicIm_succ, pow_succ, ← ih]
      simp only [map_sub, map_add, map_mul, eval_X, Complex.ofReal_sub, Complex.ofReal_add,
        Complex.ofReal_mul]
      ring_nf
      rw [Complex.I_sq]
      ring

/-- Pointwise identity `P_m(x, y) = Re((x + i y)^m)`. -/
lemma eval_harmonicRe (m : ℕ) (x : Fin 2 → ℝ) :
    MvPolynomial.eval x (harmonicRe m) = (((x 0 : ℂ) + (x 1 : ℂ) * Complex.I) ^ m).re := by
  have h := congr_arg Complex.re (eval_harmonicRe_add_I_mul_harmonicIm m x)
  simpa using h

lemma harmonicRe_and_Im_isHomogeneous (m : ℕ) :
    (harmonicRe m).IsHomogeneous m ∧ (harmonicIm m).IsHomogeneous m := by
  induction m with
  | zero =>
      exact ⟨MvPolynomial.isHomogeneous_one (Fin 2) ℝ, MvPolynomial.isHomogeneous_zero _ _ _⟩
  | succ k ih =>
      rw [harmonicRe_succ, harmonicIm_succ]
      have hX0 : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).IsHomogeneous 1 :=
        MvPolynomial.isHomogeneous_X ℝ 0
      have hX1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).IsHomogeneous 1 :=
        MvPolynomial.isHomogeneous_X ℝ 1
      have h1k : 1 + k = k + 1 := by omega
      constructor
      · rw [← h1k]
        exact (hX0.mul ih.1).sub (hX1.mul ih.2)
      · rw [← h1k]
        exact (hX0.mul ih.2).add (hX1.mul ih.1)

lemma harmonicRe_isHomogeneous (m : ℕ) : (harmonicRe m).IsHomogeneous m :=
  (harmonicRe_and_Im_isHomogeneous m).1

private lemma pderiv_harmonic_all (m : ℕ) :
    pderiv 0 (harmonicRe m) = C (m : ℝ) * harmonicRe (m - 1) ∧
    pderiv 1 (harmonicRe m) = - C (m : ℝ) * harmonicIm (m - 1) ∧
    pderiv 0 (harmonicIm m) = C (m : ℝ) * harmonicIm (m - 1) ∧
    pderiv 1 (harmonicIm m) = C (m : ℝ) * harmonicRe (m - 1) := by
  induction m with
  | zero =>
      simp [harmonicRe_zero, harmonicIm_zero]
  | succ k ih =>
      rcases ih with ⟨hr0, hr1, hi0, hi1⟩
      rw [harmonicRe_succ, harmonicIm_succ]
      cases k with
      | zero =>
          simp [harmonicRe_zero, harmonicIm_zero, pderiv_X]
      | succ j =>
          simp only [Nat.add_sub_cancel] at hr0 hr1 hi0 hi1 ⊢
          have h01 : (0 : Fin 2) ≠ 1 := by decide
          have h10 : (1 : Fin 2) ≠ 0 := by decide
          have hX00 : pderiv (0 : Fin 2) (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) = 1 := by
            simp [pderiv_X]
          have hX01 : pderiv (0 : Fin 2) (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) = 0 := by
            simp [pderiv_X, h10]
          have hX10 : pderiv (1 : Fin 2) (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) = 0 := by
            simp [pderiv_X, h01]
          have hX11 : pderiv (1 : Fin 2) (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) = 1 := by
            simp [pderiv_X]
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [map_sub, pderiv_mul, pderiv_mul, hX00, hX01, hr0, hi0]
            rw [harmonicRe_succ]
            simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
            ring
          · rw [map_sub, pderiv_mul, pderiv_mul, hX10, hX11, hr1, hi1]
            rw [harmonicIm_succ]
            simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
            ring
          · rw [map_add, pderiv_mul, pderiv_mul, hX00, hX01, hr0, hi0]
            rw [harmonicIm_succ]
            simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
            ring
          · rw [map_add, pderiv_mul, pderiv_mul, hX10, hX11, hr1, hi1]
            rw [harmonicRe_succ]
            simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
            ring

lemma harmonicRe_sq_add_harmonicIm_sq (m : ℕ) :
    harmonicRe m ^ 2 + harmonicIm m ^ 2 = (X (0 : Fin 2) ^ 2 + X 1 ^ 2) ^ m := by
  induction m with
  | zero => simp [harmonicRe_zero, harmonicIm_zero]
  | succ k ih =>
      rw [harmonicRe_succ, harmonicIm_succ, pow_succ _ k, ← ih]
      ring

lemma radialQuad_two : (radialQuad 2 2 : MvPolynomial (Fin 2) ℝ) = X 0 ^ 2 + X 1 ^ 2 := by
  rw [radialQuad_full_eq, Fin.sum_univ_two]

/-- `P_m(x, y) = Re((x + i y)^m)` satisfies the eikonal equation
`gradSq P_m = m² (x² + y²)^{m - 1}`. -/
lemma harmonicRe_eikonal (m : ℕ) :
    gradSq (harmonicRe m) = C ((m : ℝ) ^ 2) * (X (0 : Fin 2) ^ 2 + X 1 ^ 2) ^ (m - 1) := by
  rcases pderiv_harmonic_all m with ⟨hr0, hr1, _, _⟩
  rw [gradSq, Fin.sum_univ_two, hr0, hr1]
  have hsq := harmonicRe_sq_add_harmonicIm_sq (m - 1)
  rw [← hsq]
  simp only [map_pow]
  ring

private lemma ofRealPoly_harmonicRe_formula (m : ℕ) :
    (2 : MvPolynomial (Fin 2) ℂ) * ofRealPoly (harmonicRe m) =
      (X 0 + C Complex.I * X 1) ^ m + (X 0 - C Complex.I * X 1) ^ m := by
  have hboth :
      ofRealPoly (harmonicRe m) + C Complex.I * ofRealPoly (harmonicIm m) =
        (X 0 + C Complex.I * X 1) ^ m ∧
      ofRealPoly (harmonicRe m) - C Complex.I * ofRealPoly (harmonicIm m) =
        (X 0 - C Complex.I * X 1) ^ m := by
    induction m with
    | zero =>
        simp [harmonicRe_zero, harmonicIm_zero]
    | succ k ih =>
        rw [harmonicRe_succ, harmonicIm_succ]
        simp only [map_sub, map_add, map_mul, ofRealPoly_X, pow_succ, ← ih.1, ← ih.2]
        have hI2 : (C Complex.I : MvPolynomial (Fin 2) ℂ) ^ 2 = -1 := by
          rw [← map_pow, Complex.I_sq, map_neg, map_one]
        constructor
        · calc
            (X 0 * ofRealPoly (harmonicRe k) - X 1 * ofRealPoly (harmonicIm k)) +
                C Complex.I * (X 0 * ofRealPoly (harmonicIm k) + X 1 * ofRealPoly (harmonicRe k))
                = (ofRealPoly (harmonicRe k) + C Complex.I * ofRealPoly (harmonicIm k)) *
                    (X 0 + C Complex.I * X 1) -
                  (C Complex.I ^ 2 + 1) * (X 1 * ofRealPoly (harmonicIm k)) := by ring
            _ = (ofRealPoly (harmonicRe k) + C Complex.I * ofRealPoly (harmonicIm k)) *
                    (X 0 + C Complex.I * X 1) := by rw [hI2]; ring
        · calc
            (X 0 * ofRealPoly (harmonicRe k) - X 1 * ofRealPoly (harmonicIm k)) -
                C Complex.I * (X 0 * ofRealPoly (harmonicIm k) + X 1 * ofRealPoly (harmonicRe k))
                = (ofRealPoly (harmonicRe k) - C Complex.I * ofRealPoly (harmonicIm k)) *
                    (X 0 - C Complex.I * X 1) -
                  (C Complex.I ^ 2 + 1) * (X 1 * ofRealPoly (harmonicIm k)) := by ring
            _ = (ofRealPoly (harmonicRe k) - C Complex.I * ofRealPoly (harmonicIm k)) *
                    (X 0 - C Complex.I * X 1) := by rw [hI2]; ring
  calc
    (2 : MvPolynomial (Fin 2) ℂ) * ofRealPoly (harmonicRe m)
        = (ofRealPoly (harmonicRe m) + C Complex.I * ofRealPoly (harmonicIm m)) +
            (ofRealPoly (harmonicRe m) - C Complex.I * ofRealPoly (harmonicIm m)) := by ring
    _ = (X 0 + C Complex.I * X 1) ^ m + (X 0 - C Complex.I * X 1) ^ m := by
          rw [hboth.1, hboth.2]

/-- `gradSq (harmonicRe m)` does NOT divide `infLap (harmonicRe m)` for any `m ≥ 2`. -/
lemma harmonicRe_not_gradSq_dvd_infLap {m : ℕ} (hm : 2 ≤ m) :
    ¬ (gradSq (harmonicRe m) ∣ infLap (harmonicRe m)) := by
  intro hdvd
  obtain ⟨T, hT⟩ := hdvd
  have heik : gradSq (harmonicRe m) = C ((m : ℝ) ^ 2) * (radialQuad 2 2) ^ (m - 1) := by
    rw [radialQuad_two]
    exact harmonicRe_eikonal m
  have hinf := eikonal_infLap hm (harmonicRe_isHomogeneous m) heik
  rw [hinf, heik] at hT
  have hR_ne : (radialQuad 2 2 : MvPolynomial (Fin 2) ℝ) ^ (m - 2) ≠ 0 := by
    intro h0
    have hev := congr_arg (MvPolynomial.eval (fun _ : Fin 2 => (1 : ℝ))) h0
    simp only [map_pow, eval_radialQuad_full, Fin.sum_univ_two, one_pow, map_zero] at hev
    norm_num at hev
  have hexp : m - 1 = (m - 2) + 1 := by omega
  have hT' : (radialQuad 2 2) ^ (m - 2) *
      (C ((m : ℝ) ^ 3 * ((m : ℝ) - 1)) * harmonicRe m -
        C ((m : ℝ) ^ 2) * radialQuad 2 2 * T) = 0 := by
    rw [hexp, pow_succ (radialQuad 2 2) (m - 2)] at hT
    linear_combination hT
  have hcancel : C ((m : ℝ) ^ 3 * ((m : ℝ) - 1)) * harmonicRe m =
      C ((m : ℝ) ^ 2) * radialQuad 2 2 * T :=
    sub_eq_zero.mp ((mul_eq_zero.mp hT').resolve_left hR_ne)
  have hC := congr_arg ofRealPoly hcancel
  simp only [map_mul, ofRealPoly_C, radialQuad_two, map_add, map_pow, ofRealPoly_X] at hC
  let a : Fin 2 → ℂ := ![1, Complex.I]
  have hev := congr_arg (MvPolynomial.eval a) hC
  simp only [map_mul, map_add, map_pow, eval_C, eval_X] at hev
  have ha0 : a 0 = 1 := rfl
  have ha1 : a 1 = Complex.I := rfl
  have hnull : a 0 ^ 2 + a 1 ^ 2 = 0 := by
    rw [ha0, ha1, one_pow, Complex.I_sq]; ring
  rw [hnull, mul_zero, zero_mul] at hev
  have h2re := congr_arg (MvPolynomial.eval a) (ofRealPoly_harmonicRe_formula m)
  simp only [map_mul, map_add, map_sub, map_pow, eval_C, eval_X, map_ofNat] at h2re
  rw [ha0, ha1] at h2re
  have hI_sq1 : 1 + Complex.I * Complex.I = 0 := by
    rw [← pow_two, Complex.I_sq]; ring
  have hI_sq2 : 1 - Complex.I * Complex.I = 2 := by
    rw [← pow_two, Complex.I_sq]; ring
  rw [hI_sq1, hI_sq2, zero_pow (by omega : m ≠ 0), zero_add] at h2re
  have hre_ne : MvPolynomial.eval a (ofRealPoly (harmonicRe m)) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h2re
    exact pow_ne_zero m (two_ne_zero : (2 : ℂ) ≠ 0) h2re.symm
  have hcoeff_ne : (((m : ℝ) ^ 3 * ((m : ℝ) - 1) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
    have hm0 : (m : ℝ) ≠ 0 := by linarith
    exact mul_ne_zero (pow_ne_zero 3 hm0) hm1
  have hev' : (((m : ℝ) ^ 3 * ((m : ℝ) - 1) : ℝ) : ℂ) *
      MvPolynomial.eval a (ofRealPoly (harmonicRe m)) = 0 := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_pow] using hev
  exact mul_ne_zero hcoeff_ne hre_ne hev'

/-- Zero-extended normalized infinity Laplacian of `P_m(x, y) = Re((x + i y)^m)`. -/
def harmonicNormInfLapExt (m : ℕ) (x : Fin 2 → ℝ) : ℝ :=
  if x = 0 then 0 else normInfLap (fun y => MvPolynomial.eval y (harmonicRe m)) x

/-- **Example 4.2, Part 2 (`example_eikonal_sharpness`)**: For `n = 2` and `m ≥ 3`,
`P_m(x, y) = Re((x + i y)^m)` satisfies the eikonal equation `G(P_m) = m² (x² + y²)^{m - 1}`,
its zero-extended normalized infinity Laplacian `f_m` belongs to `C^{m - 3, 1}(ℝ²)`
(`ContDiff ℝ (m - 3) f_m` and `iteratedFDeriv ℝ (m - 3) f_m` is globally Lipschitz),
yet `gradSq P_m ∤ infLap P_m` and the polynomial approximation of Corollary 4.1 fails. -/
theorem example_eikonal_sharpness {m : ℕ} (hm : 3 ≤ m) :
    (harmonicRe m).IsHomogeneous m ∧
    gradSq (harmonicRe m) = C ((m : ℝ) ^ 2) * (X (0 : Fin 2) ^ 2 + X 1 ^ 2) ^ (m - 1) ∧
    ContDiff ℝ ((m - 3 : ℕ) : WithTop ℕ∞) (harmonicNormInfLapExt m) ∧
    (∃ C : NNReal, LipschitzWith C (iteratedFDeriv ℝ (m - 3) (harmonicNormInfLapExt m))) ∧
    ¬ (gradSq (harmonicRe m) ∣ infLap (harmonicRe m)) ∧
    ¬ (∃ T : MvPolynomial (Fin 2) ℝ, T.totalDegree ≤ m - 2 ∧
      (fun x => normInfLap (fun y => MvPolynomial.eval y (harmonicRe m)) x - MvPolynomial.eval x T)
        =o[𝓝[{x : Fin 2 → ℝ | gradFn (fun y => MvPolynomial.eval y (harmonicRe m)) x ≠ 0}] 0]
        (fun x => ‖x‖ ^ (m - 2))) := by
  have hm2 : 2 ≤ m := by omega
  have hhom : (harmonicRe m).IsHomogeneous m := harmonicRe_isHomogeneous m
  have heik : gradSq (harmonicRe m) = C ((m : ℝ) ^ 2) * (X (0 : Fin 2) ^ 2 + X 1 ^ 2) ^ (m - 1) :=
    harmonicRe_eikonal m
  have heik_rad : gradSq (harmonicRe m) = C ((m : ℝ) ^ 2) * (radialQuad 2 2) ^ (m - 1) := by
    rw [radialQuad_two]; exact heik
  have hformula : ∀ x : Fin 2 → ℝ, x ≠ 0 →
      harmonicNormInfLapExt m x =
        (m : ℝ) * ((m : ℝ) - 1) * MvPolynomial.eval x (harmonicRe m) / (x 0 ^ 2 + x 1 ^ 2) := by
    intro x hx
    simp only [harmonicNormInfLapExt, hx, ↓reduceIte]
    rw [eikonal_normInfLap hm2 hhom heik_rad hx, Fin.sum_univ_two]
  have hf0 : harmonicNormInfLapExt m 0 = 0 := by simp [harmonicNormInfLapExt]
  have hf_hom : ∀ t : ℝ, 0 < t → ∀ x : Fin 2 → ℝ,
      harmonicNormInfLapExt m (t • x) = t ^ (m - 2) * harmonicNormInfLapExt m x := by
    intro t ht x
    by_cases hx : x = 0
    · subst hx; simp [hf0]
    · have htx : t • x ≠ 0 := smul_ne_zero (ne_of_gt ht) hx
      rw [hformula (t • x) htx, hformula x hx, eval_smul_of_isHomogeneous hhom t x]
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
      have hdenom_ne : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by
        intro h0
        apply hx
        have h00 : x 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
        have h01 : x 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
        ext i; fin_cases i <;> assumption
      have hpow : t ^ m = t ^ (m - 2) * t ^ 2 := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]
      field_simp [ne_of_gt ht, hdenom_ne]
  have hf_cd : ContDiffOn ℝ ((m - 2 : ℕ) : WithTop ℕ∞) (harmonicNormInfLapExt m) ({0}ᶜ) := by
    have hnum : ContDiffOn ℝ ((m - 2 : ℕ) : WithTop ℕ∞)
        (fun x : Fin 2 → ℝ => (m : ℝ) * ((m : ℝ) - 1) * MvPolynomial.eval x (harmonicRe m)) ({0}ᶜ) :=
      contDiffOn_const.mul (eval_contDiff (harmonicRe m)).contDiffOn
    have hden : ContDiffOn ℝ ((m - 2 : ℕ) : WithTop ℕ∞)
        (fun x : Fin 2 → ℝ => x 0 ^ 2 + x 1 ^ 2) ({0}ᶜ) :=
      ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) (0 : Fin 2)).pow 2).contDiffOn.add
        ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) (1 : Fin 2)).pow 2).contDiffOn
    have hden_ne : ∀ x ∈ ({0}ᶜ : Set (Fin 2 → ℝ)), x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by
      intro x hx h0
      apply hx
      rw [mem_singleton_iff]
      have h00 : x 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
      have h01 : x 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
      ext i; fin_cases i <;> assumption
    exact (hnum.div hden hden_ne).congr fun x hx => hformula x hx
  have hreg := contDiff_and_lipschitz_of_homog_punctured (d := m - 2) (by omega) hf0 hf_hom hf_cd
  have hsub : m - 2 - 1 = m - 3 := by omega
  rw [hsub] at hreg
  have hndvd : ¬ (gradSq (harmonicRe m) ∣ infLap (harmonicRe m)) :=
    harmonicRe_not_gradSq_dvd_infLap hm2
  have hnapprox : ¬ (∃ T : MvPolynomial (Fin 2) ℝ, T.totalDegree ≤ m - 2 ∧
      (fun x => normInfLap (fun y => MvPolynomial.eval y (harmonicRe m)) x - MvPolynomial.eval x T)
        =o[𝓝[{x : Fin 2 → ℝ | gradFn (fun y => MvPolynomial.eval y (harmonicRe m)) x ≠ 0}] 0]
        (fun x => ‖x‖ ^ (m - 2))) := by
    rintro ⟨T, hT_deg, happrox⟩
    have hP_ne : harmonicRe m ≠ 0 := by
      intro h0
      have hev := congr_arg (MvPolynomial.eval ![1, 0]) h0
      rw [eval_harmonicRe, map_zero] at hev
      simp at hev
    have hcor := corollary_taylor (x₀ := (0 : Fin 2 → ℝ))
      (u := fun y => MvPolynomial.eval y (harmonicRe m)) hm2 (eval_contDiff _).contDiffAt
      hP_ne hhom
      (by
        have h0 : (fun x : Fin 2 → ℝ =>
            MvPolynomial.eval (0 + x) (harmonicRe m) - MvPolynomial.eval 0 (harmonicRe m) -
              MvPolynomial.eval x (harmonicRe m)) = 0 := by
          ext x
          rw [zero_add, eval_zero_of_isHomogeneous hhom (by omega), sub_zero, sub_self]
          rfl
        rw [h0]
        exact isLittleO_zero _ _)
      hT_deg (by simpa only [zero_add] using happrox)
    exact hndvd ⟨T, by rw [hcor.1, mul_comm]⟩
  exact ⟨hhom, heik, hreg.1, hreg.2, hndvd, hnapprox⟩

end ExampleEikonalSharpness

end PHarmonicPoly.TaylorEikonal
