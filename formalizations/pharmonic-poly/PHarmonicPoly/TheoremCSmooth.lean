import LewisContact
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Theorem C — Lemma 5.3 (`avybc:smooth`): Local Smooth Graph, Blowup, and Codimension ≥ 2

This file formalizes Lemma 5.3 (`avybc:smooth`) of `AVY_Dec20.tex`:
* Coordinate splitting `projZ`, `projY`, `combineZY`, `combineGraph`, `combine1`, `splitEquiv`;
* Calculus of `MvPolynomial.eval` (`contDiff_eval`, `hasFDerivAt_eval`, identity theorem on
  nonempty open sets);
* Algebraic shift/scaling (`polyShift`, `polyScale`) and finite-dimensional coefficientwise
  compactness for multivariate polynomials of bounded degree;
* Blowup Liouville contradiction (`blowup_poly_contradiction`): no real polynomial `U` with
  `U(0) = 0`, `deg U ≤ 2k`, `U_{2k} = (c/(2k)) |z|^{2k}`, and `|∇U|² = (1 + h |z|²)^{2k-1}`
  (`k ≥ 2`, `c < 0`, `h > 0`) exists, proved via `O(r)`-invariance, Householder reflections,
  reduction to `4 s W'(s)² = (1 + h s)^ℓ - 1`, and simple complex root multiplicity;
* **Part 1 (`lemma_smooth_local_graph` & `lemma_isolated_max_of_r_eq_n`)**: local real-analytic /
  smooth (`ContDiffOn ℝ ⊤`) graph parametrization of `{L = 0}` and `{u = M}` near `0` via the
  implicit function theorem on `∇_z L = 0`, blowup contradiction showing `ψ(y) = L(φ(y), y) = 0`,
  and strict convexity in `z`;
* **Part 2 (`lemma_codim_ge_two` & `lemma_codim_ge_two_of_local_graph`)**: elementary algebraic
  proof (without Jordan–Brouwer) that a codimension-`1` local graph inside `Ω` contradicts
  connectedness of `frontier Ω` and the absence of interior local minima.
-/

noncomputable section

open scoped BigOperators Matrix Topology ContDiff
open Filter MvPolynomial LewisContact

namespace PHarmonicPoly.TheoremCSmooth

private lemma mvCoeff_add {n : ℕ} (P Q : MvPolynomial (Fin n) ℝ) (α : Fin n →₀ ℕ) :
    (P + Q).coeff α = P.coeff α + Q.coeff α := rfl

private lemma mvCoeff_zero {n : ℕ} (α : Fin n →₀ ℕ) :
    (0 : MvPolynomial (Fin n) ℝ).coeff α = 0 := rfl

/-! ### Section 1: Coordinate Splitting -/

section CoordSplit

/-- Inclusion of the first `r` coordinates `Fin r ↪ Fin n`. -/
def castZ {n r : ℕ} (hr : r ≤ n) (i : Fin r) : Fin n :=
  ⟨i.val, lt_of_lt_of_le i.isLt hr⟩

/-- Inclusion of the last `n - r` coordinates `Fin (n - r) ↪ Fin n`. -/
def castY {n : ℕ} (r : ℕ) (j : Fin (n - r)) : Fin n :=
  ⟨r + j.val, by omega⟩

/-- Projection onto the first `r` (`z`) coordinates. -/
def projZ {n : ℕ} (r : ℕ) (hr : r ≤ n) (x : Fin n → ℝ) : Fin r → ℝ :=
  fun i => x (castZ hr i)

/-- Projection onto the last `n - r` (`y`) coordinates. -/
def projY {n : ℕ} (r : ℕ) (x : Fin n → ℝ) : Fin (n - r) → ℝ :=
  fun j => x (castY r j)

/-- Recombine `z : Fin r → ℝ` and `y : Fin (n - r) → ℝ` into `Fin n → ℝ`. -/
def combineZY {n r : ℕ} (hr : r ≤ n) (z : Fin r → ℝ) (y : Fin (n - r) → ℝ) : Fin n → ℝ :=
  fun i => if h : i.val < r then z ⟨i.val, h⟩ else y ⟨i.val - r, by omega⟩

/-- Graph point `(φ y, y)` in `Fin n → ℝ`. -/
def combineGraph {n r : ℕ} (hr : r ≤ n)
    (φ : (Fin (n - r) → ℝ) → (Fin r → ℝ)) (y : Fin (n - r) → ℝ) : Fin n → ℝ :=
  combineZY hr (φ y) y

/-- Codimension-1 graph point `(z, y)` in `Fin n → ℝ` (`r = 1`). -/
def combine1 {n : ℕ} (hn : 1 ≤ n) (z : ℝ) (y : Fin (n - 1) → ℝ) : Fin n → ℝ :=
  combineZY hn (fun _ => z) y

@[simp]
lemma projZ_combineZY {n r : ℕ} (hr : r ≤ n) (z : Fin r → ℝ) (y : Fin (n - r) → ℝ) :
    projZ r hr (combineZY hr z y) = z := by
  ext i
  simp [projZ, combineZY, castZ, i.isLt]

@[simp]
lemma projY_combineZY {n r : ℕ} (hr : r ≤ n) (z : Fin r → ℝ) (y : Fin (n - r) → ℝ) :
    projY r (combineZY hr z y) = y := by
  ext j
  simp [projY, combineZY, castY]

@[simp]
lemma combineZY_projZ_projY {n r : ℕ} (hr : r ≤ n) (x : Fin n → ℝ) :
    combineZY hr (projZ r hr x) (projY r x) = x := by
  ext i
  by_cases hi : i.val < r
  · simp [combineZY, projZ, castZ, hi]
  · simp only [combineZY, projY, castY, hi, ↓reduceDIte]
    congr 1
    exact Fin.ext (by dsimp; omega)

@[simp]
lemma combineZY_zero {n r : ℕ} (hr : r ≤ n) :
    combineZY hr (0 : Fin r → ℝ) (0 : Fin (n - r) → ℝ) = 0 := by
  ext i
  by_cases hi : i.val < r <;> simp [combineZY, hi]

lemma combineZY_add {n r : ℕ} (hr : r ≤ n) (z₁ z₂ : Fin r → ℝ) (y₁ y₂ : Fin (n - r) → ℝ) :
    combineZY hr (z₁ + z₂) (y₁ + y₂) = combineZY hr z₁ y₁ + combineZY hr z₂ y₂ := by
  ext i
  by_cases hi : i.val < r <;> simp [combineZY, hi]

lemma combineZY_smul {n r : ℕ} (hr : r ≤ n) (t : ℝ) (z : Fin r → ℝ) (y : Fin (n - r) → ℝ) :
    combineZY hr (t • z) (t • y) = t • combineZY hr z y := by
  ext i
  by_cases hi : i.val < r <;> simp [combineZY, hi]

lemma combineZY_castZ {n r : ℕ} (hr : r ≤ n) (z : Fin r → ℝ) (y : Fin (n - r) → ℝ) (i : Fin r) :
    combineZY hr z y (castZ hr i) = z i := by
  simp [combineZY, castZ, i.isLt]

lemma combineZY_castY {n r : ℕ} (hr : r ≤ n) (z : Fin r → ℝ) (y : Fin (n - r) → ℝ)
    (j : Fin (n - r)) :
    combineZY hr z y (castY r j) = y j := by
  simp [combineZY, castY]

lemma norm_projZ_le {n r : ℕ} (hr : r ≤ n) (x : Fin n → ℝ) :
    ‖projZ r hr x‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro i
  exact norm_le_pi_norm x (castZ hr i)

lemma norm_projY_le {n : ℕ} (r : ℕ) (x : Fin n → ℝ) :
    ‖projY r x‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro j
  exact norm_le_pi_norm x (castY r j)

lemma norm_combineZY_le {n r : ℕ} (hr : r ≤ n) (z : Fin r → ℝ) (y : Fin (n - r) → ℝ) :
    ‖combineZY hr z y‖ ≤ max ‖z‖ ‖y‖ := by
  rw [pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg z) (le_max_left _ _))]
  intro i
  by_cases hi : i.val < r
  · simp only [combineZY, hi, ↓reduceDIte]
    exact le_trans (norm_le_pi_norm z ⟨i.val, hi⟩) (le_max_left _ _)
  · simp only [combineZY, hi, ↓reduceDIte]
    exact le_trans (norm_le_pi_norm y ⟨i.val - r, by omega⟩) (le_max_right _ _)

/-- Continuous linear equivalence `(y, z) ↦ combineZY hr z y`. -/
def splitEquiv {n r : ℕ} (hr : r ≤ n) :
    ((Fin (n - r) → ℝ) × (Fin r → ℝ)) ≃L[ℝ] (Fin n → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => combineZY hr p.2 p.1
      invFun := fun x => (projY r x, projZ r hr x)
      left_inv := fun ⟨y, z⟩ => Prod.ext (projY_combineZY hr z y) (projZ_combineZY hr z y)
      right_inv := fun x => combineZY_projZ_projY hr x
      map_add' := fun ⟨y₁, z₁⟩ ⟨y₂, z₂⟩ => combineZY_add hr z₁ z₂ y₁ y₂
      map_smul' := fun t ⟨y, z⟩ => combineZY_smul hr t z y }

@[simp]
lemma splitEquiv_apply {n r : ℕ} (hr : r ≤ n) (p : (Fin (n - r) → ℝ) × (Fin r → ℝ)) :
    splitEquiv hr p = combineZY hr p.2 p.1 := rfl

@[simp]
lemma splitEquiv_symm_apply {n r : ℕ} (hr : r ≤ n) (x : Fin n → ℝ) :
    (splitEquiv hr).symm x = (projY r x, projZ r hr x) := rfl

lemma sum_fin_split {n r : ℕ} (hr : r ≤ n) {M : Type*} [AddCommMonoid M] (f : Fin n → M) :
    ∑ k : Fin n, f k = (∑ i : Fin r, f (castZ hr i)) + (∑ j : Fin (n - r), f (castY r j)) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => k.val < r) f]
  congr 1
  · refine Finset.sum_bij (fun k hk => (⟨k.val, (Finset.mem_filter.mp hk).2⟩ : Fin r))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin r → ℕ) h))
      (fun i _ => ⟨castZ hr i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
      (fun k _ => rfl)
  · refine Finset.sum_bij (fun k hk => (⟨k.val - r, by
        have := (Finset.mem_filter.mp hk).2; omega⟩ : Fin (n - r)))
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb h => by
        have ha' : ¬ a.val < r := (Finset.mem_filter.mp ha).2
        have hb' : ¬ b.val < r := (Finset.mem_filter.mp hb).2
        have hv : a.val - r = b.val - r := congrArg (Fin.val : Fin (n - r) → ℕ) h
        exact Fin.ext (by omega))
      (fun j _ => ⟨castY r j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp [castY]; omega⟩, by ext; dsimp [castY]; omega⟩)
      (fun k hk => by
        have hk' : ¬ k.val < r := (Finset.mem_filter.mp hk).2
        congr 1; ext; dsimp [castY]; omega)

end CoordSplit

/-! ### Section 2: Calculus of `MvPolynomial.eval` -/

section PolyCalculus

lemma contDiff_eval {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ ⊤ (fun x : Fin n → ℝ => MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C r =>
      simpa using (contDiff_const : ContDiff ℝ ⊤ (fun _ : Fin n → ℝ => r))
  | add p q hp hq =>
      simpa [map_add] using hp.add hq
  | mul_X p i hp =>
      simpa [map_mul, eval_X] using hp.mul (contDiff_apply ℝ (fun _ : Fin n => ℝ) i)

lemma continuous_eval {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    Continuous (fun x : Fin n → ℝ => MvPolynomial.eval x P) :=
  (contDiff_eval P).continuous

lemma hasFDerivAt_eval {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ => MvPolynomial.eval y P)
      (∑ i : Fin n, MvPolynomial.eval x (pderiv i P) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) x := by
  classical
  induction P using MvPolynomial.induction_on with
  | C r =>
      have h0 : (∑ i : Fin n,
          MvPolynomial.eval x (pderiv i (C r)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) = 0 := by
        simp
      rw [h0]
      simpa using hasFDerivAt_const r x
  | add p q hp hq =>
      have hsum : (∑ i : Fin n,
          MvPolynomial.eval x (pderiv i (p + q)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) =
          (∑ i : Fin n, MvPolynomial.eval x (pderiv i p) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) +
          (∑ i : Fin n, MvPolynomial.eval x (pderiv i q) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) := by
        simp only [map_add, add_smul, Finset.sum_add_distrib]
      rw [hsum, show (fun y : Fin n → ℝ => MvPolynomial.eval y (p + q)) =
          fun y => MvPolynomial.eval y p + MvPolynomial.eval y q
          from funext fun y => map_add _ _ _]
      exact hp.fun_add hq
  | mul_X p j hp =>
      have hmul := hp.fun_mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).hasFDerivAt
      rw [show (fun y : Fin n → ℝ => MvPolynomial.eval y (p * X j)) =
          fun y => MvPolynomial.eval y p *
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) y
          from funext fun y => by simp [map_mul, eval_X]]
      convert hmul using 1
      ext v
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, add_apply,
        pderiv_mul, pderiv_X, Pi.single_apply, map_add, map_mul, eval_X]
      have hite : ∀ i : Fin n,
          MvPolynomial.eval x (if j = i then (1 : MvPolynomial (Fin n) ℝ) else 0) =
            if j = i then (1 : ℝ) else 0 := by
        intro i; split_ifs <;> simp
      simp_rw [hite]
      have hsplit : (∑ i : Fin n, (MvPolynomial.eval x (pderiv i p) * x j +
          MvPolynomial.eval x p * (if j = i then (1 : ℝ) else 0)) * v i) =
          (∑ i : Fin n, MvPolynomial.eval x (pderiv i p) * x j * v i) +
          (∑ i : Fin n, MvPolynomial.eval x p * (if j = i then (1 : ℝ) else 0) * v i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsplit]
      have h1 : (∑ i : Fin n, MvPolynomial.eval x p * (if j = i then (1 : ℝ) else 0) * v i) =
          MvPolynomial.eval x p * v j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hi; simp [Ne.symm hi]
        · intro hm; exact False.elim (hm (Finset.mem_univ j))
      have h2 : (∑ i : Fin n, MvPolynomial.eval x (pderiv i p) * x j * v i) =
          x j * ∑ i : Fin n, MvPolynomial.eval x (pderiv i p) * v i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1, h2]
      ring

lemma fderiv_eval_apply {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (x v : Fin n → ℝ) :
    fderiv ℝ (fun y : Fin n → ℝ => MvPolynomial.eval y P) x v =
      ∑ i : Fin n, MvPolynomial.eval x (pderiv i P) * v i := by
  rw [(hasFDerivAt_eval P x).fderiv]
  simp [smul_eq_mul]

lemma hasDerivAt_eval_line {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (x v : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => MvPolynomial.eval (x + s • v) P)
      (∑ i : Fin n, MvPolynomial.eval (x + t • v) (pderiv i P) * v i) t := by
  have hline : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa using (hasDerivAt_id t).smul_const v |>.const_add x
  have hcomp := (hasFDerivAt_eval P (x + t • v)).comp_hasDerivAt t hline
  rw [show (∑ i : Fin n, MvPolynomial.eval (x + t • v) (pderiv i P) * v i) =
      (∑ i : Fin n, MvPolynomial.eval (x + t • v) (pderiv i P) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) v
      by simp [smul_eq_mul]]
  exact hcomp

lemma hasDerivAt_eval_line_deriv {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (x v : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∑ i : Fin n, MvPolynomial.eval (x + s • v) (pderiv i P) * v i)
      (∑ i : Fin n, ∑ j : Fin n,
        MvPolynomial.eval (x + t • v) (pderiv j (pderiv i P)) * v j * v i) t := by
  have hterm : ∀ i : Fin n,
      HasDerivAt (fun s : ℝ => MvPolynomial.eval (x + s • v) (pderiv i P) * v i)
        ((∑ j : Fin n, MvPolynomial.eval (x + t • v) (pderiv j (pderiv i P)) * v j) * v i) t :=
    fun i => (hasDerivAt_eval_line (pderiv i P) x v t).mul_const (v i)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)
  convert hsum using 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]

/-- A real multivariate polynomial vanishing on a nonempty open set in `ℝ^m` is identically zero. -/
theorem eval_eq_zero_of_open_nonempty :
    ∀ {m : ℕ} {P : MvPolynomial (Fin m) ℝ} {U : Set (Fin m → ℝ)},
      IsOpen U → U.Nonempty → (∀ x ∈ U, MvPolynomial.eval x P = 0) → P = 0
  | 0, P, U, _, ⟨x₀, hx₀⟩, hzero => by
      have hC : P = C (P.coeff 0) := by
        ext d
        have hd : d = 0 := Subsingleton.elim d 0
        subst hd; simp
      have h0 : P.coeff 0 = 0 := by
        have hv := hzero x₀ hx₀
        rw [hC, eval_C] at hv
        exact hv
      rw [hC, h0, map_zero]
  | m + 1, P, U, hU_open, ⟨x₀, hx₀⟩, hzero => by
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀
      let y₀ : Fin m → ℝ := Fin.tail x₀
      let t₀ : ℝ := x₀ 0
      let p : Polynomial (MvPolynomial (Fin m) ℝ) := MvPolynomial.finSuccEquiv ℝ m P
      have hcoeff_zero : ∀ k : ℕ, p.coeff k = 0 := by
        intro k
        refine eval_eq_zero_of_open_nonempty (m := m) Metric.isOpen_ball
          ⟨y₀, Metric.mem_ball_self hε⟩ ?_
        intro y hy
        let q : Polynomial ℝ := p.map (MvPolynomial.eval y)
        have hq_zero : q = 0 := by
          by_contra hq0
          have hsub : Set.Ioo (t₀ - ε) (t₀ + ε) ⊆ (q.roots.toFinset : Set ℝ) := by
            intro t ht
            rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq0]
            have hmem : Fin.cons t y ∈ Metric.ball x₀ ε := by
              rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hε]
              intro i
              refine Fin.cases ?_ ?_ i
              · simp only [Pi.sub_apply, Fin.cons_zero, Real.norm_eq_abs]
                rw [abs_lt]
                exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
              · intro j
                have hy' : ‖y j - y₀ j‖ < ε := by
                  rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hε] at hy
                  exact hy j
                simpa [y₀, Fin.tail] using hy'
            have hev := hzero (Fin.cons t y) (hball hmem)
            rw [← eval_finSuccEquiv y t P] at hev
            exact hev
          have hinf : (Set.Ioo (t₀ - ε) (t₀ + ε)).Infinite :=
            Set.Ioo_infinite (by linarith)
          exact hinf ((q.roots.toFinset.finite_toSet).subset hsub)
        have hc : q.coeff k = 0 := by rw [hq_zero, Polynomial.coeff_zero]
        simpa [q, Polynomial.coeff_map] using hc
      have hp0 : p = 0 := by ext k; rw [hcoeff_zero k, Polynomial.coeff_zero]
      exact (MvPolynomial.finSuccEquiv ℝ m).injective (by simpa [p] using hp0)

lemma eval_eq_zero_of_forall {m : ℕ} {P : MvPolynomial (Fin m) ℝ}
    (h : ∀ x : Fin m → ℝ, MvPolynomial.eval x P = 0) : P = 0 :=
  eval_eq_zero_of_open_nonempty isOpen_univ ⟨0, Set.mem_univ _⟩ (fun x _ => h x)

end PolyCalculus

/-! ### Section 3: Algebraic Shift, Scaling, Homogeneous Components, and Compactness -/

section ShiftScaleCompactness

/-- Polynomial translation `P(a + x)`. -/
def polyShift {n : ℕ} (a : Fin n → ℝ) :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval (fun i => C (a i) + X i)

/-- Polynomial scaling `P(δ • x)`. -/
def polyScale {n : ℕ} (δ : ℝ) :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval (fun i => C δ * X i)

@[simp]
lemma polyShift_C {n : ℕ} (a : Fin n → ℝ) (r : ℝ) : polyShift a (C r) = C r :=
  AlgHom.commutes (polyShift a) r

@[simp]
lemma polyShift_X {n : ℕ} (a : Fin n → ℝ) (i : Fin n) : polyShift a (X i) = C (a i) + X i :=
  MvPolynomial.aeval_X _ i

@[simp]
lemma polyScale_C {n : ℕ} (δ r : ℝ) : polyScale (n := n) δ (C r) = C r :=
  AlgHom.commutes (polyScale δ) r

@[simp]
lemma polyScale_X {n : ℕ} (δ : ℝ) (i : Fin n) : polyScale (n := n) δ (X i) = C δ * X i :=
  MvPolynomial.aeval_X _ i

lemma polyShift_zero {n : ℕ} (P : MvPolynomial (Fin n) ℝ) : polyShift 0 P = P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

lemma eval_polyShift {n : ℕ} (a x : Fin n → ℝ) (P : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval x (polyShift a P) = MvPolynomial.eval (a + x) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

lemma eval_polyScale {n : ℕ} (δ : ℝ) (x : Fin n → ℝ) (P : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval x (polyScale δ P) = MvPolynomial.eval (δ • x) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

lemma pderiv_polyShift {n : ℕ} (a : Fin n → ℝ) (i : Fin n) (P : MvPolynomial (Fin n) ℝ) :
    pderiv i (polyShift a P) = polyShift a (pderiv i P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
      simp only [map_mul, polyShift_X, pderiv_mul, map_add, pderiv_C, zero_add, pderiv_X,
        Pi.single_apply, hp]
      split_ifs <;> simp

lemma pderiv_polyScale {n : ℕ} (δ : ℝ) (i : Fin n) (P : MvPolynomial (Fin n) ℝ) :
    pderiv i (polyScale δ P) = C δ * polyScale δ (pderiv i P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq, mul_add]
  | mul_X p j hp =>
      simp only [map_mul, polyScale_X, pderiv_mul, pderiv_X,
        Pi.single_apply, map_add, hp]
      split_ifs <;> simp <;> ring

lemma gradSq_polyShift {n : ℕ} (a : Fin n → ℝ) (P : MvPolynomial (Fin n) ℝ) :
    gradSq (polyShift a P) = polyShift a (gradSq P) := by
  simp only [gradSq, map_sum, map_pow, pderiv_polyShift]

lemma gradSq_polyScale {n : ℕ} (δ : ℝ) (P : MvPolynomial (Fin n) ℝ) :
    gradSq (polyScale δ P) = C (δ ^ 2) * polyScale δ (gradSq P) := by
  simp only [gradSq, map_sum, pderiv_polyScale, mul_pow, ← map_pow, Finset.mul_sum]

lemma coeff_polyScale {n : ℕ} (δ : ℝ) (P : MvPolynomial (Fin n) ℝ) (α : Fin n →₀ ℕ) :
    (polyScale δ P).coeff α = δ ^ α.degree * P.coeff α := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq =>
      simp [map_add, hp, hq, mul_add]
  | monomial β r =>
      have hmon : polyScale δ (monomial β r) = monomial β (δ ^ β.degree * r) := by
        rw [monomial_eq, map_mul, polyScale_C, map_finsuppProd]
        simp_rw [map_pow]
        have hprod : (β.prod fun i e => polyScale δ (X i) ^ e) =
            C (δ ^ β.degree) * (β.prod fun i e => X i ^ e) := by
          simp only [polyScale_X, mul_pow, ← map_pow]
          rw [Finsupp.prod_mul, Finsupp.prod, ← map_prod, Finset.prod_pow_eq_pow_sum]
          rfl
        rw [hprod, ← mul_assoc, ← map_mul, mul_comm r, monomial_eq]
      rw [hmon, coeff_monomial, coeff_monomial]
      split_ifs with h
      · subst h; rfl
      · ring

lemma coeff_zero_eq_eval_zero {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    P.coeff 0 = MvPolynomial.eval 0 P := by
  rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]

lemma coeff_polyShift_zero {n : ℕ} (a : Fin n → ℝ) (P : MvPolynomial (Fin n) ℝ) :
    (polyShift a P).coeff 0 = MvPolynomial.eval a P := by
  rw [coeff_zero_eq_eval_zero, eval_polyShift, add_zero]

lemma coeff_single_one_eq_eval_zero_pderiv {n : ℕ} (i : Fin n) (P : MvPolynomial (Fin n) ℝ) :
    P.coeff (Finsupp.single i 1) = MvPolynomial.eval 0 (pderiv i P) := by
  rw [← coeff_zero_eq_eval_zero, coeff_pderiv]
  simp

lemma coeff_polyShift_single {n : ℕ} (a : Fin n → ℝ) (i : Fin n) (P : MvPolynomial (Fin n) ℝ) :
    (polyShift a P).coeff (Finsupp.single i 1) = MvPolynomial.eval a (pderiv i P) := by
  rw [coeff_single_one_eq_eval_zero_pderiv, pderiv_polyShift, eval_polyShift, add_zero]

lemma continuous_coeff_polyShift {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    ∀ α : Fin n →₀ ℕ, Continuous (fun a : Fin n → ℝ => (polyShift a P).coeff α) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C r =>
      intro α
      simpa using continuous_const
  | add p q hp hq =>
      intro α
      have hfun : (fun a : Fin n → ℝ => (polyShift a (p + q)).coeff α) =
          fun a => (polyShift a p).coeff α + (polyShift a q).coeff α := by
        funext a; rw [map_add, mvCoeff_add]
      rw [hfun]
      exact (hp α).add (hq α)
  | mul_X p i hp =>
      intro α
      have hform : ∀ a : Fin n → ℝ,
          (polyShift a (p * X i)).coeff α =
            a i * (polyShift a p).coeff α +
            (if 1 ≤ α i then (polyShift a p).coeff (α - Finsupp.single i 1) else 0) := by
        intro a
        rw [map_mul, polyShift_X, mul_add, mvCoeff_add, mul_comm _ (C (a i)), coeff_C_mul]
        congr 1
        by_cases h1 : 1 ≤ α i
        · simp only [h1, ↓reduceIte]
          have hle : Finsupp.single i 1 ≤ α := Finsupp.single_le_iff.mpr h1
          have hsub : α - Finsupp.single i 1 + Finsupp.single i 1 = α :=
            tsub_add_cancel_of_le hle
          conv_lhs => rw [← hsub]
          rw [MvPolynomial.coeff_mul_X]
        · simp only [h1, ↓reduceIte]
          have hnot : i ∉ α.support := by
            rw [Finsupp.mem_support_iff]
            omega
          simp [MvPolynomial.coeff_mul_X', hnot]
      simp_rw [hform]
      refine ((continuous_apply i).mul (hp α)).add ?_
      split_ifs
      · exact hp (α - Finsupp.single i 1)
      · exact continuous_const

lemma totalDegree_le_of_coeff_eq_zero {n : ℕ} {P : MvPolynomial (Fin n) ℝ} {D : ℕ}
    (h : ∀ α : Fin n →₀ ℕ, D < α.degree → P.coeff α = 0) :
    P.totalDegree ≤ D := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun α hα => ?_
  change α.degree ≤ D
  by_contra hlt
  exact (MvPolynomial.mem_support_iff.mp hα) (h α (by omega))

lemma totalDegree_C_mul_le {n : ℕ} (a : ℝ) (P : MvPolynomial (Fin n) ℝ) :
    (C a * P).totalDegree ≤ P.totalDegree := by
  simpa [MvPolynomial.totalDegree_C] using MvPolynomial.totalDegree_mul (C a) P

lemma totalDegree_polyScale_le {n : ℕ} (δ : ℝ) (P : MvPolynomial (Fin n) ℝ) :
    (polyScale δ P).totalDegree ≤ P.totalDegree := by
  refine totalDegree_le_of_coeff_eq_zero fun α hα => ?_
  rw [coeff_polyScale]
  have hP : P.coeff α = 0 := by
    by_contra hne
    have hmem : α ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
    have hle : α.degree ≤ P.totalDegree := Finset.le_sup (f := Finsupp.degree) hmem
    omega
  rw [hP, mul_zero]

lemma totalDegree_polyShift_le {n : ℕ} (a : Fin n → ℝ) (P : MvPolynomial (Fin n) ℝ) :
    (polyShift a P).totalDegree ≤ P.totalDegree := by
  classical
  have hmon : ∀ (α : Fin n →₀ ℕ) (r : ℝ),
      (polyShift a (monomial α r)).totalDegree ≤ α.degree := by
    intro α r
    induction α using Finsupp.induction with
    | zero =>
        rw [monomial_zero', polyShift_C, MvPolynomial.totalDegree_C]
        exact Nat.zero_le _
    | single_add i e β hi he ih =>
        have hmul : monomial (Finsupp.single i e + β) r = monomial β r * X i ^ e := by
          rw [add_comm, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
        rw [hmul, map_mul, map_pow, polyShift_X]
        have hlin : (C (a i) + X i : MvPolynomial (Fin n) ℝ).totalDegree ≤ 1 := by
          refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
          simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
        have hpow : ((C (a i) + X i : MvPolynomial (Fin n) ℝ) ^ e).totalDegree ≤ e :=
          le_trans (MvPolynomial.totalDegree_pow _ _) (by simpa using Nat.mul_le_mul_left e hlin)
        have hdeg_add : (Finsupp.single i e + β).degree = e + β.degree := by
          rw [map_add, Finsupp.degree_single]
        rw [hdeg_add]
        exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
  conv_lhs => rw [P.as_sum, map_sum]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun α hα => ?_)
  exact le_trans (hmon α (P.coeff α)) (Finset.le_sup (f := Finsupp.degree) hα)

/-! #### Homogeneous component lemmas -/

lemma totalDegree_pderiv_le_sub {n : ℕ} (i : Fin n) (P : MvPolynomial (Fin n) ℝ) :
    (pderiv i P).totalDegree ≤ P.totalDegree - 1 := by
  refine totalDegree_le_of_coeff_eq_zero fun α hα => ?_
  rw [coeff_pderiv]
  have hgt : P.totalDegree < (α + Finsupp.single i 1).degree := by
    rw [map_add, Finsupp.degree_single]
    omega
  have h0 : P.coeff (α + Finsupp.single i 1) = 0 := by
    by_contra hne
    have hle : (α + Finsupp.single i 1).degree ≤ P.totalDegree :=
      Finset.le_sup (f := Finsupp.degree) (MvPolynomial.mem_support_iff.mpr hne)
    omega
  rw [h0, zero_mul]

lemma homogeneousComponent_pderiv {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (i : Fin n) (d : ℕ) :
    homogeneousComponent d (pderiv i P) = pderiv i (homogeneousComponent (d + 1) P) := by
  ext α
  rw [coeff_homogeneousComponent, coeff_pderiv, coeff_pderiv, coeff_homogeneousComponent]
  have hdeg : (α + Finsupp.single i 1).degree = α.degree + 1 := by
    rw [map_add, Finsupp.degree_single]
  by_cases h : α.degree = d
  · have h' : (α + Finsupp.single i 1).degree = d + 1 := by omega
    simp [h, h']
  · have h' : (α + Finsupp.single i 1).degree ≠ d + 1 := by omega
    simp [h, hdeg]

lemma homogeneousComponent_eq_zero_of_totalDegree_lt {n : ℕ} {P : MvPolynomial (Fin n) ℝ}
    {d : ℕ} (hd : P.totalDegree < d) : homogeneousComponent d P = 0 := by
  ext α
  rw [coeff_homogeneousComponent, mvCoeff_zero]
  split_ifs with h
  · by_contra hne
    have hle : α.degree ≤ P.totalDegree :=
      Finset.le_sup (f := Finsupp.degree) (MvPolynomial.mem_support_iff.mpr hne)
    omega
  · rfl

lemma sum_homogeneousComponent_of_le {n : ℕ} {P : MvPolynomial (Fin n) ℝ} {D : ℕ}
    (hD : P.totalDegree ≤ D) :
    ∑ d ∈ Finset.range (D + 1), homogeneousComponent d P = P := by
  have hsub : Finset.range (P.totalDegree + 1) ⊆ Finset.range (D + 1) :=
    Finset.range_mono (Nat.succ_le_succ hD)
  have hsum : ∑ d ∈ Finset.range (P.totalDegree + 1), homogeneousComponent d P =
      ∑ d ∈ Finset.range (D + 1), homogeneousComponent d P := by
    refine Finset.sum_subset hsub fun d _ hd => ?_
    rw [Finset.mem_range] at hd
    exact homogeneousComponent_eq_zero_of_totalDegree_lt (by omega)
  rw [← hsum, MvPolynomial.sum_homogeneousComponent]

lemma homogeneousComponent_mul_top {n : ℕ} (A B : MvPolynomial (Fin n) ℝ)
    {dA dB : ℕ} (hA : A.totalDegree ≤ dA) (hB : B.totalDegree ≤ dB) :
    homogeneousComponent (dA + dB) (A * B) =
      homogeneousComponent dA A * homogeneousComponent dB B := by
  conv_lhs =>
    rw [← sum_homogeneousComponent_of_le hA, ← sum_homogeneousComponent_of_le hB,
      Finset.sum_mul]
  simp only [Finset.mul_sum, map_sum]
  rw [Finset.sum_eq_single dA]
  · rw [Finset.sum_eq_single dB]
    · simpa using MvPolynomial.homogeneousComponent_of_mem (m := dA + dB)
        ((homogeneousComponent_isHomogeneous dA A).mul (homogeneousComponent_isHomogeneous dB B))
    · intro b hb hne
      rw [Finset.mem_range] at hb
      have hhom : (homogeneousComponent dA A * homogeneousComponent b B).IsHomogeneous (dA + b) :=
        (homogeneousComponent_isHomogeneous dA A).mul (homogeneousComponent_isHomogeneous b B)
      rw [MvPolynomial.homogeneousComponent_of_mem (m := dA + dB) hhom, ite_eq_right_iff]
      intro heq
      omega
    · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
  · intro a ha hne
    rw [Finset.mem_range] at ha
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [Finset.mem_range] at hb
    have hhom : (homogeneousComponent a A * homogeneousComponent b B).IsHomogeneous (a + b) :=
      (homogeneousComponent_isHomogeneous a A).mul (homogeneousComponent_isHomogeneous b B)
    rw [MvPolynomial.homogeneousComponent_of_mem (m := dA + dB) hhom, ite_eq_right_iff]
    intro heq
    omega
  · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (by omega)))

private lemma degree_eq_of_isHomogeneous_coeff_ne_zero {n d : ℕ}
    {P : MvPolynomial (Fin n) ℝ} (hP : P.IsHomogeneous d) {α : Fin n →₀ ℕ}
    (hα : P.coeff α ≠ 0) : α.degree = d := by
  have hw := hP hα
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hw
  exact hw

lemma eval_zero_of_homogeneous_pos {n d : ℕ} (hd : 1 ≤ d) {P : MvPolynomial (Fin n) ℝ}
    (hP : P.IsHomogeneous d) : MvPolynomial.eval 0 P = 0 := by
  rw [← coeff_zero_eq_eval_zero]
  by_contra hne
  have h0 := hP hne
  simp at h0
  omega

lemma eval_zero_of_low_zero {n : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (h0 : homogeneousComponent 0 P = 0) : MvPolynomial.eval 0 P = 0 := by
  rw [← coeff_zero_eq_eval_zero]
  have hc := congr_arg (fun Q : MvPolynomial (Fin n) ℝ => Q.coeff 0) h0
  simpa [coeff_homogeneousComponent] using hc

lemma eval_zero_pderiv_of_low_zero {n : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (h1 : homogeneousComponent 1 P = 0) (i : Fin n) :
    MvPolynomial.eval 0 (pderiv i P) = 0 := by
  rw [← coeff_single_one_eq_eval_zero_pderiv]
  have hc := congr_arg (fun Q : MvPolynomial (Fin n) ℝ => Q.coeff (Finsupp.single i 1)) h1
  simpa [coeff_homogeneousComponent, Finsupp.degree_single] using hc

lemma eval_zero_hess_eq {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (k l : Fin n) :
    MvPolynomial.eval 0 (pderiv k (pderiv l P)) =
      MvPolynomial.eval 0 (pderiv k (pderiv l (homogeneousComponent 2 P))) := by
  rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero]
  have h1 : homogeneousComponent 0 (pderiv k (pderiv l P)) =
      pderiv k (pderiv l (homogeneousComponent 2 P)) := by
    rw [homogeneousComponent_pderiv, homogeneousComponent_pderiv]
  have hc := congr_arg (fun Q : MvPolynomial (Fin n) ℝ => Q.coeff 0) h1
  simpa [coeff_homogeneousComponent] using hc

lemma eval_zero_hess_radialQuad {n r : ℕ} (h : ℝ) (k l : Fin n) :
    MvPolynomial.eval 0 (pderiv k (pderiv l (C h * radialQuad n r))) =
      if l.val < r ∧ k = l then 2 * h else 0 := by
  rw [MvPolynomial.pderiv_C_mul, pderiv_radialQuad]
  by_cases hl : l.val < r
  · simp only [hl, ↓reduceIte, true_and, MvPolynomial.pderiv_C_mul, pderiv_X, Pi.single_apply]
    by_cases hkl : k = l
    · subst hkl; simp; ring
    · have hlk : l ≠ k := Ne.symm hkl
      simp [hkl, hlk]
  · simp [hl]

/-! #### Finite-dimensional compactness for polynomials of degree `≤ D` -/

/-- Canonical finite set of exponent multi-indices of total degree `≤ D`. -/
def degLeFinset (n D : ℕ) : Finset (Fin n →₀ ℕ) :=
  (Finset.univ.image (fun f : Fin n → Fin (D + 1) =>
    Finsupp.equivFunOnFinite.symm (fun i => (f i).val))).filter (fun α => α.degree ≤ D)

lemma mem_degLeFinset_iff {n D : ℕ} (α : Fin n →₀ ℕ) :
    α ∈ degLeFinset n D ↔ α.degree ≤ D := by
  constructor
  · intro h; exact (Finset.mem_filter.mp h).2
  · intro h
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ?_, h⟩
    have hlt : ∀ i : Fin n, α i < D + 1 := by
      intro i
      have hle : α i ≤ α.degree := by
        rw [Finsupp.degree]
        by_cases hi : i ∈ α.support
        · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
        · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
      omega
    refine ⟨fun i => ⟨α i, hlt i⟩, Finset.mem_univ _, ?_⟩
    ext i
    simp [Finsupp.equivFunOnFinite]

lemma support_subset_degLeFinset {n D : ℕ} {P : MvPolynomial (Fin n) ℝ} (hP : P.totalDegree ≤ D) :
    P.support ⊆ degLeFinset n D := by
  intro α hα
  rw [mem_degLeFinset_iff]
  exact le_trans (Finset.le_sup (f := Finsupp.degree) hα) hP

/-- Grid point in `[0, 1]^n` indexed by `Fin n → Fin (D + 1)`. -/
def gridPt {n D : ℕ} (g : Fin n → Fin (D + 1)) : Fin n → ℝ :=
  fun i => (g i : ℝ) / (D + 1 : ℝ)

lemma norm_gridPt_le_one {n D : ℕ} (g : Fin n → Fin (D + 1)) :
    ‖gridPt g‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [gridPt, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [div_le_one (by positivity)]
  have hlt : (g i).val < D + 1 := (g i).isLt
  exact_mod_cast le_of_lt hlt

lemma eq_zero_of_eval_gridPt_eq_zero :
    ∀ {n D : ℕ} {P : MvPolynomial (Fin n) ℝ},
      P.totalDegree ≤ D → (∀ g : Fin n → Fin (D + 1), MvPolynomial.eval (gridPt g) P = 0) → P = 0
  | 0, D, P, _, hzero => by
      have hC : P = C (P.coeff 0) := by
        ext d; have hd : d = 0 := Subsingleton.elim d 0; subst hd; simp
      have h0 : P.coeff 0 = 0 := by
        have hv := hzero Fin.elim0
        rw [hC, eval_C] at hv
        exact hv
      rw [hC, h0, map_zero]
  | m + 1, D, P, hdeg, hzero => by
      let p : Polynomial (MvPolynomial (Fin m) ℝ) := MvPolynomial.finSuccEquiv ℝ m P
      have hp_deg : p.natDegree ≤ D := by
        refine le_trans ?_ hdeg
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro k hk
        ext β
        rw [MvPolynomial.finSuccEquiv_coeff_coeff, mvCoeff_zero]
        by_contra hne
        have hle : (Finsupp.cons k β).degree ≤ P.totalDegree :=
          Finset.le_sup (f := Finsupp.degree) (MvPolynomial.mem_support_iff.mpr hne)
        have hk_le : k ≤ (Finsupp.cons k β).degree := by
          have : k = (Finsupp.cons k β) 0 := by simp
          rw [this]
          exact Finsupp.le_degree 0 (Finsupp.cons k β)
        omega
      have hcoeff_deg : ∀ k : ℕ, (p.coeff k).totalDegree ≤ D := by
        intro k
        by_cases hk0 : p.coeff k = 0
        · simp [hk0]
        · have hle := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le P k hk0
          change ((MvPolynomial.finSuccEquiv ℝ m P).coeff k).totalDegree ≤ D
          omega
      have hcoeff_zero : ∀ k : ℕ, p.coeff k = 0 := by
        intro k
        refine eq_zero_of_eval_gridPt_eq_zero (hcoeff_deg k) ?_
        intro g'
        let q : Polynomial ℝ := p.map (MvPolynomial.eval (gridPt g'))
        have hq_zero : q = 0 := by
          by_contra hq0
          have hq_deg : q.natDegree ≤ D := le_trans Polynomial.natDegree_map_le hp_deg
          let pts : Finset ℝ := Finset.univ.image (fun t : Fin (D + 1) => (t : ℝ) / (D + 1 : ℝ))
          have hcard_pts : pts.card = D + 1 := by
            rw [Finset.card_image_of_injective]
            · exact Finset.card_fin (D + 1)
            · intro a b hab
              have hD1 : (D + 1 : ℝ) ≠ 0 := by positivity
              have hab' : (a : ℝ) = (b : ℝ) := (div_left_inj₀ hD1).mp hab
              exact Fin.ext (by exact_mod_cast hab')
          have hsub : pts ⊆ q.roots.toFinset := by
            intro x hx
            obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
            rw [Multiset.mem_toFinset, Polynomial.mem_roots hq0]
            have hcons : Fin.cons ((t : ℝ) / (D + 1 : ℝ)) (gridPt g') =
                gridPt (Fin.cons t g') := by
              ext i
              refine Fin.cases rfl (fun _ => rfl) i
            have hev := hzero (Fin.cons t g')
            rw [← hcons, ← eval_finSuccEquiv] at hev
            exact hev
          have hle_card : pts.card ≤ q.roots.toFinset.card := Finset.card_le_card hsub
          have hle_roots : q.roots.toFinset.card ≤ q.natDegree :=
            le_trans (Multiset.toFinset_card_le q.roots) (Polynomial.card_roots' q)
          omega
        have hc : q.coeff k = 0 := by rw [hq_zero, Polynomial.coeff_zero]
        simpa [q, Polynomial.coeff_map] using hc
      have hp0 : p = 0 := by ext k; rw [hcoeff_zero k, Polynomial.coeff_zero]
      exact (MvPolynomial.finSuccEquiv ℝ m).injective (by simpa [p] using hp0)

/-- Reconstruct a polynomial from its coefficient vector on `degLeFinset n D`. -/
def polyOfCoeffs (n D : ℕ) (c : degLeFinset n D → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ α : degLeFinset n D, monomial α.1 (c α)

lemma coeff_polyOfCoeffs {n D : ℕ} (c : degLeFinset n D → ℝ) (α : Fin n →₀ ℕ) :
    (polyOfCoeffs n D c).coeff α =
      if h : α ∈ degLeFinset n D then c ⟨α, h⟩ else 0 := by
  classical
  rw [polyOfCoeffs, coeff_sum]
  by_cases h : α ∈ degLeFinset n D
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨α, h⟩]
    · simp
    · intro β _ hne
      have hne' : β.1 ≠ α := fun heq => hne (Subtype.ext heq)
      simp [coeff_monomial, hne']
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_eq_zero]
    intro β _
    have hne' : β.1 ≠ α := fun heq => h (heq ▸ β.2)
    simp [coeff_monomial, hne']

lemma totalDegree_polyOfCoeffs_le {n D : ℕ} (c : degLeFinset n D → ℝ) :
    (polyOfCoeffs n D c).totalDegree ≤ D := by
  refine totalDegree_le_of_coeff_eq_zero fun α hα => ?_
  have hnot : α ∉ degLeFinset n D := by rw [mem_degLeFinset_iff]; omega
  simp [coeff_polyOfCoeffs, hnot]

lemma polyOfCoeffs_coeff {n D : ℕ} {P : MvPolynomial (Fin n) ℝ} (hP : P.totalDegree ≤ D) :
    polyOfCoeffs n D (fun α => P.coeff α.1) = P := by
  ext α
  rw [coeff_polyOfCoeffs]
  split_ifs with h
  · rfl
  · by_contra hne
    exact h (support_subset_degLeFinset hP (MvPolynomial.mem_support_iff.mpr (Ne.symm hne)))

/-- Linear evaluation map on the finite grid `Fin n → Fin (D + 1)`. -/
def evalGridLM (n D : ℕ) : (degLeFinset n D → ℝ) →ₗ[ℝ] ((Fin n → Fin (D + 1)) → ℝ) where
  toFun c g := MvPolynomial.eval (gridPt g) (polyOfCoeffs n D c)
  map_add' c₁ c₂ := by
    ext g
    simp [polyOfCoeffs, map_sum, Finset.sum_add_distrib, map_add]
  map_smul' r c := by
    ext g
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, polyOfCoeffs, map_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp [eval_monomial, mul_assoc]

lemma evalGridLM_injective (n D : ℕ) : Function.Injective (evalGridLM n D) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  have hP0 : polyOfCoeffs n D c = 0 :=
    eq_zero_of_eval_gridPt_eq_zero (totalDegree_polyOfCoeffs_le c) (fun g => congr_fun hc g)
  ext α
  have h := congr_arg (fun Q : MvPolynomial (Fin n) ℝ => Q.coeff α.1) hP0
  simpa [coeff_polyOfCoeffs, α.2] using h

lemma exists_coeff_bound_of_grid_bound (n D : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : MvPolynomial (Fin n) ℝ, P.totalDegree ≤ D →
      ∀ α : Fin n →₀ ℕ,
        |P.coeff α| ≤ C * ‖fun g : Fin n → Fin (D + 1) => MvPolynomial.eval (gridPt g) P‖ := by
  let e : (degLeFinset n D → ℝ) ≃ₗ[ℝ] LinearMap.range (evalGridLM n D) :=
    LinearEquiv.ofInjective (evalGridLM n D) (evalGridLM_injective n D)
  let eInv : LinearMap.range (evalGridLM n D) →L[ℝ] (degLeFinset n D → ℝ) :=
    e.symm.toLinearMap.toContinuousLinearMap
  refine ⟨‖eInv‖, norm_nonneg eInv, fun P hP α => ?_⟩
  by_cases hα : α ∈ degLeFinset n D
  · let c : degLeFinset n D → ℝ := fun β => P.coeff β.1
    have hPc : polyOfCoeffs n D c = P := polyOfCoeffs_coeff hP
    have hgrid : evalGridLM n D c = fun g => MvPolynomial.eval (gridPt g) P := by
      ext g; simp [evalGridLM, hPc]
    have hnorm : ‖c‖ ≤ ‖eInv‖ * ‖evalGridLM n D c‖ := by
      have he : eInv ⟨evalGridLM n D c, LinearMap.mem_range_self _ c⟩ = c := e.symm_apply_apply c
      calc
        ‖c‖ = ‖eInv ⟨evalGridLM n D c, LinearMap.mem_range_self _ c⟩‖ := by rw [he]
        _ ≤ ‖eInv‖ * ‖(⟨evalGridLM n D c, LinearMap.mem_range_self _ c⟩ :
              LinearMap.range (evalGridLM n D))‖ := eInv.le_opNorm _
        _ = ‖eInv‖ * ‖evalGridLM n D c‖ := rfl
    rw [hgrid] at hnorm
    exact le_trans (norm_le_pi_norm c ⟨α, hα⟩) hnorm
  · have h0 : P.coeff α = 0 := by
      by_contra hne
      exact hα (support_subset_degLeFinset hP (MvPolynomial.mem_support_iff.mpr hne))
    rw [h0, abs_zero]
    positivity

/-- Compactness: every uniformly grid-bounded sequence of polynomials of degree `≤ D` has a
coefficientwise convergent subsequence. -/
lemma exists_subseq_coeff_tendsto {n D : ℕ} (U : ℕ → MvPolynomial (Fin n) ℝ)
    (hdeg : ∀ i, (U i).totalDegree ≤ D)
    (hbdd : ∃ B : ℝ, ∀ i, ∀ g : Fin n → Fin (D + 1), |MvPolynomial.eval (gridPt g) (U i)| ≤ B) :
    ∃ (U_lim : MvPolynomial (Fin n) ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧ U_lim.totalDegree ≤ D ∧
      ∀ α : Fin n →₀ ℕ, Tendsto (fun i => (U (φ i)).coeff α) atTop (𝓝 (U_lim.coeff α)) := by
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨C, hC0, hC⟩ := exists_coeff_bound_of_grid_bound n D
  let B' := max B 0
  have hB'0 : 0 ≤ B' := le_max_right _ _
  let cseq : ℕ → (degLeFinset n D → ℝ) := fun i α => (U i).coeff α.1
  have hmem : ∀ i, cseq i ∈ Metric.closedBall (0 : degLeFinset n D → ℝ) (C * B') := by
    intro i
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (mul_nonneg hC0 hB'0)]
    intro α
    have hgrid_norm : ‖fun g : Fin n → Fin (D + 1) => MvPolynomial.eval (gridPt g) (U i)‖ ≤ B' := by
      rw [pi_norm_le_iff_of_nonneg hB'0]
      intro g
      exact le_trans (hB i g) (le_max_left _ _)
    exact le_trans (hC (U i) (hdeg i) α.1) (mul_le_mul_of_nonneg_left hgrid_norm hC0)
  have hcomp : IsCompact (Metric.closedBall (0 : degLeFinset n D → ℝ) (C * B')) :=
    isCompact_closedBall _ _
  obtain ⟨c_lim, _, φ, hφ_mono, hφ_tend⟩ := hcomp.tendsto_subseq hmem
  refine ⟨polyOfCoeffs n D c_lim, φ, hφ_mono, totalDegree_polyOfCoeffs_le c_lim, fun α => ?_⟩
  by_cases hα : α ∈ degLeFinset n D
  · simp only [coeff_polyOfCoeffs, hα, ↓reduceDIte]
    exact (continuous_apply ⟨α, hα⟩).continuousAt.tendsto.comp hφ_tend
  · simp only [coeff_polyOfCoeffs, hα, ↓reduceDIte]
    have hzero : ∀ i, (U (φ i)).coeff α = 0 := by
      intro i
      by_contra hne
      exact hα (support_subset_degLeFinset (hdeg (φ i)) (MvPolynomial.mem_support_iff.mpr hne))
    simp_rw [hzero]
    exact tendsto_const_nhds

lemma tendsto_coeff_pderiv {n : ℕ} (P : ℕ → MvPolynomial (Fin n) ℝ) (Q : MvPolynomial (Fin n) ℝ)
    (htend : ∀ α, Tendsto (fun i => (P i).coeff α) atTop (𝓝 (Q.coeff α))) (j : Fin n) :
    ∀ α, Tendsto (fun i => (pderiv j (P i)).coeff α) atTop (𝓝 ((pderiv j Q).coeff α)) := by
  intro α
  simp only [coeff_pderiv]
  exact (htend (α + Finsupp.single j 1)).mul tendsto_const_nhds

lemma tendsto_coeff_mul {n : ℕ} (P₁ P₂ : ℕ → MvPolynomial (Fin n) ℝ)
    (Q₁ Q₂ : MvPolynomial (Fin n) ℝ)
    (ht₁ : ∀ α, Tendsto (fun i => (P₁ i).coeff α) atTop (𝓝 (Q₁.coeff α)))
    (ht₂ : ∀ α, Tendsto (fun i => (P₂ i).coeff α) atTop (𝓝 (Q₂.coeff α))) :
    ∀ α, Tendsto (fun i => (P₁ i * P₂ i).coeff α) atTop (𝓝 ((Q₁ * Q₂).coeff α)) := by
  intro α
  simp_rw [MvPolynomial.coeff_mul]
  exact tendsto_finsetSum _ fun p _ => (ht₁ p.1).mul (ht₂ p.2)

lemma tendsto_coeff_pow {n : ℕ} (P : ℕ → MvPolynomial (Fin n) ℝ) (Q : MvPolynomial (Fin n) ℝ)
    (ht : ∀ α, Tendsto (fun i => (P i).coeff α) atTop (𝓝 (Q.coeff α))) :
    ∀ m : ℕ, ∀ α, Tendsto (fun i => (P i ^ m).coeff α) atTop (𝓝 ((Q ^ m).coeff α))
  | 0, α => by simp
  | m + 1, α => by
      simp_rw [pow_succ]
      exact tendsto_coeff_mul (fun i => P i ^ m) P (Q ^ m) Q
        (tendsto_coeff_pow P Q ht m) ht α

lemma tendsto_coeff_gradSq {n : ℕ} (P : ℕ → MvPolynomial (Fin n) ℝ) (Q : MvPolynomial (Fin n) ℝ)
    (ht : ∀ α, Tendsto (fun i => (P i).coeff α) atTop (𝓝 (Q.coeff α))) :
    ∀ α, Tendsto (fun i => (gradSq (P i)).coeff α) atTop (𝓝 ((gradSq Q).coeff α)) := by
  intro α
  simp_rw [gradSq, coeff_sum]
  refine tendsto_finsetSum _ fun j _ => ?_
  simpa [pow_two] using
    tendsto_coeff_mul (fun i => pderiv j (P i)) (fun i => pderiv j (P i))
      (pderiv j Q) (pderiv j Q) (tendsto_coeff_pderiv P Q ht j) (tendsto_coeff_pderiv P Q ht j) α

lemma eq_of_tendsto_coeff {n : ℕ} (P : ℕ → MvPolynomial (Fin n) ℝ)
    (Q₁ Q₂ : MvPolynomial (Fin n) ℝ)
    (h₁ : ∀ α, Tendsto (fun i => (P i).coeff α) atTop (𝓝 (Q₁.coeff α)))
    (h₂ : ∀ α, Tendsto (fun i => (P i).coeff α) atTop (𝓝 (Q₂.coeff α))) :
    Q₁ = Q₂ := by
  ext α
  exact tendsto_nhds_unique (h₁ α) (h₂ α)

end ShiftScaleCompactness

/-! ### Section 4: Blowup Liouville Contradiction -/

section BlowupContradiction

lemma bounded_univariate_poly_const (p : Polynomial ℝ) (B : ℝ)
    (hbdd : ∀ t : ℝ, |p.eval t| ≤ B) : p.natDegree = 0 := by
  by_contra hne
  have hpos : 0 < p.natDegree := Nat.pos_of_ne_zero hne
  have hp0 : p ≠ 0 := fun h => hne (by simp [h])
  have hdeg_pos : 0 < p.degree := by
    rw [Polynomial.degree_eq_natDegree hp0]
    exact Nat.cast_pos.mpr hpos
  let q : Polynomial ℝ := if 0 ≤ p.leadingCoeff then p else -p
  have hq_deg : 0 < q.degree := by
    dsimp [q]
    split_ifs
    · exact hdeg_pos
    · rwa [Polynomial.degree_neg]
  have hq_lc : 0 ≤ q.leadingCoeff := by
    dsimp [q]
    split_ifs with hlc
    · exact hlc
    · rw [Polynomial.leadingCoeff_neg]; linarith
  have hq_bdd : ∀ t : ℝ, q.eval t ≤ B := by
    intro t
    dsimp [q]
    split_ifs
    · exact le_trans (le_abs_self _) (hbdd t)
    · rw [Polynomial.eval_neg]; exact le_trans (neg_le_abs _) (hbdd t)
  obtain ⟨t, ht⟩ :=
    ((q.tendsto_atTop_of_leadingCoeff_nonneg hq_deg hq_lc).eventually_gt_atTop B).exists
  linarith [hq_bdd t]

lemma eval_orthSubst {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (x : Fin m → ℝ)
    (P : MvPolynomial (Fin m) ℝ) :
    MvPolynomial.eval x (orthSubst Q P) = MvPolynomial.eval (Q.mulVec x) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
      simp only [map_mul, hp, orthSubst_X, map_sum, eval_C, eval_X, Matrix.mulVec, dotProduct]

lemma orth_transpose_mul_self_local {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q * Qᵀ = 1) : Qᵀ * Q = 1 := by
  have hQ_unit : IsUnit Q := Matrix.mulVec_surjective_iff_isUnit.mp
    (Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨Qᵀ, hQ⟩)
  obtain ⟨U, hU⟩ := hQ_unit
  have hUT : Qᵀ = ↑U⁻¹ := by
    calc Qᵀ = 1 * Qᵀ := (one_mul _).symm
      _ = (↑U⁻¹ * Q) * Qᵀ := by rw [← hU]; simp
      _ = ↑U⁻¹ * (Q * Qᵀ) := mul_assoc _ _ _
      _ = ↑U⁻¹ := by rw [hQ, mul_one]
  rw [hUT, ← hU]
  simp

lemma orthSubst_radialQuad {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Q * Qᵀ = 1) :
    orthSubst Q (radialQuad r r) = radialQuad r r := by
  have hQT : Qᵀ * Q = 1 := orth_transpose_mul_self_local hQ
  have hsum_Q : ∀ j m : Fin r, (∑ i : Fin r, Q i j * Q i m) = if j = m then 1 else 0 := by
    intro j m
    have h := congr_fun (congr_fun hQT j) m
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
  have hfilter : Finset.univ.filter (fun i : Fin r => i.val < r) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => i.isLt
  simp only [radialQuad, hfilter, map_sum, map_pow, orthSubst_X]
  calc
    ∑ i : Fin r, (∑ j : Fin r, C (Q i j) * X j) ^ 2
        = ∑ i : Fin r, ∑ j : Fin r, ∑ m : Fin r,
            C (Q i j * Q i m) * (X j * X m) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [pow_two, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [map_mul]; ring
    _ = ∑ j : Fin r, ∑ m : Fin r,
          C (∑ i : Fin r, Q i j * Q i m) * (X j * X m) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [map_sum, Finset.sum_mul]
    _ = ∑ j : Fin r, X j ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single j]
          · simp [hsum_Q j j, pow_two]
          · intro m _ hmj
            simp [hsum_Q j m, Ne.symm hmj]
          · intro hm; exact False.elim (hm (Finset.mem_univ j))

lemma orthSubst_radialModel {r k : ℕ} {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Q * Qᵀ = 1) (A : ℝ) :
    orthSubst Q (radialModel r A k) = radialModel r A k := by
  rw [radialModel, map_mul, orthSubst_C, map_pow, orthSubst_radialQuad hQ]

lemma homogeneousComponent_orthSubst {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (P : MvPolynomial (Fin m) ℝ) (d : ℕ) :
    homogeneousComponent d (orthSubst Q P) = orthSubst Q (homogeneousComponent d P) := by
  by_cases hd : d ≤ P.totalDegree
  · conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent P, map_sum, map_sum]
    rw [Finset.sum_eq_single d]
    · simpa using MvPolynomial.homogeneousComponent_of_mem (m := d)
        (isHomogeneous_orthSubst Q (homogeneousComponent_isHomogeneous d P))
    · intro j _ hjd
      have hhom := isHomogeneous_orthSubst Q (homogeneousComponent_isHomogeneous j P)
      have hneq : d ≠ j := Ne.symm hjd
      simp [MvPolynomial.homogeneousComponent_of_mem hhom, hneq]
    · intro hm; exact False.elim (hm (Finset.mem_range.mpr (by omega)))
  · have h0 : homogeneousComponent d P = 0 :=
      homogeneousComponent_eq_zero_of_totalDegree_lt (by omega)
    rw [h0, map_zero]
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent P, map_sum, map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hhom := isHomogeneous_orthSubst Q (homogeneousComponent_isHomogeneous j P)
    have hneq : d ≠ j := by omega
    simp [MvPolynomial.homogeneousComponent_of_mem hhom, hneq]

lemma totalDegree_orthSubst_le {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (P : MvPolynomial (Fin m) ℝ) :
    (orthSubst Q P).totalDegree ≤ P.totalDegree := by
  refine totalDegree_le_of_coeff_eq_zero fun α hα => ?_
  have h0 : homogeneousComponent α.degree (orthSubst Q P) = 0 := by
    rw [homogeneousComponent_orthSubst,
      homogeneousComponent_eq_zero_of_totalDegree_lt hα, map_zero]
  have hc := congr_arg (fun R : MvPolynomial (Fin m) ℝ => R.coeff α) h0
  simpa [coeff_homogeneousComponent] using hc

/-- Householder reflection mapping `e₀` to any given unit vector `v ∈ ℝ^r`. -/
lemma householder_exists {r : ℕ} (hr1 : 1 ≤ r) (v : Fin r → ℝ)
    (hv : ∑ i : Fin r, v i ^ 2 = 1) :
    ∃ Q : Matrix (Fin r) (Fin r) ℝ, Q * Qᵀ = 1 ∧
      Q.mulVec (Pi.single ⟨0, hr1⟩ 1) = v := by
  let e0 : Fin r → ℝ := Pi.single ⟨0, hr1⟩ 1
  by_cases hve : v = e0
  · refine ⟨1, by simp, ?_⟩
    rw [Matrix.one_mulVec, hve]
  · let u : Fin r → ℝ := fun i => e0 i - v i
    have he0_sq : ∑ i : Fin r, e0 i ^ 2 = 1 := by
      rw [Finset.sum_eq_single ⟨0, hr1⟩]
      · simp [e0]
      · intro i _ hi; simp [e0, Pi.single_eq_of_ne hi]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    have hsum_e0v : ∑ i : Fin r, e0 i * v i = v ⟨0, hr1⟩ := by
      rw [Finset.sum_eq_single ⟨0, hr1⟩]
      · simp [e0]
      · intro i _ hi; simp [e0, Pi.single_eq_of_ne hi]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    have hu_sq : ∑ i : Fin r, u i ^ 2 = 2 * (1 - v ⟨0, hr1⟩) := by
      have hexp : ∀ i : Fin r, u i ^ 2 = e0 i ^ 2 - 2 * (e0 i * v i) + v i ^ 2 := by
        intro i; dsimp [u]; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        he0_sq, hv, hsum_e0v]
      ring
    have hu_sq_pos : 0 < ∑ i : Fin r, u i ^ 2 := by
      have hne : ∃ i : Fin r, u i ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hve
        ext i
        have := hall i
        dsimp [u] at this
        linarith
      obtain ⟨i₀, hi₀⟩ := hne
      have hpos_i₀ : 0 < u i₀ ^ 2 := sq_pos_of_ne_zero hi₀
      have hle : u i₀ ^ 2 ≤ ∑ i : Fin r, u i ^ 2 :=
        Finset.single_le_sum (fun i _ => sq_nonneg (u i)) (Finset.mem_univ i₀)
      linarith
    set s : ℝ := ∑ i : Fin r, u i ^ 2
    have hs0 : s ≠ 0 := ne_of_gt hu_sq_pos
    let Q : Matrix (Fin r) (Fin r) ℝ :=
      Matrix.of fun i j => (if i = j then (1 : ℝ) else 0) - (2 / s) * u i * u j
    refine ⟨Q, ?_, ?_⟩
    · ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Q, Matrix.of_apply]
      have hterm : ∀ k : Fin r,
          ((if i = k then (1 : ℝ) else 0) - 2 / s * u i * u k) *
          ((if j = k then (1 : ℝ) else 0) - 2 / s * u j * u k) =
          (if i = k then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0)
          - (if i = k then (1 : ℝ) else 0) * (2 / s * u j * u k)
          - (if j = k then (1 : ℝ) else 0) * (2 / s * u i * u k)
          + (4 / s ^ 2 * u i * u j) * u k ^ 2 := by
        intro k; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h1 : (∑ k : Fin r, (if i = k then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0)) =
          if i = j then 1 else 0 := by
        rw [Finset.sum_eq_single i]
        · by_cases hij : i = j
          · subst hij; simp
          · simp [hij, Ne.symm hij]
        · intro k _ hki; simp [Ne.symm hki]
        · intro hm; exact False.elim (hm (Finset.mem_univ i))
      have h2 : (∑ k : Fin r, (if i = k then (1 : ℝ) else 0) * (2 / s * u j * u k)) =
          2 / s * u j * u i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [Ne.symm hki]
        · intro hm; exact False.elim (hm (Finset.mem_univ i))
      have h3 : (∑ k : Fin r, (if j = k then (1 : ℝ) else 0) * (2 / s * u i * u k)) =
          2 / s * u i * u j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [Ne.symm hkj]
        · intro hm; exact False.elim (hm (Finset.mem_univ j))
      rw [h1, h2, h3]
      change (if i = j then (1 : ℝ) else 0) - 2 / s * u j * u i - 2 / s * u i * u j +
          4 / s ^ 2 * u i * u j * s = if i = j then 1 else 0
      field_simp [hs0]
      ring
    · ext i
      simp only [Matrix.mulVec, dotProduct, Q, Matrix.of_apply]
      rw [Finset.sum_eq_single ⟨0, hr1⟩]
      · have hu0 : u ⟨0, hr1⟩ = 1 - v ⟨0, hr1⟩ := by simp [u, e0]
        have hs_eq : s = 2 * u ⟨0, hr1⟩ := by rw [hu0]; exact hu_sq
        have h1 : (if i = ⟨0, hr1⟩ then (1 : ℝ) else 0) = e0 i := by
          by_cases hi : i = ⟨0, hr1⟩
          · subst hi; simp [e0]
          · simp [e0, hi]
        simp only [e0, Pi.single_eq_same, mul_one] at *
        rw [h1, hs_eq]
        have hu0_ne : u ⟨0, hr1⟩ ≠ 0 := by
          intro hz; rw [hz, mul_zero] at hs_eq; exact hs0 hs_eq
        have hcalc : e0 i - 2 / (2 * u ⟨0, hr1⟩) * u i * u ⟨0, hr1⟩ = e0 i - u i := by
          field_simp [hu0_ne]
        rw [hcalc]
        dsimp [u]
        ring
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))

lemma pderiv_poly_aeval {r : ℕ} (Q : MvPolynomial (Fin r) ℝ) (W : Polynomial ℝ) (i : Fin r) :
    pderiv i (Polynomial.aeval Q W) = Polynomial.aeval Q W.derivative * pderiv i Q := by
  induction W using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [map_add, hp, hq]
      ring
  | monomial m a =>
      rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial]
      have hC : algebraMap ℝ (MvPolynomial (Fin r) ℝ) a = C a := rfl
      rw [hC, MvPolynomial.pderiv_C_mul, LewisContact.pderiv_pow]
      cases m with
      | zero => simp
      | succ m =>
          rw [Nat.add_sub_cancel, Polynomial.aeval_monomial]
          change C a * (C ((m + 1 : ℕ) : ℝ) * Q ^ m * pderiv i Q) =
            C (a * ((m + 1 : ℕ) : ℝ)) * Q ^ m * pderiv i Q
          rw [map_mul]
          ring

/-- Step 4.1: `4 X (W')^2 = (1 + h X)^ℓ - 1` is impossible for `ℓ ≥ 3` and `h > 0`. -/
lemma radial_ode_contradiction {ℓ : ℕ} {h : ℝ} (hℓ : 3 ≤ ℓ) (hh : 0 < h)
    (W : Polynomial ℝ)
    (hode : 4 * Polynomial.X * W.derivative ^ 2 =
      (1 + Polynomial.C h * Polynomial.X) ^ ℓ - 1) :
    False := by
  let ι : ℝ →+* ℂ := Complex.ofRealHom
  let Wc : Polynomial ℂ := W.map ι
  have hodeC : 4 * Polynomial.X * Wc.derivative ^ 2 =
      (1 + Polynomial.C (h : ℂ) * Polynomial.X) ^ ℓ - 1 := by
    have hmap := congr_arg (Polynomial.map ι) hode
    simpa [Wc, ι, Polynomial.derivative_map] using hmap
  let θ : ℝ := 2 * Real.pi / (ℓ : ℝ)
  let ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hℓ_ne : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hζ_pow : ζ ^ ℓ = 1 := by
    dsimp [ζ, θ]
    rw [← Complex.exp_nat_mul]
    have harg : (ℓ : ℂ) * (((2 * Real.pi / (ℓ : ℝ) : ℝ) : ℂ) * Complex.I) =
        2 * Real.pi * Complex.I := by
      push_cast
      field_simp [hℓ_ne]
    rw [harg]
    exact Complex.exp_two_pi_mul_I
  have hζ_ne_one : ζ ≠ 1 := by
    intro h1
    have him := congr_arg Complex.im h1
    rw [Complex.one_im] at him
    have hsin : ζ.im = Real.sin θ := by
      dsimp [ζ]
      rw [Complex.exp_mul_I]
      simp [Complex.sin_ofReal_re, Complex.cos_ofReal_im]
    rw [hsin] at him
    have hθ_pos : 0 < θ := by dsimp [θ]; positivity
    have hθ_lt : θ < Real.pi := by
      dsimp [θ]
      rw [div_lt_iff₀ hℓ_pos]
      have hℓ3 : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      nlinarith [Real.pi_pos]
    exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt) him
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hh)
  let s₀ : ℂ := (ζ - 1) / (h : ℂ)
  have hs₀_ne : s₀ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hζ_ne_one) hhC
  have h1hs₀ : 1 + (h : ℂ) * s₀ = ζ := by
    dsimp [s₀]
    field_simp [hhC]
    ring
  have hQ0 : Wc.derivative.eval s₀ = 0 := by
    have hev := congr_arg (Polynomial.eval s₀) hodeC
    simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_C,
      h1hs₀, hζ_pow, sub_self] at hev
    have hsq : Wc.derivative.eval s₀ ^ 2 = 0 := by
      have h4s : (4 : ℂ) * s₀ ≠ 0 := mul_ne_zero (by norm_num) hs₀_ne
      exact (mul_eq_zero.mp hev).resolve_left h4s
    exact sq_eq_zero_iff.mp hsq
  have hderiv := congr_arg Polynomial.derivative hodeC
  have hderiv_ev := congr_arg (Polynomial.eval s₀) hderiv
  have hlhs0 : (4 * Polynomial.X * Wc.derivative ^ 2).derivative.eval s₀ = 0 := by
    simp only [Polynomial.derivative_mul, Polynomial.derivative_ofNat, zero_mul,
      Polynomial.derivative_X, mul_one, zero_add, Polynomial.derivative_pow,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow,
      Polynomial.eval_X, hQ0]
    ring
  have hrhs_ne : (((1 + Polynomial.C (h : ℂ) * Polynomial.X) ^ ℓ - 1).derivative).eval s₀ ≠ 0 := by
    have hrhs_eq : (((1 + Polynomial.C (h : ℂ) * Polynomial.X) ^ ℓ - 1).derivative).eval s₀ =
        (ℓ : ℂ) * ζ ^ (ℓ - 1) * (h : ℂ) := by
      simp only [Polynomial.derivative_sub, Polynomial.derivative_one, sub_zero,
        Polynomial.derivative_pow, Polynomial.derivative_add, Polynomial.derivative_mul,
        Polynomial.derivative_C, zero_mul, Polynomial.derivative_X, mul_one, zero_add,
        Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X, h1hs₀]
    rw [hrhs_eq]
    exact mul_ne_zero (mul_ne_zero hℓ_ne (pow_ne_zero _ (Complex.exp_ne_zero _))) hhC
  exact hrhs_ne (hderiv_ev.symm.trans hlhs0)

/-- Full blowup Liouville contradiction: no polynomial `U ∈ ℝ[x₁,…,xₙ]` satisfies the blowup
gradient-length equation and top homogeneous radial model for `k ≥ 2`, `c < 0`, `h > 0`. -/
theorem blowup_poly_contradiction {n r k : ℕ}
    (hr1 : 1 ≤ r) (hrn : r < n) (hk : 2 ≤ k)
    {c h : ℝ} (hc : c < 0) (hh : 0 < h)
    {U : MvPolynomial (Fin n) ℝ}
    (hU0 : U.coeff 0 = 0)
    (hU_deg : U.totalDegree ≤ 2 * k)
    (hU_top : homogeneousComponent (2 * k) U = radialModel r (c / (2 * k : ℝ)) k)
    (hU_grad : gradSq U = (1 + C h * radialQuad n r) ^ (2 * k - 1)) :
    False := by
  have hr : r ≤ n := le_of_lt hrn
  set ℓ : ℕ := 2 * k - 1
  -- Step 1: `pderiv (castY r j) (pderiv i U) = 0` for all `i : Fin n` and `j : Fin (n - r)`.
  have hmixed_zero : ∀ (i : Fin n) (j : Fin (n - r)),
      pderiv (castY r j) (pderiv i U) = 0 := by
    intro i j
    refine eval_eq_zero_of_forall fun x => ?_
    let e_j : Fin n → ℝ := Pi.single (castY r j) 1
    let p_line : Polynomial ℝ :=
      MvPolynomial.aeval (fun m : Fin n => Polynomial.C (x m) + Polynomial.C (e_j m) * Polynomial.X)
        (pderiv i U)
    have hp_eval : ∀ t : ℝ, p_line.eval t = MvPolynomial.eval (x + t • e_j) (pderiv i U) := by
      intro t
      dsimp [p_line]
      induction (pderiv i U) using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq =>
          simp only [map_add, Polynomial.eval_add, hp, hq]
      | mul_X p m hp =>
          rw [map_mul, map_mul, Polynomial.eval_mul, hp, MvPolynomial.aeval_X, eval_X,
            Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
            Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
    -- `p_line` is bounded on `ℝ` since `(pderiv i U)^2 ≤ gradSq U = (1 + h |z|^2)^ℓ` is constant in `y`.
    have hrad_const : ∀ t : ℝ,
        MvPolynomial.eval (x + t • e_j) (radialQuad n r) = MvPolynomial.eval x (radialQuad n r) := by
      intro t
      simp only [radialQuad, map_sum, map_pow, eval_X]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmlt : m.val < r := (Finset.mem_filter.mp hm).2
      have hmne : m ≠ castY r j := by
        intro heq; rw [heq] at hmlt; dsimp [castY] at hmlt; omega
      simp [e_j, Pi.single_eq_of_ne hmne]
    let M_bd : ℝ := (1 + h * MvPolynomial.eval x (radialQuad n r)) ^ ℓ
    have hsq_le : ∀ t : ℝ, (p_line.eval t) ^ 2 ≤ M_bd := by
      intro t
      rw [hp_eval t]
      have hle_sum : MvPolynomial.eval (x + t • e_j) (pderiv i U) ^ 2 ≤
          MvPolynomial.eval (x + t • e_j) (gradSq U) := by
        rw [gradSq, map_sum]
        simpa [map_pow] using Finset.single_le_sum
          (f := fun m : Fin n => MvPolynomial.eval (x + t • e_j) (pderiv m U) ^ 2)
          (fun m _ => sq_nonneg _) (Finset.mem_univ i)
      rw [hU_grad, map_pow, map_add, map_one, map_mul, eval_C, hrad_const t] at hle_sum
      exact hle_sum
    have hM_bdd : ∀ t : ℝ, |p_line.eval t| ≤ Real.sqrt (max M_bd 0) := by
      intro t
      have h1 : |p_line.eval t| ^ 2 ≤ max M_bd 0 := by
        rw [sq_abs]; exact le_trans (hsq_le t) (le_max_left _ _)
      exact Real.le_sqrt_of_sq_le h1
    have hdeg0 : p_line.natDegree = 0 := bounded_univariate_poly_const p_line _ hM_bdd
    have hconst : ∀ t : ℝ, p_line.eval t = p_line.eval 0 := by
      intro t
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.eval_C, Polynomial.eval_C]
    have hderiv0 : HasDerivAt (fun t : ℝ => MvPolynomial.eval (x + t • e_j) (pderiv i U)) 0 0 := by
      have hfun : (fun t : ℝ => MvPolynomial.eval (x + t • e_j) (pderiv i U)) =
          fun _ => p_line.eval 0 := by
        funext t; rw [← hp_eval t, hconst t]
      rw [hfun]
      exact hasDerivAt_const 0 _
    have hderiv_line := hasDerivAt_eval_line (pderiv i U) x e_j 0
    have heq_d := hderiv_line.unique hderiv0
    rw [zero_smul, add_zero] at heq_d
    rw [Finset.sum_eq_single (castY r j)] at heq_d
    · simpa [e_j] using heq_d
    · intro m _ hm; simp [e_j, Pi.single_eq_of_ne hm]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  -- Step 2: Decompose `U = embedZ V + ∑ j, C (b₀ j) * X (castY r j)`.
  let b₀ : Fin (n - r) → ℝ := fun j => U.coeff (Finsupp.single (castY r j) 1)
  let projPoly : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin r) ℝ :=
    MvPolynomial.aeval (fun i : Fin n => if h : i.val < r then X ⟨i.val, h⟩ else 0)
  let V : MvPolynomial (Fin r) ℝ := projPoly U
  let embedZ : MvPolynomial (Fin r) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
    MvPolynomial.rename (castZ hr)
  have hcastZ_inj : Function.Injective (castZ hr) :=
    fun _ _ hab => Fin.ext (congrArg (Fin.val : Fin n → ℕ) hab)
  have hcoeff_U_deg_ge2 : ∀ (α : Fin n →₀ ℕ) (j : Fin (n - r)),
      1 ≤ α (castY r j) → 2 ≤ α.degree → U.coeff α = 0 := by
    intro α j hαj hdeg2
    -- Either `α (castY r j) ≥ 2` or `∃ i ≠ castY r j, 1 ≤ α i`.
    have hex_i : ∃ i : Fin n, Finsupp.single (castY r j) 1 + Finsupp.single i 1 ≤ α := by
      by_cases h2 : 2 ≤ α (castY r j)
      · refine ⟨castY r j, ?_⟩
        intro m
        rw [Finsupp.add_apply]
        by_cases hm : m = castY r j
        · subst hm; simp; omega
        · simp [Ne.symm hm]
      · have h1 : α (castY r j) = 1 := by omega
        have hex : ∃ i : Fin n, i ≠ castY r j ∧ 1 ≤ α i := by
          by_contra hall
          push Not at hall
          have hle1 : α.degree ≤ 1 := by
            rw [Finsupp.degree]
            calc
              α.sum (fun _ e => e) = ∑ m ∈ α.support, α m := rfl
              _ ≤ ∑ m : Fin n, α m :=
                  Finset.sum_le_sum_of_subset (Finset.subset_univ _)
              _ = α (castY r j) := by
                  rw [Finset.sum_eq_single (castY r j)]
                  · intro m _ hm
                    have := hall m hm
                    omega
                  · intro hm; exact False.elim (hm (Finset.mem_univ _))
              _ = 1 := h1
          omega
        obtain ⟨i, hi_ne, hi_ge⟩ := hex
        refine ⟨i, ?_⟩
        intro m
        rw [Finsupp.add_apply]
        by_cases hmj : m = castY r j
        · subst hmj
          simp [hi_ne]
          omega
        · by_cases hmi : m = i
          · subst hmi
            simp [Ne.symm hmj]
            omega
          · simp [Ne.symm hmj, Ne.symm hmi]
    obtain ⟨i, hle⟩ := hex_i
    let β : Fin n →₀ ℕ := α - (Finsupp.single (castY r j) 1 + Finsupp.single i 1)
    have hadd : β + Finsupp.single (castY r j) 1 + Finsupp.single i 1 = α := by
      rw [add_assoc]
      exact tsub_add_cancel_of_le hle
    have h0 := congr_arg (fun P : MvPolynomial (Fin n) ℝ => P.coeff β) (hmixed_zero i j)
    rw [mvCoeff_zero, coeff_pderiv, coeff_pderiv, hadd] at h0
    have hpos1 : ((β (castY r j) : ℝ) + 1) ≠ 0 := by positivity
    have hpos2 : ((((β + Finsupp.single (castY r j) 1 : Fin n →₀ ℕ) i : ℕ) : ℝ) + 1) ≠ 0 := by
      positivity
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hpos1)).resolve_right hpos2
  -- Prove `U = embedZ V + ∑ j, C (b₀ j) * X (castY r j)` by checking coefficients.
  have hU_decomp : U = embedZ V + ∑ j : Fin (n - r), C (b₀ j) * X (castY r j) := by
    ext α
    by_cases hy : ∃ j : Fin (n - r), 1 ≤ α (castY r j)
    · obtain ⟨j₀, hj₀⟩ := hy
      have hembed0 : (embedZ V).coeff α = 0 := by
        have hV : ∀ Q : MvPolynomial (Fin r) ℝ, (embedZ Q).coeff α = 0 := by
          intro Q
          induction Q using MvPolynomial.induction_on' with
          | add p q hp hq => simp [map_add, hp, hq]
          | monomial β a =>
              rw [show embedZ (monomial β a) = monomial (Finsupp.mapDomain (castZ hr) β) a from
                MvPolynomial.rename_monomial _ _ _, coeff_monomial]
              have hne : Finsupp.mapDomain (castZ hr) β ≠ α := by
                intro heq
                have hval := Finsupp.ext_iff.mp heq (castY r j₀)
                have hmap0 : Finsupp.mapDomain (castZ hr) β (castY r j₀) = 0 := by
                  rw [Finsupp.mapDomain_of_notMem_range]
                  rintro ⟨i, hi⟩
                  have : i.val = r + j₀.val := congrArg (Fin.val : Fin n → ℕ) hi
                  omega
                omega
              simp [hne]
        exact hV V
      rw [mvCoeff_add, hembed0, zero_add, coeff_sum]
      by_cases hdeg1 : α.degree ≤ 1
      · have hα_eq : α = Finsupp.single (castY r j₀) 1 := by
          have h1 : α (castY r j₀) = 1 := by
            have hle : α (castY r j₀) ≤ α.degree := Finsupp.le_degree (castY r j₀) α
            omega
          ext m
          by_cases hm : m = castY r j₀
          · subst hm; simp [h1]
          · simp only [Finsupp.single_apply, Ne.symm hm, ↓reduceIte]
            by_contra hm0
            have hsum_ge : α (castY r j₀) + α m ≤ α.degree := by
              rw [Finsupp.degree]
              have hsub : ({castY r j₀, m} : Finset (Fin n)) ⊆ α.support := by
                intro k hk
                rw [Finset.mem_insert, Finset.mem_singleton] at hk
                rcases hk with rfl | rfl <;> rw [Finsupp.mem_support_iff] <;> omega
              calc
                α (castY r j₀) + α m = ∑ k ∈ ({castY r j₀, m} : Finset (Fin n)), α k := by
                    rw [Finset.sum_pair (Ne.symm hm)]
                _ ≤ ∑ k ∈ α.support, α k := Finset.sum_le_sum_of_subset hsub
            omega
        rw [hα_eq, Finset.sum_eq_single j₀]
        · rw [coeff_C_mul, MvPolynomial.coeff_X]; simp [b₀]
        · intro j _ hj
          have hne : Finsupp.single (castY r j) 1 ≠ Finsupp.single (castY r j₀) 1 := by
            intro heq
            have h1 := Finsupp.ext_iff.mp heq (castY r j₀)
            have hne_idx : castY r j ≠ castY r j₀ := by
              intro hidx; apply hj; ext
              have := congrArg (Fin.val : Fin n → ℕ) hidx; dsimp [castY] at this; omega
            simp [hne_idx] at h1
          simp [coeff_C_mul, MvPolynomial.coeff_X, hne]
        · intro hm; exact False.elim (hm (Finset.mem_univ j₀))
      · have hUα : U.coeff α = 0 := hcoeff_U_deg_ge2 α j₀ hj₀ (by omega)
        rw [hUα]
        symm
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : Finsupp.single (castY r j) 1 ≠ α := by
          intro heq
          have : α.degree = 1 := by rw [← heq, Finsupp.degree_single]
          omega
        simp [coeff_C_mul, MvPolynomial.coeff_X, hne]
    · push Not at hy
      have hy0 : ∀ j : Fin (n - r), α (castY r j) = 0 := fun j => by have := hy j; omega
      have hlin0 : (∑ j : Fin (n - r), C (b₀ j) * X (castY r j)).coeff α = 0 := by
        rw [coeff_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : Finsupp.single (castY r j) 1 ≠ α := by
          intro heq
          have h1 := Finsupp.ext_iff.mp heq (castY r j)
          rw [Finsupp.single_eq_same, hy0 j] at h1
          omega
        simp [coeff_C_mul, MvPolynomial.coeff_X, hne]
      rw [mvCoeff_add, hlin0, add_zero]
      have hsame : ∀ P : MvPolynomial (Fin n) ℝ,
          (embedZ (projPoly P)).coeff α = P.coeff α := by
        intro P
        induction P using MvPolynomial.induction_on' with
        | add p q hp hq => simp [map_add, hp, hq]
        | monomial β a =>
            by_cases hβy : ∃ j : Fin (n - r), 1 ≤ β (castY r j)
            · obtain ⟨j, hj⟩ := hβy
              have hproj0 : projPoly (monomial β a) = 0 := by
                rw [monomial_eq, map_mul, map_finsuppProd]
                simp_rw [map_pow]
                have hfac0 : (β.prod fun i e => projPoly (X i) ^ e) = 0 := by
                  rw [Finsupp.prod]
                  refine Finset.prod_eq_zero (i := castY r j)
                    (Finsupp.mem_support_iff.mpr (by omega)) ?_
                  have hnot : ¬ (castY r j).val < r := by dsimp [castY]; omega
                  simp [projPoly, hnot, zero_pow (by omega : β (castY r j) ≠ 0)]
                rw [hfac0, mul_zero]
              have hβα : β ≠ α := by
                intro heq; have := hy0 j; rw [← heq] at this; omega
              simp [hproj0, coeff_monomial, hβα]
            · push Not at hβy
              have hβ_eq : embedZ (projPoly (monomial β a)) = monomial β a := by
                rw [monomial_eq, map_mul, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
                  MvPolynomial.rename_C, map_finsuppProd, map_finsuppProd]
                simp_rw [map_pow]
                congr 1
                refine Finsupp.prod_congr fun i hi => ?_
                have hilt : i.val < r := by
                  by_contra hge
                  have := hβy ⟨i.val - r, by omega⟩
                  have heq : castY r ⟨i.val - r, by omega⟩ = i := by
                    ext; dsimp [castY]; omega
                  rw [heq] at this
                  have hi0 : β i ≠ 0 := Finsupp.mem_support_iff.mp hi
                  omega
                simp [projPoly, embedZ, hilt, castZ]
              rw [hβ_eq]
      exact (hsame U).symm
  -- Extract properties of `V`!
  have hV0 : V.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero]
    have hv : MvPolynomial.eval (0 : Fin r → ℝ) V = MvPolynomial.eval (0 : Fin n → ℝ) U := by
      have h1 : ∀ P : MvPolynomial (Fin n) ℝ,
          MvPolynomial.eval (0 : Fin r → ℝ) (projPoly P) = MvPolynomial.eval (0 : Fin n → ℝ) P := by
        intro P
        induction P using MvPolynomial.induction_on with
        | C a => simp [projPoly]
        | add p q hp hq => simp only [map_add, hp, hq]
        | mul_X p i hp =>
            simp only [map_mul, hp, projPoly, MvPolynomial.aeval_X, eval_X, Pi.zero_apply]
            split_ifs <;> simp
      exact h1 U
    rw [hv, ← coeff_zero_eq_eval_zero, hU0]
  have hV_deg : V.totalDegree ≤ 2 * k := by
    have hmon : ∀ (α : Fin n →₀ ℕ) (a : ℝ),
        (projPoly (monomial α a)).totalDegree ≤ α.degree := by
      intro α a
      induction α using Finsupp.induction with
      | zero =>
          rw [monomial_zero', MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
            MvPolynomial.totalDegree_C]
          exact Nat.zero_le _
      | single_add i e β hi he ih =>
          have hmul : monomial (Finsupp.single i e + β) a = monomial β a * X i ^ e := by
            rw [add_comm, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
          rw [hmul, map_mul, map_pow]
          have hx : (projPoly (X i)).totalDegree ≤ 1 := by
            simp only [projPoly, MvPolynomial.aeval_X]
            split_ifs
            · simp [MvPolynomial.totalDegree_X]
            · simp
          have hpow : (projPoly (X i) ^ e).totalDegree ≤ e :=
            le_trans (MvPolynomial.totalDegree_pow _ _) (by simpa using Nat.mul_le_mul_left e hx)
          have hdeg_add : (Finsupp.single i e + β).degree = e + β.degree := by
            rw [map_add, Finsupp.degree_single]
          rw [hdeg_add]
          exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
    have hle : (projPoly U).totalDegree ≤ U.totalDegree := by
      conv_lhs => rw [U.as_sum, map_sum]
      refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun α hα => ?_)
      exact le_trans (hmon α (U.coeff α)) (Finset.le_sup (f := Finsupp.degree) hα)
    exact le_trans hle hU_deg
  have hproj_embed : ∀ Q : MvPolynomial (Fin r) ℝ, projPoly (embedZ Q) = Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp [projPoly, embedZ]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
        simp only [map_mul, hp, embedZ, rename_X, projPoly, MvPolynomial.aeval_X, castZ,
          i.isLt, ↓reduceDIte]
  have hproj_rad : projPoly (radialQuad n r) = radialQuad r r := by
    rw [radialQuad, radialQuad, map_sum]
    have hfilter : Finset.univ.filter (fun i : Fin r => i.val < r) = Finset.univ :=
      Finset.filter_true_of_mem fun i _ => i.isLt
    rw [hfilter]
    refine Finset.sum_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin r))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin r → ℕ) h))
      (fun j _ => ⟨castZ hr j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
      (fun i hi => by
        have hilt : i.val < r := (Finset.mem_filter.mp hi).2
        simp [projPoly, hilt])
  have hV_top : homogeneousComponent (2 * k) V = radialModel r (c / (2 * k : ℝ)) k := by
    have hproj_hom : ∀ (d : ℕ) (P : MvPolynomial (Fin n) ℝ),
        homogeneousComponent d (projPoly P) = projPoly (homogeneousComponent d P) := by
      intro d P
      have hterm : ∀ (j : ℕ) (Q : MvPolynomial (Fin n) ℝ),
          Q.IsHomogeneous j → (projPoly Q).IsHomogeneous j := by
        intro j Q hQ
        have hg : ∀ i : Fin n, (projPoly (X i)).IsHomogeneous 1 := by
          intro i
          simp only [projPoly, MvPolynomial.aeval_X]
          split_ifs
          · exact MvPolynomial.isHomogeneous_X ℝ _
          · exact MvPolynomial.isHomogeneous_zero (Fin r) ℝ 1
        simpa [projPoly, one_mul] using hQ.aeval _ hg
      by_cases hd : d ≤ P.totalDegree
      · conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent P, map_sum, map_sum]
        rw [Finset.sum_eq_single d]
        · simpa using MvPolynomial.homogeneousComponent_of_mem (m := d)
            (hterm d _ (homogeneousComponent_isHomogeneous d P))
        · intro j _ hjd
          have hneq : d ≠ j := Ne.symm hjd
          simp [MvPolynomial.homogeneousComponent_of_mem
            (hterm j _ (homogeneousComponent_isHomogeneous j P)), hneq]
        · intro hm; exact False.elim (hm (Finset.mem_range.mpr (by omega)))
      · have h0 : homogeneousComponent d P = 0 :=
          homogeneousComponent_eq_zero_of_totalDegree_lt (by omega)
        rw [h0, map_zero]
        conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent P, map_sum, map_sum]
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_range] at hj
        have hneq : d ≠ j := by omega
        simp [MvPolynomial.homogeneousComponent_of_mem
          (hterm j _ (homogeneousComponent_isHomogeneous j P)), hneq]
    rw [hproj_hom (2 * k) U, hU_top, radialModel, radialModel, map_mul, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, map_pow, hproj_rad]
  -- Compute `gradSq V + C B = (1 + C h * radialQuad r r)^ℓ`.
  set B : ℝ := ∑ j : Fin (n - r), b₀ j ^ 2
  have hV_grad : gradSq V + C B = (1 + C h * radialQuad r r) ^ ℓ := by
    have hp_Z : ∀ i : Fin r, pderiv (castZ hr i) U = embedZ (pderiv i V) := by
      intro i
      rw [hU_decomp, map_add, map_sum]
      have hlin : ∑ j : Fin (n - r), pderiv (castZ hr i) (C (b₀ j) * X (castY r j)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [MvPolynomial.pderiv_C_mul, pderiv_X, Pi.single_eq_of_ne, mul_zero]
        intro heq; have := congrArg (Fin.val : Fin n → ℕ) heq; dsimp [castZ, castY] at this; omega
      rw [hlin, add_zero]
      have hp_emb : ∀ Q : MvPolynomial (Fin r) ℝ,
          pderiv (castZ hr i) (embedZ Q) = embedZ (pderiv i Q) := by
        intro Q
        induction Q using MvPolynomial.induction_on with
        | C a => simp [embedZ]
        | add p q hp hq => simp only [map_add, hp, hq]
        | mul_X p m hp =>
            simp only [map_mul, embedZ, rename_X, pderiv_mul, pderiv_X, Pi.single_apply,
              map_add, hp]
            have hiff : castZ hr m = castZ hr i ↔ m = i := hcastZ_inj.eq_iff
            split_ifs with h1 h2 h2
            · simp
            · exact False.elim (h2 (hiff.mp h1))
            · exact False.elim (h1 (hiff.mpr h2))
            · simp
      exact hp_emb V
    have hp_Y : ∀ j : Fin (n - r), pderiv (castY r j) U = C (b₀ j) := by
      intro j
      rw [hU_decomp, map_add, map_sum]
      have hemb0 : pderiv (castY r j) (embedZ V) = 0 := by
        have h0 : ∀ Q : MvPolynomial (Fin r) ℝ, pderiv (castY r j) (embedZ Q) = 0 := by
          intro Q
          induction Q using MvPolynomial.induction_on with
          | C a => simp [embedZ]
          | add p q hp hq => simp only [map_add, hp, hq, add_zero]
          | mul_X p m hp =>
              have hne : castZ hr m ≠ castY r j := by
                intro heq; have := congrArg (Fin.val : Fin n → ℕ) heq
                dsimp [castZ, castY] at this; omega
              simp [map_mul, embedZ, pderiv_X, Pi.single_eq_of_ne hne, hp]
        exact h0 V
      rw [hemb0, zero_add, Finset.sum_eq_single j]
      · rw [MvPolynomial.pderiv_C_mul, pderiv_X, Pi.single_eq_same, mul_one]
      · intro m _ hm
        have hne : castY r m ≠ castY r j := by
          intro heq; apply hm; ext
          have := congrArg (Fin.val : Fin n → ℕ) heq; dsimp [castY] at this; omega
        rw [MvPolynomial.pderiv_C_mul, pderiv_X, Pi.single_eq_of_ne hne, mul_zero]
      · intro hm; exact False.elim (hm (Finset.mem_univ j))
    have hgrad_U_split : gradSq U = embedZ (gradSq V) + C B := by
      rw [gradSq, sum_fin_split hr]
      congr 1
      · simp_rw [hp_Z]
        rw [gradSq, map_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [map_pow]
      · simp_rw [hp_Y, ← map_pow, ← map_sum]
        rfl
    have happ := congr_arg projPoly hU_grad
    rw [hgrad_U_split, map_add, hproj_embed, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      map_pow, map_add, map_one, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      hproj_rad] at happ
    exact happ
  -- Step 3: `V` is `O(r)`-invariant!
  have hV_orth : ∀ Q : Matrix (Fin r) (Fin r) ℝ, Q * Qᵀ = 1 → orthSubst Q V = V := by
    intro Q hQ
    let V' : MvPolynomial (Fin r) ℝ := orthSubst Q V
    have hV'_grad : gradSq V' = gradSq V := by
      have h1 : gradSq V' + C B = (1 + C h * radialQuad r r) ^ ℓ := by
        rw [gradSq_orthSubst hQ]
        have h2 := congr_arg (orthSubst Q) hV_grad
        simpa [map_add, orthSubst_C, map_pow, map_mul, orthSubst_radialQuad hQ] using h2
      have hsub := congr_arg (fun P => P - C B) (h1.trans hV_grad.symm)
      simpa using hsub
    have hV'_deg : V'.totalDegree ≤ 2 * k := le_trans (totalDegree_orthSubst_le Q V) hV_deg
    have hV'_top : homogeneousComponent (2 * k) V' = radialModel r (c / (2 * k : ℝ)) k := by
      rw [homogeneousComponent_orthSubst, hV_top, orthSubst_radialModel hQ]
    have hV'0 : V'.coeff 0 = 0 := by
      rw [coeff_zero_eq_eval_zero, eval_orthSubst, Matrix.mulVec_zero,
        ← coeff_zero_eq_eval_zero, hV0]
    let S : MvPolynomial (Fin r) ℝ := V + V'
    let D : MvPolynomial (Fin r) ℝ := V - V'
    have hSD_zero : gradDir S D = 0 := by
      have hterm : ∀ i : Fin r,
          pderiv i S * pderiv i D = pderiv i V ^ 2 - pderiv i V' ^ 2 := by
        intro i; dsimp [S, D]; rw [map_add, map_sub]; ring
      simp only [gradDir, hterm, Finset.sum_sub_distrib]
      change gradSq V - gradSq V' = 0
      rw [hV'_grad, sub_self]
    by_contra hne_VV'
    have hD_ne : D ≠ 0 := sub_ne_zero.mpr (Ne.symm hne_VV')
    set j : ℕ := D.totalDegree
    have hj_pos : 1 ≤ j := by
      by_contra hj0
      have hdeg0 : D.totalDegree = 0 := by omega
      have hDC : D = C (D.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hdeg0
      have hD0 : D.coeff 0 = 0 := by dsimp [D]; rw [hV0, hV'0, sub_self]
      apply hD_ne
      rw [hDC, hD0, map_zero]
    let Qj : MvPolynomial (Fin r) ℝ := homogeneousComponent j D
    have hQj_ne : Qj ≠ 0 := by
      intro h0
      have hsupp : D.support.Nonempty := MvPolynomial.support_nonempty.mpr hD_ne
      obtain ⟨α, hα, hαdeg⟩ := Finset.exists_mem_eq_sup D.support hsupp Finsupp.degree
      have hc := congr_arg (fun P : MvPolynomial (Fin r) ℝ => P.coeff α) h0
      have hα_j : α.degree = j := hαdeg.symm
      dsimp [Qj] at hc
      rw [coeff_homogeneousComponent] at hc
      simp only [hα_j, ↓reduceIte] at hc
      exact (MvPolynomial.mem_support_iff.mp hα) hc
    have hS_deg : S.totalDegree ≤ 2 * k := le_trans (MvPolynomial.totalDegree_add _ _) (max_le hV_deg hV'_deg)
    have hS_top : homogeneousComponent (2 * k) S = radialModel r (c / (k : ℝ)) k := by
      dsimp [S]
      rw [map_add, hV_top, hV'_top]
      simp only [radialModel]
      rw [← add_mul, ← map_add]
      congr 2
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hk_ne]
      ring
    have htop_gradDir : homogeneousComponent (2 * k - 1 + (j - 1)) (gradDir S D) =
        gradDir (homogeneousComponent (2 * k) S) Qj := by
      rw [gradDir, gradDir, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hpS : (pderiv i S).totalDegree ≤ 2 * k - 1 :=
        le_trans (totalDegree_pderiv_le_sub i S) (Nat.sub_le_sub_right hS_deg 1)
      have hpD : (pderiv i D).totalDegree ≤ j - 1 := totalDegree_pderiv_le_sub i D
      rw [homogeneousComponent_mul_top _ _ hpS hpD, homogeneousComponent_pderiv,
        homogeneousComponent_pderiv]
      have h2k : 2 * k - 1 + 1 = 2 * k := by omega
      have hj1 : j - 1 + 1 = j := by omega
      rw [h2k, hj1]
    have heuler_zero : C (2 * c * (j : ℝ)) * (radialQuad r r) ^ (k - 1) * Qj = 0 := by
      have h0 : gradDir (homogeneousComponent (2 * k) S) Qj = 0 := by
        rw [← htop_gradDir, hSD_zero, map_zero]
      rw [hS_top, gradDir] at h0
      have hp_rad : ∀ i : Fin r,
          pderiv i (radialModel r (c / (k : ℝ)) k) =
            C (2 * c) * (radialQuad r r) ^ (k - 1) * X i := by
        intro i
        simp only [pderiv_radialModel, i.isLt, ↓reduceIte]
        congr 2
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hk_ne]
      simp_rw [hp_rad] at h0
      have hfact : ∑ i : Fin r, C (2 * c) * radialQuad r r ^ (k - 1) * X i * pderiv i Qj =
          C (2 * c) * radialQuad r r ^ (k - 1) * ∑ i : Fin r, X i * pderiv i Qj := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hfact, euler_homogeneous Qj (homogeneousComponent_isHomogeneous j D)] at h0
      calc
        C (2 * c * (j : ℝ)) * radialQuad r r ^ (k - 1) * Qj
            = C (2 * c) * radialQuad r r ^ (k - 1) * (C (j : ℝ) * Qj) := by
              rw [map_mul]; ring
        _ = 0 := h0
    have hcoeff_ne : C (2 * c * (j : ℝ)) ≠ (0 : MvPolynomial (Fin r) ℝ) := by
      rw [ne_eq, C_eq_zero]
      have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact mul_ne_zero (mul_ne_zero two_ne_zero (ne_of_lt hc)) hj_ne
    have hrad_ne : (radialQuad r r : MvPolynomial (Fin r) ℝ) ≠ 0 := by
      intro h0
      have hev := congr_arg (MvPolynomial.eval (fun _ : Fin r => (1 : ℝ))) h0
      simp [radialQuad] at hev
      omega
    exact mul_ne_zero (mul_ne_zero hcoeff_ne (pow_ne_zero (k - 1) hrad_ne)) hQj_ne heuler_zero
  -- Step 4: Express `V = Polynomial.aeval (radialQuad r r) W` via Householder reflections.
  let e0 : Fin r → ℝ := Pi.single ⟨0, hr1⟩ 1
  let P_line : Polynomial ℝ :=
    MvPolynomial.aeval (fun i : Fin r => if i.val = 0 then Polynomial.X else 0) V
  have hP_eval : ∀ t : ℝ, P_line.eval t = MvPolynomial.eval (t • e0) V := by
    intro t
    have h1 : ∀ Q : MvPolynomial (Fin r) ℝ,
        (MvPolynomial.aeval (fun i : Fin r => if i.val = 0 then Polynomial.X else 0) Q).eval t =
          MvPolynomial.eval (t • e0) Q := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p i hp =>
          rw [map_mul, map_mul, Polynomial.eval_mul, hp, MvPolynomial.aeval_X, eval_X,
            Pi.smul_apply, smul_eq_mul]
          by_cases hi : i.val = 0
          · have hi0 : i = ⟨0, hr1⟩ := Fin.ext hi
            subst hi0
            simp [e0]
          · have hi0 : i ≠ ⟨0, hr1⟩ := fun h => hi (congrArg (Fin.val : Fin r → ℕ) h)
            simp [e0, hi, Pi.single_eq_of_ne hi0]
    exact h1 V
  have hP_even : ∀ t : ℝ, P_line.eval (-t) = P_line.eval t := by
    intro t
    rw [hP_eval (-t), hP_eval t]
    have hneg : (-t) • e0 = (-1 : Matrix (Fin r) (Fin r) ℝ).mulVec (t • e0) := by
      ext i; simp [Matrix.neg_mulVec, Matrix.one_mulVec]
    rw [hneg, ← eval_orthSubst (-1), hV_orth (-1) (by simp)]
  have hP_odd_zero : ∀ m : ℕ, Odd m → P_line.coeff m = 0 := by
    have hcomp_eq : P_line.comp (-Polynomial.X) = P_line := by
      apply Polynomial.funext
      intro t
      rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, hP_even t]
    intro m hm
    have hc := congr_arg (fun p : Polynomial ℝ => p.coeff m) hcomp_eq
    have hcoeff_neg : (P_line.comp (-Polynomial.X)).coeff m = (-1 : ℝ) ^ m * P_line.coeff m := by
      rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff]
      have hterm_eq : ∀ k : ℕ,
          (Polynomial.C (P_line.coeff k) * (-Polynomial.X) ^ k).coeff m =
            if m = k then P_line.coeff k * (-1 : ℝ) ^ k else 0 := by
        intro k
        have hneg_pow : Polynomial.C (P_line.coeff k) * (-Polynomial.X : Polynomial ℝ) ^ k =
            Polynomial.C (P_line.coeff k * (-1 : ℝ) ^ k) * Polynomial.X ^ k := by
          rw [neg_eq_neg_one_mul, mul_pow, map_mul, map_pow, map_neg, map_one]
          ring
        rw [hneg_pow, Polynomial.coeff_C_mul_X_pow]
      simp_rw [hterm_eq]
      by_cases hmem : m ∈ P_line.support
      · rw [Finset.sum_eq_single m]
        · simp [mul_comm]
        · intro k _ hkm; simp [Ne.symm hkm]
        · intro hnot; exact False.elim (hnot hmem)
      · have h0 : P_line.coeff m = 0 := Polynomial.notMem_support_iff.mp hmem
        rw [h0, mul_zero, Finset.sum_eq_zero]
        intro k hk
        have hkm : m ≠ k := fun h => hmem (h ▸ hk)
        simp [hkm]
    rw [hcoeff_neg, hm.neg_one_pow] at hc
    linarith
  let W : Polynomial ℝ :=
    ∑ m ∈ Finset.range (P_line.natDegree + 1), Polynomial.monomial m (P_line.coeff (2 * m))
  have hW_eval : ∀ t : ℝ, W.eval (t ^ 2) = P_line.eval t := by
    intro t
    have hcomp : W.comp (Polynomial.X ^ 2) = P_line := by
      ext d
      rw [Polynomial.comp_eq_sum_left]
      have hW_coeff : ∀ m : ℕ, W.coeff m = P_line.coeff (2 * m) := by
        intro m
        dsimp [W]
        rw [Polynomial.finsetSum_coeff]
        by_cases hm : m < P_line.natDegree + 1
        · rw [Finset.sum_eq_single m]
          · simp
          · intro k _ hkm; simp [Polynomial.coeff_monomial, hkm]
          · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hm))
        · rw [Finset.sum_eq_zero]
          · symm; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          · intro k hk
            rw [Finset.mem_range] at hk
            have hkm : k ≠ m := by omega
            rw [Polynomial.coeff_monomial]
            simp [hkm]
      rw [Polynomial.sum_def, Polynomial.finsetSum_coeff]
      rcases Nat.even_or_odd d with ⟨m, rfl⟩ | hodd
      · rw [Finset.sum_eq_single m]
        · have h2m : m + m = 2 * m := by omega
          simp [← pow_mul, mul_comm 2 m, hW_coeff m, h2m]
        · intro k _ hkm
          have hne : m + m ≠ 2 * k := by omega
          simp [← pow_mul, hne]
        · intro hnot
          have h0 : W.coeff m = 0 := Polynomial.notMem_support_iff.mp hnot
          simp [h0]
      · rw [hP_odd_zero d hodd]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hne : d ≠ 2 * k := by
          intro h2k; obtain ⟨m, hm⟩ := hodd; omega
        simp [← pow_mul, hne]
    have := congr_arg (Polynomial.eval t) hcomp
    simpa [Polynomial.eval_comp] using this
  have hV_eq_W : V = Polynomial.aeval (radialQuad r r) W := by
    refine sub_eq_zero.mp (eval_eq_zero_of_forall fun z => ?_)
    rw [map_sub, sub_eq_zero]
    have hrad_z : MvPolynomial.eval z (radialQuad r r) = ∑ i : Fin r, z i ^ 2 := by
      simp [radialQuad]
    have haeval_z : MvPolynomial.eval z (Polynomial.aeval (radialQuad r r) W) =
        W.eval (∑ i : Fin r, z i ^ 2) := by
      rw [← hrad_z]
      induction W using Polynomial.induction_on' with
      | add p q hp hq => simp [map_add, hp, hq]
      | monomial m a => simp [Polynomial.aeval_monomial]
    rw [haeval_z]
    by_cases hz : z = 0
    · subst hz
      have h0sum : (∑ i : Fin r, (0 : Fin r → ℝ) i ^ 2) = 0 := by simp
      rw [h0sum]
      simpa [zero_pow (by decide : 2 ≠ 0)] using (hP_eval 0).symm.trans (hW_eval 0).symm
    · have hsum_pos : 0 < ∑ i : Fin r, z i ^ 2 := by
        have hex : ∃ i : Fin r, z i ≠ 0 := by
          by_contra hall; push Not at hall; exact hz (funext hall)
        obtain ⟨i₀, hi₀⟩ := hex
        exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
          (Finset.single_le_sum (fun i _ => sq_nonneg (z i)) (Finset.mem_univ i₀))
      set t : ℝ := Real.sqrt (∑ i : Fin r, z i ^ 2)
      have ht_pos : 0 < t := Real.sqrt_pos.mpr hsum_pos
      have ht_sq : t ^ 2 = ∑ i : Fin r, z i ^ 2 := Real.sq_sqrt (le_of_lt hsum_pos)
      let v : Fin r → ℝ := t⁻¹ • z
      have hv : ∑ i : Fin r, v i ^ 2 = 1 := by
        have hterm : ∀ i : Fin r, v i ^ 2 = (t ^ 2)⁻¹ * z i ^ 2 := by
          intro i; dsimp [v]; ring
        simp_rw [hterm, ← Finset.mul_sum, ← ht_sq]
        field_simp [ne_of_gt ht_pos]
      obtain ⟨Q, hQ, hQv⟩ := householder_exists hr1 v hv
      have hQz : Q.mulVec (t • e0) = z := by
        rw [Matrix.mulVec_smul, hQv]
        ext i; dsimp [v]; field_simp [ne_of_gt ht_pos]
      calc
        MvPolynomial.eval z V = MvPolynomial.eval (Q.mulVec (t • e0)) V := by rw [hQz]
        _ = MvPolynomial.eval (t • e0) (orthSubst Q V) := (eval_orthSubst Q (t • e0) V).symm
        _ = MvPolynomial.eval (t • e0) V := by rw [hV_orth Q hQ]
        _ = P_line.eval t := (hP_eval t).symm
        _ = W.eval (t ^ 2) := (hW_eval t).symm
        _ = W.eval (∑ i : Fin r, z i ^ 2) := by rw [ht_sq]
  -- Step 5: Compute `gradSq V`, deduce `B = 1` and `4 X W'^2 = (1 + h X)^ℓ - 1`, contradict!
  have hgradV_eq : gradSq V =
      Polynomial.aeval (radialQuad r r) (4 * Polynomial.X * W.derivative ^ 2) := by
    rw [hV_eq_W, gradSq]
    have hterm : ∀ i : Fin r,
        pderiv i (Polynomial.aeval (radialQuad r r : MvPolynomial (Fin r) ℝ) W) ^ 2 =
          (C (4 : ℝ) : MvPolynomial (Fin r) ℝ) *
            (Polynomial.aeval (radialQuad r r : MvPolynomial (Fin r) ℝ) W.derivative) ^ 2 *
            X i ^ 2 := by
      intro i
      simp only [pderiv_poly_aeval, pderiv_radialQuad, i.isLt, ↓reduceIte]
      have h4 : (C (4 : ℝ) : MvPolynomial (Fin r) ℝ) = C (2 : ℝ) ^ 2 := by rw [← map_pow]; norm_num
      rw [h4]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hrad_sum : (∑ i : Fin r, X i ^ 2 : MvPolynomial (Fin r) ℝ) = radialQuad r r := by
      simp [radialQuad]
    rw [hrad_sum]
    simp only [map_mul, map_ofNat, Polynomial.aeval_X, map_pow]
    ring
  have hB1 : B = 1 := by
    have hev := congr_arg (MvPolynomial.eval (0 : Fin r → ℝ)) hV_grad
    rw [hgradV_eq] at hev
    have hrad0 : MvPolynomial.eval (0 : Fin r → ℝ) (radialQuad r r) = 0 := by
      simp [radialQuad]
    have hlhs0 : MvPolynomial.eval (0 : Fin r → ℝ)
        (Polynomial.aeval (radialQuad r r) (4 * Polynomial.X * W.derivative ^ 2)) = 0 := by
      rw [map_mul, map_mul, map_mul, map_mul, Polynomial.aeval_X, hrad0, mul_zero, zero_mul]
    rw [map_add, eval_C, hlhs0, zero_add, map_pow, map_add, map_one, map_mul, eval_C,
      hrad0, mul_zero, add_zero, one_pow] at hev
    exact hev
  have hode_mv : Polynomial.aeval (radialQuad r r : MvPolynomial (Fin r) ℝ)
      (4 * Polynomial.X * W.derivative ^ 2) =
      Polynomial.aeval (radialQuad r r : MvPolynomial (Fin r) ℝ)
        ((1 + Polynomial.C h * Polynomial.X) ^ ℓ - 1) := by
    have h1 : gradSq V = (1 + C h * radialQuad r r) ^ ℓ - 1 := by
      have := congr_arg (fun P => P - C B) hV_grad
      simpa [hB1] using this
    rw [← hgradV_eq, h1]
    simp [Polynomial.aeval_X, MvPolynomial.algebraMap_eq]
  have hode : 4 * Polynomial.X * W.derivative ^ 2 =
      (1 + Polynomial.C h * Polynomial.X) ^ ℓ - 1 := by
    set diff : Polynomial ℝ :=
      4 * Polynomial.X * W.derivative ^ 2 - ((1 + Polynomial.C h * Polynomial.X) ^ ℓ - 1)
    suffices hdiff : diff = 0 from sub_eq_zero.mp hdiff
    by_contra hne
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆ (diff.roots.toFinset : Set ℝ) := by
      intro s hs
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
      let t : ℝ := Real.sqrt s
      have ht2 : t ^ 2 = s := Real.sq_sqrt (le_of_lt hs.1)
      have hrad_te0 : MvPolynomial.eval (t • e0) (radialQuad r r) = s := by
        have hfilter : Finset.univ.filter (fun i : Fin r => i.val < r) = Finset.univ :=
          Finset.filter_true_of_mem fun i _ => i.isLt
        simp only [radialQuad, hfilter, map_sum, map_pow, eval_X]
        rw [Finset.sum_eq_single ⟨0, hr1⟩]
        · simp [e0, ht2]
        · intro i _ hi; simp [e0, Pi.single_eq_of_ne hi]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      have haeval_eval : ∀ p : Polynomial ℝ,
          MvPolynomial.eval (t • e0) (Polynomial.aeval (radialQuad r r) p) = p.eval s := by
        intro p
        induction p using Polynomial.induction_on' with
        | add a b ha hb => simp [map_add, ha, hb]
        | monomial m a =>
            simp [Polynomial.aeval_monomial, hrad_te0]
      have hev := congr_arg (MvPolynomial.eval (t • e0)) hode_mv
      rw [haeval_eval, haeval_eval] at hev
      dsimp [diff]
      rw [Polynomial.IsRoot.def, Polynomial.eval_sub, hev, sub_self]
    exact (Set.Ioo_infinite zero_lt_one).not_finite ((diff.roots.toFinset.finite_toSet).subset hsub)
  exact radial_ode_contradiction (by omega) hh W hode

end BlowupContradiction

/-! ### Section 5: Part 1 — Isolated Maximum (`r = n`) and Smooth Local Graph (`1 ≤ r < n`) -/

section SmoothLocalGraph

/-- Trivial `r = n` case: `0` is an isolated zero of `L` (and hence an isolated local maximum). -/
theorem lemma_isolated_max_of_r_eq_n {n : ℕ} (hn : 1 ≤ n)
    {L : MvPolynomial (Fin n) ℝ} {h : ℝ} (hh : 0 < h)
    (hL_low : ∀ j < 2, homogeneousComponent j L = 0)
    (hL_lead : homogeneousComponent 2 L = C h * radialQuad n n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Metric.ball (0 : Fin n → ℝ) δ,
      MvPolynomial.eval x L = 0 ↔ x = 0 := by
  let R : MvPolynomial (Fin n) ℝ := L - C h * radialQuad n n
  have hR_deg : ∀ α ∈ R.support, 3 ≤ α.degree := by
    intro α hα
    by_contra hlt
    have hle2 : α.degree ≤ 2 := by omega
    have hzero : R.coeff α = 0 := by
      rcases Nat.lt_or_eq_of_le hle2 with hlt2 | heq2
      · have hL0 := congr_arg (fun P : MvPolynomial (Fin n) ℝ => P.coeff α) (hL_low α.degree hlt2)
        simp only [mvCoeff_zero, coeff_homogeneousComponent, ↓reduceIte] at hL0
        have hQ0 : (C h * radialQuad n n).coeff α = 0 := by
          have hhom : (C h * radialQuad n n : MvPolynomial (Fin n) ℝ).IsHomogeneous 2 := by
            refine MvPolynomial.IsHomogeneous.C_mul ?_ h
            apply MvPolynomial.IsHomogeneous.sum
            intro i _
            simpa [pow_two] using
              (MvPolynomial.isHomogeneous_X ℝ i).mul (MvPolynomial.isHomogeneous_X ℝ i)
          by_contra hne
          have : α.degree = 2 := degree_eq_of_isHomogeneous_coeff_ne_zero hhom hne
          omega
        dsimp [R]; rw [hL0, hQ0, sub_self]
      · have hL2 := congr_arg (fun P : MvPolynomial (Fin n) ℝ => P.coeff α) hL_lead
        simp only [coeff_homogeneousComponent, heq2, ↓reduceIte] at hL2
        dsimp [R]; rw [hL2, sub_self]
    exact (MvPolynomial.mem_support_iff.mp hα) hzero
  set C_R : ℝ := ∑ α ∈ R.support, |R.coeff α|
  have hCR_nonneg : 0 ≤ C_R := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hR_bound : ∀ x : Fin n → ℝ, ‖x‖ ≤ 1 → |MvPolynomial.eval x R| ≤ C_R * ‖x‖ ^ 3 := by
    intro x hx1
    conv_lhs => rw [R.as_sum, map_sum]
    calc
      |∑ α ∈ R.support, MvPolynomial.eval x (monomial α (R.coeff α))|
          ≤ ∑ α ∈ R.support, |MvPolynomial.eval x (monomial α (R.coeff α))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ α ∈ R.support, |R.coeff α| * ‖x‖ ^ 3 := by
            refine Finset.sum_le_sum fun α hα => ?_
            rw [eval_monomial, abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hprod : |α.prod fun i e => x i ^ e| ≤ ‖x‖ ^ α.degree := by
              rw [Finsupp.prod, Finset.abs_prod, Finsupp.degree]
              calc
                ∏ i ∈ α.support, |x i ^ α i|
                    = ∏ i ∈ α.support, |x i| ^ α i := by
                      refine Finset.prod_congr rfl fun i _ => abs_pow _ _
                _ ≤ ∏ i ∈ α.support, ‖x‖ ^ α i := by
                      refine Finset.prod_le_prod₀ (fun i _ => pow_nonneg (abs_nonneg (x i)) (α i))
                        fun i _ => pow_le_pow_left₀ (abs_nonneg (x i)) (norm_le_pi_norm x i) (α i)
                _ = ‖x‖ ^ ∑ i ∈ α.support, α i := Finset.prod_pow_eq_pow_sum _ _ _
            exact le_trans hprod (pow_le_pow_of_le_one (norm_nonneg x) hx1 (hR_deg α hα))
      _ = C_R * ‖x‖ ^ 3 := (Finset.sum_mul _ _ _).symm
  let δ : ℝ := min 1 (h / (C_R + 1))
  have hδ : 0 < δ := lt_min one_pos (div_pos hh (by linarith))
  refine ⟨δ, hδ, fun x hx => ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hx
  constructor
  · intro hLx
    by_contra hx0
    have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hnx1 : ‖x‖ ≤ 1 := le_of_lt (lt_of_lt_of_le hx (min_le_left _ _))
    have hnx_h : ‖x‖ < h / (C_R + 1) := lt_of_lt_of_le hx (min_le_right _ _)
    have hquad_ge : h * ‖x‖ ^ 2 ≤ MvPolynomial.eval x (C h * radialQuad n n) := by
      have hfilter : Finset.univ.filter (fun i : Fin n => i.val < n) = Finset.univ :=
        Finset.filter_true_of_mem fun i _ => i.isLt
      simp only [map_mul, eval_C, radialQuad, hfilter, map_sum, map_pow, eval_X]
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hh)
      have hex : ∃ i : Fin n, ‖x‖ = |x i| := by
        have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun j : Fin n => ‖x j‖₊)
        refine ⟨i, ?_⟩
        rw [Pi.norm_def]
        exact congrArg NNReal.toReal hi
      obtain ⟨i₀, hi₀⟩ := hex
      rw [hi₀, sq_abs]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i₀)
    have hL_split : MvPolynomial.eval x L =
        MvPolynomial.eval x (C h * radialQuad n n) + MvPolynomial.eval x R := by
      dsimp [R]; rw [map_sub]; ring
    have hR_le := hR_bound x hnx1
    have hL_pos : 0 < MvPolynomial.eval x L := by
      have h1 : - (C_R * ‖x‖ ^ 3) ≤ MvPolynomial.eval x R := neg_le_of_abs_le hR_le
      have h2 : C_R * ‖x‖ < h := by
        have h3 : ‖x‖ * (C_R + 1) < h := (lt_div_iff₀ (by linarith)).mp hnx_h
        nlinarith
      nlinarith [sq_pos_of_pos hnx_pos]
    linarith
  · intro hx0
    subst hx0
    exact eval_zero_of_low_zero (hL_low 0 (by omega))

/-- Helper 1 for `lemma_smooth_local_graph`: along any sequence `y_m → 0` with
`δ_m = √(L(φ(y_m), y_m)) > 0`, we have `∇L(φ(y_m), y_m) = o(δ_m)`. -/
private lemma smooth_graph_gradL_o_delta {n r : ℕ} (hr : r ≤ n)
    {L : MvPolynomial (Fin n) ℝ} {h : ℝ}
    (hL_nonneg : ∀ x : Fin n → ℝ, 0 ≤ MvPolynomial.eval x L)
    (hLhess0 : ∀ k₁ l₁ : Fin n,
      MvPolynomial.eval 0 (pderiv k₁ (pderiv l₁ L)) =
        if l₁.val < r ∧ k₁ = l₁ then 2 * h else 0)
    {φ : (Fin (n - r) → ℝ) → (Fin r → ℝ)}
    (hφ0 : φ 0 = 0)
    (hφ_strict : HasStrictFDerivAt φ (0 : (Fin (n - r) → ℝ) →L[ℝ] (Fin r → ℝ)) 0)
    {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hφ_cdAt_ρ : ∀ y ∈ Metric.ball (0 : Fin (n - r) → ℝ) ρ, ContDiffAt ℝ ⊤ φ y)
    (hφ_gradZ_ρ : ∀ y ∈ Metric.ball (0 : Fin (n - r) → ℝ) ρ, ∀ i : Fin r,
      MvPolynomial.eval (combineZY hr (φ y) y) (pderiv (castZ hr i) L) = 0)
    {y_seq : ℕ → Fin (n - r) → ℝ}
    (hy_in_ρ : ∀ m, y_seq m ∈ Metric.ball (0 : Fin (n - r) → ℝ) ρ)
    (hy_tend : Tendsto y_seq atTop (𝓝 (0 : Fin (n - r) → ℝ)))
    (hδ_pos : ∀ m, 0 < Real.sqrt (MvPolynomial.eval (combineZY hr (φ (y_seq m)) (y_seq m)) L))
    (hδ_tend0 : Tendsto (fun m => Real.sqrt (MvPolynomial.eval (combineZY hr (φ (y_seq m)) (y_seq m)) L))
      atTop (𝓝 0)) :
    ∀ m_idx : Fin n,
      Tendsto (fun m =>
        MvPolynomial.eval (combineZY hr (φ (y_seq m)) (y_seq m)) (pderiv m_idx L) /
          Real.sqrt (MvPolynomial.eval (combineZY hr (φ (y_seq m)) (y_seq m)) L))
        atTop (𝓝 0) := by
  have htop_ne0 : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  let ψ : (Fin (n - r) → ℝ) → ℝ := fun y => MvPolynomial.eval (combineZY hr (φ y) y) L
  let gY : Fin (n - r) → (Fin (n - r) → ℝ) → ℝ :=
    fun j y => MvPolynomial.eval (combineZY hr (φ y) y) (pderiv (castY r j) L)
  let Gψ : (Fin (n - r) → ℝ) → ((Fin (n - r) → ℝ) →L[ℝ] ℝ) :=
    fun y => ∑ j : Fin (n - r), gY j y •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n - r) => ℝ) j
  let δ_seq : ℕ → ℝ := fun m => Real.sqrt (ψ (y_seq m))
  have hψ_nonneg : ∀ y, 0 ≤ ψ y := fun y => hL_nonneg _
  have hδ_sq : ∀ m, δ_seq m ^ 2 = ψ (y_seq m) := fun m => Real.sq_sqrt (hψ_nonneg (y_seq m))
  have hgraph_cdAt : ∀ y ∈ Metric.ball (0 : Fin (n - r) → ℝ) ρ,
      ContDiffAt ℝ ⊤ (fun y' => combineZY hr (φ y') y') y := by
    intro y hy
    have hpair : ContDiffAt ℝ ⊤ (fun y' => (y', φ y')) y := contDiffAt_id.prodMk (hφ_cdAt_ρ y hy)
    exact (splitEquiv hr).contDiff.contDiffAt.comp y hpair
  have hψ_hasFDeriv : ∀ y ∈ Metric.ball (0 : Fin (n - r) → ℝ) ρ,
      HasFDerivAt ψ (Gψ y) y := by
    intro y hy
    have hφy : DifferentiableAt ℝ φ y := (hφ_cdAt_ρ y hy).differentiableAt htop_ne0
    have hpair : HasFDerivAt (fun y' => (y', φ y'))
        ((ContinuousLinearMap.id ℝ (Fin (n - r) → ℝ)).prod (fderiv ℝ φ y)) y :=
      (hasFDerivAt_id y).prodMk hφy.hasFDerivAt
    have hcomb : HasFDerivAt (fun y' => combineZY hr (φ y') y')
        ((splitEquiv hr).toContinuousLinearMap ∘L
          ((ContinuousLinearMap.id ℝ _).prod (fderiv ℝ φ y))) y :=
      (splitEquiv hr).hasFDerivAt.comp y hpair
    have hcomp : HasFDerivAt ψ
        ((∑ m : Fin n, MvPolynomial.eval (combineZY hr (φ y) y) (pderiv m L) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) m) ∘L
          ((splitEquiv hr).toContinuousLinearMap ∘L
            ((ContinuousLinearMap.id ℝ _).prod (fderiv ℝ φ y)))) y :=
      HasFDerivAt.comp (f := fun y' => combineZY hr (φ y') y') y
        (hasFDerivAt_eval L (combineZY hr (φ y) y)) hcomb
    have hder : Gψ y =
        (∑ m : Fin n, MvPolynomial.eval (combineZY hr (φ y) y) (pderiv m L) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) m) ∘L
          ((splitEquiv hr).toContinuousLinearMap ∘L
            ((ContinuousLinearMap.id ℝ _).prod (fderiv ℝ φ y))) := by
      ext v
      simp only [Gψ, FunLike.coe_sum, Finset.sum_apply,
        smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe, splitEquiv_apply]
      rw [sum_fin_split hr]
      have hZ0 : (∑ i : Fin r,
          MvPolynomial.eval (combineZY hr (φ y) y) (pderiv (castZ hr i) L) *
            combineZY hr (fderiv ℝ φ y v) v (castZ hr i)) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hφ_gradZ_ρ y hy i, zero_mul]
      rw [hZ0, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [combineZY_castY]
    rw [hder]
    exact hcomp
  have hGψ_cdAt : ∀ y ∈ Metric.ball (0 : Fin (n - r) → ℝ) ρ, ContDiffAt ℝ ⊤ Gψ y := by
    intro y hy
    have hgY_cd : ∀ j : Fin (n - r), ContDiffAt ℝ ⊤ (gY j) y := fun j =>
      (contDiff_eval (pderiv (castY r j) L)).contDiffAt.comp y (hgraph_cdAt y hy)
    refine ContDiffAt.sum fun j _ => ?_
    exact (hgY_cd j).smul contDiffAt_const
  have hGψ_fderiv0 : fderiv ℝ Gψ 0 = 0 := by
    have hgY_deriv0 : ∀ j : Fin (n - r),
        HasFDerivAt (gY j) (0 : (Fin (n - r) → ℝ) →L[ℝ] ℝ) 0 := by
      intro j
      have hpair : HasFDerivAt (fun y' => (y', φ y'))
          ((ContinuousLinearMap.id ℝ (Fin (n - r) → ℝ)).prod (0 : _ →L[ℝ] _)) 0 :=
        (hasFDerivAt_id 0).prodMk hφ_strict.hasFDerivAt
      have hcomb : HasFDerivAt (fun y' => combineZY hr (φ y') y')
          ((splitEquiv hr).toContinuousLinearMap ∘L
            ((ContinuousLinearMap.id ℝ _).prod 0)) 0 :=
        (splitEquiv hr).hasFDerivAt.comp 0 hpair
      have hcomp : HasFDerivAt (gY j)
          ((∑ m : Fin n, MvPolynomial.eval (combineZY hr (φ 0) 0)
              (pderiv m (pderiv (castY r j) L)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) m) ∘L
            ((splitEquiv hr).toContinuousLinearMap ∘L
              ((ContinuousLinearMap.id ℝ _).prod 0))) 0 :=
        HasFDerivAt.comp (f := fun y' => combineZY hr (φ y') y') (0 : Fin (n - r) → ℝ)
          (hasFDerivAt_eval (pderiv (castY r j) L) (combineZY hr (φ 0) 0)) hcomb
      have hder : (0 : (Fin (n - r) → ℝ) →L[ℝ] ℝ) =
          (∑ m : Fin n, MvPolynomial.eval (combineZY hr (φ 0) 0)
              (pderiv m (pderiv (castY r j) L)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) m) ∘L
            ((splitEquiv hr).toContinuousLinearMap ∘L
              ((ContinuousLinearMap.id ℝ _).prod 0)) := by
        ext v
        simp only [zero_apply, ContinuousLinearMap.comp_apply,
          FunLike.coe_sum, Finset.sum_apply, smul_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe, splitEquiv_apply,
          hφ0, combineZY_zero]
        symm
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [hLhess0 m (castY r j)]
        have hnot : ¬ (castY r j).val < r := by dsimp [castY]; omega
        simp [hnot]
      rw [hder]
      exact hcomp
    have hG_deriv : HasFDerivAt Gψ
        (0 : (Fin (n - r) → ℝ) →L[ℝ] ((Fin (n - r) → ℝ) →L[ℝ] ℝ)) 0 := by
      have hsum : HasFDerivAt Gψ
          (∑ j : Fin (n - r),
            (0 : (Fin (n - r) → ℝ) →L[ℝ] ℝ).smulRight
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n - r) => ℝ) j)) 0 :=
        HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
          (hgY_deriv0 j).smul_const
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n - r) => ℝ) j)
      simpa using hsum
    exact hG_deriv.fderiv
  intro m_idx
  by_cases hm_lt : m_idx.val < r
  · change Tendsto (fun m => MvPolynomial.eval (combineZY hr (φ (y_seq m)) (y_seq m)) (pderiv m_idx L) /
        δ_seq m) atTop (𝓝 0)
    have hzero : ∀ m, MvPolynomial.eval (combineZY hr (φ (y_seq m)) (y_seq m)) (pderiv m_idx L) /
        δ_seq m = 0 := by
      intro m
      have heq : m_idx = castZ hr ⟨m_idx.val, hm_lt⟩ := rfl
      rw [heq, hφ_gradZ_ρ (y_seq m) (hy_in_ρ m) ⟨m_idx.val, hm_lt⟩, zero_div]
    simp_rw [hzero]
    exact tendsto_const_nhds
  · let j : Fin (n - r) := ⟨m_idx.val - r, by omega⟩
    have hm_eq : m_idx = castY r j := by ext; dsimp [castY, j]; omega
    rw [hm_eq, Metric.tendsto_atTop]
    intro η hη
    let T : ℝ := 4 / η
    let ε : ℝ := η / (4 * T)
    have hT_pos : 0 < T := by positivity
    have hε_pos : 0 < ε := by positivity
    have hDG_cont : ContinuousAt (fderiv ℝ Gψ) 0 :=
      (hGψ_cdAt 0 (Metric.mem_ball_self hρ_pos)).continuousAt_fderiv htop_ne0
    have hDG_ev : ∀ᶠ z in 𝓝 (0 : Fin (n - r) → ℝ), ‖fderiv ℝ Gψ z‖ ≤ ε := by
      have hball_ev := hDG_cont.eventually (Metric.closedBall_mem_nhds (fderiv ℝ Gψ 0) hε_pos)
      filter_upwards [hball_ev] with z hz
      rw [hGψ_fderiv0] at hz
      have h1 : dist (fderiv ℝ Gψ z) 0 = ‖fderiv ℝ Gψ z - 0‖ :=
        @dist_eq_norm ((Fin (n - r) → ℝ) →L[ℝ] ((Fin (n - r) → ℝ) →L[ℝ] ℝ)) _ (fderiv ℝ Gψ z) 0
      have h2 : fderiv ℝ Gψ z - 0 = fderiv ℝ Gψ z := by
        apply ContinuousLinearMap.ext; intro x
        apply ContinuousLinearMap.ext; intro v
        simp
      rw [h2] at h1
      rw [← h1]
      exact hz
    obtain ⟨ρ_ε, hρε_pos, hρε_spec⟩ := Metric.eventually_nhds_iff.mp hDG_ev
    let ρ' : ℝ := min ρ ρ_ε
    have hρ'_pos : 0 < ρ' := lt_min hρ_pos hρε_pos
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hy_tend) (ρ' / 2) (by linarith)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hδ_tend0) (ρ' / (2 * T)) (by positivity)
    refine ⟨max N₁ N₂, fun m hm => ?_⟩
    rw [dist_zero_right, Real.norm_eq_abs]
    have hy_half : ‖y_seq m‖ < ρ' / 2 := by
      simpa [dist_zero_right] using hN₁ m (le_trans (le_max_left _ _) hm)
    have hδ_half : T * δ_seq m < ρ' / 2 := by
      have h1 : |δ_seq m| < ρ' / (2 * T) := by
        simpa [dist_zero_right, Real.norm_eq_abs] using hN₂ m (le_trans (le_max_right _ _) hm)
      rw [abs_of_pos (hδ_pos m)] at h1
      have h2 : δ_seq m * (2 * T) < ρ' := (lt_div_iff₀ (by positivity)).mp h1
      linarith
    let sgn : ℝ := if 0 ≤ gY j (y_seq m) then 1 else -1
    let w : Fin (n - r) → ℝ := (-(T * δ_seq m * sgn)) • Pi.single j 1
    have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
    have hsgn_mul : gY j (y_seq m) * sgn = |gY j (y_seq m)| := by
      dsimp [sgn]
      split_ifs with hge
      · rw [mul_one, abs_of_nonneg hge]
      · rw [mul_neg_one, abs_of_neg (lt_of_not_ge hge)]
    have hw_norm : ‖w‖ = T * δ_seq m := by
      dsimp [w]
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (mul_pos hT_pos (hδ_pos m)),
        hsgn_abs, mul_one, Pi.norm_single, norm_one, mul_one]
    have hseg_in : ∀ t ∈ Set.Icc (0 : ℝ) 1, y_seq m + t • w ∈ Metric.ball 0 ρ' := by
      intro t ht
      rw [Metric.mem_ball, dist_zero_right]
      calc
        ‖y_seq m + t • w‖ ≤ ‖y_seq m‖ + ‖t • w‖ := norm_add_le _ _
        _ = ‖y_seq m‖ + |t| * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖y_seq m‖ + 1 * (T * δ_seq m) := by
            rw [hw_norm, abs_of_nonneg ht.1]
            exact add_le_add (le_refl ‖y_seq m‖)
              (mul_le_mul_of_nonneg_right ht.2 (le_of_lt (mul_pos hT_pos (hδ_pos m))))
        _ < ρ' / 2 + ρ' / 2 := by linarith
        _ = ρ' := by ring
    let f : ℝ → ℝ := fun t => ψ (y_seq m + t • w) - ψ (y_seq m) - t * Gψ (y_seq m) w
    have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt f ((Gψ (y_seq m + t • w) - Gψ (y_seq m)) w) (Set.Icc 0 1) t := by
      intro t ht
      have hmem_ρ : y_seq m + t • w ∈ Metric.ball 0 ρ :=
        Metric.ball_subset_ball (min_le_left _ _) (hseg_in t ht)
      have hline : HasDerivAt (fun s : ℝ => y_seq m + s • w) w t := by
        simpa using (hasDerivAt_id t).smul_const w |>.const_add (y_seq m)
      have hψ_d : HasDerivAt (fun s : ℝ => ψ (y_seq m + s • w))
          (Gψ (y_seq m + t • w) w) t :=
        HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => y_seq m + s • w) t
          (hψ_hasFDeriv (y_seq m + t • w) hmem_ρ) hline
      have hlin_d : HasDerivAt (fun s : ℝ => s * Gψ (y_seq m) w) (Gψ (y_seq m) w) t := by
        simpa using (hasDerivAt_id t).mul_const (Gψ (y_seq m) w)
      have hfull : HasDerivAt f (Gψ (y_seq m + t • w) w - 0 - Gψ (y_seq m) w) t :=
        (hψ_d.fun_sub (hasDerivAt_const t (ψ (y_seq m)))).fun_sub hlin_d
      rw [sub_zero, ← sub_apply] at hfull
      exact hfull.hasDerivWithinAt
    have hf_bound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
        ‖(Gψ (y_seq m + t • w) - Gψ (y_seq m)) w‖ ≤ ε * ‖w‖ ^ 2 := by
      intro t ht
      have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, le_of_lt ht.2⟩
      have hG_lip : ‖Gψ (y_seq m + t • w) - Gψ (y_seq m)‖ ≤ ε * ‖(y_seq m + t • w) - y_seq m‖ := by
        refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
          (s := Metric.ball (0 : Fin (n - r) → ℝ) ρ') ?_ ?_ (convex_ball 0 ρ')
          (by simpa using hseg_in 0 ⟨le_refl 0, zero_le_one⟩) (hseg_in t ht_icc)
        · intro z hz
          exact (hGψ_cdAt z (Metric.ball_subset_ball (min_le_left _ _) hz)).differentiableAt
            htop_ne0
        · intro z hz
          exact hρε_spec (by simpa [Metric.mem_ball] using
            Metric.ball_subset_ball (min_le_right _ _) hz)
      have hdiff_norm : ‖(y_seq m + t • w) - y_seq m‖ ≤ ‖w‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg w) (le_of_lt ht.2)
      calc
        ‖(Gψ (y_seq m + t • w) - Gψ (y_seq m)) w‖
            ≤ ‖Gψ (y_seq m + t • w) - Gψ (y_seq m)‖ * ‖w‖ :=
              ContinuousLinearMap.le_opNorm _ w
        _ ≤ (ε * ‖w‖) * ‖w‖ :=
              mul_le_mul_of_nonneg_right
                (le_trans hG_lip (mul_le_mul_of_nonneg_left hdiff_norm (le_of_lt hε_pos)))
                (norm_nonneg w)
        _ = ε * ‖w‖ ^ 2 := by ring
    have hmvt : ‖f 1 - f 0‖ ≤ ε * ‖w‖ ^ 2 :=
      norm_image_sub_le_of_norm_deriv_le_segment_01' hf_deriv hf_bound
    have hf0 : f 0 = 0 := by simp [f]
    rw [hf0, sub_zero, Real.norm_eq_abs] at hmvt
    have hf1_le : f 1 ≤ ε * ‖w‖ ^ 2 := le_trans (le_abs_self _) hmvt
    have hGw : Gψ (y_seq m) w = -(T * δ_seq m * |gY j (y_seq m)|) := by
      dsimp [Gψ, w]
      simp only [FunLike.coe_sum, Finset.sum_apply,
        smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        Pi.smul_apply]
      rw [Finset.sum_eq_single j]
      · simp only [Pi.single_eq_same, mul_one]
        calc
          gY j (y_seq m) * -(T * δ_seq m * sgn)
              = -(T * δ_seq m * (gY j (y_seq m) * sgn)) := by ring
          _ = -(T * δ_seq m * |gY j (y_seq m)|) := by rw [hsgn_mul]
      · intro j' _ hj'; simp [Pi.single_eq_of_ne hj']
      · intro hm; exact False.elim (hm (Finset.mem_univ j))
    have hψ1_nonneg : 0 ≤ ψ (y_seq m + (1 : ℝ) • w) := hψ_nonneg _
    dsimp [f] at hf1_le
    rw [one_mul, hGw, hw_norm, ← hδ_sq m] at hf1_le
    have hineq : T * δ_seq m * |gY j (y_seq m)| ≤
        δ_seq m ^ 2 + ε * (T * δ_seq m) ^ 2 := by linarith
    have hdiv : |gY j (y_seq m)| / δ_seq m ≤ 1 / T + ε * T := by
      rw [div_le_iff₀ (hδ_pos m)]
      have hT0 : T ≠ 0 := ne_of_gt hT_pos
      have hT1 : (1 / T + ε * T) * T = 1 + ε * T ^ 2 := by
        rw [add_mul, one_div_mul_cancel hT0]; ring
      have hmul : |gY j (y_seq m)| * (T * δ_seq m) ≤
          ((1 / T + ε * T) * δ_seq m) * (T * δ_seq m) := by
        calc
          |gY j (y_seq m)| * (T * δ_seq m) = T * δ_seq m * |gY j (y_seq m)| := by ring
          _ ≤ δ_seq m ^ 2 + ε * (T * δ_seq m) ^ 2 := hineq
          _ = (1 + ε * T ^ 2) * δ_seq m ^ 2 := by ring
          _ = ((1 / T + ε * T) * T) * δ_seq m ^ 2 := by rw [hT1]
          _ = ((1 / T + ε * T) * δ_seq m) * (T * δ_seq m) := by ring
      exact le_of_mul_le_mul_right hmul (mul_pos hT_pos (hδ_pos m))
    have hbound_η : 1 / T + ε * T = η / 2 := by
      have h1 : 1 / T = η / 4 := by dsimp [T]; rw [one_div_div]
      have h2 : ε * T = η / 4 := by
        change (η / (4 * T)) * T = η / 4
        rw [div_mul_eq_mul_div, mul_comm η T, mul_comm (4 : ℝ) T,
          mul_div_mul_left η 4 (ne_of_gt hT_pos)]
      rw [h1, h2]; ring
    have hfinal : |gY j (y_seq m) / δ_seq m| ≤ η / 2 := by
      rw [abs_div, abs_of_pos (hδ_pos m), ← hbound_η]
      exact hdiv
    change |gY j (y_seq m) / δ_seq m| < η
    linarith

/-- Helper 2 for `lemma_smooth_local_graph`: `ψ(y) = L(φ(y), y)` vanishes identically near `0`
via blowup compactness and `blowup_poly_contradiction`. -/
private lemma smooth_graph_psi_eventually_zero {n r k : ℕ}
    (hr1 : 1 ≤ r) (hrn : r < n) (hk : 2 ≤ k)
    {u L : MvPolynomial (Fin n) ℝ} {M c h : ℝ}
    (hc : c < 0) (hh : 0 < h)
    (hgrad : gradSq u = L ^ (2 * k - 1))
    (hL_nonneg : ∀ x : Fin n → ℝ, 0 ≤ MvPolynomial.eval x L)
    (hu_lead : homogeneousComponent (2 * k) (u - C M) = radialModel r (c / (2 * k : ℝ)) k)
    (hL0 : MvPolynomial.eval 0 L = 0)
    (hL_lead : homogeneousComponent 2 L = C h * radialQuad n r)
    (hLhess0 : ∀ k₁ l₁ : Fin n,
      MvPolynomial.eval 0 (pderiv k₁ (pderiv l₁ L)) =
        if l₁.val < r ∧ k₁ = l₁ then 2 * h else 0)
    {φ : (Fin (n - r) → ℝ) → (Fin r → ℝ)}
    (hφ0 : φ 0 = 0)
    (hφ_strict : HasStrictFDerivAt φ (0 : (Fin (n - r) → ℝ) →L[ℝ] (Fin r → ℝ)) 0)
    {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hφ_cdAt_ρ : ∀ y ∈ Metric.ball (0 : Fin (n - r) → ℝ) ρ, ContDiffAt ℝ ⊤ φ y)
    (hφ_gradZ_ρ : ∀ y ∈ Metric.ball (0 : Fin (n - r) → ℝ) ρ, ∀ i : Fin r,
      MvPolynomial.eval (combineZY (le_of_lt hrn) (φ y) y) (pderiv (castZ (le_of_lt hrn) i) L) = 0) :
    ∀ᶠ y in 𝓝 (0 : Fin (n - r) → ℝ), MvPolynomial.eval (combineZY (le_of_lt hrn) (φ y) y) L = 0 := by
  have hr : r ≤ n := le_of_lt hrn
  set ℓ : ℕ := 2 * k - 1
  let ψ : (Fin (n - r) → ℝ) → ℝ := fun y => MvPolynomial.eval (combineZY hr (φ y) y) L
  have hψ_nonneg : ∀ y, 0 ≤ ψ y := fun y => hL_nonneg _
  have hψ0 : ψ 0 = 0 := by dsimp [ψ]; rw [hφ0, combineZY_zero, hL0]
  have hgraph_cdAt0 : ContDiffAt ℝ ⊤ (fun y' => combineZY hr (φ y') y') 0 := by
    have hpair : ContDiffAt ℝ ⊤ (fun y' => (y', φ y')) 0 :=
      contDiffAt_id.prodMk (hφ_cdAt_ρ 0 (Metric.mem_ball_self hρ_pos))
    exact (splitEquiv hr).contDiff.contDiffAt.comp 0 hpair
  by_contra hnot
  have hex_seq : ∀ m : ℕ, ∃ y : Fin (n - r) → ℝ,
      y ∈ Metric.ball 0 (min (ρ / 2) (1 / ((m : ℝ) + 1))) ∧ ψ y ≠ 0 := by
    intro m
    have hm_pos : 0 < min (ρ / 2) (1 / ((m : ℝ) + 1)) :=
      lt_min (by linarith) (by positivity)
    by_contra hall
    push Not at hall
    apply hnot
    exact Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hm_pos) hall
  choose y_seq hy_ball hy_ne using hex_seq
  have hy_in_ρ : ∀ m, y_seq m ∈ Metric.ball (0 : Fin (n - r) → ℝ) ρ := fun m => by
    have hlt := Metric.mem_ball.mp (hy_ball m)
    rw [Metric.mem_ball]
    exact lt_of_lt_of_le hlt (le_trans (min_le_left _ _) (by linarith))
  have hy_tend : Tendsto y_seq atTop (𝓝 (0 : Fin (n - r) → ℝ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun m hm => ?_⟩
    have h1 : dist (y_seq m) 0 < 1 / ((m : ℝ) + 1) :=
      lt_of_lt_of_le (Metric.mem_ball.mp (hy_ball m)) (min_le_right _ _)
    have h2 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact_mod_cast Nat.add_le_add_right hm 1
    exact lt_of_lt_of_le h1 (le_trans h2 (le_of_lt hN))
  let δ_seq : ℕ → ℝ := fun m => Real.sqrt (ψ (y_seq m))
  have hψ_pos : ∀ m, 0 < ψ (y_seq m) := fun m =>
    lt_of_le_of_ne (hψ_nonneg (y_seq m)) (Ne.symm (hy_ne m))
  have hδ_pos : ∀ m, 0 < δ_seq m := fun m => Real.sqrt_pos.mpr (hψ_pos m)
  have hδ_sq : ∀ m, δ_seq m ^ 2 = ψ (y_seq m) := fun m =>
    Real.sq_sqrt (hψ_nonneg (y_seq m))
  have hψ_cont0 : ContinuousAt ψ 0 :=
    ((contDiff_eval L).contDiffAt.comp 0 hgraph_cdAt0).continuousAt
  have hψ_tend0 : Tendsto (fun m => ψ (y_seq m)) atTop (𝓝 0) := by
    rw [← hψ0]
    exact hψ_cont0.tendsto.comp hy_tend
  have hδ_tend0 : Tendsto δ_seq atTop (𝓝 0) := by
    rw [← Real.sqrt_zero]
    exact Real.continuous_sqrt.continuousAt.tendsto.comp hψ_tend0
  let a_seq : ℕ → Fin n → ℝ := fun m => combineZY hr (φ (y_seq m)) (y_seq m)
  have ha_tend0 : Tendsto a_seq atTop (𝓝 (0 : Fin n → ℝ)) := by
    have hcont : ContinuousAt (fun y => combineZY hr (φ y) y) 0 := hgraph_cdAt0.continuousAt
    have h0 : combineZY hr (φ 0) 0 = 0 := by rw [hφ0, combineZY_zero]
    rw [← h0]
    exact hcont.tendsto.comp hy_tend
  have hgradL_o_δ : ∀ m_idx : Fin n,
      Tendsto (fun m => MvPolynomial.eval (a_seq m) (pderiv m_idx L) / δ_seq m) atTop (𝓝 0) :=
    smooth_graph_gradL_o_delta hr hL_nonneg hLhess0 hφ0 hφ_strict hρ_pos hφ_cdAt_ρ hφ_gradZ_ρ
      hy_in_ρ hy_tend hδ_pos hδ_tend0
  let L_seq : ℕ → MvPolynomial (Fin n) ℝ := fun m =>
    C ((δ_seq m)⁻¹ ^ 2) * polyScale (δ_seq m) (polyShift (a_seq m) L)
  let U_seq : ℕ → MvPolynomial (Fin n) ℝ := fun m =>
    C ((δ_seq m)⁻¹ ^ (2 * k)) *
      (polyScale (δ_seq m) (polyShift (a_seq m) u) - C (MvPolynomial.eval (a_seq m) u))
  let L_lim : MvPolynomial (Fin n) ℝ := 1 + C h * radialQuad n r
  have hL_tend : ∀ α : Fin n →₀ ℕ,
      Tendsto (fun m => (L_seq m).coeff α) atTop (𝓝 (L_lim.coeff α)) := by
    intro α
    have hcoeff : ∀ m, (L_seq m).coeff α =
        (δ_seq m)⁻¹ ^ 2 * (δ_seq m) ^ α.degree * (polyShift (a_seq m) L).coeff α := by
      intro m
      dsimp [L_seq]
      rw [coeff_C_mul, coeff_polyScale]
      ring
    simp_rw [hcoeff]
    by_cases h0 : α.degree = 0
    · have hα0 : α = 0 := by
        ext j
        have hle : α j ≤ α.degree := Finsupp.le_degree j α
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        omega
      subst hα0
      have h1 : ∀ m, (δ_seq m)⁻¹ ^ 2 * (δ_seq m) ^ (0 : Fin n →₀ ℕ).degree *
          (polyShift (a_seq m) L).coeff 0 = 1 := by
        intro m
        rw [map_zero Finsupp.degree, pow_zero, mul_one, coeff_polyShift_zero]
        change (δ_seq m)⁻¹ ^ 2 * ψ (y_seq m) = 1
        rw [← hδ_sq m]
        field_simp [ne_of_gt (hδ_pos m)]
      simp_rw [h1]
      have hLlim0 : L_lim.coeff 0 = 1 := by
        rw [coeff_zero_eq_eval_zero]
        simp [L_lim, radialQuad]
      rw [hLlim0]
      exact tendsto_const_nhds
    · by_cases h1 : α.degree = 1
      · have hex : ∃ j : Fin n, α = Finsupp.single j 1 := by
          have hsupp : α.support.Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            have : α.degree = 0 := by
              change ∑ i ∈ α.support, α i = 0
              rw [hemp, Finset.sum_empty]
            omega
          obtain ⟨j, hj⟩ := hsupp
          have hj1 : α j = 1 := by
            have hle : α j ≤ α.degree := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
            have hpos : 1 ≤ α j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
            omega
          refine ⟨j, ?_⟩
          ext m
          by_cases hm : m = j
          · subst hm; simp [hj1]
          · simp only [Finsupp.single_apply, Ne.symm hm, ↓reduceIte]
            by_contra hm0
            have hsub : ({j, m} : Finset (Fin n)) ⊆ α.support := by
              intro s hs
              rw [Finset.mem_insert, Finset.mem_singleton] at hs
              rcases hs with rfl | rfl <;> rw [Finsupp.mem_support_iff] <;> omega
            have hsum : α j + α m ≤ α.degree := by
              rw [Finsupp.degree]
              calc α j + α m = ∑ s ∈ ({j, m} : Finset (Fin n)), α s :=
                    (Finset.sum_pair (Ne.symm hm)).symm
                _ ≤ ∑ s ∈ α.support, α s := Finset.sum_le_sum_of_subset hsub
            omega
        obtain ⟨j, rfl⟩ := hex
        have hform : ∀ m, (δ_seq m)⁻¹ ^ 2 * (δ_seq m) ^ (Finsupp.single j 1).degree *
            (polyShift (a_seq m) L).coeff (Finsupp.single j 1) =
            MvPolynomial.eval (a_seq m) (pderiv j L) / δ_seq m := by
          intro m
          rw [Finsupp.degree_single, pow_one, coeff_polyShift_single]
          field_simp [ne_of_gt (hδ_pos m)]
        simp_rw [hform]
        have hLlim1 : L_lim.coeff (Finsupp.single j 1) = 0 := by
          rw [coeff_single_one_eq_eval_zero_pderiv]
          dsimp [L_lim]
          rw [show (1 : MvPolynomial (Fin n) ℝ) = C 1 from (map_one C).symm, map_add,
            pderiv_C, zero_add, MvPolynomial.pderiv_C_mul, pderiv_radialQuad]
          split_ifs <;> simp
        rw [hLlim1]
        exact hgradL_o_δ j
      · by_cases h2 : α.degree = 2
        · have hform : ∀ m, (δ_seq m)⁻¹ ^ 2 * (δ_seq m) ^ α.degree *
              (polyShift (a_seq m) L).coeff α = (polyShift (a_seq m) L).coeff α := by
            intro m
            rw [h2]
            field_simp [ne_of_gt (hδ_pos m)]
          simp_rw [hform]
          have hlim_eq : L_lim.coeff α = (polyShift 0 L).coeff α := by
            rw [polyShift_zero]
            have h2eq := congr_arg (fun P : MvPolynomial (Fin n) ℝ => P.coeff α) hL_lead
            simp only [coeff_homogeneousComponent, h2, ↓reduceIte] at h2eq
            rw [h2eq]
            have hα_ne0 : (0 : Fin n →₀ ℕ) ≠ α := by intro heq; rw [← heq] at h2; simp at h2
            dsimp [L_lim]
            simp only [coeff_one, hα_ne0, ↓reduceIte, zero_add]
          rw [hlim_eq]
          exact (continuous_coeff_polyShift L α).continuousAt.tendsto.comp ha_tend0
        · have hge3 : 3 ≤ α.degree := by omega
          have hform : ∀ m, (δ_seq m)⁻¹ ^ 2 * (δ_seq m) ^ α.degree *
              (polyShift (a_seq m) L).coeff α =
              (δ_seq m) ^ (α.degree - 2) * (polyShift (a_seq m) L).coeff α := by
            intro m
            have hexp : α.degree = 2 + (α.degree - 2) := by omega
            conv_lhs => rw [hexp, pow_add]
            field_simp [ne_of_gt (hδ_pos m)]
          simp_rw [hform]
          have hLlim3 : L_lim.coeff α = 0 := by
            have hα_ne0 : (0 : Fin n →₀ ℕ) ≠ α := by intro heq; rw [← heq] at hge3; simp at hge3
            dsimp [L_lim]
            simp only [coeff_one, hα_ne0, ↓reduceIte, zero_add]
            have hhom : (C h * radialQuad n r : MvPolynomial (Fin n) ℝ).IsHomogeneous 2 := by
              refine MvPolynomial.IsHomogeneous.C_mul ?_ h
              apply MvPolynomial.IsHomogeneous.sum
              intro i _
              simpa [pow_two] using
                (MvPolynomial.isHomogeneous_X ℝ i).mul (MvPolynomial.isHomogeneous_X ℝ i)
            by_contra hne
            have : α.degree = 2 := degree_eq_of_isHomogeneous_coeff_ne_zero hhom hne
            omega
          rw [hLlim3]
          have hpow0 : Tendsto (fun m => (δ_seq m) ^ (α.degree - 2)) atTop (𝓝 0) := by
            have hp := hδ_tend0.pow (α.degree - 2)
            rw [zero_pow (by omega : α.degree - 2 ≠ 0)] at hp
            exact hp
          have hshift_t := (continuous_coeff_polyShift L α).continuousAt.tendsto.comp ha_tend0
          have hmul := hpow0.mul hshift_t
          rw [zero_mul] at hmul
          exact hmul
  have hgrad_U_seq : ∀ m, gradSq (U_seq m) = L_seq m ^ ℓ := by
    intro m
    dsimp [U_seq, L_seq]
    have hp_sub : ∀ i : Fin n,
        pderiv i (C ((δ_seq m)⁻¹ ^ (2 * k)) *
          (polyScale (δ_seq m) (polyShift (a_seq m) u) - C (MvPolynomial.eval (a_seq m) u))) =
        C ((δ_seq m)⁻¹ ^ (2 * k) * δ_seq m) *
          polyScale (δ_seq m) (polyShift (a_seq m) (pderiv i u)) := by
      intro i
      rw [MvPolynomial.pderiv_C_mul, map_sub, pderiv_C, sub_zero, pderiv_polyScale,
        pderiv_polyShift, ← mul_assoc, ← map_mul]
    rw [gradSq]
    simp_rw [hp_sub, mul_pow, ← map_pow, ← Finset.mul_sum]
    have hsum_eq : (∑ i : Fin n, polyScale (δ_seq m) (polyShift (a_seq m) (pderiv i u ^ 2))) =
        polyScale (δ_seq m) (polyShift (a_seq m) (gradSq u)) := by
      rw [gradSq, map_sum, map_sum]
    rw [hsum_eq, hgrad]
    congr 2
    have hpos := ne_of_gt (hδ_pos m)
    have h1 : 2 * k = ℓ + 1 := by omega
    have hbase : (δ_seq m)⁻¹ ^ (2 * k) * δ_seq m = (δ_seq m)⁻¹ ^ ℓ := by
      rw [h1, pow_succ, mul_assoc, inv_mul_cancel₀ hpos, mul_one]
    rw [hbase, ← pow_mul, ← pow_mul, mul_comm ℓ 2]
  let D_u : ℕ := max u.totalDegree (2 * k)
  have hU_seq_deg : ∀ m, (U_seq m).totalDegree ≤ D_u := by
    intro m
    dsimp [U_seq]
    refine le_trans (totalDegree_C_mul_le _ _) ?_
    refine le_trans (MvPolynomial.totalDegree_sub _ _) ?_
    refine max_le ?_ (by simp)
    exact le_trans (totalDegree_polyScale_le _ _)
      (le_trans (totalDegree_polyShift_le _ _) (le_max_left _ _))
  have hL_seq_deg : ∀ m, (L_seq m).totalDegree ≤ L.totalDegree := by
    intro m
    dsimp [L_seq]
    exact le_trans (totalDegree_C_mul_le _ _)
      (le_trans (totalDegree_polyScale_le _ _) (totalDegree_polyShift_le _ _))
  have hL_coeff_bdd : ∀ α : Fin n →₀ ℕ, ∃ B_α : ℝ, ∀ m, |(L_seq m).coeff α| ≤ B_α := by
    intro α
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hL_tend α)) 1 one_pos
    refine ⟨max (|L_lim.coeff α| + 1) (∑ k_i ∈ Finset.range N, |(L_seq k_i).coeff α|), fun m => ?_⟩
    by_cases hm : N ≤ m
    · have hlt : |(L_seq m).coeff α - L_lim.coeff α| < 1 := by
        simpa [Real.dist_eq] using hN m hm
      have hle : |(L_seq m).coeff α| ≤ |L_lim.coeff α| + 1 := by
        have := abs_sub_abs_le_abs_sub ((L_seq m).coeff α) (L_lim.coeff α)
        linarith
      exact le_trans hle (le_max_left _ _)
    · have hmem : m ∈ Finset.range N := Finset.mem_range.mpr (by omega)
      have hle : |(L_seq m).coeff α| ≤ ∑ k_i ∈ Finset.range N, |(L_seq k_i).coeff α| :=
        Finset.single_le_sum (f := fun k_i => |(L_seq k_i).coeff α|) (fun _ _ => abs_nonneg _) hmem
      exact le_trans hle (le_max_right _ _)
  choose B_L hB_L using hL_coeff_bdd
  let B_L_sum : ℝ := ∑ α ∈ degLeFinset n L.totalDegree, max (B_L α) 0
  have hL_eval_bdd : ∀ m, ∀ x : Fin n → ℝ, ‖x‖ ≤ 1 →
      |MvPolynomial.eval x (L_seq m)| ≤ B_L_sum := by
    intro m x hx1
    have hsupp : (L_seq m).support ⊆ degLeFinset n L.totalDegree :=
      support_subset_degLeFinset (hL_seq_deg m)
    conv_lhs => rw [(L_seq m).as_sum, map_sum]
    calc
      |∑ α ∈ (L_seq m).support, MvPolynomial.eval x (monomial α ((L_seq m).coeff α))|
          ≤ ∑ α ∈ (L_seq m).support, |MvPolynomial.eval x (monomial α ((L_seq m).coeff α))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ α ∈ (L_seq m).support, max (B_L α) 0 := by
            refine Finset.sum_le_sum fun α _ => ?_
            rw [eval_monomial, abs_mul]
            have hprod : |α.prod fun i e => x i ^ e| ≤ 1 := by
              rw [Finsupp.prod, Finset.abs_prod]
              refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
              rw [abs_pow]
              exact pow_le_one₀ (abs_nonneg _) (le_trans (norm_le_pi_norm x i) hx1)
            calc
              |(L_seq m).coeff α| * |α.prod fun i e => x i ^ e|
                  ≤ |(L_seq m).coeff α| * 1 :=
                    mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
              _ = |(L_seq m).coeff α| := mul_one _
              _ ≤ max (B_L α) 0 := le_trans (hB_L α m) (le_max_left _ _)
      _ ≤ B_L_sum := Finset.sum_le_sum_of_subset_of_nonneg hsupp
            (fun _ _ _ => le_max_right _ _)
  have hU_grid_bdd : ∃ B : ℝ, ∀ m, ∀ g : Fin n → Fin (D_u + 1),
      |MvPolynomial.eval (gridPt g) (U_seq m)| ≤ B := by
    let C_grad : ℝ := Real.sqrt (B_L_sum ^ ℓ)
    refine ⟨(n : ℝ) * C_grad, fun m g => ?_⟩
    let x := gridPt g
    have hx1 : ‖x‖ ≤ 1 := norm_gridPt_le_one g
    have hU_m0 : MvPolynomial.eval 0 (U_seq m) = 0 := by
      dsimp [U_seq]
      rw [map_mul, map_sub, eval_polyScale, smul_zero, eval_polyShift, add_zero, eval_C, eval_C,
        sub_self, mul_zero]
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun s : ℝ => MvPolynomial.eval (s • x) (U_seq m))
          (∑ i : Fin n, MvPolynomial.eval (t • x) (pderiv i (U_seq m)) * x i)
          (Set.Icc 0 1) t := by
      intro t _
      simpa using (hasDerivAt_eval_line (U_seq m) 0 x t).hasDerivWithinAt
    have hbd : ∀ t ∈ Set.Ico (0 : ℝ) 1,
        ‖∑ i : Fin n, MvPolynomial.eval (t • x) (pderiv i (U_seq m)) * x i‖ ≤
          (n : ℝ) * C_grad := by
      intro t ht
      have htx1 : ‖t • x‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact le_trans (mul_le_of_le_one_left (norm_nonneg x) (le_of_lt ht.2)) hx1
      rw [Real.norm_eq_abs]
      calc
        |∑ i : Fin n, MvPolynomial.eval (t • x) (pderiv i (U_seq m)) * x i|
            ≤ ∑ i : Fin n, |MvPolynomial.eval (t • x) (pderiv i (U_seq m)) * x i| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, C_grad := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [abs_mul]
              have hxi : |x i| ≤ 1 := le_trans (norm_le_pi_norm x i) hx1
              have hpi_sq : MvPolynomial.eval (t • x) (pderiv i (U_seq m)) ^ 2 ≤ B_L_sum ^ ℓ := by
                have h1 : MvPolynomial.eval (t • x) (pderiv i (U_seq m)) ^ 2 ≤
                    MvPolynomial.eval (t • x) (gradSq (U_seq m)) := by
                  rw [gradSq, map_sum]
                  simpa [map_pow] using Finset.single_le_sum
                    (f := fun j : Fin n => MvPolynomial.eval (t • x) (pderiv j (U_seq m)) ^ 2)
                    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
                rw [hgrad_U_seq m, map_pow] at h1
                have hLle : |MvPolynomial.eval (t • x) (L_seq m)| ≤ B_L_sum :=
                  hL_eval_bdd m (t • x) htx1
                exact le_trans h1 (le_trans (le_abs_self _) (by
                  rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hLle ℓ))
              have hpi : |MvPolynomial.eval (t • x) (pderiv i (U_seq m))| ≤ C_grad :=
                Real.le_sqrt_of_sq_le (by rwa [sq_abs])
              calc
                |MvPolynomial.eval (t • x) (pderiv i (U_seq m))| * |x i|
                    ≤ C_grad * 1 := mul_le_mul hpi hxi (abs_nonneg _) (Real.sqrt_nonneg _)
                _ = C_grad := mul_one _
        _ = (n : ℝ) * C_grad := by simp
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01' hderiv hbd
    rw [one_smul, zero_smul, hU_m0, sub_zero, Real.norm_eq_abs] at hmvt
    exact hmvt
  obtain ⟨U_lim, sub, hsub_mono, _, hU_tend⟩ :=
    exists_subseq_coeff_tendsto U_seq hU_seq_deg hU_grid_bdd
  have hL_sub_tend : ∀ α, Tendsto (fun i => (L_seq (sub i)).coeff α) atTop (𝓝 (L_lim.coeff α)) :=
    fun α => (hL_tend α).comp hsub_mono.tendsto_atTop
  have hU_lim_grad : gradSq U_lim = L_lim ^ ℓ := by
    refine eq_of_tendsto_coeff (fun i => gradSq (U_seq (sub i))) (gradSq U_lim) (L_lim ^ ℓ)
      (tendsto_coeff_gradSq _ _ hU_tend) ?_
    intro α
    have hfun : (fun i => (gradSq (U_seq (sub i))).coeff α) =
        fun i => (L_seq (sub i) ^ ℓ).coeff α := by
      funext i; rw [hgrad_U_seq (sub i)]
    rw [hfun]
    exact tendsto_coeff_pow _ _ hL_sub_tend ℓ α
  have hU_lim_0 : U_lim.coeff 0 = 0 := by
    have h0 : ∀ i, (U_seq (sub i)).coeff 0 = 0 := by
      intro i
      rw [coeff_zero_eq_eval_zero]
      dsimp [U_seq]
      rw [map_mul, map_sub, eval_polyScale, smul_zero, eval_polyShift, add_zero, eval_C, eval_C,
        sub_self, mul_zero]
    have ht0 : Tendsto (fun i => (U_seq (sub i)).coeff 0) atTop (𝓝 0) := by
      simp_rw [h0]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hU_tend 0) ht0
  have hU_lim_deg : U_lim.totalDegree ≤ 2 * k := by
    refine totalDegree_le_of_coeff_eq_zero fun α hα => ?_
    have hα0 : (0 : Fin n →₀ ℕ) ≠ α := by intro h; rw [← h] at hα; simp at hα
    have hform : ∀ i, (U_seq (sub i)).coeff α =
        (δ_seq (sub i)) ^ (α.degree - 2 * k) * (polyShift (a_seq (sub i)) u).coeff α := by
      intro i
      dsimp [U_seq]
      simp only [coeff_C_mul, coeff_sub, coeff_polyScale, coeff_C, hα0, ↓reduceIte, sub_zero]
      have hexp : α.degree = 2 * k + (α.degree - 2 * k) := by omega
      have hcancel : (δ_seq (sub i))⁻¹ ^ (2 * k) * (δ_seq (sub i)) ^ (2 * k) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt (hδ_pos (sub i))), one_pow]
      conv_lhs => rw [hexp, pow_add]
      rw [← mul_assoc, ← mul_assoc, hcancel, one_mul]
    have ht0 : Tendsto (fun i => (U_seq (sub i)).coeff α) atTop (𝓝 0) := by
      simp_rw [hform]
      have hpow0 : Tendsto (fun i => (δ_seq (sub i)) ^ (α.degree - 2 * k)) atTop (𝓝 0) := by
        have hp := (hδ_tend0.comp hsub_mono.tendsto_atTop).pow (α.degree - 2 * k)
        rw [zero_pow (by omega : α.degree - 2 * k ≠ 0)] at hp
        exact hp
      have hsh := (continuous_coeff_polyShift u α).continuousAt.tendsto.comp
        (ha_tend0.comp hsub_mono.tendsto_atTop)
      have hmul := hpow0.mul hsh
      rw [zero_mul] at hmul
      exact hmul
    exact tendsto_nhds_unique (hU_tend α) ht0
  have hU_lim_top : homogeneousComponent (2 * k) U_lim = radialModel r (c / (2 * k : ℝ)) k := by
    ext α
    rw [coeff_homogeneousComponent]
    by_cases h2k : α.degree = 2 * k
    · simp only [h2k, ↓reduceIte]
      have hα0 : (0 : Fin n →₀ ℕ) ≠ α := by intro h; rw [← h] at h2k; simp at h2k; omega
      have hform : ∀ i, (U_seq (sub i)).coeff α = (polyShift (a_seq (sub i)) u).coeff α := by
        intro i
        dsimp [U_seq]
        simp only [coeff_C_mul, coeff_sub, coeff_polyScale, coeff_C, hα0, ↓reduceIte, sub_zero, h2k]
        have hcancel : (δ_seq (sub i))⁻¹ ^ (2 * k) * (δ_seq (sub i)) ^ (2 * k) = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt (hδ_pos (sub i))), one_pow]
        rw [← mul_assoc, hcancel, one_mul]
      have htu : Tendsto (fun i => (U_seq (sub i)).coeff α) atTop (𝓝 (u.coeff α)) := by
        simp_rw [hform]
        have ht := (continuous_coeff_polyShift u α).continuousAt.tendsto.comp
          (ha_tend0.comp hsub_mono.tendsto_atTop)
        rw [polyShift_zero] at ht
        exact ht
      have hu_eq : U_lim.coeff α = u.coeff α := tendsto_nhds_unique (hU_tend α) htu
      rw [hu_eq]
      have hlead := congr_arg (fun P : MvPolynomial (Fin n) ℝ => P.coeff α) hu_lead
      simp only [coeff_homogeneousComponent, h2k, ↓reduceIte, coeff_sub, coeff_C, hα0,
        sub_zero] at hlead
      exact hlead
    · simp only [h2k, ↓reduceIte]
      symm
      have hhom : (radialModel (n := n) r (c / (2 * k : ℝ)) k).IsHomogeneous (2 * k) := by
        refine MvPolynomial.IsHomogeneous.C_mul ?_ _
        have hq2 : (radialQuad n r : MvPolynomial (Fin n) ℝ).IsHomogeneous 2 := by
          apply MvPolynomial.IsHomogeneous.sum
          intro i _
          simpa [pow_two] using
            (MvPolynomial.isHomogeneous_X ℝ i).mul (MvPolynomial.isHomogeneous_X ℝ i)
        simpa [mul_comm] using hq2.pow k
      by_contra hne
      exact h2k (degree_eq_of_isHomogeneous_coeff_ne_zero hhom hne)
  exact blowup_poly_contradiction hr1 hrn hk hc hh hU_lim_0 hU_lim_deg hU_lim_top hU_lim_grad

/-- **Part 1 (`lemma_smooth_local_graph`, Lemma 5.3 of `AVY_Dec20.tex`)**:
In translated and rotated coordinates where `b = 0`, `z ∈ ℝʳ`, `y ∈ ℝⁿ⁻ʳ` (`1 ≤ r < n`),
`k ≥ 2`, `ℓ = 2k - 1`, `c < 0`, `h > 0`, `{L = 0}` and `{u = M}` coincide near `0` with
a smooth (`ContDiffOn ℝ ⊤`) graph `z = φ(y)` with `φ(0) = 0` and `Dφ(0) = 0`. -/
theorem lemma_smooth_local_graph {n r k : ℕ}
    (hr1 : 1 ≤ r) (hrn : r < n) (hk : 2 ≤ k)
    {u L : MvPolynomial (Fin n) ℝ} {M c h : ℝ}
    (hc : c < 0) (hh : 0 < h)
    (hgrad : gradSq u = L ^ (2 * k - 1))
    (hL_nonneg : ∀ x : Fin n → ℝ, 0 ≤ MvPolynomial.eval x L)
    (hu_max_nhds : ∀ᶠ x in 𝓝 (0 : Fin n → ℝ), MvPolynomial.eval x u ≤ M)
    (hu_low : ∀ j < 2 * k, homogeneousComponent j (u - C M) = 0)
    (hu_lead : homogeneousComponent (2 * k) (u - C M) = radialModel r (c / (2 * k : ℝ)) k)
    (hL_low : ∀ j < 2, homogeneousComponent j L = 0)
    (hL_lead : homogeneousComponent 2 L = C h * radialQuad n r) :
    ∃ (U_y : Set (Fin (n - r) → ℝ)) (U_x : Set (Fin n → ℝ))
      (φ : (Fin (n - r) → ℝ) → (Fin r → ℝ)),
      IsOpen U_y ∧ (0 : Fin (n - r) → ℝ) ∈ U_y ∧
      IsOpen U_x ∧ (0 : Fin n → ℝ) ∈ U_x ∧
      ContDiffOn ℝ ⊤ φ U_y ∧ φ 0 = 0 ∧ fderiv ℝ φ 0 = 0 ∧
      (∀ y ∈ U_y,
        MvPolynomial.eval (combineGraph (le_of_lt hrn) φ y) L = 0 ∧
        MvPolynomial.eval (combineGraph (le_of_lt hrn) φ y) u = M) ∧
      (∀ x ∈ U_x,
        MvPolynomial.eval x L = 0 ↔
          (projY r x ∈ U_y ∧ projZ r (le_of_lt hrn) x = φ (projY r x))) ∧
      (∀ x ∈ U_x,
        MvPolynomial.eval x u = M ↔
          (projY r x ∈ U_y ∧ projZ r (le_of_lt hrn) x = φ (projY r x))) := by
  have hr : r ≤ n := le_of_lt hrn
  -- Basic evaluations at 0 from the homogeneous expansions.
  have hL0 : MvPolynomial.eval 0 L = 0 := eval_zero_of_low_zero (hL_low 0 (by omega))
  have hLp0 : ∀ m : Fin n, MvPolynomial.eval 0 (pderiv m L) = 0 :=
    eval_zero_pderiv_of_low_zero (hL_low 1 (by omega))
  have hLhess0 : ∀ k₁ l₁ : Fin n,
      MvPolynomial.eval 0 (pderiv k₁ (pderiv l₁ L)) =
        if l₁.val < r ∧ k₁ = l₁ then 2 * h else 0 := by
    intro k₁ l₁
    rw [eval_zero_hess_eq L k₁ l₁, hL_lead, eval_zero_hess_radialQuad]
  have hu0 : MvPolynomial.eval 0 u = M := by
    have h0 := eval_zero_of_low_zero (hu_low 0 (by omega))
    rw [map_sub, eval_C] at h0
    linarith
  -- Step 1: Implicit Function Theorem on `F (y, z) = ∇_z L(z, y)`.
  let F : (Fin (n - r) → ℝ) × (Fin r → ℝ) → (Fin r → ℝ) :=
    fun p i => MvPolynomial.eval (splitEquiv hr p) (pderiv (castZ hr i) L)
  have hF_cd : ContDiff ℝ ⊤ F := by
    refine contDiff_pi.mpr fun i => ?_
    exact (contDiff_eval (pderiv (castZ hr i) L)).comp (splitEquiv hr).contDiff
  have hF_zero : F (0, 0) = 0 := by
    ext i
    dsimp [F]
    rw [combineZY_zero]
    exact hLp0 (castZ hr i)
  have hF_deriv0 : HasFDerivAt F
      ((2 * h) • ContinuousLinearMap.snd ℝ (Fin (n - r) → ℝ) (Fin r → ℝ)) (0, 0) := by
    have hpi : HasFDerivAt F
        (ContinuousLinearMap.pi fun i : Fin r =>
          (2 * h) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) i ∘L
            ContinuousLinearMap.snd ℝ (Fin (n - r) → ℝ) (Fin r → ℝ))) (0, 0) := by
      rw [hasFDerivAt_pi]
      intro i
      have hcomp := (hasFDerivAt_eval (pderiv (castZ hr i) L) (splitEquiv hr (0, 0))).comp
        (0, 0) (splitEquiv hr).hasFDerivAt
      have hder : (2 * h) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) i ∘L
          ContinuousLinearMap.snd ℝ (Fin (n - r) → ℝ) (Fin r → ℝ)) =
          (∑ m : Fin n, MvPolynomial.eval (splitEquiv hr (0, 0))
              (pderiv m (pderiv (castZ hr i) L)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) m) ∘L
            (splitEquiv hr).toContinuousLinearMap := by
        apply ContinuousLinearMap.ext
        rintro ⟨dy, dz⟩
        have hlhs : ((2 * h) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) i ∘L
            ContinuousLinearMap.snd ℝ (Fin (n - r) → ℝ) (Fin r → ℝ))) (dy, dz) =
            2 * h * dz i := by simp [smul_eq_mul]
        have hrhs : ((∑ m : Fin n, MvPolynomial.eval (splitEquiv hr (0, 0))
              (pderiv m (pderiv (castZ hr i) L)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) m) ∘L
            (splitEquiv hr).toContinuousLinearMap) (dy, dz) =
            ∑ m : Fin n, MvPolynomial.eval 0 (pderiv m (pderiv (castZ hr i) L)) *
              combineZY hr dz dy m := by
          simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
            smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
            ContinuousLinearEquiv.coe_coe, splitEquiv_apply]
          rw [combineZY_zero]
        rw [hlhs, hrhs]
        simp_rw [hLhess0 _ (castZ hr i)]
        rw [Finset.sum_eq_single (castZ hr i)]
        · rw [combineZY_castZ]
          simp [castZ, i.isLt]
        · intro m _ hm; simp [hm]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      rw [hder]
      exact hcomp
    have hpi_eq : (2 * h) • ContinuousLinearMap.snd ℝ (Fin (n - r) → ℝ) (Fin r → ℝ) =
        ContinuousLinearMap.pi fun i : Fin r =>
          (2 * h) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) i ∘L
            ContinuousLinearMap.snd ℝ (Fin (n - r) → ℝ) (Fin r → ℝ)) := by
      apply ContinuousLinearMap.ext
      rintro ⟨dy, dz⟩
      ext i
      simp
    rw [hpi_eq]
    exact hpi
  have hF_fderiv0 : fderiv ℝ F (0, 0) =
      (2 * h) • ContinuousLinearMap.snd ℝ (Fin (n - r) → ℝ) (Fin r → ℝ) :=
    hF_deriv0.fderiv
  have hF_inr : fderiv ℝ F (0, 0) ∘L
      ContinuousLinearMap.inr ℝ (Fin (n - r) → ℝ) (Fin r → ℝ) =
      (2 * h) • ContinuousLinearMap.id ℝ (Fin r → ℝ) := by
    rw [hF_fderiv0]
    ext dz i
    simp
  have hF_inl : fderiv ℝ F (0, 0) ∘L
      ContinuousLinearMap.inl ℝ (Fin (n - r) → ℝ) (Fin r → ℝ) = 0 := by
    rw [hF_fderiv0]
    ext dy i
    simp
  have hF_inv : (fderiv ℝ F (0, 0) ∘L
      ContinuousLinearMap.inr ℝ (Fin (n - r) → ℝ) (Fin r → ℝ)).IsInvertible := by
    rw [hF_inr]
    refine ContinuousLinearMap.IsInvertible.of_inverse
      (g := (2 * h)⁻¹ • ContinuousLinearMap.id ℝ (Fin r → ℝ)) ?_ ?_
    · ext z i; simp; field_simp [ne_of_gt hh]
    · ext z i; simp; field_simp [ne_of_gt hh]
  have hF_cdAt : ContDiffAt ℝ ⊤ F (0, 0) := hF_cd.contDiffAt
  have htop_ne0 : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  let φ : (Fin (n - r) → ℝ) → (Fin r → ℝ) := hF_cdAt.implicitFunction htop_ne0 hF_inv
  have hφ0 : φ 0 = 0 := hF_cdAt.implicitFunction_apply_self htop_ne0 hF_inv
  have hφ_cdAt : ContDiffAt ℝ ⊤ φ 0 := hF_cdAt.contDiffAt_implicitFunction htop_ne0 hF_inv
  have hφ_strict : HasStrictFDerivAt φ (0 : (Fin (n - r) → ℝ) →L[ℝ] (Fin r → ℝ)) 0 := by
    have hs := hF_cdAt.hasStrictFDerivAt_implicitFunction htop_ne0 hF_inv
    simpa [hF_inl] using hs
  have hφ_fderiv0 : fderiv ℝ φ 0 = 0 := hφ_strict.hasFDerivAt.fderiv
  have hφ_ev_eq : ∀ᶠ y in 𝓝 (0 : Fin (n - r) → ℝ), F (y, φ y) = 0 := by
    simpa [hF_zero] using hF_cdAt.eventually_apply_implicitFunction htop_ne0 hF_inv
  have hφ_ev_cd : ∀ᶠ y in 𝓝 (0 : Fin (n - r) → ℝ), ContDiffAt ℝ ⊤ φ y :=
    hφ_cdAt.eventually WithTop.top_ne_coe
  obtain ⟨ρ, hρ_pos, hρ_spec⟩ := Metric.eventually_nhds_iff.mp (hφ_ev_eq.and hφ_ev_cd)
  have hφ_cdAt_ρ : ∀ y ∈ Metric.ball (0 : Fin (n - r) → ℝ) ρ, ContDiffAt ℝ ⊤ φ y :=
    fun y hy => (hρ_spec (by simpa [Metric.mem_ball] using hy)).2
  have hφ_cdOn_ρ : ContDiffOn ℝ ⊤ φ (Metric.ball 0 ρ) :=
    fun y hy => (hφ_cdAt_ρ y hy).contDiffWithinAt
  have hφ_gradZ_ρ : ∀ y ∈ Metric.ball (0 : Fin (n - r) → ℝ) ρ, ∀ i : Fin r,
      MvPolynomial.eval (combineZY hr (φ y) y) (pderiv (castZ hr i) L) = 0 := by
    intro y hy i
    have hFy := (hρ_spec (by simpa [Metric.mem_ball] using hy)).1
    exact congr_fun hFy i
  have hgraph_cdAt : ∀ y ∈ Metric.ball (0 : Fin (n - r) → ℝ) ρ,
      ContDiffAt ℝ ⊤ (fun y' => combineZY hr (φ y') y') y := by
    intro y hy
    have hpair : ContDiffAt ℝ ⊤ (fun y' => (y', φ y')) y := contDiffAt_id.prodMk (hφ_cdAt_ρ y hy)
    exact (splitEquiv hr).contDiff.contDiffAt.comp y hpair
  -- Steps 2–3: `L(φ(y), y) = 0` near `0`.
  have hψ_ev_zero : ∀ᶠ y in 𝓝 (0 : Fin (n - r) → ℝ),
      MvPolynomial.eval (combineZY hr (φ y) y) L = 0 :=
    smooth_graph_psi_eventually_zero hr1 hrn hk hc hh hgrad hL_nonneg hu_lead hL0 hL_lead
      hLhess0 hφ0 hφ_strict hρ_pos hφ_cdAt_ρ hφ_gradZ_ρ
  -- Step 4: Strict convexity of `L` in `z` near `0` gives `{L = 0} = graph(φ)` near `0`.
  have hhess_cont : ∀ i j : Fin r,
      ContinuousAt (fun x : Fin n → ℝ =>
        MvPolynomial.eval x (pderiv (castZ hr i) (pderiv (castZ hr j) L))) 0 :=
    fun i j => (continuous_eval _).continuousAt
  have hhess_ev : ∀ᶠ x in 𝓝 (0 : Fin n → ℝ), ∀ i j : Fin r,
      |MvPolynomial.eval x (pderiv (castZ hr i) (pderiv (castZ hr j) L)) -
        (if i = j then 2 * h else 0)| ≤ h / (r : ℝ) := by
    have hhr_pos : 0 < h / (r : ℝ) := div_pos hh (by exact_mod_cast (by omega : 0 < r))
    have hall : ∀ i j : Fin r, ∀ᶠ x in 𝓝 (0 : Fin n → ℝ),
        |MvPolynomial.eval x (pderiv (castZ hr i) (pderiv (castZ hr j) L)) -
          (if i = j then 2 * h else 0)| ≤ h / (r : ℝ) := by
      intro i j
      have h0eq : MvPolynomial.eval 0 (pderiv (castZ hr i) (pderiv (castZ hr j) L)) =
          if i = j then 2 * h else 0 := by
        rw [hLhess0 (castZ hr i) (castZ hr j)]
        have hiff : castZ hr i = castZ hr j ↔ i = j :=
          ⟨fun heq => Fin.ext (congrArg (Fin.val : Fin n → ℕ) heq), fun heq => by rw [heq]⟩
        by_cases hij : i = j
        · subst hij; simp [castZ, i.isLt]
        · have hne : castZ hr i ≠ castZ hr j := fun heq => hij (hiff.mp heq)
          simp [hij, hne]
      have hball := (hhess_cont i j).eventually
        (Metric.closedBall_mem_nhds _ hhr_pos)
      filter_upwards [hball] with x hx
      rw [h0eq, Real.dist_eq] at hx
      exact hx
    have hfin : ∀ᶠ x in 𝓝 (0 : Fin n → ℝ), ∀ p : Fin r × Fin r,
        |MvPolynomial.eval x (pderiv (castZ hr p.1) (pderiv (castZ hr p.2) L)) -
          (if p.1 = p.2 then 2 * h else 0)| ≤ h / (r : ℝ) :=
      Filter.eventually_all.mpr fun p => hall p.1 p.2
    filter_upwards [hfin] with x hx i j using hx (i, j)
  obtain ⟨ρ₂, hρ₂_pos, hρ₂_spec⟩ := Metric.eventually_nhds_iff.mp (hhess_ev.and hu_max_nhds)
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_spec⟩ := Metric.eventually_nhds_iff.mp hψ_ev_zero
  -- Choose `ρ₃ > 0` with `ρ₃ ≤ min ρ ρ₁` and `∀ y ∈ ball 0 ρ₃, combineZY (φ y) y ∈ ball 0 ρ₂`.
  have hgraph_ev_ρ₂ : ∀ᶠ y in 𝓝 (0 : Fin (n - r) → ℝ),
      combineZY hr (φ y) y ∈ Metric.ball (0 : Fin n → ℝ) ρ₂ := by
    have hcont : ContinuousAt (fun y => combineZY hr (φ y) y) 0 :=
      (hgraph_cdAt 0 (Metric.mem_ball_self hρ_pos)).continuousAt
    have h0 : combineZY hr (φ 0) 0 = 0 := by rw [hφ0, combineZY_zero]
    have hball_nhds : Metric.ball (0 : Fin n → ℝ) ρ₂ ∈ 𝓝 (combineZY hr (φ 0) 0) := by
      rw [h0]; exact Metric.ball_mem_nhds 0 hρ₂_pos
    exact hcont.eventually hball_nhds
  obtain ⟨ρ_g, hρg_pos, hρg_spec⟩ := Metric.eventually_nhds_iff.mp hgraph_ev_ρ₂
  let ρ₃ : ℝ := min (min ρ ρ₁) ρ_g
  have hρ₃_pos : 0 < ρ₃ := lt_min (lt_min hρ_pos hρ₁_pos) hρg_pos
  let U_y : Set (Fin (n - r) → ℝ) := Metric.ball 0 ρ₃
  let ρ₄ : ℝ := min ρ₃ ρ₂
  have hρ₄_pos : 0 < ρ₄ := lt_min hρ₃_pos hρ₂_pos
  let U_x : Set (Fin n → ℝ) := Metric.ball 0 ρ₄
  -- On `U_y`, `L = 0` on the graph, and `u = M` on the graph (since `∇u = 0` along rays `t ↦ t • y`).
  have hUy_L : ∀ y ∈ U_y, MvPolynomial.eval (combineGraph hr φ y) L = 0 := by
    intro y hy
    have h1 : dist y 0 < ρ₁ :=
      lt_of_lt_of_le (Metric.mem_ball.mp hy) (le_trans (min_le_left _ _) (min_le_right _ _))
    exact hρ₁_spec h1
  have hUy_ρ : U_y ⊆ Metric.ball 0 ρ :=
    Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_left _ _))
  have hUy_u : ∀ y ∈ U_y, MvPolynomial.eval (combineGraph hr φ y) u = M := by
    intro y hy
    let γ : ℝ → ℝ := fun t => MvPolynomial.eval (combineGraph hr φ (t • y)) u
    have hγ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ 0 t := by
      intro t ht
      have hty_mem : t • y ∈ U_y := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        have hy_lt : ‖y‖ < ρ₃ := by simpa [U_y, Metric.mem_ball, dist_zero_right] using hy
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg y) ht.2) hy_lt
      have hL0_t : MvPolynomial.eval (combineGraph hr φ (t • y)) L = 0 := hUy_L _ hty_mem
      have hgrad0_t : ∀ m : Fin n,
          MvPolynomial.eval (combineGraph hr φ (t • y)) (pderiv m u) = 0 := by
        have hgs : MvPolynomial.eval (combineGraph hr φ (t • y)) (gradSq u) = 0 := by
          rw [hgrad, map_pow, hL0_t, zero_pow (by omega)]
        rw [gradSq, map_sum] at hgs
        intro m
        have hsq : MvPolynomial.eval (combineGraph hr φ (t • y)) (pderiv m u) ^ 2 = 0 := by
          have := (Finset.sum_eq_zero_iff_of_nonneg
            (fun j _ => by rw [map_pow]; exact sq_nonneg _)).mp hgs m (Finset.mem_univ m)
          simpa [map_pow] using this
        exact sq_eq_zero_iff.mp hsq
      have hdiff_graph : DifferentiableAt ℝ (fun s : ℝ => combineGraph hr φ (s • y)) t := by
        have hcd := hgraph_cdAt (t • y) (hUy_ρ hty_mem)
        have hline : DifferentiableAt ℝ (fun s : ℝ => s • y) t :=
          (differentiableAt_id).smul_const y
        exact DifferentiableAt.comp (f := fun s : ℝ => s • y) t
          (hcd.differentiableAt htop_ne0) hline
      have hcomp : HasDerivAt γ
          ((∑ m : Fin n, MvPolynomial.eval (combineGraph hr φ (t • y)) (pderiv m u) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) m)
            (deriv (fun s : ℝ => combineGraph hr φ (s • y)) t)) t :=
        HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => combineGraph hr φ (s • y)) t
          (hasFDerivAt_eval u (combineGraph hr φ (t • y))) hdiff_graph.hasDerivAt
      have hzero_val : (∑ m : Fin n, MvPolynomial.eval (combineGraph hr φ (t • y)) (pderiv m u) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) m)
          (deriv (fun s : ℝ => combineGraph hr φ (s • y)) t) = 0 := by
        simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul]
        exact Finset.sum_eq_zero fun m _ => by rw [hgrad0_t m, zero_mul]
      rw [← hzero_val]
      exact hcomp
    have hconst : γ 1 = γ 0 := by
      have hmvt : ‖γ 1 - γ 0‖ ≤ 0 :=
        norm_image_sub_le_of_norm_deriv_le_segment_01'
          (fun t ht => (hγ_deriv t ht).hasDerivWithinAt) (fun _ _ => by simp)
      have : γ 1 - γ 0 = 0 := norm_le_zero_iff.mp hmvt
      linarith
    have hγ0 : γ 0 = M := by
      dsimp [γ, combineGraph]; rw [zero_smul, hφ0, combineZY_zero, hu0]
    have hγ1 : γ 1 = MvPolynomial.eval (combineGraph hr φ y) u := by
      dsimp [γ]; rw [one_smul]
    linarith
  -- Strict convexity in `z` on `U_x`: `eval x L = 0 ↔ projY r x ∈ U_y ∧ projZ r hr x = φ (projY r x)`.
  have hUx_L_iff : ∀ x ∈ U_x,
      MvPolynomial.eval x L = 0 ↔ (projY r x ∈ U_y ∧ projZ r hr x = φ (projY r x)) := by
    intro x hx
    have hx_lt : ‖x‖ < ρ₄ := by simpa [U_x, Metric.mem_ball, dist_zero_right] using hx
    have hy_in : projY r x ∈ U_y := by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt (norm_projY_le r x) (lt_of_lt_of_le hx_lt (min_le_left _ _))
    constructor
    · intro hLx
      refine ⟨hy_in, ?_⟩
      by_contra hne
      let y := projY r x
      let z₀ := φ y
      let z := projZ r hr x
      let w : Fin r → ℝ := z - z₀
      have hw_ne : w ≠ 0 := sub_ne_zero.mpr hne
      have hw_sq_pos : 0 < ∑ i : Fin r, w i ^ 2 := by
        have hex : ∃ i : Fin r, w i ≠ 0 := by
          by_contra hall; push Not at hall; exact hw_ne (funext hall)
        obtain ⟨i₀, hi₀⟩ := hex
        exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
          (Finset.single_le_sum (fun i _ => sq_nonneg (w i)) (Finset.mem_univ i₀))
      let x₀ : Fin n → ℝ := combineZY hr z₀ y
      let v : Fin n → ℝ := combineZY hr w 0
      have hx_eq : x₀ + (1 : ℝ) • v = x := by
        rw [one_smul]
        dsimp [x₀, v]
        rw [← combineZY_add, add_zero]
        have : z₀ + w = z := add_sub_cancel _ _
        rw [this, combineZY_projZ_projY]
      have hx₀_in_ρ₂ : x₀ ∈ Metric.ball 0 ρ₂ := by
        have hy_g : dist y 0 < ρ_g :=
          lt_of_lt_of_le (Metric.mem_ball.mp hy_in) (min_le_right _ _)
        exact hρg_spec hy_g
      have hx_in_ρ₂ : x ∈ Metric.ball 0 ρ₂ :=
        Metric.ball_subset_ball (min_le_right _ _) hx
      have hseg_ρ₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1, x₀ + t • v ∈ Metric.ball 0 ρ₂ := by
        intro t ht
        have hconv := (convex_ball (0 : Fin n → ℝ) ρ₂) hx₀_in_ρ₂ hx_in_ρ₂
          (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
        convert hconv using 1
        rw [← hx_eq, one_smul, smul_add]
        ext i; simp; ring
      let f : ℝ → ℝ := fun t => MvPolynomial.eval (x₀ + t • v) L
      let f' : ℝ → ℝ := fun t => ∑ m : Fin n, MvPolynomial.eval (x₀ + t • v) (pderiv m L) * v m
      let f'' : ℝ → ℝ := fun t => ∑ m₁ : Fin n, ∑ m₂ : Fin n,
        MvPolynomial.eval (x₀ + t • v) (pderiv m₂ (pderiv m₁ L)) * v m₂ * v m₁
      have hf_d : ∀ t, HasDerivAt f (f' t) t := fun t => hasDerivAt_eval_line L x₀ v t
      have hf'_d : ∀ t, HasDerivAt f' (f'' t) t := fun t => hasDerivAt_eval_line_deriv L x₀ v t
      have hf0 : f 0 = 0 := by
        dsimp [f]; rw [zero_smul, add_zero]; exact hUy_L y hy_in
      have hf'0 : f' 0 = 0 := by
        dsimp [f']; rw [zero_smul, add_zero, sum_fin_split hr]
        have h1 : (∑ i : Fin r, MvPolynomial.eval x₀ (pderiv (castZ hr i) L) * v (castZ hr i)) = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hφ_gradZ_ρ y (hUy_ρ hy_in) i, zero_mul]
        have h2 : (∑ j : Fin (n - r), MvPolynomial.eval x₀ (pderiv (castY r j) L) * v (castY r j)) = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [v, combineZY_castY]
        rw [h1, h2, add_zero]
      set c₀ : ℝ := h * ∑ i : Fin r, w i ^ 2
      have hc₀_pos : 0 < c₀ := mul_pos hh hw_sq_pos
      have hf''_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1, c₀ ≤ f'' t := by
        intro t ht
        have hxt := (hρ₂_spec (by simpa [Metric.mem_ball] using hseg_ρ₂ t ht)).1
        -- Rewrite `f'' t` as a double sum over `Fin r`.
        have hf''_eq : f'' t = ∑ i : Fin r, ∑ j : Fin r,
            MvPolynomial.eval (x₀ + t • v) (pderiv (castZ hr j) (pderiv (castZ hr i) L)) * w j * w i := by
          dsimp [f'']
          rw [sum_fin_split hr]
          have hY1 : (∑ j : Fin (n - r), ∑ m₂ : Fin n,
              MvPolynomial.eval (x₀ + t • v) (pderiv m₂ (pderiv (castY r j) L)) *
                v m₂ * v (castY r j)) = 0 :=
            Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun _ _ => by simp [v, combineZY_castY]
          rw [hY1, add_zero]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sum_fin_split hr]
          have hY2 : (∑ j : Fin (n - r),
              MvPolynomial.eval (x₀ + t • v) (pderiv (castY r j) (pderiv (castZ hr i) L)) *
                v (castY r j) * v (castZ hr i)) = 0 :=
            Finset.sum_eq_zero fun j _ => by simp [v, combineZY_castY]
          rw [hY2, add_zero]
          refine Finset.sum_congr rfl fun j _ => by simp [v, combineZY_castZ]
        rw [hf''_eq]
        let H_err : Fin r → Fin r → ℝ := fun i j =>
          MvPolynomial.eval (x₀ + t • v) (pderiv (castZ hr j) (pderiv (castZ hr i) L)) -
            (if j = i then 2 * h else 0)
        have hdecomp : (∑ i : Fin r, ∑ j : Fin r,
            MvPolynomial.eval (x₀ + t • v) (pderiv (castZ hr j) (pderiv (castZ hr i) L)) * w j * w i) =
            2 * c₀ + ∑ i : Fin r, ∑ j : Fin r, H_err i j * w j * w i := by
          have hdiag : (∑ i : Fin r, ∑ j : Fin r, (if j = i then 2 * h else 0) * w j * w i) =
              2 * c₀ := by
            have hi : ∀ i : Fin r,
                (∑ j : Fin r, (if j = i then 2 * h else 0) * w j * w i) = 2 * h * w i ^ 2 := by
              intro i
              rw [Finset.sum_eq_single i]
              · simp; ring
              · intro j _ hji; simp [hji]
              · intro hm; exact False.elim (hm (Finset.mem_univ i))
            simp_rw [hi, ← Finset.mul_sum]
            dsimp [c₀]; ring
          rw [← hdiag, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp [H_err]; ring
        rw [hdecomp]
        have herr_le : |∑ i : Fin r, ∑ j : Fin r, H_err i j * w j * w i| ≤ c₀ := by
          calc
            |∑ i : Fin r, ∑ j : Fin r, H_err i j * w j * w i|
                ≤ ∑ i : Fin r, |∑ j : Fin r, H_err i j * w j * w i| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i : Fin r, ∑ j : Fin r, |H_err i j * w j * w i| :=
                  Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i : Fin r, ∑ j : Fin r, (h / (r : ℝ)) * |w j| * |w i| := by
                  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
                  rw [abs_mul, abs_mul]
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (hxt j i) (abs_nonneg _)) (abs_nonneg _)
            _ = (h / (r : ℝ)) * (∑ i : Fin r, |w i|) ^ 2 := by
                  rw [pow_two, Finset.sum_mul, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.mul_sum, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => by ring
            _ ≤ (h / (r : ℝ)) * ((r : ℝ) * ∑ i : Fin r, |w i| ^ 2) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  have hnonneg : (0 : ℝ) ≤ ∑ i : Fin r, ∑ j : Fin r, (|w i| - |w j|) ^ 2 :=
                    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
                  have hsum1 : (∑ i : Fin r, ∑ _j : Fin r, |w i| ^ 2) =
                      (r : ℝ) * ∑ i : Fin r, |w i| ^ 2 := by
                    simp [Finset.mul_sum]
                  have hsum2 : (∑ _i : Fin r, ∑ j : Fin r, |w j| ^ 2) =
                      (r : ℝ) * ∑ j : Fin r, |w j| ^ 2 := by
                    simp
                  have hsum3 : (∑ i : Fin r, ∑ j : Fin r, |w i| * |w j|) =
                      (∑ i : Fin r, |w i|) ^ 2 := by
                    rw [pow_two, Finset.sum_mul]
                    refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
                  have h1 : ∀ i j : Fin r,
                      (|w i| - |w j|) ^ 2 = |w i| ^ 2 + |w j| ^ 2 - 2 * (|w i| * |w j|) :=
                    fun _ _ => by ring
                  have hexp : (∑ i : Fin r, ∑ j : Fin r, (|w i| - |w j|) ^ 2) =
                      (∑ i : Fin r, ∑ _j : Fin r, |w i| ^ 2) +
                        (∑ _i : Fin r, ∑ j : Fin r, |w j| ^ 2) -
                        2 * ∑ i : Fin r, ∑ j : Fin r, |w i| * |w j| := by
                    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
                  rw [hexp, hsum1, hsum2, hsum3] at hnonneg
                  linarith
            _ = c₀ := by
                  simp_rw [sq_abs]
                  dsimp [c₀]
                  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                  field_simp [hr_ne]
        linarith [neg_le_of_abs_le herr_le]
      -- Integrate `f'' ≥ c₀` twice on `[0, 1]` via `monotoneOn_of_hasDerivWithinAt_nonneg`.
      have hf'_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1, c₀ * t ≤ f' t := by
        have hmono : MonotoneOn (fun t : ℝ => f' t - c₀ * t) (Set.Icc 0 1) := by
          refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
            (fun t _ => ((hf'_d t).continuousAt.sub
              (continuousAt_const.mul continuousAt_id)).continuousWithinAt)
            (fun t _ => ((hf'_d t).fun_sub (by simpa using (hasDerivAt_id t).const_mul c₀)).hasDerivWithinAt)
            (fun t ht => ?_)
          have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
          linarith [hf''_ge t ht_icc]
        intro t ht
        have hle := hmono ⟨le_refl 0, zero_le_one⟩ ht ht.1
        dsimp only at hle
        rw [hf'0, mul_zero, sub_self] at hle
        linarith
      have hf_ge : c₀ / 2 ≤ f 1 := by
        have hmono : MonotoneOn (fun t : ℝ => f t - (c₀ / 2) * t ^ 2) (Set.Icc 0 1) := by
          refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t : ℝ => f' t - c₀ * t)
            (convex_Icc 0 1)
            (fun t _ => ((hf_d t).continuousAt.sub
              (continuousAt_const.mul (continuousAt_id.pow 2))).continuousWithinAt)
            (fun t _ => ?_)
            (fun t ht => ?_)
          · have h2 : HasDerivAt (fun s : ℝ => (c₀ / 2) * s ^ 2) (c₀ * t) t := by
              rw [show c₀ * t = (c₀ / 2) * ((2 : ℕ) * t ^ (2 - 1)) by ring]
              exact (hasDerivAt_pow 2 t).const_mul (c₀ / 2)
            exact ((hf_d t).fun_sub h2).hasDerivWithinAt
          · have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
            linarith [hf'_ge t ht_icc]
        have hle := hmono ⟨le_refl 0, zero_le_one⟩ ⟨zero_le_one, le_refl 1⟩ zero_le_one
        dsimp only at hle
        rw [hf0] at hle
        linarith
      have hf1 : f 1 = MvPolynomial.eval x L := by dsimp [f]; rw [hx_eq]
      linarith
    · rintro ⟨hy, hz⟩
      have hx_eq : x = combineGraph hr φ (projY r x) := by
        dsimp [combineGraph]; rw [← hz, combineZY_projZ_projY]
      rw [hx_eq]
      exact hUy_L _ hy
  -- Deduce `eval x u = M ↔ (projY r x ∈ U_y ∧ projZ r hr x = φ (projY r x))` on `U_x`.
  have hUx_u_iff : ∀ x ∈ U_x,
      MvPolynomial.eval x u = M ↔ (projY r x ∈ U_y ∧ projZ r hr x = φ (projY r x)) := by
    intro x hx
    constructor
    · intro hux
      have hloc : IsLocalMax (fun x' : Fin n → ℝ => MvPolynomial.eval x' u) x := by
        have hx_ρ₂ : x ∈ Metric.ball 0 ρ₂ := Metric.ball_subset_ball (min_le_right _ _) hx
        refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx_ρ₂) fun x' hx' => ?_
        dsimp only
        rw [hux]
        exact (hρ₂_spec (by simpa [Metric.mem_ball] using hx')).2
      have hfderiv0 : fderiv ℝ (fun x' : Fin n → ℝ => MvPolynomial.eval x' u) x = 0 :=
        hloc.fderiv_eq_zero
      have hgrad0 : ∀ m : Fin n, MvPolynomial.eval x (pderiv m u) = 0 := by
        intro m
        have h1 := congr_arg (fun L' : (Fin n → ℝ) →L[ℝ] ℝ => L' (Pi.single m 1)) hfderiv0
        rw [zero_apply, fderiv_eval_apply] at h1
        rw [Finset.sum_eq_single m] at h1
        · simpa using h1
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro hm; exact False.elim (hm (Finset.mem_univ m))
      have hLx0 : MvPolynomial.eval x L = 0 := by
        have hgs0 : MvPolynomial.eval x (gradSq u) = 0 := by
          rw [gradSq, map_sum]
          exact Finset.sum_eq_zero fun m _ => by rw [map_pow, hgrad0 m, zero_pow (by decide)]
        rw [hgrad, map_pow] at hgs0
        exact eq_zero_of_pow_eq_zero hgs0
      exact (hUx_L_iff x hx).mp hLx0
    · rintro ⟨hy, hz⟩
      have hx_eq : x = combineGraph hr φ (projY r x) := by
        dsimp [combineGraph]; rw [← hz, combineZY_projZ_projY]
      rw [hx_eq]
      exact hUy_u _ hy
  exact ⟨U_y, U_x, φ, Metric.isOpen_ball, Metric.mem_ball_self hρ₃_pos,
    Metric.isOpen_ball, Metric.mem_ball_self hρ₄_pos,
    hφ_cdOn_ρ.mono hUy_ρ, hφ0, hφ_fderiv0,
    fun y hy => ⟨hUy_L y hy, hUy_u y hy⟩, hUx_L_iff, hUx_u_iff⟩

end SmoothLocalGraph

/-! ### Section 6: Part 2 — Codimension `≥ 2` (Elementary Algebraic Proof, No Jordan–Brouwer) -/

section CodimGeTwo

/-- Finite-union-of-relatively-closed-sets Baire lemma (no Baire Category Theorem needed). -/
lemma finite_union_relClosed_open {X ι : Type*} [TopologicalSpace X]
    (F : Finset ι) (C : ι → Set X) :
    ∀ {s : Set X}, IsOpen s → s.Nonempty →
      (∀ i ∈ F, IsOpen (s \ C i)) → (s ⊆ ⋃ i ∈ F, C i) →
      ∃ i ∈ F, ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ U ⊆ s ∧ U ⊆ C i := by
  classical
  induction F using Finset.induction_on with
  | empty =>
      intro s _ ⟨x, hx⟩ _ hcov
      have := hcov hx
      simp at this
  | @insert a F ha ih =>
      intro s hs_open hs_ne hrel hcov
      by_cases hsub : s ⊆ C a
      · exact ⟨a, Finset.mem_insert_self a F, s, hs_open, hs_ne, Set.Subset.rfl, hsub⟩
      · have hs'_ne : (s \ C a).Nonempty := Set.sdiff_nonempty.mpr hsub
        have hs'_open : IsOpen (s \ C a) := hrel a (Finset.mem_insert_self a F)
        have hrel' : ∀ i ∈ F, IsOpen ((s \ C a) \ C i) := by
          intro i hi
          have heq : (s \ C a) \ C i = (s \ C a) ∩ (s \ C i) := by
            ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto
          rw [heq]
          exact hs'_open.inter (hrel i (Finset.mem_insert_of_mem hi))
        have hcov' : s \ C a ⊆ ⋃ i ∈ F, C i := by
          intro x ⟨hxs, hxna⟩
          have hx_u := hcov hxs
          simp only [Set.mem_iUnion, Finset.mem_insert, exists_prop] at hx_u ⊢
          rcases hx_u with ⟨i, rfl | hiF, hxi⟩
          · exact False.elim (hxna hxi)
          · exact ⟨i, hiF, hxi⟩
        obtain ⟨i, hiF, U, hU_open, hU_ne, hU_sub, hU_C⟩ := ih hs'_open hs'_ne hrel' hcov'
        exact ⟨i, Finset.mem_insert_of_mem hiF, U, hU_open, hU_ne,
          Set.Subset.trans hU_sub Set.sdiff_subset, hU_C⟩

/-- Algebraic helper for Steps B–D of `lemma_codim_ge_two`: an irreducible polynomial
`p₀ ∈ Polynomial (MvPolynomial (Fin m) ℝ)` of positive degree is primitive, is coprime to
`p₀.derivative` over `FractionRing (MvPolynomial (Fin m) ℝ)`, and satisfies Bezout's identity
with any `q` not divisible by `p₀`. -/
private lemma mvPoly_finSucc_bezout {m : ℕ}
    {p₀ : Polynomial (MvPolynomial (Fin m) ℝ)}
    (hp₀_irr : Irreducible p₀) (hp₀_deg_pos : 1 ≤ p₀.natDegree) :
    (∃ (A B : Polynomial (MvPolynomial (Fin m) ℝ)) (D : MvPolynomial (Fin m) ℝ),
      D ≠ 0 ∧ A * p₀ + B * p₀.derivative = Polynomial.C D) ∧
    (∀ q : Polynomial (MvPolynomial (Fin m) ℝ), ¬ (p₀ ∣ q) →
      ∃ (A B : Polynomial (MvPolynomial (Fin m) ℝ)) (D : MvPolynomial (Fin m) ℝ),
        D ≠ 0 ∧ A * p₀ + B * q = Polynomial.C D) := by
  classical
  let R := MvPolynomial (Fin m) ℝ
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  have hp₀_prim : p₀.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    rcases hr with ⟨s, hs⟩
    rcases hp₀_irr.isUnit_or_isUnit hs with hu | hu
    · exact Polynomial.isUnit_C.mp hu
    · exfalso
      have hdeg_s : s.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hdeg_p : p₀.natDegree ≤ 0 := by
        calc p₀.natDegree = (Polynomial.C r * s).natDegree := by rw [hs]
          _ ≤ (Polynomial.C r).natDegree + s.natDegree := Polynomial.natDegree_mul_le
          _ = 0 := by rw [Polynomial.natDegree_C, hdeg_s]
      omega
  let p₀K : Polynomial K := p₀.map ι
  have hp₀K_irr : Irreducible p₀K :=
    hp₀_prim.irreducible_iff_irreducible_map_fraction_map.mp hp₀_irr
  have hp₀K_deg : p₀K.natDegree = p₀.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R K) p₀
  have hbezout : ∀ q : Polynomial R, ¬ (p₀K ∣ q.map ι) →
      ∃ (A B : Polynomial R) (D : R), D ≠ 0 ∧ A * p₀ + B * q = Polynomial.C D := by
    intro q hndvd
    let qK := q.map ι
    have hcop : IsCoprime p₀K qK := by
      let g : Polynomial K := EuclideanDomain.gcd p₀K qK
      have hg_p : g ∣ p₀K := EuclideanDomain.gcd_dvd_left p₀K qK
      have hg_q : g ∣ qK := EuclideanDomain.gcd_dvd_right p₀K qK
      have hg_u : IsUnit g := by
        rcases hp₀K_irr.dvd_iff.mp hg_p with hu | hass
        · exact hu
        · exact False.elim (hndvd (dvd_trans hass.dvd hg_q))
      obtain ⟨u_g, hu_g⟩ := hg_u
      have hab := EuclideanDomain.gcd_eq_gcd_ab p₀K qK
      refine ⟨(u_g⁻¹ : (Polynomial K)ˣ) * EuclideanDomain.gcdA p₀K qK,
        (u_g⁻¹ : (Polynomial K)ˣ) * EuclideanDomain.gcdB p₀K qK, ?_⟩
      calc
        ((u_g⁻¹ : (Polynomial K)ˣ) : Polynomial K) * EuclideanDomain.gcdA p₀K qK * p₀K +
            ((u_g⁻¹ : (Polynomial K)ˣ) : Polynomial K) * EuclideanDomain.gcdB p₀K qK * qK
            = ((u_g⁻¹ : (Polynomial K)ˣ) : Polynomial K) *
                (p₀K * EuclideanDomain.gcdA p₀K qK + qK * EuclideanDomain.gcdB p₀K qK) := by ring
        _ = ((u_g⁻¹ : (Polynomial K)ˣ) : Polynomial K) * (u_g : Polynomial K) := by
            rw [← hab]
            exact congrArg (_ * ·) hu_g.symm
        _ = 1 := Units.inv_mul u_g
    obtain ⟨uK, vK, huv⟩ := hcop
    let coeffs : Finset K := uK.support.image uK.coeff ∪ vK.support.image vK.coeff
    obtain ⟨D, hD0, hD_spec⟩ := exists_common_denom (R := R) coeffs
    have hlift : ∀ (wK : Polynomial K),
        (∀ k ∈ wK.support, wK.coeff k ∈ coeffs) →
        ∃ W : Polynomial R, W.map ι = Polynomial.C (ι D) * wK := by
      intro wK hwK
      choose rW hrW using fun k (hk : k ∈ wK.support) => hD_spec (wK.coeff k) (hwK k hk)
      refine ⟨∑ k ∈ wK.support.attach, Polynomial.monomial k.1 (rW k.1 k.2), ?_⟩
      rw [Polynomial.map_sum]
      ext k
      rw [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
      by_cases hk : k ∈ wK.support
      · rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp only [Polynomial.map_monomial, Polynomial.coeff_monomial_same]
          exact (hrW k hk).symm
        · intro b _ hne
          have hbk : b.1 ≠ k := fun h => hne (Subtype.ext h)
          simp [Polynomial.map_monomial, Polynomial.coeff_monomial, hbk]
        · intro hm; exact False.elim (hm (Finset.mem_attach _ _))
      · have hck : wK.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
        rw [hck, mul_zero, Finset.sum_eq_zero]
        intro b _
        have hbk : b.1 ≠ k := fun h => hk (h ▸ b.2)
        simp [Polynomial.map_monomial, Polynomial.coeff_monomial, hbk]
    obtain ⟨A, hA⟩ := hlift uK fun k hk =>
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hk)
    obtain ⟨B, hB⟩ := hlift vK fun k hk =>
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk)
    refine ⟨A, B, D, hD0, ?_⟩
    apply Polynomial.map_injective ι (IsFractionRing.injective R K)
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, hA, hB]
    calc
      Polynomial.C (ι D) * uK * p₀K + Polynomial.C (ι D) * vK * qK
          = Polynomial.C (ι D) * (uK * p₀K + vK * qK) := by ring
      _ = Polynomial.C (ι D) * 1 := by rw [huv]
      _ = Polynomial.C (ι D) := mul_one _
  constructor
  · have hp₀K_deriv_ne : p₀K.derivative ≠ 0 := by
      intro h0
      have hc := congr_arg (fun p : Polynomial K => p.coeff (p₀K.natDegree - 1)) h0
      rw [Polynomial.coeff_zero, Polynomial.coeff_derivative] at hc
      have hsub : p₀K.natDegree - 1 + 1 = p₀K.natDegree := by omega
      have hcast : ((p₀K.natDegree - 1 : ℕ) : K) + 1 = (p₀K.natDegree : K) := by
        exact_mod_cast hsub
      rw [hsub, hcast] at hc
      have hlc : p₀K.coeff p₀K.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp₀K_irr.ne_zero
      have hnat : ((p₀K.natDegree : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact mul_ne_zero hlc hnat hc
    have hndvd_deriv : ¬ (p₀K ∣ p₀.derivative.map ι) := by
      rw [← Polynomial.derivative_map]
      intro hd
      have hle : p₀K.natDegree ≤ p₀K.derivative.natDegree :=
        Polynomial.natDegree_le_of_dvd hd hp₀K_deriv_ne
      have hlt : p₀K.derivative.natDegree < p₀K.natDegree :=
        Polynomial.natDegree_derivative_lt (by omega)
      omega
    exact hbezout p₀.derivative hndvd_deriv
  · intro q hndvd
    have hndvd_K : ¬ (p₀K ∣ q.map ι) := by
      intro hd
      exact hndvd ((hp₀_prim.dvd_iff_fraction_map_dvd_fraction_map K).mpr hd)
    exact hbezout q hndvd_K

/-- **Part 2 (`lemma_codim_ge_two`)**: Elementary algebraic proof (no Jordan–Brouwer) that a
codimension-`1` local graph inside `Ω` where `L = 0` and `u = M > 0` contradicts connectedness
of `frontier Ω` and the absence of interior local minima of `u` in `Ω`. -/
theorem lemma_codim_ge_two {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (Fin n → ℝ)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hfront_conn : IsConnected (frontier Ω))
    {u L : MvPolynomial (Fin n) ℝ} {M : ℝ} (hM : 0 < M)
    (hu_bdry : ∀ x ∈ frontier Ω, MvPolynomial.eval x u = 0)
    (hu_le : ∀ x ∈ Ω, MvPolynomial.eval x u ≤ M)
    (hu_no_min : ∀ x ∈ Ω, ¬ IsLocalMin (fun y => MvPolynomial.eval y u) x)
    (hL_ne : L ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) {φ : (Fin (n - 1) → ℝ) → ℝ}
    (hφ_cont : ContinuousOn φ (Metric.ball 0 δ))
    (hgraph_mem : ∀ y ∈ Metric.ball 0 δ, combine1 (by omega) (φ y) y ∈ Ω)
    (hgraph_L : ∀ y ∈ Metric.ball 0 δ, MvPolynomial.eval (combine1 (by omega) (φ y) y) L = 0)
    (hgraph_u : ∀ y ∈ Metric.ball 0 δ, MvPolynomial.eval (combine1 (by omega) (φ y) y) u = M) :
    False := by
  classical
  have hn1 : 1 ≤ n := by omega
  -- Step A: Factor `L` into irreducibles and pick an irreducible factor `g₀` vanishing on a
  -- nonempty open subset `U ⊆ ball 0 δ`.
  obtain ⟨factors, hfactors_irr, hfactors_ass⟩ := WfDvdMonoid.exists_factors L hL_ne
  obtain ⟨unit_L, hunit_L⟩ := hfactors_ass
  have hcover : Metric.ball (0 : Fin (n - 1) → ℝ) δ ⊆
      ⋃ g ∈ factors.toFinset, {y : Fin (n - 1) → ℝ |
        MvPolynomial.eval (combine1 hn1 (φ y) y) g = 0} := by
    intro y hy
    have hL0 : MvPolynomial.eval (combine1 hn1 (φ y) y) L = 0 := hgraph_L y hy
    rw [← hunit_L, map_mul] at hL0
    have hunit_ne : MvPolynomial.eval (combine1 hn1 (φ y) y) (unit_L : MvPolynomial (Fin n) ℝ) ≠ 0 := by
      intro h0
      have h1 := congr_arg (MvPolynomial.eval (combine1 hn1 (φ y) y)) unit_L.mul_inv
      rw [map_mul, map_one, h0, zero_mul] at h1
      exact zero_ne_one h1
    have hprod0 : MvPolynomial.eval (combine1 hn1 (φ y) y) factors.prod = 0 :=
      (mul_eq_zero.mp hL0).resolve_right hunit_ne
    rw [map_multiset_prod, Multiset.prod_eq_zero_iff] at hprod0
    obtain ⟨g, hg_mem, hg0⟩ := Multiset.mem_map.mp hprod0
    exact Set.mem_biUnion (Multiset.mem_toFinset.mpr hg_mem) hg0
  have hrel_open : ∀ g ∈ factors.toFinset,
      IsOpen (Metric.ball (0 : Fin (n - 1) → ℝ) δ \
        {y | MvPolynomial.eval (combine1 hn1 (φ y) y) g = 0}) := by
    intro g _
    have hcont_g : ContinuousOn (fun y : Fin (n - 1) → ℝ =>
        MvPolynomial.eval (combine1 hn1 (φ y) y) g) (Metric.ball 0 δ) := by
      have hcomb_cont : ContinuousOn (fun y : Fin (n - 1) → ℝ => combine1 hn1 (φ y) y)
          (Metric.ball 0 δ) := by
        have hpair : ContinuousOn (fun y : Fin (n - 1) → ℝ => (y, fun _ : Fin 1 => φ y))
            (Metric.ball 0 δ) :=
          continuousOn_id.prodMk (continuousOn_pi.mpr fun _ => hφ_cont)
        exact (splitEquiv hn1).continuous.comp_continuousOn hpair
      exact (continuous_eval g).comp_continuousOn hcomb_cont
    have heq : Metric.ball (0 : Fin (n - 1) → ℝ) δ \
        {y | MvPolynomial.eval (combine1 hn1 (φ y) y) g = 0} =
        Metric.ball 0 δ ∩ (fun y => MvPolynomial.eval (combine1 hn1 (φ y) y) g) ⁻¹' ({0} : Set ℝ)ᶜ := by
      ext y; simp
    rw [heq, isOpen_iff_mem_nhds]
    intro y hy
    have hcont_at : ContinuousAt (fun y' : Fin (n - 1) → ℝ =>
        MvPolynomial.eval (combine1 hn1 (φ y') y') g) y :=
      hcont_g.continuousAt (Metric.isOpen_ball.mem_nhds hy.1)
    have h1 : (fun y' => MvPolynomial.eval (combine1 hn1 (φ y') y') g) ⁻¹' ({0} : Set ℝ)ᶜ ∈ 𝓝 y :=
      hcont_at.preimage_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds hy.2)
    exact Filter.inter_mem (Metric.isOpen_ball.mem_nhds hy.1) h1
  obtain ⟨g₀, hg₀_mem, U, hU_open, hU_ne, hU_sub, hU_zero⟩ :=
    finite_union_relClosed_open factors.toFinset
      (fun g => {y | MvPolynomial.eval (combine1 hn1 (φ y) y) g = 0})
      Metric.isOpen_ball ⟨0, Metric.mem_ball_self hδ⟩ hrel_open hcover
  have hg₀_irr : Irreducible g₀ := hfactors_irr g₀ (Multiset.mem_toFinset.mp hg₀_mem)
  -- Step B: Isolate the `0`-th coordinate via `e_mv : MvPolynomial (Fin n) ℝ ≃ₐ[ℝ] Polynomial R`.
  have hmn : (n - 1) + 1 = n := by omega
  let e_fin : Fin ((n - 1) + 1) ≃ Fin n := finCongr hmn
  let e_mv : MvPolynomial (Fin n) ℝ ≃ₐ[ℝ] Polynomial (MvPolynomial (Fin (n - 1)) ℝ) :=
    (MvPolynomial.renameEquiv ℝ e_fin.symm).trans (MvPolynomial.finSuccEquiv ℝ (n - 1))
  have he_mv_eval : ∀ (P : MvPolynomial (Fin n) ℝ) (t : ℝ) (y : Fin (n - 1) → ℝ),
      Polynomial.eval t ((e_mv P).map (MvPolynomial.eval y)) =
        MvPolynomial.eval (combine1 hn1 t y) P := by
    intro P t y
    dsimp [e_mv]
    rw [eval_finSuccEquiv, MvPolynomial.renameEquiv_apply, MvPolynomial.eval_rename]
    refine congrArg (fun f => MvPolynomial.eval f P) (funext fun i => ?_)
    simp only [Function.comp_apply, combine1, combineZY]
    by_cases hi : i.val = 0
    · have hi' : i.val < 1 := by omega
      have hsymm : e_fin.symm i = 0 := by ext; simp [e_fin, hi]
      simp [hi', hsymm]
    · have hi' : ¬ i.val < 1 := by omega
      have hsymm : e_fin.symm i = Fin.succ ⟨i.val - 1, by omega⟩ := by
        ext; simp [e_fin]; omega
      rw [hsymm, Fin.cons_succ]
      simp [hi']
  have he_mv_deriv : ∀ P : MvPolynomial (Fin n) ℝ,
      (e_mv P).derivative = e_mv (pderiv ⟨0, by omega⟩ P) := by
    intro P
    dsimp [e_mv]
    rw [derivative_finSuccEquiv]
    congr 1
    have h0 : e_fin.symm ⟨0, by omega⟩ = 0 := by ext; simp [e_fin]
    have hren : pderiv (e_fin.symm ⟨0, by omega⟩) (MvPolynomial.rename e_fin.symm P) =
        MvPolynomial.rename e_fin.symm (pderiv ⟨0, by omega⟩ P) := by
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p j hp =>
          simp only [map_mul, rename_X, pderiv_mul, pderiv_X, Pi.single_apply, map_add, hp]
          have hiff : e_fin.symm j = e_fin.symm ⟨0, by omega⟩ ↔ j = ⟨0, by omega⟩ :=
            e_fin.symm.injective.eq_iff
          split_ifs with h1 h2 h2
          · simp
          · exact False.elim (h2 (hiff.mp h1))
          · exact False.elim (h1 (hiff.mpr h2))
          · simp
    simpa [h0] using hren
  let p₀ : Polynomial (MvPolynomial (Fin (n - 1)) ℝ) := e_mv g₀
  have hp₀_irr : Irreducible p₀ := irreducible_of_algEquiv e_mv hg₀_irr
  have hp₀_deg_pos : 1 ≤ p₀.natDegree := by
    by_contra hdeg
    have hdeg0 : p₀.natDegree = 0 := by omega
    have hC : p₀ = Polynomial.C (p₀.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : p₀.coeff 0 = 0 := by
      refine eval_eq_zero_of_open_nonempty hU_open hU_ne fun y hy => ?_
      have hv : MvPolynomial.eval (combine1 hn1 (φ y) y) g₀ = 0 := hU_zero hy
      rw [← he_mv_eval g₀ (φ y) y] at hv
      change Polynomial.eval (φ y) (p₀.map (MvPolynomial.eval y)) = 0 at hv
      rw [hC, Polynomial.map_C, Polynomial.eval_C] at hv
      exact hv
    apply hp₀_irr.ne_zero
    rw [hC, hc0, map_zero]
  obtain ⟨⟨A_d, B_d, D_d, hDd_ne, hbez_d⟩, hbez_ndvd⟩ :=
    mvPoly_finSucc_bezout hp₀_irr hp₀_deg_pos
  -- Step C: Find `y₁ ∈ U` with `eval (combine1 hn1 (φ y₁) y₁) (pderiv 0 g₀) ≠ 0`.
  have hex_y₁ : ∃ y₁ ∈ U, MvPolynomial.eval y₁ D_d ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hDd_ne (eval_eq_zero_of_open_nonempty hU_open hU_ne hall)
  obtain ⟨y₁, hy₁_U, hy₁_D⟩ := hex_y₁
  let b₁ : Fin n → ℝ := combine1 hn1 (φ y₁) y₁
  have hb₁_Ω : b₁ ∈ Ω := hgraph_mem y₁ (hU_sub hy₁_U)
  have hb₁_g₀ : MvPolynomial.eval b₁ g₀ = 0 := hU_zero hy₁_U
  have hb₁_pderiv : MvPolynomial.eval b₁ (pderiv ⟨0, by omega⟩ g₀) ≠ 0 := by
    have hev := congr_arg (fun P : Polynomial (MvPolynomial (Fin (n - 1)) ℝ) =>
      Polynomial.eval (φ y₁) (P.map (MvPolynomial.eval y₁))) hbez_d
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at hev
    rw [he_mv_eval g₀ (φ y₁) y₁, hb₁_g₀, mul_zero, zero_add] at hev
    rw [he_mv_deriv g₀, he_mv_eval (pderiv ⟨0, by omega⟩ g₀) (φ y₁) y₁] at hev
    intro h0
    rw [h0, mul_zero] at hev
    exact hy₁_D hev.symm
  -- Step D: Prove `g₀ ∣ (u - C M)`!
  have hg₀_dvd : g₀ ∣ (u - C M) := by
    by_contra hndvd_mv
    have hndvd_R : ¬ (p₀ ∣ e_mv (u - C M)) := by
      intro hd
      obtain ⟨s, hs⟩ := hd
      apply hndvd_mv
      refine ⟨e_mv.symm s, ?_⟩
      have := congr_arg e_mv.symm hs
      simpa [p₀] using this
    obtain ⟨A_u, B_u, D_u, hDu_ne, hbez_u⟩ := hbez_ndvd (e_mv (u - C M)) hndvd_R
    have hDu_zero : ∀ y ∈ U, MvPolynomial.eval y D_u = 0 := by
      intro y hy
      have hev := congr_arg (fun P : Polynomial (MvPolynomial (Fin (n - 1)) ℝ) =>
        Polynomial.eval (φ y) (P.map (MvPolynomial.eval y))) hbez_u
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at hev
      rw [he_mv_eval g₀ (φ y) y, he_mv_eval (u - C M) (φ y) y] at hev
      have hg0 : MvPolynomial.eval (combine1 hn1 (φ y) y) g₀ = 0 := hU_zero hy
      have hu0 : MvPolynomial.eval (combine1 hn1 (φ y) y) (u - C M) = 0 := by
        rw [map_sub, eval_C, hgraph_u y (hU_sub hy), sub_self]
      rw [hg0, hu0, mul_zero, mul_zero, add_zero] at hev
      exact hev.symm
    exact hDu_ne (eval_eq_zero_of_open_nonempty hU_open hU_ne hDu_zero)
  -- Step E: Constant sign of `g₀` on `frontier Ω`; orient to `g₁ < 0` on `frontier Ω`.
  have hg₀_zero_imp : ∀ x, MvPolynomial.eval x g₀ = 0 → MvPolynomial.eval x u = M := by
    intro x hx
    obtain ⟨q, hq⟩ := hg₀_dvd
    have hev := congr_arg (MvPolynomial.eval x) hq
    rw [map_sub, eval_C, map_mul, hx, zero_mul] at hev
    linarith
  have hg₀_front_ne : ∀ x ∈ frontier Ω, MvPolynomial.eval x g₀ ≠ 0 := by
    intro x hx h0
    have h1 := hg₀_zero_imp x h0
    have h2 := hu_bdry x hx
    linarith
  have hg₀_const_sign : (∀ x ∈ frontier Ω, MvPolynomial.eval x g₀ < 0) ∨
      (∀ x ∈ frontier Ω, 0 < MvPolynomial.eval x g₀) := by
    by_contra hboth
    push Not at hboth
    obtain ⟨⟨a, ha_fr, ha_ge⟩, ⟨b, hb_fr, hb_le⟩⟩ := hboth
    have ha_pos : 0 < MvPolynomial.eval a g₀ :=
      lt_of_le_of_ne ha_ge (Ne.symm (hg₀_front_ne a ha_fr))
    have hb_neg : MvPolynomial.eval b g₀ < 0 :=
      lt_of_le_of_ne hb_le (hg₀_front_ne b hb_fr)
    have himg_conn : IsPreconnected ((fun x => MvPolynomial.eval x g₀) '' frontier Ω) :=
      hfront_conn.isPreconnected.image _ (continuous_eval g₀).continuousOn
    have hord : Set.OrdConnected ((fun x => MvPolynomial.eval x g₀) '' frontier Ω) :=
      isPreconnected_iff_ordConnected.mp himg_conn
    have h0_mem : (0 : ℝ) ∈ (fun x => MvPolynomial.eval x g₀) '' frontier Ω :=
      hord.out ⟨b, hb_fr, rfl⟩ ⟨a, ha_fr, rfl⟩ ⟨le_of_lt hb_neg, le_of_lt ha_pos⟩
    obtain ⟨x₀, hx₀_fr, hx₀_eq⟩ := h0_mem
    exact hg₀_front_ne x₀ hx₀_fr hx₀_eq
  let g₁ : MvPolynomial (Fin n) ℝ :=
    if ∀ x ∈ frontier Ω, MvPolynomial.eval x g₀ < 0 then g₀ else -g₀
  have hg₁_front_neg : ∀ x ∈ frontier Ω, MvPolynomial.eval x g₁ < 0 := by
    dsimp [g₁]
    split_ifs with hneg
    · exact hneg
    · intro x hx
      have hpos : 0 < MvPolynomial.eval x g₀ := (hg₀_const_sign.resolve_left hneg) x hx
      rw [map_neg]; linarith
  have hg₁_zero_imp : ∀ x, MvPolynomial.eval x g₁ = 0 → MvPolynomial.eval x u = M := by
    intro x hx
    apply hg₀_zero_imp x
    dsimp [g₁] at hx
    split_ifs at hx
    · exact hx
    · rw [map_neg, neg_eq_zero] at hx; exact hx
  have hb₁_g₁ : MvPolynomial.eval b₁ g₁ = 0 := by
    dsimp [g₁]; split_ifs <;> simp [hb₁_g₀]
  have hb₁_pderiv₁ : MvPolynomial.eval b₁ (pderiv ⟨0, by omega⟩ g₁) ≠ 0 := by
    dsimp [g₁]
    split_ifs
    · exact hb₁_pderiv
    · rw [map_neg, map_neg]; exact neg_ne_zero.mpr hb₁_pderiv
  -- Step F: Define `D_set = {x ∈ Ω | 0 < eval x g₁}`; show nonempty, open, bounded, `u = M` on `frontier D_set`.
  let D_set : Set (Fin n → ℝ) := {x ∈ Ω | 0 < MvPolynomial.eval x g₁}
  have hD_open : IsOpen D_set := by
    change IsOpen (Ω ∩ {x : Fin n → ℝ | (0 : ℝ) < MvPolynomial.eval x g₁})
    exact hΩ_open.inter (isOpen_lt continuous_const (continuous_eval g₁))
  have hD_sub : D_set ⊆ Ω := fun _ hx => hx.1
  have hD_ne : D_set.Nonempty := by
    let e0 : Fin n → ℝ := Pi.single ⟨0, by omega⟩ 1
    let d₀ : ℝ := MvPolynomial.eval b₁ (pderiv ⟨0, by omega⟩ g₁)
    have hd₀_ne : d₀ ≠ 0 := hb₁_pderiv₁
    have hline_d : HasDerivAt (fun t : ℝ => MvPolynomial.eval (b₁ + t • e0) g₁) d₀ 0 := by
      have h := hasDerivAt_eval_line g₁ b₁ e0 0
      rw [zero_smul, add_zero] at h
      convert h using 1
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp [e0, d₀]
      · intro i _ hi; simp [e0, Pi.single_eq_of_ne hi]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    -- By definition of `HasDerivAt`, `slope` converges to `d₀ ≠ 0`.
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hline_d
    have hΩ_ev : ∀ᶠ t in 𝓝 (0 : ℝ), b₁ + t • e0 ∈ Ω := by
      have hcont : ContinuousAt (fun t : ℝ => b₁ + t • e0) 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      exact hcont.eventually (by simpa using hΩ_open.mem_nhds hb₁_Ω)
    have hslope_pos : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        0 < (t⁻¹ * MvPolynomial.eval (b₁ + t • e0) g₁) * d₀ := by
      have hpos_d : 0 < d₀ * d₀ := mul_self_pos.mpr hd₀_ne
      have hmul : Tendsto (fun t : ℝ => (t⁻¹ * MvPolynomial.eval (b₁ + t • e0) g₁) * d₀)
          (𝓝[≠] 0) (𝓝 (d₀ * d₀)) := by
        have h1 := hslope.mul_const d₀
        simpa [hb₁_g₁, sub_zero, smul_eq_mul] using h1
      exact hmul.eventually (Ioi_mem_nhds hpos_d)
    have hboth : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        b₁ + t • e0 ∈ Ω ∧ 0 < (t⁻¹ * MvPolynomial.eval (b₁ + t • e0) g₁) * d₀ :=
      Filter.inter_mem (nhdsWithin_le_nhds hΩ_ev) hslope_pos
    rcases lt_or_gt_of_ne hd₀_ne with hd_neg | hd_pos
    · -- Pick `t < 0` close to `0`.
      have hmem : ∀ᶠ t in 𝓝[<] (0 : ℝ),
          b₁ + t • e0 ∈ Ω ∧ 0 < (t⁻¹ * MvPolynomial.eval (b₁ + t • e0) g₁) * d₀ :=
        nhdsWithin_mono 0 (show Set.Iio (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from fun t ht => ne_of_lt ht) hboth
      have hex : ∀ᶠ t in 𝓝[<] (0 : ℝ),
          t < 0 ∧ (b₁ + t • e0 ∈ Ω ∧ 0 < (t⁻¹ * MvPolynomial.eval (b₁ + t • e0) g₁) * d₀) :=
        Filter.inter_mem self_mem_nhdsWithin hmem
      obtain ⟨t, ht_neg, ht_Ω, ht_pos⟩ := hex.exists
      have hg_pos : 0 < MvPolynomial.eval (b₁ + t • e0) g₁ := by
        have htinv_d : 0 < t⁻¹ * d₀ := mul_pos_of_neg_of_neg (inv_lt_zero.mpr ht_neg) hd_neg
        have hre : (t⁻¹ * MvPolynomial.eval (b₁ + t • e0) g₁) * d₀ =
            (t⁻¹ * d₀) * MvPolynomial.eval (b₁ + t • e0) g₁ := by ring
        rw [hre] at ht_pos
        exact pos_of_mul_pos_right ht_pos (le_of_lt htinv_d)
      exact ⟨b₁ + t • e0, ht_Ω, hg_pos⟩
    · -- Pick `t > 0` close to `0`.
      have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          b₁ + t • e0 ∈ Ω ∧ 0 < (t⁻¹ * MvPolynomial.eval (b₁ + t • e0) g₁) * d₀ :=
        nhdsWithin_mono 0 (show Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from fun t ht => ne_of_gt ht) hboth
      have hex : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          0 < t ∧ (b₁ + t • e0 ∈ Ω ∧ 0 < (t⁻¹ * MvPolynomial.eval (b₁ + t • e0) g₁) * d₀) :=
        Filter.inter_mem self_mem_nhdsWithin hmem
      obtain ⟨t, ht_pos_t, ht_Ω, ht_pos⟩ := hex.exists
      have hg_pos : 0 < MvPolynomial.eval (b₁ + t • e0) g₁ := by
        have htinv_d : 0 < t⁻¹ * d₀ := mul_pos (inv_pos.mpr ht_pos_t) hd_pos
        have hre : (t⁻¹ * MvPolynomial.eval (b₁ + t • e0) g₁) * d₀ =
            (t⁻¹ * d₀) * MvPolynomial.eval (b₁ + t • e0) g₁ := by ring
        rw [hre] at ht_pos
        exact pos_of_mul_pos_right ht_pos (le_of_lt htinv_d)
      exact ⟨b₁ + t • e0, ht_Ω, hg_pos⟩
  have hfront_D_u : ∀ x ∈ frontier D_set, MvPolynomial.eval x u = M := by
    intro x hx
    have hx_clD : x ∈ closure D_set := hx.1
    have hx_notD : x ∉ D_set := by
      have := hx.2
      rwa [hD_open.interior_eq] at this
    have hx_clΩ : x ∈ closure Ω := closure_mono hD_sub hx_clD
    have hx_g1_nonneg : 0 ≤ MvPolynomial.eval x g₁ := by
      have hcl : D_set ⊆ {y | 0 ≤ MvPolynomial.eval y g₁} := fun y hy => le_of_lt hy.2
      have hclosed : IsClosed {y : Fin n → ℝ | 0 ≤ MvPolynomial.eval y g₁} :=
        isClosed_le continuous_const (continuous_eval g₁)
      exact (closure_minimal hcl hclosed) hx_clD
    have hx_not_frΩ : x ∉ frontier Ω := fun hfr => not_lt_of_ge hx_g1_nonneg (hg₁_front_neg x hfr)
    have hx_Ω : x ∈ Ω := by
      have hdecomp : closure Ω = Ω ∪ frontier Ω := by
        calc closure Ω = interior Ω ∪ frontier Ω := closure_eq_interior_union_frontier Ω
          _ = Ω ∪ frontier Ω := by rw [hΩ_open.interior_eq]
      rw [hdecomp] at hx_clΩ
      exact hx_clΩ.resolve_right hx_not_frΩ
    have hx_g1_le0 : MvPolynomial.eval x g₁ ≤ 0 := by
      by_contra hpos
      exact hx_notD ⟨hx_Ω, lt_of_not_ge hpos⟩
    exact hg₁_zero_imp x (le_antisymm hx_g1_le0 hx_g1_nonneg)
  -- Step G: Compactness of `closure D_set` yields an interior local minimum of `u` in `D_set ⊆ Ω`.
  have hclD_comp : IsCompact (closure D_set) := (hΩ_bdd.subset hD_sub).isCompact_closure
  obtain ⟨x_star, hx_star_cl, hx_star_min⟩ :=
    hclD_comp.exists_isMinOn (hD_ne.mono subset_closure) (continuous_eval u).continuousOn
  have hx_star_lt_M : MvPolynomial.eval x_star u < M := by
    by_contra hge
    push Not at hge
    have hu_const_D : ∀ x ∈ D_set, MvPolynomial.eval x (u - C M) = 0 := by
      intro x hx
      rw [map_sub, eval_C]
      have h1 : MvPolynomial.eval x_star u ≤ MvPolynomial.eval x u :=
        hx_star_min (subset_closure hx)
      have h2 : MvPolynomial.eval x u ≤ M := hu_le x (hD_sub hx)
      linarith
    have hu_eq_M : u - C M = 0 := eval_eq_zero_of_open_nonempty hD_open hD_ne hu_const_D
    obtain ⟨x_fr, hx_fr⟩ := hfront_conn.nonempty
    have hev := congr_arg (MvPolynomial.eval x_fr) hu_eq_M
    rw [map_sub, eval_C, map_zero, hu_bdry x_fr hx_fr] at hev
    linarith
  have hx_star_not_fr : x_star ∉ frontier D_set := fun hfr =>
    ne_of_lt hx_star_lt_M (hfront_D_u x_star hfr)
  have hx_star_D : x_star ∈ D_set := by
    have hdecomp : closure D_set = D_set ∪ frontier D_set := by
      calc closure D_set = interior D_set ∪ frontier D_set :=
            closure_eq_interior_union_frontier D_set
        _ = D_set ∪ frontier D_set := by rw [hD_open.interior_eq]
    rw [hdecomp] at hx_star_cl
    exact hx_star_cl.resolve_right hx_star_not_fr
  have hloc_min : IsLocalMin (fun y => MvPolynomial.eval y u) x_star :=
    Filter.eventually_of_mem (hD_open.mem_nhds hx_star_D) fun y hy =>
      hx_star_min (subset_closure hy)
  exact hu_no_min x_star (hD_sub hx_star_D) hloc_min

/-- Corollary combining Parts 1 and 2: if the local radial model holds at `0 ∈ Ω` with `1 ≤ r ≤ n`
and `n ≥ 2` on a bounded open domain `Ω` with connected frontier and no interior local minima,
then `2 ≤ r` (the codimension of the maximum set at `0` is at least `2`). -/
theorem lemma_codim_ge_two_of_local_graph {n r k : ℕ}
    (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n) (hk : 2 ≤ k)
    {Ω : Set (Fin n → ℝ)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hfront_conn : IsConnected (frontier Ω)) (h0_mem : (0 : Fin n → ℝ) ∈ Ω)
    {u L : MvPolynomial (Fin n) ℝ} {M c h : ℝ} (hM : 0 < M) (hc : c < 0) (hh : 0 < h)
    (hgrad : gradSq u = L ^ (2 * k - 1))
    (hL_nonneg : ∀ x : Fin n → ℝ, 0 ≤ MvPolynomial.eval x L)
    (hu_bdry : ∀ x ∈ frontier Ω, MvPolynomial.eval x u = 0)
    (hu_le : ∀ x ∈ Ω, MvPolynomial.eval x u ≤ M)
    (hu_no_min : ∀ x ∈ Ω, ¬ IsLocalMin (fun y => MvPolynomial.eval y u) x)
    (hu_low : ∀ j < 2 * k, homogeneousComponent j (u - C M) = 0)
    (hu_lead : homogeneousComponent (2 * k) (u - C M) = radialModel r (c / (2 * k : ℝ)) k)
    (hL_low : ∀ j < 2, homogeneousComponent j L = 0)
    (hL_lead : homogeneousComponent 2 L = C h * radialQuad n r) :
    2 ≤ r := by
  by_contra hr_lt
  have hr_eq1 : r = 1 := by omega
  subst hr_eq1
  have hu_max_nhds : ∀ᶠ x in 𝓝 (0 : Fin n → ℝ), MvPolynomial.eval x u ≤ M :=
    Filter.eventually_of_mem (hΩ_open.mem_nhds h0_mem) hu_le
  obtain ⟨U_y, _, φ, hUy_open, h0_Uy, _, _, hφ_cd, hφ0, _, hUy_spec, _, _⟩ :=
    lemma_smooth_local_graph (le_refl 1) (by omega : 1 < n) hk hc hh hgrad hL_nonneg
      hu_max_nhds hu_low hu_lead hL_low hL_lead
  have hL_ne : L ≠ 0 := by
    intro h0
    have h2 := hL_lead
    rw [h0, map_zero] at h2
    have hev := congr_arg (MvPolynomial.eval (Pi.single ⟨0, by omega⟩ 1)) h2
    simp only [map_zero, map_mul, eval_C, radialQuad, map_sum, map_pow, eval_X] at hev
    rw [Finset.sum_eq_single ⟨0, by omega⟩] at hev
    · simp at hev; linarith
    · intro i hi hne
      have hi1 : i.val < 1 := (Finset.mem_filter.mp hi).2
      exfalso; apply hne; ext; dsimp; omega
    · intro hnot
      exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, show (0 : ℕ) < 1 by omega⟩))
  -- Shrink `U_y` to an open ball `ball 0 δ` whose graph stays inside `Ω`.
  have hgraph_cont : ContinuousOn (fun y : Fin (n - 1) → ℝ => combineGraph (by omega) φ y) U_y := by
    have hpair : ContinuousOn (fun y : Fin (n - 1) → ℝ => (y, φ y)) U_y :=
      continuousOn_id.prodMk hφ_cd.continuousOn
    exact (splitEquiv (by omega : 1 ≤ n)).continuous.comp_continuousOn hpair
  have hgraph_ev : ∀ᶠ y in 𝓝 (0 : Fin (n - 1) → ℝ),
      y ∈ U_y ∧ combineGraph (by omega) φ y ∈ Ω := by
    have hcont0 : ContinuousAt (fun y => combineGraph (by omega) φ y) 0 :=
      hgraph_cont.continuousAt (hUy_open.mem_nhds h0_Uy)
    have h0_g : combineGraph (by omega) φ 0 = 0 := by
      dsimp [combineGraph]; rw [hφ0, combineZY_zero]
    have hΩ_nhds : Ω ∈ 𝓝 (combineGraph (by omega : 1 ≤ n) φ 0) := by
      rw [h0_g]; exact hΩ_open.mem_nhds h0_mem
    exact Filter.inter_mem (hUy_open.mem_nhds h0_Uy) (hcont0.eventually hΩ_nhds)
  obtain ⟨δ, hδ_pos, hδ_spec⟩ := Metric.eventually_nhds_iff.mp hgraph_ev
  let φ₁ : (Fin (n - 1) → ℝ) → ℝ := fun y => φ y 0
  have hcomb_eq : ∀ y, combine1 (by omega : 1 ≤ n) (φ₁ y) y = combineGraph (by omega) φ y := by
    intro y
    dsimp [combine1, combineGraph]
    congr 1
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi; rfl
  have hφ₁_cont : ContinuousOn φ₁ (Metric.ball 0 δ) := by
    refine (continuous_apply (0 : Fin 1)).comp_continuousOn ?_
    exact hφ_cd.continuousOn.mono fun y hy => (hδ_spec (by simpa [Metric.mem_ball] using hy)).1
  exact lemma_codim_ge_two hn hΩ_open hΩ_bdd hfront_conn hM hu_bdry hu_le hu_no_min hL_ne
    hδ_pos hφ₁_cont
    (fun y hy => by rw [hcomb_eq]; exact (hδ_spec (by simpa [Metric.mem_ball] using hy)).2)
    (fun y hy => by rw [hcomb_eq]; exact (hUy_spec y (hδ_spec (by simpa [Metric.mem_ball] using hy)).1).1)
    (fun y hy => by rw [hcomb_eq]; exact (hUy_spec y (hδ_spec (by simpa [Metric.mem_ball] using hy)).1).2)

end CodimGeTwo

end PHarmonicPoly.TheoremCSmooth

