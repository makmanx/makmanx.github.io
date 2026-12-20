import LewisContact.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Theorem C — Normal Coordinates, Local Cone Lemma (Lemma 5.1), and Complex Null Normal Lines (Lemma 5.4)

This file formalizes from `AVY_Dec20.tex`:
1. Explicit smooth normal coordinates around a local smooth graph `σ(y) = (φ(y), y)` of
   codimension `r` (`2 ≤ r ≤ n`, seamlessly covering the point case `r = n`), with an explicit
   Gram–Schmidt orthonormal normal frame `ν₁(y), ..., νᵣ(y)`, affine normal map
   `X(y, z) = σ(y) + ∑ i, zᵢ νᵢ(y)`, metric `g(y, z) = (DX)ᵀ DX`, and the exact normal identities
   `∇S = 2(X - σ)`, `∇S · ∇ = 2E`, `∇S · ∇S = 4S` (`\eqref{avybc:normal}`).
2. Polynomial reduction modulo `S = z · z` (`\eqref{avybc:reduction}`) and cone nonvanishing
   for `r ≥ 2`.
3. Local scaling-limit lemma (`lemma_cone_local`, **Lemma 5.1** `avybc:cone` for `t ↓ 0, β > 2`)
   via the bilinear gradient operator `ℬ`, Lagrange interpolation, and root-multiplicity counting.
4. Complex null normal lines (**Lemma 5.4** `avybc:lines`, `lemma_complex_null_normal_lines`):
   if `G(u) ∣ q(u)` and `u(X(y, z)) - M` has leading term `(c(y)/(2k)) (z · z)^k` with `c(y) < 0`
   on the patch, then `S^k` divides `u(X(y, z)) - M` in `z`, and `u(t ζ) = M` for all `t ∈ ℂ`
   and every complex null normal vector `ζ`.
-/

noncomputable section

open scoped BigOperators Matrix ContDiff Topology
open MvPolynomial LewisContact Filter

namespace PHarmonicPoly.TheoremCLines

/-! ## Section 1: Coordinate Splitting, Real/Complex Dot Products, and Basic Helpers -/

section Helpers

/-- Lift a real multivariate polynomial to `ℂ`. -/
def ofRealPoly {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℂ :=
  MvPolynomial.map Complex.ofRealHom p

/-- Real Euclidean dot product on `ℝᵏ`. -/
def dotR {k : ℕ} (u v : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, u i * v i

/-- Combine a normal vector `a : Fin r → α` and tangential vector `b : Fin (n - r) → α`
into `Fin n → α` (for `r ≤ n`). When `r = n`, this is identically `a`. -/
def combine {n r : ℕ} (hr : r ≤ n) {α : Type*} (a : Fin r → α) (b : Fin (n - r) → α) :
    Fin n → α :=
  fun i =>
    if h : i.val < r then a ⟨i.val, h⟩
    else b ⟨i.val - r, by omega⟩

/-- Extract the first `r` (normal) coordinates from `Fin n → α`. -/
def splitNormal {n r : ℕ} (hr : r ≤ n) {α : Type*} (w : Fin n → α) : Fin r → α :=
  fun i => w ⟨i.val, lt_of_lt_of_le i.isLt hr⟩

/-- Extract the last `n - r` (tangential) coordinates from `Fin n → α`. -/
def splitTangent {n r : ℕ} (hr : r ≤ n) {α : Type*} (w : Fin n → α) : Fin (n - r) → α :=
  fun j => w ⟨r + j.val, by omega⟩

/-- Lift a complex normal coordinate vector `ζ : Fin r → ℂ` via a real normal frame
`ν : Fin r → Fin n → ℝ` into `ℂⁿ`. -/
def liftNormal {n r : ℕ} (ν : Fin r → Fin n → ℝ) (ζ : Fin r → ℂ) : Fin n → ℂ :=
  fun j => ∑ i : Fin r, ζ i * (ν i j : ℂ)

/-- Directional partial derivative along coordinate `j : Fin m`. -/
def pderivY {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin m) (f : (Fin m → ℝ) → F) (y : Fin m → ℝ) : F :=
  fderiv ℝ f y (Pi.single j 1)

lemma dotR_comm {k : ℕ} (u v : Fin k → ℝ) : dotR u v = dotR v u := by
  simp only [dotR, mul_comm]

@[simp]
lemma dotR_zero_left {k : ℕ} (v : Fin k → ℝ) : dotR 0 v = 0 := by
  simp [dotR]

@[simp]
lemma dotR_zero_right {k : ℕ} (u : Fin k → ℝ) : dotR u 0 = 0 := by
  simp [dotR]

@[simp]
lemma dotR_add_left {k : ℕ} (u₁ u₂ v : Fin k → ℝ) :
    dotR (u₁ + u₂) v = dotR u₁ v + dotR u₂ v := by
  simp only [dotR, Pi.add_apply, add_mul, Finset.sum_add_distrib]

@[simp]
lemma dotR_add_right {k : ℕ} (u v₁ v₂ : Fin k → ℝ) :
    dotR u (v₁ + v₂) = dotR u v₁ + dotR u v₂ := by
  simp only [dotR, Pi.add_apply, mul_add, Finset.sum_add_distrib]

@[simp]
lemma dotR_sub_left {k : ℕ} (u₁ u₂ v : Fin k → ℝ) :
    dotR (u₁ - u₂) v = dotR u₁ v - dotR u₂ v := by
  simp only [dotR, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

@[simp]
lemma dotR_sub_right {k : ℕ} (u v₁ v₂ : Fin k → ℝ) :
    dotR u (v₁ - v₂) = dotR u v₁ - dotR u v₂ := by
  simp only [dotR, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

@[simp]
lemma dotR_smul_left {k : ℕ} (c : ℝ) (u v : Fin k → ℝ) :
    dotR (c • u) v = c * dotR u v := by
  simp only [dotR, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

@[simp]
lemma dotR_smul_right {k : ℕ} (c : ℝ) (u v : Fin k → ℝ) :
    dotR u (c • v) = c * dotR u v := by
  rw [dotR_comm, dotR_smul_left, dotR_comm]

lemma dotR_sum_left {k : ℕ} {ι : Type*} (s : Finset ι) (u : ι → Fin k → ℝ) (v : Fin k → ℝ) :
    dotR (∑ i ∈ s, u i) v = ∑ i ∈ s, dotR (u i) v := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma dotR_sum_right {k : ℕ} {ι : Type*} (s : Finset ι) (u : Fin k → ℝ) (v : ι → Fin k → ℝ) :
    dotR u (∑ i ∈ s, v i) = ∑ i ∈ s, dotR u (v i) := by
  rw [dotR_comm, dotR_sum_left]
  exact Finset.sum_congr rfl fun _ _ => dotR_comm _ _

lemma dotR_self_nonneg {k : ℕ} (u : Fin k → ℝ) : 0 ≤ dotR u u :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

lemma dotR_self_eq_zero_iff {k : ℕ} (u : Fin k → ℝ) : dotR u u = 0 ↔ u = 0 := by
  rw [dotR, Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (u i)]
  simp [funext_iff]

@[simp]
lemma splitNormal_combine {n r : ℕ} (hr : r ≤ n) {α : Type*}
    (a : Fin r → α) (b : Fin (n - r) → α) :
    splitNormal hr (combine hr a b) = a := by
  ext i
  simp [splitNormal, combine, i.isLt]

@[simp]
lemma splitTangent_combine {n r : ℕ} (hr : r ≤ n) {α : Type*}
    (a : Fin r → α) (b : Fin (n - r) → α) :
    splitTangent hr (combine hr a b) = b := by
  ext j
  have hnot : ¬ (r + j.val < r) := by omega
  simp [splitTangent, combine, hnot]

@[simp]
lemma combine_split {n r : ℕ} (hr : r ≤ n) {α : Type*} (w : Fin n → α) :
    combine hr (splitNormal hr w) (splitTangent hr w) = w := by
  ext i
  simp only [combine, splitNormal, splitTangent]
  split_ifs with h
  · rfl
  · congr 1; ext; dsimp; omega

@[simp]
lemma combine_zero {n r : ℕ} (hr : r ≤ n) {α : Type*} [Zero α] :
    combine hr (0 : Fin r → α) (0 : Fin (n - r) → α) = 0 := by
  ext i
  simp [combine]

@[simp]
lemma combine_add {n r : ℕ} (hr : r ≤ n) {α : Type*} [Add α]
    (a₁ a₂ : Fin r → α) (b₁ b₂ : Fin (n - r) → α) :
    combine hr (a₁ + a₂) (b₁ + b₂) = combine hr a₁ b₁ + combine hr a₂ b₂ := by
  ext i
  simp only [combine, Pi.add_apply]
  split_ifs <;> rfl

@[simp]
lemma combine_smul {n r : ℕ} (hr : r ≤ n) {R α : Type*} [SMul R α]
    (c : R) (a : Fin r → α) (b : Fin (n - r) → α) :
    combine hr (c • a) (c • b) = c • combine hr a b := by
  ext i
  simp only [combine, Pi.smul_apply]
  split_ifs <;> rfl

lemma sum_combine {n r : ℕ} (hr : r ≤ n) {α : Type*} [AddCommMonoid α]
    (f : Fin n → α) :
    ∑ i : Fin n, f i =
      (∑ a : Fin r, f ⟨a.val, lt_of_lt_of_le a.isLt hr⟩) +
        (∑ b : Fin (n - r), f ⟨r + b.val, by omega⟩) := by
  classical
  have hpart : (Finset.univ : Finset (Fin n)) =
      Finset.univ.filter (fun i : Fin n => i.val < r) ∪
        Finset.univ.filter (fun i : Fin n => ¬ i.val < r) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact em (i.val < r)
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin n => i.val < r))
      (Finset.univ.filter (fun i : Fin n => ¬ i.val < r)) := by
    rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h2 h1
  rw [hpart, Finset.sum_union hdisj]
  congr 1
  · refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x _ y _ h; exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) h)
    · intro a _
      exact ⟨⟨a.val, lt_of_lt_of_le a.isLt hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩,
        by ext; rfl⟩
    · intro i _; rfl
  · refine Finset.sum_bij (fun i hi => ⟨i.val - r, by have := (Finset.mem_filter.mp hi).2; omega⟩)
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x hx y hy h
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      have hv := congrArg (Fin.val : Fin (n - r) → ℕ) h
      dsimp at hv
      exact Fin.ext (by omega)
    · intro b _
      refine ⟨⟨r + b.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
      ext; dsimp; omega
    · intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      congr 1; ext; dsimp; omega

lemma dotR_combine {n r : ℕ} (hr : r ≤ n)
    (a₁ a₂ : Fin r → ℝ) (b₁ b₂ : Fin (n - r) → ℝ) :
    dotR (combine hr a₁ b₁) (combine hr a₂ b₂) = dotR a₁ a₂ + dotR b₁ b₂ := by
  unfold dotR
  rw [sum_combine hr]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    simp [combine, a.isLt]
  · refine Finset.sum_congr rfl fun b _ => ?_
    have hnot : ¬ (r + b.val < r) := by omega
    simp [combine, hnot]

lemma cdotC_combine {n r : ℕ} (hr : r ≤ n)
    (a₁ a₂ : Fin r → ℂ) (b₁ b₂ : Fin (n - r) → ℂ) :
    cdotC (combine hr a₁ b₁) (combine hr a₂ b₂) = cdotC a₁ a₂ + cdotC b₁ b₂ := by
  unfold cdotC
  rw [sum_combine hr]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    simp [combine, a.isLt]
  · refine Finset.sum_congr rfl fun b _ => ?_
    have hnot : ¬ (r + b.val < r) := by omega
    simp [combine, hnot]

lemma combine_single_left {n r : ℕ} (hr : r ≤ n) (i : Fin r) :
    combine hr (Pi.single i (1 : ℝ)) (0 : Fin (n - r) → ℝ) =
      Pi.single (⟨i.val, lt_of_lt_of_le i.isLt hr⟩ : Fin n) (1 : ℝ) := by
  ext k
  simp only [combine, Pi.zero_apply]
  split_ifs with h
  · by_cases hki : k.val = i.val
    · have h2 : k = ⟨i.val, lt_of_lt_of_le i.isLt hr⟩ := Fin.ext hki
      simp [h2]
    · have h1 : (⟨k.val, h⟩ : Fin r) ≠ i := fun heq => hki (congrArg Fin.val heq)
      have h2 : k ≠ ⟨i.val, lt_of_lt_of_le i.isLt hr⟩ := fun heq => hki (congrArg Fin.val heq)
      simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
  · have h2 : k ≠ ⟨i.val, lt_of_lt_of_le i.isLt hr⟩ := fun heq => by
      have := congrArg Fin.val heq
      dsimp at this; omega
    simp [h2]

lemma combine_single_right {n r : ℕ} (hr : r ≤ n) (j : Fin (n - r)) :
    combine hr (0 : Fin r → ℝ) (Pi.single j (1 : ℝ)) =
      Pi.single (⟨r + j.val, by omega⟩ : Fin n) (1 : ℝ) := by
  ext k
  simp only [combine, Pi.zero_apply]
  split_ifs with h
  · have h2 : k ≠ ⟨r + j.val, by omega⟩ := fun heq => by
      have := congrArg Fin.val heq
      dsimp at this; omega
    simp [h2]
  · by_cases hkj : k.val - r = j.val
    · have h2 : k = ⟨r + j.val, by omega⟩ := Fin.ext (by dsimp; omega)
      simp [h2]
    · have h1 : (⟨k.val - r, by omega⟩ : Fin (n - r)) ≠ j := fun heq => hkj (congrArg Fin.val heq)
      have h2 : k ≠ ⟨r + j.val, by omega⟩ := fun heq => by
        have := congrArg Fin.val heq
        dsimp at this; omega
      simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]

lemma contDiffOn_dotR {m k : ℕ} {U : Set (Fin m → ℝ)}
    {u v : (Fin m → ℝ) → Fin k → ℝ}
    (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U) :
    ContDiffOn ℝ ∞ (fun y => dotR (u y) (v y)) U := by
  unfold dotR
  exact ContDiffOn.sum fun i _ =>
    ((contDiffOn_pi.mp hu i).mul (contDiffOn_pi.mp hv i))

lemma contDiffOn_combine {m n r : ℕ} (hr : r ≤ n) {U : Set (Fin m → ℝ)}
    {a : (Fin m → ℝ) → Fin r → ℝ} {b : (Fin m → ℝ) → Fin (n - r) → ℝ}
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) :
    ContDiffOn ℝ ∞ (fun y => combine hr (a y) (b y)) U := by
  refine contDiffOn_pi.mpr fun i => ?_
  simp only [combine]
  split_ifs with h
  · exact contDiffOn_pi.mp ha ⟨i.val, h⟩
  · exact contDiffOn_pi.mp hb ⟨i.val - r, by omega⟩

lemma contDiffOn_pderivY {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (Fin m → ℝ)} (hU : IsOpen U) {f : (Fin m → ℝ) → F}
    (hf : ContDiffOn ℝ ∞ f U) (j : Fin m) :
    ContDiffOn ℝ ∞ (pderivY j f) U := by
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ f) U :=
    hf.fderiv_of_isOpen hU (by simp)
  exact hfd.clm_apply contDiffOn_const

lemma pderivY_eq_zero_of_const {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (Fin m → ℝ)} (hU : IsOpen U) {f : (Fin m → ℝ) → F} {c : F}
    (hfc : ∀ y ∈ U, f y = c) {y : Fin m → ℝ} (hy : y ∈ U) (j : Fin m) :
    pderivY j f y = 0 := by
  have hev : f =ᶠ[𝓝 y] fun _ => c :=
    Filter.eventually_of_mem (hU.mem_nhds hy) hfc
  have hhd : HasFDerivAt f (0 : (Fin m → ℝ) →L[ℝ] F) y :=
    (hasFDerivAt_const c y).congr_of_eventuallyEq hev
  simp [pderivY, hhd.fderiv]

lemma pderivY_dotR {m k : ℕ} {U : Set (Fin m → ℝ)} (hU : IsOpen U)
    {u v : (Fin m → ℝ) → Fin k → ℝ}
    (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U)
    {y : Fin m → ℝ} (hy : y ∈ U) (j : Fin m) :
    pderivY j (fun y' => dotR (u y') (v y')) y =
      dotR (pderivY j u y) (v y) + dotR (u y) (pderivY j v y) := by
  have hγ : HasDerivAt (fun t : ℝ => Function.update y j t) (Pi.single j (1 : ℝ)) (y j) := by
    refine hasDerivAt_pi.mpr fun l => ?_
    by_cases hlj : l = j
    · subst hlj
      simpa using (hasDerivAt_id' (y l))
    · simpa [hlj, Pi.single_eq_of_ne hlj] using hasDerivAt_const (y j) (y l)
  have hdot_diff : DifferentiableAt ℝ (fun y' => dotR (u y') (v y')) y :=
    ((contDiffOn_dotR hu hv).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hy)
  have hdot_f : HasFDerivAt (fun y' => dotR (u y') (v y'))
      (fderiv ℝ (fun y' => dotR (u y') (v y')) y) (Function.update y j (y j)) := by
    rw [Function.update_eq_self]; exact hdot_diff.hasFDerivAt
  have hL : HasDerivAt (fun t : ℝ => dotR (u (Function.update y j t)) (v (Function.update y j t)))
      (pderivY j (fun y' => dotR (u y') (v y')) y) (y j) :=
    hdot_f.comp_hasDerivAt (y j) hγ
  have hu_diff : DifferentiableAt ℝ u y :=
    (hu.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hy)
  have hv_diff : DifferentiableAt ℝ v y :=
    (hv.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hy)
  have hu_t : HasDerivAt (fun t : ℝ => u (Function.update y j t)) (pderivY j u y) (y j) := by
    have hf : HasFDerivAt u (fderiv ℝ u y) (Function.update y j (y j)) := by
      rw [Function.update_eq_self]; exact hu_diff.hasFDerivAt
    exact hf.comp_hasDerivAt (y j) hγ
  have hv_t : HasDerivAt (fun t : ℝ => v (Function.update y j t)) (pderivY j v y) (y j) := by
    have hf : HasFDerivAt v (fderiv ℝ v y) (Function.update y j (y j)) := by
      rw [Function.update_eq_self]; exact hv_diff.hasFDerivAt
    exact hf.comp_hasDerivAt (y j) hγ
  have hterm : ∀ i : Fin k,
      HasDerivAt (fun t : ℝ => u (Function.update y j t) i * v (Function.update y j t) i)
        (pderivY j u y i * v y i + u y i * pderivY j v y i) (y j) := by
    intro i
    have h1 := (hasDerivAt_pi.mp hu_t) i
    have h2 := (hasDerivAt_pi.mp hv_t) i
    have hm := h1.mul h2
    rw [Function.update_eq_self] at hm
    exact hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hR : HasDerivAt (fun t : ℝ => dotR (u (Function.update y j t)) (v (Function.update y j t)))
      (dotR (pderivY j u y) (v y) + dotR (u y) (pderivY j v y)) (y j) := by
    have h := HasDerivAt.sum (u := (Finset.univ : Finset (Fin k))) fun i _ => hterm i
    convert h using 1
    · funext t; simp [dotR, Finset.sum_apply]
    · simp [dotR, Finset.sum_add_distrib]
  exact hL.unique hR

private lemma tendsto_finset_sum' {ι α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} (s : Finset ι) {f : ι → α → M} {a : ι → M}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 (a i))) :
    Filter.Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

end Helpers

/-! ## Section 2: Explicit Gram–Schmidt Normal Frame and Normal Coordinates -/

section NormalCoordinates

/-- Explicit Gram–Schmidt recursion for `r` vector fields in `ℝⁿ` parametrized by `y ∈ ℝᵐ`. -/
def gsFrameAux {n r m : ℕ} (v : Fin r → (Fin m → ℝ) → Fin n → ℝ) (y : Fin m → ℝ) :
    (k : ℕ) → k < r → Fin n → ℝ
  | k, hk =>
      let w : Fin n → ℝ :=
        v ⟨k, hk⟩ y - ∑ j : Fin k,
          let e := gsFrameAux v y j.val (lt_trans j.isLt hk)
          (dotR (v ⟨k, hk⟩ y) e) • e
      (Real.sqrt (dotR w w))⁻¹ • w

/-- Unnormalized Gram–Schmidt step `w_i(y)`. -/
def gsUnnorm {n r m : ℕ} (v : Fin r → (Fin m → ℝ) → Fin n → ℝ)
    (i : Fin r) (y : Fin m → ℝ) : Fin n → ℝ :=
  v i y - ∑ j : Fin i.val,
    let e := gsFrameAux v y j.val (lt_trans j.isLt i.isLt)
    (dotR (v i y) e) • e

/-- Orthonormal Gram–Schmidt frame `ν_i(y)`. -/
def gsFrame {n r m : ℕ} (v : Fin r → (Fin m → ℝ) → Fin n → ℝ)
    (i : Fin r) (y : Fin m → ℝ) : Fin n → ℝ :=
  gsFrameAux v y i.val i.isLt

lemma gsFrame_eq_smul_gsUnnorm {n r m : ℕ} (v : Fin r → (Fin m → ℝ) → Fin n → ℝ)
    (i : Fin r) (y : Fin m → ℝ) :
    gsFrame v i y = (Real.sqrt (dotR (gsUnnorm v i y) (gsUnnorm v i y)))⁻¹ • gsUnnorm v i y := by
  unfold gsFrame gsUnnorm
  conv_lhs => unfold gsFrameAux

/-- Gram–Schmidt produces a smooth orthonormal frame on an open ball around `0` whenever the
input smooth frame `v` is orthonormal at `0`, preserving orthogonality to any tangent subspace. -/
lemma gsFrame_properties {n r m : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (v : Fin r → (Fin m → ℝ) → Fin n → ℝ)
    (hv_smooth : ∀ i : Fin r, ContDiffOn ℝ ∞ (v i) (Metric.ball 0 ρ))
    (hv0_ortho : ∀ i j : Fin r, dotR (v i 0) (v j 0) = if i = j then 1 else 0) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ ρ ∧
      (∀ i : Fin r, ContDiffOn ℝ ∞ (gsFrame v i) (Metric.ball 0 ρ₀)) ∧
      (∀ i : Fin r, gsFrame v i 0 = v i 0) ∧
      (∀ y ∈ Metric.ball 0 ρ₀, ∀ i j : Fin r,
        dotR (gsFrame v i y) (gsFrame v j y) = if i = j then 1 else 0) ∧
      (∀ y ∈ Metric.ball 0 ρ₀, ∀ u : Fin n → ℝ,
        (∀ a : Fin r, dotR (v a y) u = 0) →
        ∀ i : Fin r, dotR (gsFrame v i y) u = 0) := by
  suffices hmain : ∀ k : ℕ, k ≤ r →
      ∃ ρk : ℝ, 0 < ρk ∧ ρk ≤ ρ ∧
        (∀ (i : Fin r), i.val < k → ContDiffOn ℝ ∞ (gsFrame v i) (Metric.ball 0 ρk)) ∧
        (∀ (i : Fin r), i.val < k → gsFrame v i 0 = v i 0) ∧
        (∀ y ∈ Metric.ball 0 ρk, ∀ (i j : Fin r), i.val < k → j.val < k →
          dotR (gsFrame v i y) (gsFrame v j y) = if i = j then 1 else 0) ∧
        (∀ y ∈ Metric.ball 0 ρk, ∀ u : Fin n → ℝ,
          (∀ a : Fin r, dotR (v a y) u = 0) →
          ∀ (i : Fin r), i.val < k → dotR (gsFrame v i y) u = 0) by
    obtain ⟨ρ₀, hρ₀, hle, hsm, h0, horth, hperp⟩ := hmain r le_rfl
    exact ⟨ρ₀, hρ₀, hle,
      fun i => hsm i i.isLt,
      fun i => h0 i i.isLt,
      fun y hy i j => horth y hy i j i.isLt j.isLt,
      fun y hy u hu i => hperp y hy u hu i i.isLt⟩
  intro k
  induction k with
  | zero =>
      intro _
      refine ⟨ρ, hρ, le_rfl, ?_, ?_, ?_, ?_⟩
      · intro i hi; exact absurd hi (Nat.not_lt_zero _)
      · intro i hi; exact absurd hi (Nat.not_lt_zero _)
      · intro _ _ i _ hi _; exact absurd hi (Nat.not_lt_zero _)
      · intro _ _ _ _ i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ k ih =>
      intro hk_le
      obtain ⟨ρk, hρk, hρk_le, hsm_k, h0_k, horth_k, hperp_k⟩ := ih (Nat.le_of_succ_le hk_le)
      let ik : Fin r := ⟨k, hk_le⟩
      have hw_smooth : ContDiffOn ℝ ∞ (gsUnnorm v ik) (Metric.ball 0 ρk) := by
        unfold gsUnnorm
        refine (hv_smooth ik).mono (Metric.ball_subset_ball hρk_le) |>.sub ?_
        refine ContDiffOn.sum fun j _ => ?_
        have hj_sm : ContDiffOn ℝ ∞ (gsFrame v ⟨j.val, lt_trans j.isLt ik.isLt⟩)
            (Metric.ball 0 ρk) := hsm_k ⟨j.val, lt_trans j.isLt ik.isLt⟩ j.isLt
        exact (contDiffOn_dotR ((hv_smooth ik).mono (Metric.ball_subset_ball hρk_le)) hj_sm).smul
          hj_sm
      have hw0 : gsUnnorm v ik 0 = v ik 0 := by
        unfold gsUnnorm
        have hsum0 : (∑ j : Fin ik.val,
            (dotR (v ik 0) (gsFrameAux v 0 j.val (lt_trans j.isLt ik.isLt))) •
              gsFrameAux v 0 j.val (lt_trans j.isLt ik.isLt)) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          let j' : Fin r := ⟨j.val, lt_trans j.isLt ik.isLt⟩
          have hj0 : gsFrameAux v 0 j.val (lt_trans j.isLt ik.isLt) = v j' 0 :=
            h0_k j' j.isLt
          rw [hj0, hv0_ortho ik j']
          have hne : ik ≠ j' := fun h => by
            have := congrArg Fin.val h
            dsimp [ik, j'] at this; omega
          simp [hne]
        simp [hsum0]
      have hnorm0 : dotR (gsUnnorm v ik 0) (gsUnnorm v ik 0) = 1 := by
        rw [hw0, hv0_ortho ik ik]; simp
      have hnorm_sm : ContDiffOn ℝ ∞ (fun y => dotR (gsUnnorm v ik y) (gsUnnorm v ik y))
          (Metric.ball 0 ρk) := contDiffOn_dotR hw_smooth hw_smooth
      have hcont0 : ContinuousAt (fun y => dotR (gsUnnorm v ik y) (gsUnnorm v ik y)) 0 :=
        hnorm_sm.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρk))
      have hev_pos : ∀ᶠ y in 𝓝 (0 : Fin m → ℝ),
          0 < dotR (gsUnnorm v ik y) (gsUnnorm v ik y) := by
        have hnhds : Set.Ioi (0 : ℝ) ∈ 𝓝 (dotR (gsUnnorm v ik 0) (gsUnnorm v ik 0)) := by
          rw [hnorm0]; exact isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr zero_lt_one)
        exact hcont0.preimage_mem_nhds hnhds
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hev_pos
      let ρ' : ℝ := min ρk δ
      have hρ'_pos : 0 < ρ' := lt_min hρk hδ_pos
      have hρ'_le_k : ρ' ≤ ρk := min_le_left _ _
      have hρ'_le_ρ : ρ' ≤ ρ := le_trans hρ'_le_k hρk_le
      have hpos_on : ∀ y ∈ Metric.ball 0 ρ', 0 < dotR (gsUnnorm v ik y) (gsUnnorm v ik y) := by
        intro y hy
        exact hδ_sub (lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_right _ _))
      have hik_sm : ContDiffOn ℝ ∞ (gsFrame v ik) (Metric.ball 0 ρ') := by
        have heq : gsFrame v ik = fun y =>
            (Real.sqrt (dotR (gsUnnorm v ik y) (gsUnnorm v ik y)))⁻¹ • gsUnnorm v ik y := by
          funext y; exact gsFrame_eq_smul_gsUnnorm v ik y
        rw [heq]
        refine (((hnorm_sm.mono (Metric.ball_subset_ball hρ'_le_k)).sqrt
          (fun y hy => ne_of_gt (hpos_on y hy))).inv
          (fun y hy => ne_of_gt (Real.sqrt_pos.mpr (hpos_on y hy)))).smul
          (hw_smooth.mono (Metric.ball_subset_ball hρ'_le_k))
      have hik0 : gsFrame v ik 0 = v ik 0 := by
        rw [gsFrame_eq_smul_gsUnnorm, hw0, hv0_ortho ik ik]
        simp
      have hw_orth_prev : ∀ y ∈ Metric.ball 0 ρ', ∀ (j : Fin r), j.val < k →
          dotR (gsUnnorm v ik y) (gsFrame v j y) = 0 := by
        intro y hy j hj
        have hyk : y ∈ Metric.ball 0 ρk := Metric.ball_subset_ball hρ'_le_k hy
        unfold gsUnnorm
        rw [dotR_sub_left, dotR_sum_left]
        have hsum : ∑ l : Fin ik.val,
            dotR ((dotR (v ik y) (gsFrameAux v y l.val (lt_trans l.isLt ik.isLt))) •
              gsFrameAux v y l.val (lt_trans l.isLt ik.isLt)) (gsFrame v j y) =
            dotR (v ik y) (gsFrame v j y) := by
          let jFin : Fin ik.val := ⟨j.val, hj⟩
          rw [Finset.sum_eq_single jFin]
          · rw [dotR_smul_left]
            have hsame : gsFrameAux v y jFin.val (lt_trans jFin.isLt ik.isLt) = gsFrame v j y :=
              rfl
            rw [hsame, horth_k y hyk j j hj hj]
            simp
          · intro l _ hlj
            rw [dotR_smul_left]
            let l' : Fin r := ⟨l.val, lt_trans l.isLt ik.isLt⟩
            have hlne : l' ≠ j := fun h => hlj (Fin.ext (congrArg (Fin.val : Fin r → ℕ) h))
            have hdot : dotR (gsFrameAux v y l.val (lt_trans l.isLt ik.isLt)) (gsFrame v j y) =
                if l' = j then 1 else 0 := horth_k y hyk l' j l.isLt hj
            rw [hdot, ite_eq_right_iff.mpr (fun h => absurd h hlne), mul_zero]
          · intro h; exact absurd (Finset.mem_univ jFin) h
        rw [hsum, sub_self]
      have hik_unit : ∀ y ∈ Metric.ball 0 ρ', dotR (gsFrame v ik y) (gsFrame v ik y) = 1 := by
        intro y hy
        rw [gsFrame_eq_smul_gsUnnorm, dotR_smul_left, dotR_smul_right]
        have hp : 0 < dotR (gsUnnorm v ik y) (gsUnnorm v ik y) := hpos_on y hy
        have hsq : Real.sqrt (dotR (gsUnnorm v ik y) (gsUnnorm v ik y)) *
            Real.sqrt (dotR (gsUnnorm v ik y) (gsUnnorm v ik y)) =
            dotR (gsUnnorm v ik y) (gsUnnorm v ik y) := Real.mul_self_sqrt (le_of_lt hp)
        have hne : Real.sqrt (dotR (gsUnnorm v ik y) (gsUnnorm v ik y)) ≠ 0 :=
          ne_of_gt (Real.sqrt_pos.mpr hp)
        field_simp [hne]
        linarith
      refine ⟨ρ', hρ'_pos, hρ'_le_ρ, ?_, ?_, ?_, ?_⟩
      · intro i hi
        by_cases hlt : i.val < k
        · exact (hsm_k i hlt).mono (Metric.ball_subset_ball hρ'_le_k)
        · have heq : i = ik := Fin.ext (by dsimp [ik]; omega)
          rw [heq]; exact hik_sm
      · intro i hi
        by_cases hlt : i.val < k
        · exact h0_k i hlt
        · have heq : i = ik := Fin.ext (by dsimp [ik]; omega)
          rw [heq]; exact hik0
      · intro y hy i j hi hj
        have hyk : y ∈ Metric.ball 0 ρk := Metric.ball_subset_ball hρ'_le_k hy
        by_cases hik_i : i.val < k
        · by_cases hik_j : j.val < k
          · exact horth_k y hyk i j hik_i hik_j
          · have hj_eq : j = ik := Fin.ext (by dsimp [ik]; omega)
            have hne : i ≠ j := fun h => hik_j (h ▸ hik_i)
            subst hj_eq
            rw [dotR_comm, gsFrame_eq_smul_gsUnnorm, dotR_smul_left, hw_orth_prev y hy i hik_i]
            simp [hne]
        · have hi_eq : i = ik := Fin.ext (by dsimp [ik]; omega)
          subst hi_eq
          by_cases hik_j : j.val < k
          · have hne : ik ≠ j := fun h => by
              have := congrArg Fin.val h; dsimp [ik] at this; omega
            rw [gsFrame_eq_smul_gsUnnorm, dotR_smul_left, hw_orth_prev y hy j hik_j]
            simp [hne]
          · have hj_eq : j = ik := Fin.ext (by dsimp [ik]; omega)
            subst hj_eq
            simp [hik_unit y hy]
      · intro y hy u hu i hi
        have hyk : y ∈ Metric.ball 0 ρk := Metric.ball_subset_ball hρ'_le_k hy
        by_cases hik_i : i.val < k
        · exact hperp_k y hyk u hu i hik_i
        · have hi_eq : i = ik := Fin.ext (by dsimp [ik]; omega)
          subst hi_eq
          rw [gsFrame_eq_smul_gsUnnorm, dotR_smul_left]
          have hw_u : dotR (gsUnnorm v ik y) u = 0 := by
            unfold gsUnnorm
            rw [dotR_sub_left, dotR_sum_left, hu ik, zero_sub, neg_eq_zero]
            refine Finset.sum_eq_zero fun j _ => ?_
            rw [dotR_smul_left]
            have hperp_j := hperp_k y hyk u hu ⟨j.val, lt_trans j.isLt ik.isLt⟩ j.isLt
            change dotR (gsFrameAux v y j.val (lt_trans j.isLt ik.isLt)) u = 0 at hperp_j
            rw [hperp_j, mul_zero]
          rw [hw_u, mul_zero]

/-- Normal coordinates around a local smooth graph `σ(y) = combine hr (φ y) y` in `ℝⁿ`
with codimension `r` (`r ≤ n`). Covers both `2 ≤ r < n` and the point case `r = n` (`n - r = 0`). -/
structure NormalCoords (n r : ℕ) (hr : r ≤ n) where
  /-- Radius of the smooth patch `U₀ = Metric.ball 0 ρ₀` around `0 : Fin (n - r) → ℝ`. -/
  ρ₀ : ℝ
  hρ₀ : 0 < ρ₀
  /-- Graph map `φ : ℝ^{n-r} → ℝʳ` with `φ 0 = 0`, `Dφ(0) = 0`. -/
  φ : (Fin (n - r) → ℝ) → Fin r → ℝ
  hφ_smooth : ContDiffOn ℝ ∞ φ (Metric.ball 0 ρ₀)
  hφ0 : φ 0 = 0
  hDφ0 : fderiv ℝ φ 0 = 0
  /-- Smooth orthonormal normal frame `ν_1(y), ..., ν_r(y)`. -/
  ν : Fin r → (Fin (n - r) → ℝ) → Fin n → ℝ
  hν_smooth : ∀ i : Fin r, ContDiffOn ℝ ∞ (ν i) (Metric.ball 0 ρ₀)
  hν0 : ∀ i : Fin r, ν i 0 = combine hr (Pi.single i 1) 0
  hν_ortho : ∀ y ∈ Metric.ball 0 ρ₀, ∀ i j : Fin r,
    dotR (ν i y) (ν j y) = if i = j then 1 else 0
  hν_normal : ∀ y ∈ Metric.ball 0 ρ₀, ∀ i : Fin r, ∀ j : Fin (n - r),
    dotR (ν i y) (combine hr (fderiv ℝ φ y (Pi.single j 1)) (Pi.single j 1)) = 0

/-- Explicit normal vector `v_i(y) = combine (e_i) (-(Dφ(y))ᵀ e_i)` before Gram–Schmidt. -/
def rawNormal {n r : ℕ} (hr : r ≤ n) (φ : (Fin (n - r) → ℝ) → Fin r → ℝ)
    (i : Fin r) (y : Fin (n - r) → ℝ) : Fin n → ℝ :=
  combine hr (Pi.single i 1) (fun j : Fin (n - r) => - fderiv ℝ φ y (Pi.single j 1) i)

/-- Construct explicit smooth normal coordinates around a local smooth graph `φ` via
Gram–Schmidt on `rawNormal hr φ`. -/
def mkNormalCoords {n r : ℕ} (hr : r ≤ n) {ρ : ℝ} (hρ : 0 < ρ)
    (φ : (Fin (n - r) → ℝ) → Fin r → ℝ)
    (hφ_smooth : ContDiffOn ℝ ∞ φ (Metric.ball 0 ρ))
    (hφ0 : φ 0 = 0) (hDφ0 : fderiv ℝ φ 0 = 0) :
    NormalCoords n r hr := by
  let v := rawNormal hr φ
  have hv_smooth : ∀ i : Fin r, ContDiffOn ℝ ∞ (v i) (Metric.ball 0 ρ) := by
    intro i
    refine contDiffOn_combine hr contDiffOn_const (contDiffOn_pi.mpr fun j => ?_)
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ φ) (Metric.ball 0 ρ) :=
      hφ_smooth.fderiv_of_isOpen Metric.isOpen_ball (by simp)
    have h1 : ContDiffOn ℝ ∞ (fun y => fderiv ℝ φ y (Pi.single j 1)) (Metric.ball 0 ρ) :=
      hfd.clm_apply contDiffOn_const
    exact (contDiffOn_pi.mp h1 i).neg
  have hv0 : ∀ i : Fin r, v i 0 = combine hr (Pi.single i 1) 0 := by
    intro i
    change combine hr (Pi.single i 1) (fun j => - fderiv ℝ φ 0 (Pi.single j 1) i) =
      combine hr (Pi.single i 1) 0
    simp [hDφ0]
    rfl
  have hv0_ortho : ∀ i j : Fin r, dotR (v i 0) (v j 0) = if i = j then 1 else 0 := by
    intro i j
    rw [hv0 i, hv0 j, dotR_combine, dotR_zero_left, add_zero]
    unfold dotR
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · intro k _ hki; simp [Pi.single_eq_of_ne hki]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hv_normal : ∀ y : Fin (n - r) → ℝ, ∀ j : Fin (n - r), ∀ a : Fin r,
      dotR (v a y) (combine hr (fderiv ℝ φ y (Pi.single j 1)) (Pi.single j 1)) = 0 := by
    intro y j a
    change dotR (combine hr (Pi.single a 1) (fun b => - fderiv ℝ φ y (Pi.single b 1) a))
      (combine hr (fderiv ℝ φ y (Pi.single j 1)) (Pi.single j 1)) = 0
    rw [dotR_combine]
    have h1 : dotR (Pi.single a (1 : ℝ)) (fderiv ℝ φ y (Pi.single j 1)) =
        fderiv ℝ φ y (Pi.single j 1) a := by
      unfold dotR
      rw [Finset.sum_eq_single a]
      · simp
      · intro k _ hka; simp [Pi.single_eq_of_ne hka]
      · intro h; exact absurd (Finset.mem_univ a) h
    have h2 : dotR (fun b : Fin (n - r) => - fderiv ℝ φ y (Pi.single b 1) a) (Pi.single j 1) =
        - fderiv ℝ φ y (Pi.single j 1) a := by
      unfold dotR
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [h1, h2, add_neg_cancel]
  have hgs := gsFrame_properties hρ v hv_smooth hv0_ortho
  exact
    { ρ₀ := Classical.choose hgs
      hρ₀ := (Classical.choose_spec hgs).1
      φ := φ
      hφ_smooth := hφ_smooth.mono (Metric.ball_subset_ball (Classical.choose_spec hgs).2.1)
      hφ0 := hφ0
      hDφ0 := hDφ0
      ν := gsFrame v
      hν_smooth := (Classical.choose_spec hgs).2.2.1
      hν0 := fun i => ((Classical.choose_spec hgs).2.2.2.1 i).trans (hv0 i)
      hν_ortho := (Classical.choose_spec hgs).2.2.2.2.1
      hν_normal := fun y hy i j =>
        (Classical.choose_spec hgs).2.2.2.2.2 y hy _ (hv_normal y j) i }

/-- Point case (`r = n`) normal coordinates at `b = 0`: `φ = 0`, `ν_i = e_i`, `X(0, z) = z`. -/
def pointNormalCoords (n : ℕ) : NormalCoords n n le_rfl :=
  { ρ₀ := 1
    hρ₀ := zero_lt_one
    φ := fun _ => 0
    hφ_smooth := contDiffOn_const
    hφ0 := rfl
    hDφ0 := fderiv_const_apply (0 : Fin n → ℝ)
    ν := fun i _ => Pi.single i 1
    hν_smooth := fun _ => contDiffOn_const
    hν0 := fun i => by
      ext k
      simp [combine, k.isLt]
    hν_ortho := fun _ _ i j => by
      unfold dotR
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      · intro k _ hki; simp [Pi.single_eq_of_ne hki]
      · intro h; exact absurd (Finset.mem_univ i) h
    hν_normal := fun _ _ _ j => Fin.elim0 (Nat.sub_self n ▸ j) }

namespace NormalCoords

variable {n r : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr)

/-- The open patch `U₀ = Metric.ball 0 nc.ρ₀`. -/
def U₀ : Set (Fin (n - r) → ℝ) := Metric.ball 0 nc.ρ₀

lemma isOpen_U₀ : IsOpen nc.U₀ := Metric.isOpen_ball

lemma zero_mem_U₀ : (0 : Fin (n - r) → ℝ) ∈ nc.U₀ := Metric.mem_ball_self nc.hρ₀

/-- Local graph parametrization `σ(y) = combine hr (φ y) y`. -/
def σ (y : Fin (n - r) → ℝ) : Fin n → ℝ :=
  combine hr (nc.φ y) y

lemma σ_zero : nc.σ 0 = 0 := by
  simp [σ, nc.hφ0]

lemma σ_smooth : ContDiffOn ℝ ∞ nc.σ nc.U₀ :=
  contDiffOn_combine hr nc.hφ_smooth contDiffOn_id

/-- Normal coordinate map `X(y, z) = σ(y) + ∑ i, z_i • ν_i(y)`. -/
def X (y : Fin (n - r) → ℝ) (z : Fin r → ℝ) : Fin n → ℝ :=
  nc.σ y + ∑ i : Fin r, z i • nc.ν i y

/-- Complexified normal coordinate map `Xℂ(y, z)` (real `y`, complex `z`). -/
def Xℂ (y : Fin (n - r) → ℝ) (z : Fin r → ℂ) : Fin n → ℂ :=
  fun p => (nc.σ y p : ℂ) + ∑ i : Fin r, z i * (nc.ν i y p : ℂ)

lemma Xℂ_ofReal (y : Fin (n - r) → ℝ) (z : Fin r → ℝ) (p : Fin n) :
    nc.Xℂ y (fun i => (z i : ℂ)) p = (nc.X y z p : ℂ) := by
  simp [Xℂ, X, Complex.ofReal_sum, Complex.ofReal_mul]

lemma Xℂ_zero_eq_liftNormal (ζ : Fin r → ℂ) :
    nc.Xℂ 0 ζ = liftNormal (fun i => nc.ν i 0) ζ := by
  ext p
  simp [Xℂ, liftNormal, nc.σ_zero]

/-- Packed coordinate map `Ψ(w) = X(splitTangent w, splitNormal w)`. -/
def Ψ (w : Fin n → ℝ) : Fin n → ℝ :=
  nc.X (splitTangent hr w) (splitNormal hr w)

/-- Partial derivative `∂_{y_j} σ(y)`. -/
def dσ (j : Fin (n - r)) (y : Fin (n - r) → ℝ) : Fin n → ℝ :=
  pderivY j nc.σ y

/-- Partial derivative `∂_{y_j} ν_i(y)`. -/
def dν (j : Fin (n - r)) (i : Fin r) (y : Fin (n - r) → ℝ) : Fin n → ℝ :=
  pderivY j (nc.ν i) y

lemma dσ_smooth (j : Fin (n - r)) : ContDiffOn ℝ ∞ (nc.dσ j) nc.U₀ :=
  contDiffOn_pderivY nc.isOpen_U₀ nc.σ_smooth j

lemma dν_smooth (j : Fin (n - r)) (i : Fin r) : ContDiffOn ℝ ∞ (nc.dν j i) nc.U₀ :=
  contDiffOn_pderivY nc.isOpen_U₀ (nc.hν_smooth i) j

lemma dσ_eq_combine {y : Fin (n - r) → ℝ} (hy : y ∈ nc.U₀) (j : Fin (n - r)) :
    nc.dσ j y = combine hr (fderiv ℝ nc.φ y (Pi.single j 1)) (Pi.single j 1) := by
  have hφ_diff : DifferentiableAt ℝ nc.φ y :=
    (nc.hφ_smooth.differentiableOn (by simp)).differentiableAt (nc.isOpen_U₀.mem_nhds hy)
  have hcomb : HasFDerivAt nc.σ
      (ContinuousLinearMap.pi fun k : Fin n =>
        if h : k.val < r then
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) ⟨k.val, h⟩).comp
            (fderiv ℝ nc.φ y)
        else
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n - r) => ℝ)
            ⟨k.val - r, by omega⟩) y := by
    refine hasFDerivAt_pi.mpr fun k => ?_
    simp only [σ, combine]
    split_ifs with h
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ)
        ⟨k.val, h⟩).hasFDerivAt.comp y hφ_diff.hasFDerivAt
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n - r) => ℝ)
        ⟨k.val - r, by omega⟩).hasFDerivAt
  rw [dσ, pderivY, hcomb.fderiv]
  ext k
  simp only [ContinuousLinearMap.pi_apply, combine]
  split_ifs with h <;> simp

lemma dotR_ν_dσ {y : Fin (n - r) → ℝ} (hy : y ∈ nc.U₀) (i : Fin r) (j : Fin (n - r)) :
    dotR (nc.ν i y) (nc.dσ j y) = 0 := by
  rw [nc.dσ_eq_combine hy j]
  exact nc.hν_normal y hy i j

lemma dotR_dν_skew {y : Fin (n - r) → ℝ} (hy : y ∈ nc.U₀)
    (j : Fin (n - r)) (a b : Fin r) :
    dotR (nc.dν j a y) (nc.ν b y) + dotR (nc.ν a y) (nc.dν j b y) = 0 := by
  have hconst := pderivY_eq_zero_of_const nc.isOpen_U₀
    (fun y' hy' => nc.hν_ortho y' hy' a b) hy j
  unfold dν
  rw [← pderivY_dotR nc.isOpen_U₀ (nc.hν_smooth a) (nc.hν_smooth b) hy j]
  exact hconst

/-- Real Jacobian matrix `DX(y, z)` with columns `(∂_{z_0} X, ..., ∂_{z_{r-1}} X, ∂_{y_0} X, ...)`. -/
def jac (y : Fin (n - r) → ℝ) (z : Fin r → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun p k =>
    if hk : k.val < r then
      nc.ν ⟨k.val, hk⟩ y p
    else
      nc.dσ ⟨k.val - r, by omega⟩ y p +
        ∑ i : Fin r, z i * nc.dν ⟨k.val - r, by omega⟩ i y p

/-- Complexified Jacobian matrix `DX(y, z)` (real `y`, complex `z`). -/
def jacℂ (y : Fin (n - r) → ℝ) (z : Fin r → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun p k =>
    if hk : k.val < r then
      (nc.ν ⟨k.val, hk⟩ y p : ℂ)
    else
      (nc.dσ ⟨k.val - r, by omega⟩ y p : ℂ) +
        ∑ i : Fin r, z i * (nc.dν ⟨k.val - r, by omega⟩ i y p : ℂ)

lemma jacℂ_ofReal (y : Fin (n - r) → ℝ) (z : Fin r → ℝ) :
    nc.jacℂ y (fun i => (z i : ℂ)) = (nc.jac y z).map Complex.ofRealHom := by
  ext p k
  simp only [jacℂ, jac, Matrix.map_apply]
  split_ifs <;> simp

/-- Real metric tensor `g(y, z) = (DX(y, z))ᵀ * DX(y, z)`. -/
def metric (y : Fin (n - r) → ℝ) (z : Fin r → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (nc.jac y z)ᵀ * nc.jac y z

/-- Complexified metric tensor `gℂ(y, z) = (DX(y, z))ᵀ * DX(y, z)`. -/
def metricℂ (y : Fin (n - r) → ℝ) (z : Fin r → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (nc.jacℂ y z)ᵀ * nc.jacℂ y z

lemma metricℂ_transpose (y : Fin (n - r) → ℝ) (z : Fin r → ℂ) :
    (nc.metricℂ y z)ᵀ = nc.metricℂ y z := by
  simp [metricℂ, Matrix.transpose_mul]

lemma metric_transpose (y : Fin (n - r) → ℝ) (z : Fin r → ℝ) :
    (nc.metric y z)ᵀ = nc.metric y z := by
  simp [metric, Matrix.transpose_mul]

lemma jac_zero_zero : nc.jac 0 0 = 1 := by
  ext p k
  simp only [jac, Matrix.one_apply]
  by_cases hk : k.val < r
  · simp only [hk, ↓reduceDIte]
    rw [nc.hν0 ⟨k.val, hk⟩, combine_single_left hr ⟨k.val, hk⟩]
    simp only [Pi.single_apply]
  · simp only [hk, ↓reduceDIte, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    rw [nc.dσ_eq_combine nc.zero_mem_U₀ ⟨k.val - r, by omega⟩, nc.hDφ0]
    simp only [zero_apply]
    rw [combine_single_right hr ⟨k.val - r, by omega⟩]
    simp only [Pi.single_apply]
    by_cases hpk : p = k
    · subst hpk
      have h1 : p = ⟨r + (p.val - r), by omega⟩ := Fin.ext (by dsimp; omega)
      simp [← h1]
    · have hne : p ≠ ⟨r + (k.val - r), by omega⟩ := fun h => by
        apply hpk; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      simp [hne, hpk]

/-- `fderiv ℝ nc.Ψ 0 = ContinuousLinearMap.id ℝ (Fin n → ℝ)`, i.e., `DX(0, 0) = I`. -/
lemma hasFDerivAt_Ψ_zero :
    HasFDerivAt nc.Ψ (ContinuousLinearMap.id ℝ (Fin n → ℝ)) 0 := by
  let projN : Fin r → (Fin n → ℝ) →L[ℝ] ℝ :=
    fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ)
      ⟨i.val, lt_of_lt_of_le i.isLt hr⟩
  let projT : (Fin n → ℝ) →L[ℝ] (Fin (n - r) → ℝ) :=
    ContinuousLinearMap.pi fun j : Fin (n - r) =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) ⟨r + j.val, by omega⟩
  have hsplitT : HasFDerivAt (splitTangent hr (α := ℝ)) projT 0 := by
    have h : (splitTangent hr (α := ℝ)) = projT := rfl
    rw [h]; exact projT.hasFDerivAt
  have hσ_diff : DifferentiableAt ℝ nc.σ 0 :=
    (nc.σ_smooth.differentiableOn (by simp)).differentiableAt (nc.isOpen_U₀.mem_nhds nc.zero_mem_U₀)
  have hσ_comp : HasFDerivAt (fun w => nc.σ (splitTangent hr w))
      ((fderiv ℝ nc.σ 0).comp projT) 0 := by
    change HasFDerivAt (nc.σ ∘ splitTangent hr) _ 0
    exact hσ_diff.hasFDerivAt.comp 0 hsplitT
  have hterm : ∀ i : Fin r, HasFDerivAt (fun w => splitNormal hr w i • nc.ν i (splitTangent hr w))
      ((projN i).smulRight (nc.ν i 0)) 0 := by
    intro i
    have hν_diff : DifferentiableAt ℝ (nc.ν i) 0 :=
      ((nc.hν_smooth i).differentiableOn (by simp)).differentiableAt
        (nc.isOpen_U₀.mem_nhds nc.zero_mem_U₀)
    have h1 : HasFDerivAt (fun w : Fin n → ℝ => splitNormal hr w i) (projN i) 0 := by
      have h : (fun w : Fin n → ℝ => splitNormal hr w i) = projN i := rfl
      rw [h]; exact (projN i).hasFDerivAt
    have h2 : HasFDerivAt (fun w : Fin n → ℝ => nc.ν i (splitTangent hr w))
        ((fderiv ℝ (nc.ν i) 0).comp projT) 0 := by
      change HasFDerivAt (nc.ν i ∘ splitTangent hr) _ 0
      exact hν_diff.hasFDerivAt.comp 0 hsplitT
    have hsm := (h1.smul h2).congr_of_eventuallyEq
      (f₁ := fun w : Fin n → ℝ => splitNormal hr w i • nc.ν i (splitTangent hr w))
      (Filter.Eventually.of_forall fun _ => rfl)
    have hst0 : splitTangent hr (0 : Fin n → ℝ) = 0 := rfl
    have hsn0 : splitNormal hr (0 : Fin n → ℝ) i = 0 := rfl
    have hsm_der : splitNormal hr (0 : Fin n → ℝ) i • (fderiv ℝ (nc.ν i) 0).comp projT +
        (projN i).smulRight (nc.ν i (splitTangent hr (0 : Fin n → ℝ))) =
        (projN i).smulRight (nc.ν i 0) := by
      rw [hsn0, zero_smul, zero_add, hst0]
    rwa [hsm_der] at hsm
  have hsum : HasFDerivAt (fun w => ∑ i : Fin r, splitNormal hr w i • nc.ν i (splitTangent hr w))
      (∑ i : Fin r, (projN i).smulRight (nc.ν i 0)) 0 := by
    have h := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin r))) fun i _ => hterm i
    convert h using 1
    funext w; simp [Finset.sum_apply]
  have hΨ := hσ_comp.add hsum
  have hfun : nc.Ψ =
      (fun w => nc.σ (splitTangent hr w)) +
        fun w => ∑ i : Fin r, splitNormal hr w i • nc.ν i (splitTangent hr w) := rfl
  have hderiv : ContinuousLinearMap.id ℝ (Fin n → ℝ) =
      (fderiv ℝ nc.σ 0).comp projT + ∑ i : Fin r, (projN i).smulRight (nc.ν i 0) := by
    ext w p
    simp only [ContinuousLinearMap.id_apply, add_apply, ContinuousLinearMap.comp_apply,
      sum_apply, ContinuousLinearMap.smulRight_apply, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    have hlin : projT w = ∑ j : Fin (n - r), w ⟨r + j.val, by omega⟩ • Pi.single j 1 := by
      ext j
      simp [projT, Finset.sum_apply, Pi.single_apply]
    rw [hlin, map_sum]
    have hσ_eval : ∀ j : Fin (n - r),
        fderiv ℝ nc.σ 0 (w ⟨r + j.val, by omega⟩ • Pi.single j 1) p =
          w ⟨r + j.val, by omega⟩ *
            Pi.single (M := fun _ : Fin n => ℝ) (⟨r + j.val, by omega⟩ : Fin n) (1 : ℝ) p := by
      intro j
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      congr 1
      change nc.dσ j 0 p = _
      rw [nc.dσ_eq_combine nc.zero_mem_U₀ j, nc.hDφ0]
      simp only [zero_apply]
      rw [combine_single_right hr j]
    simp only [Finset.sum_apply, hσ_eval]
    have hν_eval : ∀ i : Fin r,
        projN i w * nc.ν i 0 p =
          w ⟨i.val, lt_of_lt_of_le i.isLt hr⟩ *
            Pi.single (M := fun _ : Fin n => ℝ) (⟨i.val, lt_of_lt_of_le i.isLt hr⟩ : Fin n) (1 : ℝ) p := by
      intro i
      change w ⟨i.val, lt_of_lt_of_le i.isLt hr⟩ * nc.ν i 0 p = _
      rw [nc.hν0 i, combine_single_left hr i]
    simp_rw [hν_eval]
    rw [add_comm, ← sum_combine hr (fun k : Fin n => w k * Pi.single (M := fun _ : Fin n => ℝ) k (1 : ℝ) p)]
    rw [Finset.sum_eq_single p]
    · simp
    · intro k _ hkp; simp [Pi.single_eq_of_ne (Ne.symm hkp)]
    · intro h; exact absurd (Finset.mem_univ p) h
  rw [hfun, hderiv]
  exact hΨ

/-- `det g(y, 0) ≠ 0` for every `y ∈ U₀` (since `J(y, 0)` is injective / positive definite). -/
lemma metric_det_zero_ne_zero {y : Fin (n - r) → ℝ} (hy : y ∈ nc.U₀) :
    (nc.metric y 0).det ≠ 0 := by
  have hJ_inj : ∀ w : Fin n → ℝ, (nc.jac y 0).mulVec w = 0 → w = 0 := by
    intro w hw
    have hmul : (nc.jac y 0).mulVec w =
        (∑ i : Fin r, splitNormal hr w i • nc.ν i y) +
          (∑ j : Fin (n - r), splitTangent hr w j • nc.dσ j y) := by
      ext p
      simp only [Matrix.mulVec, dotProduct, jac, Pi.add_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [sum_combine hr]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp [splitNormal, i.isLt, mul_comm]
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hnot : ¬ (r + j.val < r) := by omega
        simp [splitTangent, hnot, mul_comm]
    have hdot0 : dotR ((nc.jac y 0).mulVec w) ((nc.jac y 0).mulVec w) = 0 := by
      rw [hw]; simp
    rw [hmul, dotR_add_left, dotR_add_right, dotR_add_right] at hdot0
    have hcross : dotR (∑ i : Fin r, splitNormal hr w i • nc.ν i y)
        (∑ j : Fin (n - r), splitTangent hr w j • nc.dσ j y) = 0 := by
      rw [dotR_sum_left]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [dotR_sum_right]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [dotR_smul_left, dotR_smul_right, nc.dotR_ν_dσ hy i j, mul_zero, mul_zero]
    have hcross' : dotR (∑ j : Fin (n - r), splitTangent hr w j • nc.dσ j y)
        (∑ i : Fin r, splitNormal hr w i • nc.ν i y) = 0 := by
      rw [dotR_comm]; exact hcross
    have hnormN : dotR (∑ i : Fin r, splitNormal hr w i • nc.ν i y)
        (∑ i : Fin r, splitNormal hr w i • nc.ν i y) =
        dotR (splitNormal hr w) (splitNormal hr w) := by
      rw [dotR_sum_left]
      change ∑ i : Fin r, dotR (splitNormal hr w i • nc.ν i y)
          (∑ l : Fin r, splitNormal hr w l • nc.ν l y) =
        ∑ i : Fin r, splitNormal hr w i * splitNormal hr w i
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dotR_sum_right]
      rw [Finset.sum_eq_single i]
      · rw [dotR_smul_left, dotR_smul_right, nc.hν_ortho y hy i i]; simp
      · intro l _ hli
        rw [dotR_smul_left, dotR_smul_right, nc.hν_ortho y hy i l]
        simp [Ne.symm hli]
      · intro h; exact absurd (Finset.mem_univ i) h
    have htan_eq : (∑ j : Fin (n - r), splitTangent hr w j • nc.dσ j y) =
        combine hr (∑ j : Fin (n - r), splitTangent hr w j • fderiv ℝ nc.φ y (Pi.single j 1))
          (splitTangent hr w) := by
      ext p
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, combine]
      split_ifs with h
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [nc.dσ_eq_combine hy j]
        simp [combine, h]
      · have hterm : ∀ j : Fin (n - r),
            splitTangent hr w j * nc.dσ j y p =
              splitTangent hr w j *
                Pi.single (M := fun _ : Fin (n - r) => ℝ) j (1 : ℝ) ⟨p.val - r, by omega⟩ := by
          intro j
          rw [nc.dσ_eq_combine hy j]
          simp [combine, h]
        simp_rw [hterm]
        rw [Finset.sum_eq_single (⟨p.val - r, by omega⟩ : Fin (n - r))]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne (Ne.symm hj)]
        · intro hm; exact absurd (Finset.mem_univ _) hm
    have hnormT : dotR (∑ j : Fin (n - r), splitTangent hr w j • nc.dσ j y)
        (∑ j : Fin (n - r), splitTangent hr w j • nc.dσ j y) =
        dotR (∑ j : Fin (n - r), splitTangent hr w j • fderiv ℝ nc.φ y (Pi.single j 1))
          (∑ j : Fin (n - r), splitTangent hr w j • fderiv ℝ nc.φ y (Pi.single j 1)) +
          dotR (splitTangent hr w) (splitTangent hr w) := by
      rw [htan_eq, dotR_combine]
    rw [hcross, hcross', hnormN, hnormT] at hdot0
    have h1 := dotR_self_nonneg (splitNormal hr w)
    have h2 := dotR_self_nonneg
      (∑ j : Fin (n - r), splitTangent hr w j • fderiv ℝ nc.φ y (Pi.single j 1))
    have h3 := dotR_self_nonneg (splitTangent hr w)
    have hN0 : splitNormal hr w = 0 := (dotR_self_eq_zero_iff _).mp (by linarith)
    have hT0 : splitTangent hr w = 0 := (dotR_self_eq_zero_iff _).mp (by linarith)
    rw [← combine_split hr w, hN0, hT0, combine_zero]
  have hJ_det : (nc.jac y 0).det ≠ 0 := by
    intro hdet0
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    exact hw0 (hJ_inj w hw)
  rw [metric, Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero hJ_det hJ_det

lemma metricℂ_ofReal (y : Fin (n - r) → ℝ) (z : Fin r → ℝ) :
    nc.metricℂ y (fun i => (z i : ℂ)) = (nc.metric y z).map Complex.ofRealHom := by
  rw [metricℂ, nc.jacℂ_ofReal, ← Matrix.transpose_map, ← Matrix.map_mul]
  rfl

lemma metricℂ_det_zero_ne_zero {y : Fin (n - r) → ℝ} (hy : y ∈ nc.U₀) :
    (nc.metricℂ y 0).det ≠ 0 := by
  have h0 : (0 : Fin r → ℂ) = fun i => ((0 : Fin r → ℝ) i : ℂ) := by ext; simp
  rw [h0, nc.metricℂ_ofReal]
  change ((RingHom.mapMatrix Complex.ofRealHom) (nc.metric y 0)).det ≠ 0
  rw [← RingHom.map_det]
  exact Complex.ofReal_ne_zero.mpr (nc.metric_det_zero_ne_zero hy)

/-! ### Exact Normal-Coordinate Identities (`\eqref{avybc:normal}`) -/

lemma jac_mulVec_radial (y : Fin (n - r) → ℝ) (z : Fin r → ℝ) :
    (nc.jac y z).mulVec (combine hr z 0) = nc.X y z - nc.σ y := by
  ext p
  simp only [Matrix.mulVec, dotProduct, jac, X, Pi.sub_apply, Pi.add_apply, add_sub_cancel_left,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [sum_combine hr]
  have h2 : ∑ b : Fin (n - r),
      (if hk : r + b.val < r then nc.ν ⟨r + b.val, hk⟩ y p
       else nc.dσ ⟨r + b.val - r, by omega⟩ y p +
         ∑ i : Fin r, z i * nc.dν ⟨r + b.val - r, by omega⟩ i y p) *
      combine hr z (0 : Fin (n - r) → ℝ) ⟨r + b.val, by omega⟩ = 0 := by
    refine Finset.sum_eq_zero fun b _ => ?_
    have hnot : ¬ (r + b.val < r) := by omega
    simp [combine, hnot]
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [combine, a.isLt, mul_comm]

lemma jacℂ_mulVec_radial (y : Fin (n - r) → ℝ) (z : Fin r → ℂ) :
    (nc.jacℂ y z).mulVec (combine hr z 0) = fun p => ∑ i : Fin r, z i * (nc.ν i y p : ℂ) := by
  ext p
  simp only [Matrix.mulVec, dotProduct, jacℂ]
  rw [sum_combine hr]
  have h2 : ∑ b : Fin (n - r),
      (if hk : r + b.val < r then (nc.ν ⟨r + b.val, hk⟩ y p : ℂ)
       else (nc.dσ ⟨r + b.val - r, by omega⟩ y p : ℂ) +
         ∑ i : Fin r, z i * (nc.dν ⟨r + b.val - r, by omega⟩ i y p : ℂ)) *
      combine hr z (0 : Fin (n - r) → ℂ) ⟨r + b.val, by omega⟩ = 0 := by
    refine Finset.sum_eq_zero fun b _ => ?_
    have hnot : ¬ (r + b.val < r) := by omega
    simp [combine, hnot]
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [combine, a.isLt, mul_comm]

/-- Helper: a bilinear form with a skew-symmetric real matrix vanishes on `(z, z)` over `ℂ`. -/
private lemma sum_skew_eq_zero {k : ℕ} (M : Fin k → Fin k → ℝ)
    (hskew : ∀ a b, M a b + M b a = 0) (z : Fin k → ℂ) :
    ∑ a : Fin k, ∑ b : Fin k, z a * z b * (M a b : ℂ) = 0 := by
  have hdouble : (∑ a : Fin k, ∑ b : Fin k, z a * z b * (M a b : ℂ)) +
      (∑ a : Fin k, ∑ b : Fin k, z a * z b * (M a b : ℂ)) = 0 := by
    conv_rhs => rw [← Finset.sum_const_zero (s := (Finset.univ : Finset (Fin k)))]
    conv_lhs =>
      arg 2
      rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hC : (M a b : ℂ) + (M b a : ℂ) = 0 := by exact_mod_cast hskew a b
    calc
      z a * z b * (M a b : ℂ) + z b * z a * (M b a : ℂ)
          = z a * z b * ((M a b : ℂ) + (M b a : ℂ)) := by ring
      _ = 0 := by rw [hC, mul_zero]
  have h2 : (2 : ℂ) * (∑ a : Fin k, ∑ b : Fin k, z a * z b * (M a b : ℂ)) = 0 := by
    rw [two_mul]; exact hdouble
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Exact normal identity `\eqref{avybc:normal}` (complex form):
`(DX)ᵀ (2 (X - σ)) = (2z, 0)` and therefore `gℂ(y, z) *ᵥ (z, 0) = (z, 0)`. -/
lemma metricℂ_mulVec_radial {y : Fin (n - r) → ℝ} (hy : y ∈ nc.U₀) (z : Fin r → ℂ) :
    (nc.metricℂ y z).mulVec (combine hr z 0) = combine hr z 0 := by
  rw [metricℂ, ← Matrix.mulVec_mulVec, nc.jacℂ_mulVec_radial]
  ext k
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, jacℂ, combine]
  split_ifs with hk
  · let a : Fin r := ⟨k.val, hk⟩
    calc
      ∑ p : Fin n, (nc.ν a y p : ℂ) * ∑ i : Fin r, z i * (nc.ν i y p : ℂ)
          = ∑ i : Fin r, z i * ((dotR (nc.ν a y) (nc.ν i y) : ℝ) : ℂ) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [dotR, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => by ring
      _ = ∑ i : Fin r, z i * (if a = i then (1 : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [nc.hν_ortho y hy a i]
            split_ifs <;> simp
      _ = z a := by
            rw [Finset.sum_eq_single a]
            · simp
            · intro i _ hia; simp [Ne.symm hia]
            · intro h; exact absurd (Finset.mem_univ a) h
  · let j : Fin (n - r) := ⟨k.val - r, by omega⟩
    simp only [Pi.zero_apply]
    have h1 : ∑ p : Fin n, (nc.dσ j y p : ℂ) * ∑ i : Fin r, z i * (nc.ν i y p : ℂ) = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hdot : ∑ p : Fin n, (nc.dσ j y p : ℂ) * (z i * (nc.ν i y p : ℂ)) =
          z i * ((dotR (nc.ν i y) (nc.dσ j y) : ℝ) : ℂ) := by
        simp only [dotR, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by ring
      rw [hdot, nc.dotR_ν_dσ hy i j, Complex.ofReal_zero, mul_zero]
    have h2 : ∑ p : Fin n,
        (∑ a : Fin r, z a * (nc.dν j a y p : ℂ)) *
        (∑ b : Fin r, z b * (nc.ν b y p : ℂ)) = 0 := by
      have hswap : ∑ p : Fin n,
          (∑ a : Fin r, z a * (nc.dν j a y p : ℂ)) *
          (∑ b : Fin r, z b * (nc.ν b y p : ℂ)) =
          ∑ a : Fin r, ∑ b : Fin r, z a * z b * ((dotR (nc.dν j a y) (nc.ν b y) : ℝ) : ℂ) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [dotR, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by ring
      rw [hswap]
      exact sum_skew_eq_zero (fun a b => dotR (nc.dν j a y) (nc.ν b y))
        (fun a b => by
          have := nc.dotR_dν_skew hy j a b
          rw [dotR_comm (nc.ν a y) (nc.dν j b y)] at this
          exact this) z
    simp_rw [add_mul, Finset.sum_add_distrib]
    rw [h1, h2, add_zero]

/-- Real form of `g(y, z) *ᵥ (z, 0) = (z, 0)`. -/
lemma metric_mulVec_radial {y : Fin (n - r) → ℝ} (hy : y ∈ nc.U₀) (z : Fin r → ℝ) :
    (nc.metric y z).mulVec (combine hr z 0) = combine hr z 0 := by
  have hC := nc.metricℂ_mulVec_radial hy (fun i => (z i : ℂ))
  ext k
  apply Complex.ofReal_injective
  have hk := congr_fun hC k
  rw [nc.metricℂ_ofReal] at hk
  have hcomb : combine hr (fun i => (z i : ℂ)) (0 : Fin (n - r) → ℂ) =
      fun j => ((combine hr (α := ℝ) z (0 : Fin (n - r) → ℝ) j : ℝ) : ℂ) := by
    ext j; simp only [combine]; split_ifs <;> simp
  rw [hcomb] at hk
  simpa [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul] using hk

/-- Real form of `\eqref{avybc:normal}` (1): `(DX)ᵀ (2 (X - σ)) = (2z, 0)`. -/
lemma jac_transpose_mulVec_two_sub_σ {y : Fin (n - r) → ℝ} (hy : y ∈ nc.U₀) (z : Fin r → ℝ) :
    (nc.jac y z)ᵀ.mulVec ((2 : ℝ) • (nc.X y z - nc.σ y)) = combine hr ((2 : ℝ) • z) 0 := by
  have h2z : combine hr ((2 : ℝ) • z) (0 : Fin (n - r) → ℝ) = (2 : ℝ) • combine hr z 0 := by
    rw [← combine_smul hr (2 : ℝ) z 0, smul_zero]
  rw [← nc.jac_mulVec_radial y z, Matrix.mulVec_smul]
  change (2 : ℝ) • ((nc.jac y z)ᵀ.mulVec ((nc.jac y z).mulVec (combine hr z 0))) =
    combine hr ((2 : ℝ) • z) 0
  rw [Matrix.mulVec_mulVec]
  change (2 : ℝ) • ((nc.metric y z).mulVec (combine hr z 0)) = combine hr ((2 : ℝ) • z) 0
  rw [nc.metric_mulVec_radial hy z, h2z]

/-- Inverse metric acts as identity on `(z, 0)` whenever `det gℂ(y, z) ≠ 0`. -/
lemma metricℂ_inv_mulVec_radial {y : Fin (n - r) → ℝ} (hy : y ∈ nc.U₀) (z : Fin r → ℂ)
    (hdet : (nc.metricℂ y z).det ≠ 0) :
    (nc.metricℂ y z)⁻¹.mulVec (combine hr z 0) = combine hr z 0 := by
  have hinv : (nc.metricℂ y z)⁻¹ * nc.metricℂ y z = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  calc
    (nc.metricℂ y z)⁻¹.mulVec (combine hr z 0)
        = (nc.metricℂ y z)⁻¹.mulVec ((nc.metricℂ y z).mulVec (combine hr z 0)) := by
          rw [nc.metricℂ_mulVec_radial hy z]
    _ = ((nc.metricℂ y z)⁻¹ * nc.metricℂ y z).mulVec (combine hr z 0) := by
          rw [Matrix.mulVec_mulVec]
    _ = combine hr z 0 := by rw [hinv, Matrix.one_mulVec]

/-- Real inverse metric identity `\eqref{avybc:normal}` (2): `∇_X S · ∇_X f = 2 E f`. -/
lemma normal_gradS_dot_grad {y : Fin (n - r) → ℝ} (hy : y ∈ nc.U₀) (z : Fin r → ℝ)
    (hdet : (nc.metric y z).det ≠ 0) (dz : Fin r → ℝ) (dy : Fin (n - r) → ℝ) :
    dotR (combine hr ((2 : ℝ) • z) 0) ((nc.metric y z)⁻¹.mulVec (combine hr dz dy)) =
      2 * ∑ i : Fin r, z i * dz i := by
  have hinv : (nc.metric y z)⁻¹ * nc.metric y z = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  have hinv_rad : (nc.metric y z)⁻¹.mulVec (combine hr z 0) = combine hr z 0 := by
    calc
      (nc.metric y z)⁻¹.mulVec (combine hr z 0)
          = (nc.metric y z)⁻¹.mulVec ((nc.metric y z).mulVec (combine hr z 0)) := by
            rw [nc.metric_mulVec_radial hy z]
      _ = ((nc.metric y z)⁻¹ * nc.metric y z).mulVec (combine hr z 0) := by
            rw [Matrix.mulVec_mulVec]
      _ = combine hr z 0 := by rw [hinv, Matrix.one_mulVec]
  have hsym : ((nc.metric y z)⁻¹)ᵀ = (nc.metric y z)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, nc.metric_transpose]
  have h2z : combine hr ((2 : ℝ) • z) (0 : Fin (n - r) → ℝ) = (2 : ℝ) • combine hr z 0 := by
    rw [← combine_smul hr (2 : ℝ) z 0, smul_zero]
  calc
    dotR (combine hr ((2 : ℝ) • z) 0) ((nc.metric y z)⁻¹.mulVec (combine hr dz dy))
        = dotR (((nc.metric y z)⁻¹)ᵀ.mulVec (combine hr ((2 : ℝ) • z) 0)) (combine hr dz dy) := by
          unfold dotR
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum,
            Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    _ = dotR ((2 : ℝ) • combine hr z 0) (combine hr dz dy) := by
          rw [hsym, h2z, Matrix.mulVec_smul, hinv_rad]
    _ = 2 * ∑ i : Fin r, z i * dz i := by
          rw [dotR_smul_left, dotR_combine, dotR_zero_left, add_zero]; rfl

/-- Real inverse metric identity `\eqref{avybc:normal}` (3): `∇_X S · ∇_X S = 4 S`. -/
lemma normal_gradS_dot_gradS {y : Fin (n - r) → ℝ} (hy : y ∈ nc.U₀) (z : Fin r → ℝ)
    (hdet : (nc.metric y z).det ≠ 0) :
    dotR (combine hr ((2 : ℝ) • z) 0) ((nc.metric y z)⁻¹.mulVec (combine hr ((2 : ℝ) • z) 0)) =
      4 * dotR z z := by
  rw [nc.normal_gradS_dot_grad hy z hdet ((2 : ℝ) • z) 0]
  unfold dotR
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Complex inverse metric identity: `(2z, 0) · gℂ⁻¹ (dz, dy) = 2 ∑ z_i dz_i`. -/
lemma normal_gradS_dot_grad_C {y : Fin (n - r) → ℝ} (hy : y ∈ nc.U₀) (z : Fin r → ℂ)
    (hdet : (nc.metricℂ y z).det ≠ 0) (dz : Fin r → ℂ) (dy : Fin (n - r) → ℂ) :
    cdotC (combine hr ((2 : ℂ) • z) 0) ((nc.metricℂ y z)⁻¹.mulVec (combine hr dz dy)) =
      2 * ∑ i : Fin r, z i * dz i := by
  have hsym : ((nc.metricℂ y z)⁻¹)ᵀ = (nc.metricℂ y z)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, nc.metricℂ_transpose]
  have h2z : combine hr ((2 : ℂ) • z) (0 : Fin (n - r) → ℂ) = (2 : ℂ) • combine hr z 0 := by
    rw [← combine_smul hr (2 : ℂ) z 0, smul_zero]
  calc
    cdotC (combine hr ((2 : ℂ) • z) 0) ((nc.metricℂ y z)⁻¹.mulVec (combine hr dz dy))
        = cdotC (((nc.metricℂ y z)⁻¹)ᵀ.mulVec (combine hr ((2 : ℂ) • z) 0))
            (combine hr dz dy) := by
          unfold cdotC
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum,
            Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    _ = cdotC ((2 : ℂ) • combine hr z 0) (combine hr dz dy) := by
          rw [hsym, h2z, Matrix.mulVec_smul, nc.metricℂ_inv_mulVec_radial hy z hdet]
    _ = 2 * ∑ i : Fin r, z i * dz i := by
          rw [cdotC_smul_left, cdotC_combine]
          simp [cdotC]

/-- Complex inverse metric identity: `(2z, 0) · gℂ⁻¹ (2z, 0) = 4 S`. -/
lemma normal_gradS_dot_gradS_C {y : Fin (n - r) → ℝ} (hy : y ∈ nc.U₀) (z : Fin r → ℂ)
    (hdet : (nc.metricℂ y z).det ≠ 0) :
    cdotC (combine hr ((2 : ℂ) • z) 0)
        ((nc.metricℂ y z)⁻¹.mulVec (combine hr ((2 : ℂ) • z) 0)) =
      4 * cdotC z z := by
  rw [nc.normal_gradS_dot_grad_C hy z hdet ((2 : ℂ) • z) 0]
  unfold cdotC
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

end NormalCoords

lemma pointNormalCoords_X (n : ℕ) (z : Fin n → ℝ) :
    (pointNormalCoords n).X 0 z = z := by
  ext p
  simp [NormalCoords.X, NormalCoords.σ, pointNormalCoords, Finset.sum_apply, Pi.single_apply]

lemma pointNormalCoords_Xℂ (n : ℕ) (z : Fin n → ℂ) :
    (pointNormalCoords n).Xℂ 0 z = z := by
  ext p
  simp only [NormalCoords.Xℂ, NormalCoords.σ, pointNormalCoords, combine, p.isLt, ↓reduceDIte,
    Pi.zero_apply, Complex.ofReal_zero, zero_add]
  rw [Finset.sum_eq_single p]
  · simp
  · intro i _ hip; simp [Pi.single_eq_of_ne (Ne.symm hip)]
  · intro h; exact absurd (Finset.mem_univ p) h

lemma pointNormalCoords_metric (n : ℕ) (z : Fin n → ℝ) :
    (pointNormalCoords n).metric 0 z = 1 := by
  have hjac : (pointNormalCoords n).jac 0 z = 1 := by
    ext p k
    simp [NormalCoords.jac, pointNormalCoords, k.isLt, Pi.single_apply, Matrix.one_apply]
  simp [NormalCoords.metric, hjac]

end NormalCoordinates

/-! ## Section 3: Polynomial Reduction Modulo `S = z · z`, Cone Nonvanishing, and `PolyZS` -/

section ReductionModS

/-- The distinguished last normal coordinate index `r - 1 : Fin r` (for `r ≥ 2`). -/
def lastIdx {r : ℕ} (hr2 : 2 ≤ r) : Fin r := ⟨r - 1, by omega⟩

/-- The full normal quadratic form `S = ∑_{i : Fin r} z_i²`. -/
def quadFull (r : ℕ) {R : Type*} [CommRing R] : MvPolynomial (Fin r) R :=
  ∑ i : Fin r, MvPolynomial.X i ^ 2

/-- The remaining sum of squares `Q' = ∑_{i ≠ r - 1} z_i²`. -/
def quadOther {r : ℕ} (hr2 : 2 ≤ r) {R : Type*} [CommRing R] : MvPolynomial (Fin r) R :=
  ∑ i ∈ Finset.univ.erase (lastIdx hr2), MvPolynomial.X i ^ 2

lemma quadFull_eq_add_quadOther {r : ℕ} (hr2 : 2 ≤ r) {R : Type*} [CommRing R] :
    (quadFull r : MvPolynomial (Fin r) R) =
      MvPolynomial.X (lastIdx hr2) ^ 2 + quadOther hr2 := by
  unfold quadFull quadOther
  exact (Finset.add_sum_erase Finset.univ (fun i : Fin r => (MvPolynomial.X i : MvPolynomial (Fin r) R) ^ 2)
    (Finset.mem_univ (lastIdx hr2))).symm

/-- Predicate: every monomial in `P` has exponent `≤ k` in `z_{r-1}`. -/
def DegLastLe {r : ℕ} (hr2 : 2 ≤ r) {R : Type*} [CommRing R] (k : ℕ)
    (P : MvPolynomial (Fin r) R) : Prop :=
  ∀ d ∈ P.support, d (lastIdx hr2) ≤ k

lemma degLastLe_zero {r : ℕ} (hr2 : 2 ≤ r) {R : Type*} [CommRing R] (k : ℕ) :
    DegLastLe hr2 k (0 : MvPolynomial (Fin r) R) := by
  intro d hd; simp at hd

lemma finsupp_degree_eq_sum {r : ℕ} (d : Fin r →₀ ℕ) :
    d.degree = d.sum (fun _ k => k) := rfl

lemma finsupp_weight_one_eq_sum {r : ℕ} (d : Fin r →₀ ℕ) :
    Finsupp.weight 1 d = d.sum (fun _ k => k) := by
  have h := congr_arg (fun f : (Fin r →₀ ℕ) →+ ℕ => f d)
    (Finsupp.degree_eq_weight_one (σ := Fin r) (R := ℕ))
  exact h.symm

lemma poly_sum_coeff {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (j : ℕ) :
    (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha _ => simp [Finset.sum_insert ha]

lemma poly_eval_sum {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma eval_ofRealPoly_ofReal {r : ℕ} (Q : MvPolynomial (Fin r) ℝ) (x : Fin r → ℝ) :
    MvPolynomial.eval (fun i => (x i : ℂ)) (ofRealPoly Q) = (MvPolynomial.eval x Q : ℂ) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [ofRealPoly]
  | add p q hp hq =>
      have h1 : ofRealPoly (p + q) = ofRealPoly p + ofRealPoly q := map_add _ _ _
      rw [h1, map_add, map_add, Complex.ofReal_add, hp, hq]
  | mul_X p i hp =>
      have h1 : ofRealPoly (p * MvPolynomial.X i) = ofRealPoly p * MvPolynomial.X i := by
        simp [ofRealPoly, map_mul]
      rw [h1, map_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X,
        Complex.ofReal_mul, hp]

lemma degLastLe_C {r : ℕ} (hr2 : 2 ≤ r) {R : Type*} [CommRing R] (k : ℕ) (a : R) :
    DegLastLe hr2 k (MvPolynomial.C a) := by
  intro d hd
  have hd0 : d = 0 := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hd
    by_contra h
    exact hd (by simp [Ne.symm h])
  subst hd0; simp

lemma degLastLe_monomial {r : ℕ} (hr2 : 2 ≤ r) {R : Type*} [CommRing R] {k : ℕ}
    {d : Fin r →₀ ℕ} (hd : d (lastIdx hr2) ≤ k) (a : R) :
    DegLastLe hr2 k (MvPolynomial.monomial d a) := by
  intro e he
  have hed : e = d := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)
  subst hed; exact hd

lemma degLastLe_add {r : ℕ} (hr2 : 2 ≤ r) {R : Type*} [CommRing R] {k : ℕ}
    {P Q : MvPolynomial (Fin r) R} (hP : DegLastLe hr2 k P) (hQ : DegLastLe hr2 k Q) :
    DegLastLe hr2 k (P + Q) := by
  intro d hd
  rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
  · exact hP d h
  · exact hQ d h

lemma degLastLe_neg {r : ℕ} (hr2 : 2 ≤ r) {R : Type*} [CommRing R] {k : ℕ}
    {P : MvPolynomial (Fin r) R} (hP : DegLastLe hr2 k P) :
    DegLastLe hr2 k (-P) := by
  intro d hd
  apply hP d
  rw [MvPolynomial.mem_support_iff] at hd ⊢
  simpa using hd

lemma degLastLe_sub {r : ℕ} (hr2 : 2 ≤ r) {R : Type*} [CommRing R] {k : ℕ}
    {P Q : MvPolynomial (Fin r) R} (hP : DegLastLe hr2 k P) (hQ : DegLastLe hr2 k Q) :
    DegLastLe hr2 k (P - Q) := by
  rw [sub_eq_add_neg]
  exact degLastLe_add hr2 hP (degLastLe_neg hr2 hQ)

lemma degLastLe_sum {r : ℕ} (hr2 : 2 ≤ r) {R : Type*} [CommRing R] {k : ℕ}
    {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin r) R)
    (hf : ∀ i ∈ s, DegLastLe hr2 k (f i)) :
    DegLastLe hr2 k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using degLastLe_zero hr2 k
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact degLastLe_add hr2 (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma degLastLe_mul {r : ℕ} (hr2 : 2 ≤ r) {R : Type*} [CommRing R] {k₁ k₂ : ℕ}
    {P Q : MvPolynomial (Fin r) R} (hP : DegLastLe hr2 k₁ P) (hQ : DegLastLe hr2 k₂ Q) :
    DegLastLe hr2 (k₁ + k₂) (P * Q) := by
  intro d hd
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q hd)
  simp only [Finsupp.add_apply]
  exact Nat.add_le_add (hP a ha) (hQ b hb)

lemma degLastLe_pow {r : ℕ} (hr2 : 2 ≤ r) {R : Type*} [CommRing R] {k : ℕ}
    {P : MvPolynomial (Fin r) R} (hP : DegLastLe hr2 k P) :
    ∀ m : ℕ, DegLastLe hr2 (k * m) (P ^ m)
  | 0 => by simpa using degLastLe_C hr2 0 (1 : R)
  | m + 1 => by
      rw [pow_succ, Nat.mul_succ]
      exact degLastLe_mul hr2 (degLastLe_pow hr2 hP m) hP

lemma degLastLe_mono {r : ℕ} (hr2 : 2 ≤ r) {R : Type*} [CommRing R] {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) {P : MvPolynomial (Fin r) R} (hP : DegLastLe hr2 k₁ P) :
    DegLastLe hr2 k₂ P :=
  fun d hd => le_trans (hP d hd) hk

lemma degLastLe_quadOther {r : ℕ} (hr2 : 2 ≤ r) {R : Type*} [CommRing R] :
    DegLastLe hr2 0 (quadOther hr2 : MvPolynomial (Fin r) R) := by
  refine degLastLe_sum hr2 _ _ fun i hi => ?_
  have hne : i ≠ lastIdx hr2 := Finset.ne_of_mem_erase hi
  have hsq : (MvPolynomial.X i : MvPolynomial (Fin r) R) ^ 2 =
      MvPolynomial.monomial (Finsupp.single i 2) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial]
  rw [hsq]
  exact degLastLe_monomial hr2 (by simp [hne.symm]) 1

lemma degLastLe_quadFull {r : ℕ} (hr2 : 2 ≤ r) {R : Type*} [CommRing R] :
    DegLastLe hr2 2 (quadFull r : MvPolynomial (Fin r) R) := by
  rw [quadFull_eq_add_quadOther hr2]
  refine degLastLe_add hr2 ?_ (degLastLe_mono hr2 (by omega) (degLastLe_quadOther hr2))
  rw [MvPolynomial.X_pow_eq_monomial]
  exact degLastLe_monomial hr2 (by simp) 1

lemma degLastLe_homogeneousComponent {r : ℕ} (hr2 : 2 ≤ r) {R : Type*} [CommRing R] {k : ℕ}
    {P : MvPolynomial (Fin r) R} (hP : DegLastLe hr2 k P) (b : ℕ) :
    DegLastLe hr2 k (P.homogeneousComponent b) := by
  intro d hd
  apply hP d
  rw [MvPolynomial.mem_support_iff] at hd ⊢
  rw [MvPolynomial.coeff_homogeneousComponent] at hd
  split_ifs at hd with h
  · exact hd
  · exact absurd rfl hd

lemma degLastLe_iff_degreeOf_le {r : ℕ} (hr2 : 2 ≤ r) {R : Type*} [CommRing R] (k : ℕ)
    (P : MvPolynomial (Fin r) R) :
    DegLastLe hr2 k P ↔ P.degreeOf (lastIdx hr2) ≤ k := by
  rw [DegLastLe, MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff]

/-- Reduce a single monomial `z^d` modulo `z_{r-1}² + Q' - s`:
write `d(r - 1) = 2 q + rem`, replace `(z_{r-1}²)^q` by `(s - Q')^q`. -/
def reduceMonomial {r : ℕ} (hr2 : 2 ≤ r) {R : Type*} [CommRing R] (d : Fin r →₀ ℕ) :
    Polynomial (MvPolynomial (Fin r) R) :=
  let r' := lastIdx hr2
  let q := d r' / 2
  let d' := d - Finsupp.single r' (2 * q)
  Polynomial.C (MvPolynomial.monomial d' (1 : R)) *
    (Polynomial.X - Polynomial.C (quadOther hr2)) ^ q

/-- Reduce `P : MvPolynomial (Fin r) R` modulo `z_{r-1}² + ∑_{i < r-1} z_i² - s`. -/
def reduceModS {r : ℕ} (hr2 : 2 ≤ r) {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin r) R) : Polynomial (MvPolynomial (Fin r) R) :=
  ∑ d ∈ P.support, Polynomial.C (MvPolynomial.C (P.coeff d)) * reduceMonomial hr2 d

lemma reduceModS_zero {r : ℕ} (hr2 : 2 ≤ r) {R : Type*} [CommRing R] :
    reduceModS hr2 (0 : MvPolynomial (Fin r) R) = 0 := by
  simp [reduceModS]

lemma reduceModS_add {r : ℕ} (hr2 : 2 ≤ r) {R : Type*} [CommRing R]
    (P Q : MvPolynomial (Fin r) R) :
    reduceModS hr2 (P + Q) = reduceModS hr2 P + reduceModS hr2 Q := by
  classical
  unfold reduceModS
  set S := P.support ∪ Q.support
  have hPQ : ∑ d ∈ (P + Q).support,
      Polynomial.C (MvPolynomial.C ((P + Q).coeff d)) * reduceMonomial hr2 d =
      ∑ d ∈ S, Polynomial.C (MvPolynomial.C ((P + Q).coeff d)) * reduceMonomial hr2 d := by
    refine Finset.sum_subset MvPolynomial.support_add fun d _ hd => ?_
    have h0 : (P + Q).coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd
    rw [h0, map_zero, map_zero, zero_mul]
  have hP : ∑ d ∈ P.support,
      Polynomial.C (MvPolynomial.C (P.coeff d)) * reduceMonomial hr2 d =
      ∑ d ∈ S, Polynomial.C (MvPolynomial.C (P.coeff d)) * reduceMonomial hr2 d := by
    refine Finset.sum_subset Finset.subset_union_left fun d _ hd => ?_
    have h0 : P.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd
    rw [h0, map_zero, map_zero, zero_mul]
  have hQ : ∑ d ∈ Q.support,
      Polynomial.C (MvPolynomial.C (Q.coeff d)) * reduceMonomial hr2 d =
      ∑ d ∈ S, Polynomial.C (MvPolynomial.C (Q.coeff d)) * reduceMonomial hr2 d := by
    refine Finset.sum_subset Finset.subset_union_right fun d _ hd => ?_
    have h0 : Q.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd
    rw [h0, map_zero, map_zero, zero_mul]
  rw [hPQ, hP, hQ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, map_add, add_mul]

lemma reduceModS_sum {r : ℕ} (hr2 : 2 ≤ r) {R : Type*} [CommRing R]
    {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin r) R) :
    reduceModS hr2 (∑ i ∈ s, f i) = ∑ i ∈ s, reduceModS hr2 (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [reduceModS_zero]
  | @insert a s ha ih => simp [Finset.sum_insert ha, reduceModS_add, ih]

lemma reduceModS_eval {r : ℕ} (hr2 : 2 ≤ r) {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin r) R) :
    (reduceModS hr2 P).eval (quadFull r) = P := by
  unfold reduceModS
  rw [poly_eval_sum]
  conv_rhs => rw [MvPolynomial.as_sum P]
  refine Finset.sum_congr rfl fun d _ => ?_
  unfold reduceMonomial
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X]
  have hsub : (quadFull r : MvPolynomial (Fin r) R) - quadOther hr2 =
      MvPolynomial.X (lastIdx hr2) ^ 2 := by
    rw [quadFull_eq_add_quadOther hr2, add_sub_cancel_right]
  rw [hsub, ← pow_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.C_mul_monomial, mul_one, mul_one]
  have hexp : d - Finsupp.single (lastIdx hr2) (2 * (d (lastIdx hr2) / 2)) +
      Finsupp.single (lastIdx hr2) (2 * (d (lastIdx hr2) / 2)) = d := by
    ext i
    by_cases hi : i = lastIdx hr2
    · subst hi
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    · simp [Finsupp.single_eq_of_ne hi]
  rw [hexp]

lemma degLastLe_X_sub_quadOther_pow {r : ℕ} (hr2 : 2 ≤ r) {R : Type*} [CommRing R] :
    ∀ (q j : ℕ), DegLastLe hr2 0
      (((Polynomial.X - Polynomial.C (quadOther hr2 : MvPolynomial (Fin r) R)) ^ q).coeff j)
  | 0, j => by
      rw [pow_zero, Polynomial.coeff_one]
      split_ifs
      · exact degLastLe_C hr2 0 1
      · exact degLastLe_zero hr2 0
  | q + 1, j => by
      rw [pow_succ, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_C]
      refine degLastLe_sub hr2 ?_ ?_
      · cases j with
        | zero =>
            rw [Polynomial.coeff_mul_X_zero]
            exact degLastLe_zero hr2 0
        | succ j =>
            rw [Polynomial.coeff_mul_X]
            exact degLastLe_X_sub_quadOther_pow hr2 q j
      · exact degLastLe_mul hr2 (degLastLe_X_sub_quadOther_pow hr2 q j)
          (degLastLe_quadOther hr2)

lemma reduceModS_degLastLe_one {r : ℕ} (hr2 : 2 ≤ r) {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin r) R) (j : ℕ) :
    DegLastLe hr2 1 ((reduceModS hr2 P).coeff j) := by
  unfold reduceModS
  rw [poly_sum_coeff]
  refine degLastLe_sum hr2 _ _ fun d _ => ?_
  unfold reduceMonomial
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  have hd' : (d - Finsupp.single (lastIdx hr2) (2 * (d (lastIdx hr2) / 2))) (lastIdx hr2) ≤ 1 := by
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
  have h1 : DegLastLe hr2 1
      (MvPolynomial.monomial (d - Finsupp.single (lastIdx hr2) (2 * (d (lastIdx hr2) / 2))) (1 : R) *
        ((Polynomial.X - Polynomial.C (quadOther hr2)) ^ (d (lastIdx hr2) / 2)).coeff j) := by
    simpa using degLastLe_mul hr2 (degLastLe_monomial hr2 hd' (1 : R))
      (degLastLe_X_sub_quadOther_pow hr2 (d (lastIdx hr2) / 2) j)
  simpa using degLastLe_mul hr2 (degLastLe_C hr2 0 (P.coeff d)) h1

/-- Uniqueness of reduction modulo `S`: if every coefficient of `A(z, s)` has degree `≤ 1`
in `z_{r-1}` and `A(z, S) = 0`, then `A = 0`. Works over any `CommRing R`. -/
lemma reduceModS_unique {r : ℕ} (hr2 : 2 ≤ r) {R : Type*} [CommRing R]
    {A : Polynomial (MvPolynomial (Fin r) R)}
    (hdeg : ∀ j, DegLastLe hr2 1 (A.coeff j))
    (heval : A.eval (quadFull r) = 0) :
    A = 0 := by
  by_contra hA0
  set N := A.natDegree
  have hAN : A.coeff N ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hA0
  have heval_sum : A.eval (quadFull r) =
      ∑ j ∈ Finset.range (N + 1), A.coeff j * (quadFull r) ^ j := by
    rw [Polynomial.eval_eq_sum_range]
  have hpow_split : (quadFull r : MvPolynomial (Fin r) R) ^ N =
      MvPolynomial.X (lastIdx hr2) ^ (2 * N) +
        ∑ a ∈ Finset.range N,
          ((MvPolynomial.X (lastIdx hr2) ^ 2) ^ a * (quadOther hr2) ^ (N - a)) *
            (Nat.choose N a : MvPolynomial (Fin r) R) := by
    rw [quadFull_eq_add_quadOther hr2, add_pow, Finset.sum_range_succ, add_comm]
    congr 1
    simp [← pow_mul]
  have hrem_deg : DegLastLe hr2 (2 * (N - 1))
      (∑ a ∈ Finset.range N,
        ((MvPolynomial.X (lastIdx hr2) ^ 2 : MvPolynomial (Fin r) R) ^ a *
          (quadOther hr2) ^ (N - a)) * (Nat.choose N a : MvPolynomial (Fin r) R)) := by
    refine degLastLe_sum hr2 _ _ fun a ha => ?_
    have haN : a < N := Finset.mem_range.mp ha
    have h1 : DegLastLe hr2 (2 * a) ((MvPolynomial.X (lastIdx hr2) ^ 2 : MvPolynomial (Fin r) R) ^ a) := by
      rw [← pow_mul, MvPolynomial.X_pow_eq_monomial]
      exact degLastLe_monomial hr2 (by simp) 1
    have h2 : DegLastLe hr2 0 ((quadOther hr2 : MvPolynomial (Fin r) R) ^ (N - a)) := by
      simpa using degLastLe_pow hr2 (degLastLe_quadOther hr2) (N - a)
    have h3 : DegLastLe hr2 0 ((Nat.choose N a : ℕ) : MvPolynomial (Fin r) R) := by
      rw [← MvPolynomial.C_eq_natCast]; exact degLastLe_C hr2 0 _
    have hprod := degLastLe_mul hr2 (degLastLe_mul hr2 h1 h2) h3
    exact degLastLe_mono hr2 (by omega) hprod
  have hcoeff_shift : ∀ (d₀ : Fin r →₀ ℕ),
      (A.coeff N * MvPolynomial.X (lastIdx hr2) ^ (2 * N)).coeff
        (d₀ + Finsupp.single (lastIdx hr2) (2 * N)) = (A.coeff N).coeff d₀ := by
    intro d₀
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial, mul_one]
  have hzero_of_lt : ∀ (P : MvPolynomial (Fin r) R) (k : ℕ) (e : Fin r →₀ ℕ),
      DegLastLe hr2 k P → k < e (lastIdx hr2) → P.coeff e = 0 := by
    intro P k e hP hlt
    by_contra hne
    have hle := hP e (MvPolynomial.mem_support_iff.mpr hne)
    omega
  by_cases h1 : ∃ d₀ ∈ (A.coeff N).support, d₀ (lastIdx hr2) = 1
  · obtain ⟨d₀, hd₀_mem, hd₀_val⟩ := h1
    let e := d₀ + Finsupp.single (lastIdx hr2) (2 * N)
    have he_val : e (lastIdx hr2) = 2 * N + 1 := by simp [e, hd₀_val]; omega
    have hcoeff0 : (A.eval (quadFull r)).coeff e = 0 := by rw [heval]; simp
    rw [heval_sum, MvPolynomial.coeff_sum, Finset.sum_range_succ] at hcoeff0
    have hlower : ∑ j ∈ Finset.range N, (A.coeff j * (quadFull r) ^ j).coeff e = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjN : j < N := Finset.mem_range.mp hj
      have hd : DegLastLe hr2 (1 + 2 * j) (A.coeff j * (quadFull r) ^ j) :=
        degLastLe_mul hr2 (hdeg j) (degLastLe_pow hr2 (degLastLe_quadFull hr2) j)
      exact hzero_of_lt _ _ e hd (by omega)
    rw [hlower, zero_add, hpow_split, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hcoeff0
    have hrem0 : (A.coeff N * ∑ a ∈ Finset.range N,
        ((MvPolynomial.X (lastIdx hr2) ^ 2 : MvPolynomial (Fin r) R) ^ a *
          (quadOther hr2) ^ (N - a)) * (Nat.choose N a : MvPolynomial (Fin r) R)).coeff e = 0 := by
      by_cases hN0 : N = 0
      · rw [hN0]; simp
      · exact hzero_of_lt _ _ e (degLastLe_mul hr2 (hdeg N) hrem_deg) (by omega)
    rw [hrem0, add_zero, hcoeff_shift d₀] at hcoeff0
    exact (MvPolynomial.mem_support_iff.mp hd₀_mem) hcoeff0
  · push Not at h1
    have hdegN0 : DegLastLe hr2 0 (A.coeff N) := by
      intro d hd
      have hle := hdeg N d hd
      have hne := h1 d hd
      omega
    have hsupp_ne : (A.coeff N).support.Nonempty := by
      by_contra h
      exact hAN (MvPolynomial.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp h))
    obtain ⟨d₀, hd₀_mem⟩ := hsupp_ne
    have hd₀_val : d₀ (lastIdx hr2) = 0 := Nat.eq_zero_of_le_zero (hdegN0 d₀ hd₀_mem)
    let e := d₀ + Finsupp.single (lastIdx hr2) (2 * N)
    have he_val : e (lastIdx hr2) = 2 * N := by simp [e, hd₀_val]
    have hcoeff0 : (A.eval (quadFull r)).coeff e = 0 := by rw [heval]; simp
    rw [heval_sum, MvPolynomial.coeff_sum, Finset.sum_range_succ] at hcoeff0
    have hlower : ∑ j ∈ Finset.range N, (A.coeff j * (quadFull r) ^ j).coeff e = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjN : j < N := Finset.mem_range.mp hj
      have hd : DegLastLe hr2 (1 + 2 * j) (A.coeff j * (quadFull r) ^ j) :=
        degLastLe_mul hr2 (hdeg j) (degLastLe_pow hr2 (degLastLe_quadFull hr2) j)
      exact hzero_of_lt _ _ e hd (by omega)
    rw [hlower, zero_add, hpow_split, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hcoeff0
    have hrem0 : (A.coeff N * ∑ a ∈ Finset.range N,
        ((MvPolynomial.X (lastIdx hr2) ^ 2 : MvPolynomial (Fin r) R) ^ a *
          (quadOther hr2) ^ (N - a)) * (Nat.choose N a : MvPolynomial (Fin r) R)).coeff e = 0 := by
      by_cases hN0 : N = 0
      · rw [hN0]; simp
      · exact hzero_of_lt _ _ e (degLastLe_mul hr2 hdegN0 hrem_deg) (by omega)
    rw [hrem0, add_zero, hcoeff_shift d₀] at hcoeff0
    exact (MvPolynomial.mem_support_iff.mp hd₀_mem) hcoeff0

lemma reduceModS_eq_of_eval {r : ℕ} (hr2 : 2 ≤ r) {R : Type*} [CommRing R]
    {P : MvPolynomial (Fin r) R} {A : Polynomial (MvPolynomial (Fin r) R)}
    (hdeg : ∀ j, DegLastLe hr2 1 (A.coeff j))
    (heval : A.eval (quadFull r) = P) :
    reduceModS hr2 P = A := by
  apply sub_eq_zero.mp
  refine reduceModS_unique hr2 (fun j => ?_) ?_
  · rw [Polynomial.coeff_sub]
    exact degLastLe_sub hr2 (reduceModS_degLastLe_one hr2 P j) (hdeg j)
  · rw [Polynomial.eval_sub, reduceModS_eval, heval, sub_self]

lemma reduceModS_C_mul_quadFull_pow {r : ℕ} (hr2 : 2 ≤ r) {R : Type*} [CommRing R]
    (c : R) (k : ℕ) :
    reduceModS hr2 (MvPolynomial.C c * (quadFull r) ^ k) =
      Polynomial.C (MvPolynomial.C c) * Polynomial.X ^ k := by
  refine reduceModS_eq_of_eval hr2 (fun j => ?_) ?_
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs
    · rw [mul_one]; exact degLastLe_C hr2 1 c
    · rw [mul_zero]; exact degLastLe_zero hr2 1
  · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

lemma reduceModS_map {r : ℕ} (hr2 : 2 ≤ r) {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (P : MvPolynomial (Fin r) R) :
    (reduceModS hr2 P).map (MvPolynomial.map f) = reduceModS hr2 (MvPolynomial.map f P) := by
  symm
  refine reduceModS_eq_of_eval hr2 (fun j => ?_) ?_
  · rw [Polynomial.coeff_map]
    intro d hd
    have hd' : d ∈ ((reduceModS hr2 P).coeff j).support := by
      rw [MvPolynomial.mem_support_iff] at hd ⊢
      rw [MvPolynomial.coeff_map] at hd
      intro h0; exact hd (by rw [h0, map_zero])
    exact reduceModS_degLastLe_one hr2 P j d hd'
  · have hquad : MvPolynomial.map f (quadFull r) = quadFull r := by
      simp [quadFull, map_sum]
    rw [← hquad, Polynomial.eval_map, Polynomial.eval₂_hom, reduceModS_eval]

lemma quadOther_isHomogeneous {r : ℕ} (hr2 : 2 ≤ r) {R : Type*} [CommRing R] :
    (quadOther hr2 : MvPolynomial (Fin r) R).IsHomogeneous 2 := by
  unfold quadOther
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
  simpa using (MvPolynomial.isHomogeneous_X R i).pow 2

lemma isHomogeneous_X_sub_quadOther_pow_coeff {r : ℕ} (hr2 : 2 ≤ r) {R : Type*} [CommRing R] :
    ∀ (q j : ℕ),
      (((Polynomial.X - Polynomial.C (quadOther hr2 : MvPolynomial (Fin r) R)) ^ q).coeff j).IsHomogeneous
        (2 * (q - j)) ∧
      (q < j →
        ((Polynomial.X - Polynomial.C (quadOther hr2 : MvPolynomial (Fin r) R)) ^ q).coeff j = 0)
  | 0, j => by
      rw [pow_zero, Polynomial.coeff_one]
      constructor
      · split_ifs with h
        · subst h; simpa using MvPolynomial.isHomogeneous_one (Fin r) R
        · exact MvPolynomial.isHomogeneous_zero (Fin r) R _
      · intro hj; exact ite_eq_right_iff.mpr (fun h => by omega)
  | q + 1, j => by
      have ih1 := isHomogeneous_X_sub_quadOther_pow_coeff (R := R) hr2 q j
      rw [pow_succ, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_C]
      cases j with
      | zero =>
          rw [Polynomial.coeff_mul_X_zero, zero_sub]
          constructor
          · have h2 : 2 * (q + 1 - 0) = 2 * (q - 0) + 2 := by omega
            rw [h2]
            exact (ih1.1.mul (quadOther_isHomogeneous hr2)).neg
          · intro hj; omega
      | succ j =>
          have ih2 := isHomogeneous_X_sub_quadOther_pow_coeff (R := R) hr2 q j
          rw [Polynomial.coeff_mul_X]
          constructor
          · have hA : 2 * (q + 1 - (j + 1)) = 2 * (q - j) := by omega
            by_cases hqj : q < j + 1
            · rw [ih1.2 hqj, zero_mul, sub_zero, hA]; exact ih2.1
            · have hB : 2 * (q + 1 - (j + 1)) = 2 * (q - (j + 1)) + 2 := by omega
              refine MvPolynomial.IsHomogeneous.sub ?_ ?_
              · rw [hA]; exact ih2.1
              · rw [hB]; exact ih1.1.mul (quadOther_isHomogeneous hr2)
          · intro hj
            rw [ih2.2 (by omega), ih1.2 (by omega), zero_mul, sub_zero]

lemma reduceModS_isHomogeneous {r : ℕ} (hr2 : 2 ≤ r) {R : Type*} [CommRing R]
    {deg : ℕ} {P : MvPolynomial (Fin r) R} (hP : P.IsHomogeneous deg) (j : ℕ) :
    ((reduceModS hr2 P).coeff j).IsHomogeneous (deg - 2 * j) ∧
      (deg < 2 * j → (reduceModS hr2 P).coeff j = 0) := by
  unfold reduceModS
  rw [poly_sum_coeff]
  constructor
  · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd => ?_
    have hdeg_d : d.sum (fun _ k => k) = deg := by
      rw [← finsupp_weight_one_eq_sum]
      exact hP (MvPolynomial.mem_support_iff.mp hd)
    unfold reduceMonomial
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    set q := d (lastIdx hr2) / 2
    set d' := d - Finsupp.single (lastIdx hr2) (2 * q)
    have hq_le : 2 * q ≤ deg := by
      have hle : d (lastIdx hr2) ≤ d.sum (fun _ k => k) := by
        rw [Finsupp.sum]
        by_cases hmem : lastIdx hr2 ∈ d.support
        · exact Finset.single_le_sum (f := fun i => d i) (fun _ _ => Nat.zero_le _) hmem
        · have : d (lastIdx hr2) = 0 := Finsupp.notMem_support_iff.mp hmem
          omega
      omega
    have hd'_sum : d'.sum (fun _ k => k) = deg - 2 * q := by
      have hadd : d' + Finsupp.single (lastIdx hr2) (2 * q) = d := by
        ext i
        by_cases hi : i = lastIdx hr2
        · subst hi; simp only [d', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        · simp [d', Finsupp.single_eq_of_ne hi]
      have hsum_add : d'.sum (fun _ k => k) +
          (Finsupp.single (lastIdx hr2) (2 * q)).sum (fun _ k => k) = d.sum (fun _ k => k) := by
        rw [← Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hadd]
      have hsing : (Finsupp.single (lastIdx hr2) (2 * q)).sum (fun _ k => k) = 2 * q := by
        simp [Finsupp.sum_single_index]
      omega
    have hmon : (MvPolynomial.monomial d' (1 : R)).IsHomogeneous (deg - 2 * q) :=
      MvPolynomial.isHomogeneous_monomial (1 : R) (by rw [finsupp_degree_eq_sum, hd'_sum])
    have hpow := isHomogeneous_X_sub_quadOther_pow_coeff (R := R) hr2 q j
    by_cases hqj : q < j
    · rw [hpow.2 hqj, mul_zero, mul_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
    · have hadd_deg : (deg - 2 * q) + 2 * (q - j) = deg - 2 * j := by omega
      have hC := MvPolynomial.isHomogeneous_C (Fin r) (P.coeff d)
      have hmul := hmon.mul hpow.1
      rw [hadd_deg] at hmul
      simpa using hC.mul hmul
  · intro hlt
    refine Finset.sum_eq_zero fun d hd => ?_
    have hdeg_d : d.sum (fun _ k => k) = deg := by
      rw [← finsupp_weight_one_eq_sum]
      exact hP (MvPolynomial.mem_support_iff.mp hd)
    unfold reduceMonomial
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    set q := d (lastIdx hr2) / 2
    have hq_le : 2 * q ≤ deg := by
      have hle : d (lastIdx hr2) ≤ d.sum (fun _ k => k) := by
        rw [Finsupp.sum]
        by_cases hmem : lastIdx hr2 ∈ d.support
        · exact Finset.single_le_sum (f := fun i => d i) (fun _ _ => Nat.zero_le _) hmem
        · have : d (lastIdx hr2) = 0 := Finsupp.notMem_support_iff.mp hmem
          omega
      omega
    rw [(isHomogeneous_X_sub_quadOther_pow_coeff (R := R) hr2 q j).2 (by omega), mul_zero, mul_zero]

/-- Weighted-degree preservation: the `(j, b)` homogeneous component of `reduceModS P`
equals the `s^j` coefficient of `reduceModS (P.homogeneousComponent (2j + b))`. -/
lemma reduceModS_homogeneousComponent {r : ℕ} (hr2 : 2 ≤ r) {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin r) R) (j b : ℕ) :
    ((reduceModS hr2 P).coeff j).homogeneousComponent b =
      (reduceModS hr2 (P.homogeneousComponent (2 * j + b))).coeff j := by
  let N := max P.totalDegree (2 * j + b)
  have hP_sum : P = ∑ d ∈ Finset.range (N + 1), P.homogeneousComponent d := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent P]
    refine Finset.sum_subset
      (Finset.range_mono (Nat.succ_le_succ (le_max_left P.totalDegree (2 * j + b)))) ?_
    intro d _ hd_not
    rw [Finset.mem_range] at hd_not
    exact MvPolynomial.homogeneousComponent_eq_zero d P (by omega)
  conv_lhs => rw [hP_sum]
  rw [reduceModS_sum, poly_sum_coeff, map_sum]
  rw [Finset.sum_eq_single (2 * j + b)]
  · have hhom := (reduceModS_isHomogeneous hr2
      (MvPolynomial.homogeneousComponent_isHomogeneous (2 * j + b) P) j).1
    have hsub : 2 * j + b - 2 * j = b := by omega
    rw [hsub] at hhom
    exact MvPolynomial.homogeneousComponent_eq_self hhom
  · intro d _ hd_ne
    have hres := reduceModS_isHomogeneous hr2
      (MvPolynomial.homogeneousComponent_isHomogeneous d P) j
    by_cases hlt : d < 2 * j
    · rw [hres.2 hlt, map_zero]
    · rw [MvPolynomial.homogeneousComponent_of_mem hres.1,
        ite_eq_right_iff.mpr (fun h => by omega)]
  · intro h; exact absurd (Finset.mem_range.mpr (by dsimp [N]; omega)) h

/-- **Cone Nonvanishing for `r ≥ 2`**: if `P : MvPolynomial (Fin r) ℝ` is nonzero and has
degree `≤ 1` in `z_{r-1}`, then there exists a nonzero complex null vector `ξ ∈ ℂʳ`
(`ξ · ξ = 0`) with `P(ξ) ≠ 0`. -/
lemma cone_nonvanishing {r : ℕ} (hr2 : 2 ≤ r) {P : MvPolynomial (Fin r) ℝ}
    (hP0 : P ≠ 0) (hdeg : DegLastLe hr2 1 P) :
    ∃ ξ : Fin r → ℂ, ξ ≠ 0 ∧ cdotC ξ ξ = 0 ∧ MvPolynomial.eval ξ (ofRealPoly P) ≠ 0 := by
  let r' := lastIdx hr2
  let i0 : Fin r := ⟨0, by omega⟩
  have hi0_ne : i0 ≠ r' := by
    intro h; have := congrArg Fin.val h; dsimp [i0, r', lastIdx] at this; omega
  let B : MvPolynomial (Fin r) ℝ :=
    ∑ d ∈ P.support.filter (fun d => d r' = 0), MvPolynomial.monomial d (P.coeff d)
  let C₁ : MvPolynomial (Fin r) ℝ :=
    ∑ d ∈ P.support.filter (fun d => d r' = 1),
      MvPolynomial.monomial (d - Finsupp.single r' 1) (P.coeff d)
  have hP_split : P = B + MvPolynomial.X r' * C₁ := by
    conv_lhs => rw [MvPolynomial.as_sum P]
    have hpart : P.support = P.support.filter (fun d => d r' = 0) ∪
        P.support.filter (fun d => d r' = 1) := by
      ext d
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hd
        have hle : d r' ≤ 1 := hdeg d hd
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
        · exact Or.inl ⟨hd, h0⟩
        · exact Or.inr ⟨hd, h1⟩
      · rintro (⟨hd, _⟩ | ⟨hd, _⟩) <;> exact hd
    have hdisj : Disjoint (P.support.filter (fun d => d r' = 0))
        (P.support.filter (fun d => d r' = 1)) := by
      rw [Finset.disjoint_filter]; intro _ _ h0 h1; omega
    rw [hpart, Finset.sum_union hdisj]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : d r' = 1 := (Finset.mem_filter.mp hd).2
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    have hexp : Finsupp.single r' 1 + (d - Finsupp.single r' 1) = d := by
      ext i
      by_cases hi : i = r'
      · subst hi; simp [hd1]
      · simp [Finsupp.single_eq_of_ne hi]
    rw [hexp]
  have hB0 : DegLastLe hr2 0 B := by
    refine degLastLe_sum hr2 _ _ fun d hd =>
      degLastLe_monomial hr2 (by
        have h0 : d r' = 0 := (Finset.mem_filter.mp hd).2
        change d r' ≤ 0; omega) _
  have hC0 : DegLastLe hr2 0 C₁ := by
    refine degLastLe_sum hr2 _ _ fun d hd =>
      degLastLe_monomial hr2 (by
        have h1 : d r' = 1 := (Finset.mem_filter.mp hd).2
        change (d - Finsupp.single r' 1 : Fin r →₀ ℕ) r' ≤ 0
        simp [Finsupp.tsub_apply, h1]) _
  have eval_indep : ∀ (Q : MvPolynomial (Fin r) ℝ), DegLastLe hr2 0 Q →
      ∀ (x y : Fin r → ℂ), (∀ i ≠ r', x i = y i) →
        MvPolynomial.eval x (ofRealPoly Q) = MvPolynomial.eval y (ofRealPoly Q) := by
    intro Q hQ x y hxy
    rw [MvPolynomial.as_sum Q]
    simp only [ofRealPoly, map_sum, MvPolynomial.map_monomial, MvPolynomial.eval_monomial]
    refine Finset.sum_congr rfl fun d hd => ?_
    congr 1
    refine Finsupp.prod_congr fun i hi => ?_
    have hir : i ≠ r' := by
      intro heq; subst heq
      have h0 : d r' = 0 := Nat.eq_zero_of_le_zero (hQ d hd)
      exact (Finsupp.mem_support_iff.mp hi) h0
    rw [hxy i hir]
  have hex_x : ∃ x : Fin r → ℝ, x i0 ≠ 0 ∧ x r' = 0 ∧
      (MvPolynomial.eval x B ≠ 0 ∨ MvPolynomial.eval x C₁ ≠ 0) := by
    have hBC : B ≠ 0 ∨ C₁ ≠ 0 := by
      by_contra h
      push Not at h
      exact hP0 (by rw [hP_split, h.1, h.2, mul_zero, add_zero])
    have hex_of_ne : ∀ Q : MvPolynomial (Fin r) ℝ, DegLastLe hr2 0 Q → Q ≠ 0 →
        ∃ x : Fin r → ℝ, x i0 ≠ 0 ∧ x r' = 0 ∧ MvPolynomial.eval x Q ≠ 0 := by
      intro Q hQ hQ0
      have hmul0 : MvPolynomial.X i0 * Q ≠ 0 := mul_ne_zero (MvPolynomial.X_ne_zero i0) hQ0
      have hnotall : ¬ ∀ x : Fin r → ℝ, MvPolynomial.eval x (MvPolynomial.X i0 * Q) = 0 := by
        intro hall
        apply hmul0
        exact MvPolynomial.funext fun x => by simpa using hall x
      push Not at hnotall
      obtain ⟨x, hx⟩ := hnotall
      rw [map_mul, MvPolynomial.eval_X] at hx
      let x' := Function.update x r' 0
      refine ⟨x', ?_, by simp [x'], ?_⟩
      · simp [x', hi0_ne, left_ne_zero_of_mul hx]
      · have hsame : MvPolynomial.eval x' Q = MvPolynomial.eval x Q := by
          apply Complex.ofReal_injective
          rw [← eval_ofRealPoly_ofReal Q x', ← eval_ofRealPoly_ofReal Q x]
          exact eval_indep Q hQ _ _ (fun i hi => by simp [x', hi])
        rw [hsame]
        exact right_ne_zero_of_mul hx
    rcases hBC with hBne | hCne
    · obtain ⟨x, h1, h2, h3⟩ := hex_of_ne B hB0 hBne
      exact ⟨x, h1, h2, Or.inl h3⟩
    · obtain ⟨x, h1, h2, h3⟩ := hex_of_ne C₁ hC0 hCne
      exact ⟨x, h1, h2, Or.inr h3⟩
  obtain ⟨x, hxi0, hxr', hBC_ne⟩ := hex_x
  set S' : ℝ := ∑ i ∈ Finset.univ.erase r', x i ^ 2
  have hS'_pos : 0 < S' := by
    have hmem : i0 ∈ Finset.univ.erase r' := Finset.mem_erase.mpr ⟨hi0_ne, Finset.mem_univ i0⟩
    have hle : x i0 ^ 2 ≤ S' :=
      Finset.single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) hmem
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hxi0) hle
  set ρ := Real.sqrt S'
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hS'_pos
  have hρ_sq : ρ ^ 2 = S' := Real.sq_sqrt (le_of_lt hS'_pos)
  let ξp : Fin r → ℂ := Function.update (fun i => (x i : ℂ)) r' (Complex.I * (ρ : ℂ))
  let ξm : Fin r → ℂ := Function.update (fun i => (x i : ℂ)) r' (-(Complex.I * (ρ : ℂ)))
  have hξp_ne : ξp ≠ 0 := by
    intro h
    have := congr_fun h i0
    simp [ξp, hi0_ne] at this
    exact hxi0 this
  have hξm_ne : ξm ≠ 0 := by
    intro h
    have := congr_fun h i0
    simp [ξm, hi0_ne] at this
    exact hxi0 this
  have hξp_null : cdotC ξp ξp = 0 := by
    unfold cdotC
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r')]
    have hother : ∑ i ∈ Finset.univ.erase r', ξp i * ξp i = (S' : ℂ) := by
      simp only [S', Complex.ofReal_sum, sq]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ r' := Finset.ne_of_mem_erase hi
      simp [ξp, hne]
    rw [hother]
    simp only [ξp, Function.update_self]
    have hC : (S' : ℂ) = (ρ : ℂ) ^ 2 := by exact_mod_cast hρ_sq.symm
    rw [hC]
    calc
      Complex.I * ↑ρ * (Complex.I * ↑ρ) + ↑ρ ^ 2
          = Complex.I ^ 2 * ↑ρ ^ 2 + ↑ρ ^ 2 := by ring
      _ = 0 := by rw [Complex.I_sq]; ring
  have hξm_null : cdotC ξm ξm = 0 := by
    unfold cdotC
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r')]
    have hother : ∑ i ∈ Finset.univ.erase r', ξm i * ξm i = (S' : ℂ) := by
      simp only [S', Complex.ofReal_sum, sq]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ r' := Finset.ne_of_mem_erase hi
      simp [ξm, hne]
    rw [hother]
    simp only [ξm, Function.update_self]
    have hC : (S' : ℂ) = (ρ : ℂ) ^ 2 := by exact_mod_cast hρ_sq.symm
    rw [hC]
    calc
      -(Complex.I * ↑ρ) * -(Complex.I * ↑ρ) + ↑ρ ^ 2
          = Complex.I ^ 2 * ↑ρ ^ 2 + ↑ρ ^ 2 := by ring
      _ = 0 := by rw [Complex.I_sq]; ring
  have hofReal_split : ofRealPoly P = ofRealPoly B + MvPolynomial.X r' * ofRealPoly C₁ := by
    rw [hP_split]; simp [ofRealPoly, map_add, map_mul]
  have heval_p : MvPolynomial.eval ξp (ofRealPoly P) =
      (MvPolynomial.eval x B : ℂ) + Complex.I * (ρ : ℂ) * (MvPolynomial.eval x C₁ : ℂ) := by
    rw [hofReal_split, map_add, map_mul, MvPolynomial.eval_X,
      eval_indep B hB0 ξp (fun i => (x i : ℂ)) (fun i hi => by simp [ξp, hi]),
      eval_indep C₁ hC0 ξp (fun i => (x i : ℂ)) (fun i hi => by simp [ξp, hi]),
      eval_ofRealPoly_ofReal B x, eval_ofRealPoly_ofReal C₁ x]
    simp [ξp]
  have heval_m : MvPolynomial.eval ξm (ofRealPoly P) =
      (MvPolynomial.eval x B : ℂ) - Complex.I * (ρ : ℂ) * (MvPolynomial.eval x C₁ : ℂ) := by
    rw [hofReal_split, map_add, map_mul, MvPolynomial.eval_X,
      eval_indep B hB0 ξm (fun i => (x i : ℂ)) (fun i hi => by simp [ξm, hi]),
      eval_indep C₁ hC0 ξm (fun i => (x i : ℂ)) (fun i hi => by simp [ξm, hi]),
      eval_ofRealPoly_ofReal B x, eval_ofRealPoly_ofReal C₁ x]
    simp [ξm, sub_eq_add_neg]
  by_cases hp : MvPolynomial.eval ξp (ofRealPoly P) ≠ 0
  · exact ⟨ξp, hξp_ne, hξp_null, hp⟩
  · by_cases hm : MvPolynomial.eval ξm (ofRealPoly P) ≠ 0
    · exact ⟨ξm, hξm_ne, hξm_null, hm⟩
    · push Not at hp hm
      rw [heval_p] at hp
      rw [heval_m] at hm
      have hB_zero : (MvPolynomial.eval x B : ℂ) = 0 := by
        have hadd : (2 : ℂ) * (MvPolynomial.eval x B : ℂ) = 0 := by linear_combination hp + hm
        exact (mul_eq_zero.mp hadd).resolve_left two_ne_zero
      have hC_zero : (MvPolynomial.eval x C₁ : ℂ) = 0 := by
        have hsub : (2 : ℂ) * Complex.I * (ρ : ℂ) * (MvPolynomial.eval x C₁ : ℂ) = 0 := by
          linear_combination hp - hm
        have hfac : (2 : ℂ) * Complex.I * (ρ : ℂ) ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
            (Complex.ofReal_ne_zero.mpr (ne_of_gt hρ_pos))
        exact (mul_eq_zero.mp hsub).resolve_left hfac
      rcases hBC_ne with hBne | hCne
      · exact False.elim (hBne (Complex.ofReal_injective (by simpa using hB_zero)))
      · exact False.elim (hCne (Complex.ofReal_injective (by simpa using hC_zero)))

end ReductionModS

/-! ## Section 4: Smooth Polynomials in `(z, s)` over `U₀`, Algebraic Differentiation, and Pullbacks -/

section SmoothPolyZS

/-- Polynomials in `s` with coefficients that are polynomials in `z : Fin r → _`,
whose coefficients are real functions of `y : Fin m → ℝ`. -/
abbrev PolyZS (r m : ℕ) := Polynomial (MvPolynomial (Fin r) ((Fin m → ℝ) → ℝ))

/-- Smoothness of a polynomial in `z` with `y`-dependent coefficients on `U`. -/
def SmoothPolyOn {r m : ℕ} (U : Set (Fin m → ℝ))
    (P : MvPolynomial (Fin r) ((Fin m → ℝ) → ℝ)) : Prop :=
  ∀ d : Fin r →₀ ℕ, ContDiffOn ℝ ∞ (fun y => P.coeff d y) U

/-- Smoothness of a `PolyZS` on `U`. -/
def SmoothPolyZSOn {r m : ℕ} (U : Set (Fin m → ℝ)) (F : PolyZS r m) : Prop :=
  ∀ j : ℕ, SmoothPolyOn U (F.coeff j)

/-- Evaluate a `y`-dependent polynomial in `z` at `(y, z) ∈ ℝᵐ × ℂʳ`. -/
def evalAtC {r m : ℕ} (y : Fin m → ℝ) (z : Fin r → ℂ) :
    MvPolynomial (Fin r) ((Fin m → ℝ) → ℝ) →+* ℂ :=
  MvPolynomial.eval₂Hom (Complex.ofRealHom.comp (Pi.evalRingHom (fun _ => ℝ) y)) z

/-- Evaluate a `PolyZS` at `(y, z, s) ∈ ℝᵐ × ℂʳ × ℂ`. -/
def evalZS {r m : ℕ} (F : PolyZS r m) (y : Fin m → ℝ) (z : Fin r → ℂ) (s : ℂ) : ℂ :=
  (F.map (evalAtC y z)).eval s

/-- Lift a `y`-dependent polynomial in `z` to a `PolyZS` (constant in `s`). -/
def liftZ {r m : ℕ} (P : MvPolynomial (Fin r) ((Fin m → ℝ) → ℝ)) : PolyZS r m :=
  Polynomial.C P

/-- Algebraic `∂_s` on `PolyZS`. -/
def dS {r m : ℕ} (F : PolyZS r m) : PolyZS r m :=
  Polynomial.derivative F

/-- Algebraic `∂_{z_i}` on `PolyZS`. -/
def dZ {r m : ℕ} (i : Fin r) (F : PolyZS r m) : PolyZS r m :=
  ∑ j ∈ F.support, Polynomial.C (MvPolynomial.pderiv i (F.coeff j)) * Polynomial.X ^ j

/-- Algebraic `∂_{y_p}` on `MvPolynomial (Fin r) ((Fin m → ℝ) → ℝ)`. -/
def dYPoly {r m : ℕ} (p : Fin m) (P : MvPolynomial (Fin r) ((Fin m → ℝ) → ℝ)) :
    MvPolynomial (Fin r) ((Fin m → ℝ) → ℝ) :=
  ∑ d ∈ P.support, MvPolynomial.monomial d (pderivY p (fun y => P.coeff d y))

/-- Algebraic `∂_{y_p}` on `PolyZS`. -/
def dY {r m : ℕ} (p : Fin m) (F : PolyZS r m) : PolyZS r m :=
  ∑ j ∈ F.support, Polynomial.C (dYPoly p (F.coeff j)) * Polynomial.X ^ j

/-- Algebraic Euler operator `E = ∑_i z_i ∂_{z_i}` on `PolyZS`. -/
def eulerZ {r m : ℕ} (F : PolyZS r m) : PolyZS r m :=
  ∑ i : Fin r, Polynomial.C (MvPolynomial.X i) * dZ i F

lemma smoothPolyOn_zero {r m : ℕ} {U : Set (Fin m → ℝ)} :
    SmoothPolyOn U (0 : MvPolynomial (Fin r) ((Fin m → ℝ) → ℝ)) := by
  intro d; simpa using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Fin m → ℝ => (0 : ℝ)) U)

lemma smoothPolyOn_C {r m : ℕ} {U : Set (Fin m → ℝ)} {f : (Fin m → ℝ) → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) :
    SmoothPolyOn U (MvPolynomial.C f : MvPolynomial (Fin r) ((Fin m → ℝ) → ℝ)) := by
  intro d
  by_cases hd : d = 0
  · subst hd; simpa using hf
  · have h0 : (MvPolynomial.C f : MvPolynomial (Fin r) ((Fin m → ℝ) → ℝ)).coeff d = 0 := by
      rw [MvPolynomial.coeff_C]; simp [Ne.symm hd]
    rw [h0]
    exact contDiffOn_const

lemma smoothPolyOn_X {r m : ℕ} {U : Set (Fin m → ℝ)} (i : Fin r) :
    SmoothPolyOn U (MvPolynomial.X i : MvPolynomial (Fin r) ((Fin m → ℝ) → ℝ)) := by
  intro d
  rw [MvPolynomial.coeff_X]
  split_ifs
  · exact contDiffOn_const
  · exact contDiffOn_const

lemma smoothPolyOn_add {r m : ℕ} {U : Set (Fin m → ℝ)}
    {P Q : MvPolynomial (Fin r) ((Fin m → ℝ) → ℝ)}
    (hP : SmoothPolyOn U P) (hQ : SmoothPolyOn U Q) :
    SmoothPolyOn U (P + Q) := by
  intro d
  simpa [AddMonoidAlgebra.coeff_add] using (hP d).add (hQ d)

lemma smoothPolyOn_neg {r m : ℕ} {U : Set (Fin m → ℝ)}
    {P : MvPolynomial (Fin r) ((Fin m → ℝ) → ℝ)} (hP : SmoothPolyOn U P) :
    SmoothPolyOn U (-P) := by
  intro d
  simpa [MvPolynomial.coeff_neg] using (hP d).neg

lemma smoothPolyOn_sum {r m : ℕ} {U : Set (Fin m → ℝ)} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin r) ((Fin m → ℝ) → ℝ))
    (hf : ∀ i ∈ s, SmoothPolyOn U (f i)) :
    SmoothPolyOn U (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using smoothPolyOn_zero
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact smoothPolyOn_add (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma smoothPolyOn_mul {r m : ℕ} {U : Set (Fin m → ℝ)}
    {P Q : MvPolynomial (Fin r) ((Fin m → ℝ) → ℝ)}
    (hP : SmoothPolyOn U P) (hQ : SmoothPolyOn U Q) :
    SmoothPolyOn U (P * Q) := by
  intro d
  have h : (fun y => (P * Q).coeff d y) =
      fun y => ∑ x ∈ Finset.antidiagonal d, P.coeff x.1 y * Q.coeff x.2 y := by
    funext y
    rw [MvPolynomial.coeff_mul]
    simp [Finset.sum_apply]
  rw [h]
  exact ContDiffOn.sum fun x _ => (hP x.1).mul (hQ x.2)

lemma smoothPolyOn_one {r m : ℕ} {U : Set (Fin m → ℝ)} :
    SmoothPolyOn U (1 : MvPolynomial (Fin r) ((Fin m → ℝ) → ℝ)) := by
  have h1 : (1 : MvPolynomial (Fin r) ((Fin m → ℝ) → ℝ)) = MvPolynomial.C (fun _ => (1 : ℝ)) := by
    rw [← MvPolynomial.C_1]; rfl
  rw [h1]
  exact smoothPolyOn_C contDiffOn_const

lemma smoothPolyOn_pow {r m : ℕ} {U : Set (Fin m → ℝ)}
    {P : MvPolynomial (Fin r) ((Fin m → ℝ) → ℝ)} (hP : SmoothPolyOn U P) :
    ∀ k : ℕ, SmoothPolyOn U (P ^ k)
  | 0 => by rw [pow_zero]; exact smoothPolyOn_one
  | k + 1 => by rw [pow_succ]; exact smoothPolyOn_mul (smoothPolyOn_pow hP k) hP

lemma smoothPolyOn_monomial {r m : ℕ} {U : Set (Fin m → ℝ)}
    (d : Fin r →₀ ℕ) {f : (Fin m → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
    SmoothPolyOn U (MvPolynomial.monomial d f) := by
  intro e
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  · exact hf
  · exact contDiffOn_const

lemma smoothPolyOn_pderiv {r m : ℕ} {U : Set (Fin m → ℝ)} (i : Fin r)
    {P : MvPolynomial (Fin r) ((Fin m → ℝ) → ℝ)} (hP : SmoothPolyOn U P) :
    SmoothPolyOn U (MvPolynomial.pderiv i P) := by
  intro d
  have h : (fun y => (MvPolynomial.pderiv i P).coeff d y) =
      fun y => P.coeff (d + Finsupp.single i 1) y * ((d i + 1 : ℕ) : ℝ) := by
    funext y
    rw [MvPolynomial.coeff_pderiv]
    simp
  rw [h]
  exact (hP (d + Finsupp.single i 1)).mul contDiffOn_const

lemma smoothPolyOn_dYPoly {r m : ℕ} {U : Set (Fin m → ℝ)} (hU : IsOpen U) (p : Fin m)
    {P : MvPolynomial (Fin r) ((Fin m → ℝ) → ℝ)} (hP : SmoothPolyOn U P) :
    SmoothPolyOn U (dYPoly p P) := by
  unfold dYPoly
  refine smoothPolyOn_sum _ _ fun d _ =>
    smoothPolyOn_monomial d (contDiffOn_pderivY hU (hP d) p)

lemma smoothPolyOn_homogeneousComponent {r m : ℕ} {U : Set (Fin m → ℝ)} (b : ℕ)
    {P : MvPolynomial (Fin r) ((Fin m → ℝ) → ℝ)} (hP : SmoothPolyOn U P) :
    SmoothPolyOn U (P.homogeneousComponent b) := by
  intro d
  rw [MvPolynomial.coeff_homogeneousComponent]
  split_ifs
  · exact hP d
  · exact contDiffOn_const

lemma smoothPolyZSOn_zero {r m : ℕ} {U : Set (Fin m → ℝ)} :
    SmoothPolyZSOn U (0 : PolyZS r m) := fun _ => by simpa using smoothPolyOn_zero

lemma smoothPolyZSOn_add {r m : ℕ} {U : Set (Fin m → ℝ)} {F G : PolyZS r m}
    (hF : SmoothPolyZSOn U F) (hG : SmoothPolyZSOn U G) :
    SmoothPolyZSOn U (F + G) := fun j => by
  rw [Polynomial.coeff_add]; exact smoothPolyOn_add (hF j) (hG j)

lemma smoothPolyZSOn_sub {r m : ℕ} {U : Set (Fin m → ℝ)} {F G : PolyZS r m}
    (hF : SmoothPolyZSOn U F) (hG : SmoothPolyZSOn U G) :
    SmoothPolyZSOn U (F - G) := fun j => by
  rw [Polynomial.coeff_sub, sub_eq_add_neg]; exact smoothPolyOn_add (hF j) (smoothPolyOn_neg (hG j))

lemma smoothPolyZSOn_C {r m : ℕ} {U : Set (Fin m → ℝ)}
    {P : MvPolynomial (Fin r) ((Fin m → ℝ) → ℝ)} (hP : SmoothPolyOn U P) :
    SmoothPolyZSOn U (Polynomial.C P) := fun j => by
  rw [Polynomial.coeff_C]
  split_ifs
  · exact hP
  · exact smoothPolyOn_zero

lemma smoothPolyZSOn_X {r m : ℕ} {U : Set (Fin m → ℝ)} :
    SmoothPolyZSOn U (Polynomial.X : PolyZS r m) := fun j => by
  rw [Polynomial.coeff_X]
  split_ifs
  · exact smoothPolyOn_one
  · exact smoothPolyOn_zero

lemma smoothPolyZSOn_mul {r m : ℕ} {U : Set (Fin m → ℝ)} {F G : PolyZS r m}
    (hF : SmoothPolyZSOn U F) (hG : SmoothPolyZSOn U G) :
    SmoothPolyZSOn U (F * G) := fun j => by
  rw [Polynomial.coeff_mul]
  exact smoothPolyOn_sum _ _ fun x _ => smoothPolyOn_mul (hF x.1) (hG x.2)

lemma smoothPolyZSOn_pow {r m : ℕ} {U : Set (Fin m → ℝ)} {F : PolyZS r m}
    (hF : SmoothPolyZSOn U F) : ∀ k : ℕ, SmoothPolyZSOn U (F ^ k)
  | 0 => by
      rw [pow_zero, ← Polynomial.C_1]
      exact smoothPolyZSOn_C smoothPolyOn_one
  | k + 1 => by rw [pow_succ]; exact smoothPolyZSOn_mul (smoothPolyZSOn_pow hF k) hF

lemma smoothPolyZSOn_sum {r m : ℕ} {U : Set (Fin m → ℝ)} {ι : Type*} (s : Finset ι)
    (f : ι → PolyZS r m) (hf : ∀ i ∈ s, SmoothPolyZSOn U (f i)) :
    SmoothPolyZSOn U (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using smoothPolyZSOn_zero
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact smoothPolyZSOn_add (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma smoothPolyZSOn_reduceModS {r m : ℕ} (hr2 : 2 ≤ r) {U : Set (Fin m → ℝ)}
    {P : MvPolynomial (Fin r) ((Fin m → ℝ) → ℝ)} (hP : SmoothPolyOn U P) :
    SmoothPolyZSOn U (reduceModS hr2 P) := by
  unfold reduceModS
  refine smoothPolyZSOn_sum _ _ fun d _ => ?_
  unfold reduceMonomial
  refine smoothPolyZSOn_mul (smoothPolyZSOn_C (smoothPolyOn_C (hP d))) ?_
  refine smoothPolyZSOn_mul (smoothPolyZSOn_C (smoothPolyOn_monomial _ contDiffOn_const)) ?_
  refine smoothPolyZSOn_pow (smoothPolyZSOn_sub smoothPolyZSOn_X (smoothPolyZSOn_C ?_)) _
  unfold quadOther
  exact smoothPolyOn_sum _ _ fun i _ => smoothPolyOn_pow (smoothPolyOn_X i) 2

lemma smoothPolyZSOn_dS {r m : ℕ} {U : Set (Fin m → ℝ)} {F : PolyZS r m}
    (hF : SmoothPolyZSOn U F) : SmoothPolyZSOn U (dS F) := by
  intro j
  rw [dS, Polynomial.coeff_derivative]
  have hnat : ((j : MvPolynomial (Fin r) ((Fin m → ℝ) → ℝ)) + 1) =
      MvPolynomial.C (fun _ => ((j : ℝ) + 1)) := by
    rw [← MvPolynomial.C_eq_natCast, ← MvPolynomial.C_1, ← map_add]; rfl
  rw [hnat]
  exact smoothPolyOn_mul (hF (j + 1)) (smoothPolyOn_C contDiffOn_const)

lemma smoothPolyZSOn_dZ {r m : ℕ} {U : Set (Fin m → ℝ)} (i : Fin r) {F : PolyZS r m}
    (hF : SmoothPolyZSOn U F) : SmoothPolyZSOn U (dZ i F) := by
  unfold dZ
  refine smoothPolyZSOn_sum _ _ fun j _ =>
    smoothPolyZSOn_mul (smoothPolyZSOn_C (smoothPolyOn_pderiv i (hF j)))
      (smoothPolyZSOn_pow smoothPolyZSOn_X j)

lemma smoothPolyZSOn_dY {r m : ℕ} {U : Set (Fin m → ℝ)} (hU : IsOpen U) (p : Fin m)
    {F : PolyZS r m} (hF : SmoothPolyZSOn U F) : SmoothPolyZSOn U (dY p F) := by
  unfold dY
  refine smoothPolyZSOn_sum _ _ fun j _ =>
    smoothPolyZSOn_mul (smoothPolyZSOn_C (smoothPolyOn_dYPoly hU p (hF j)))
      (smoothPolyZSOn_pow smoothPolyZSOn_X j)

lemma smoothPolyZSOn_eulerZ {r m : ℕ} {U : Set (Fin m → ℝ)} {F : PolyZS r m}
    (hF : SmoothPolyZSOn U F) : SmoothPolyZSOn U (eulerZ F) :=
  smoothPolyZSOn_sum _ _ fun i _ =>
    smoothPolyZSOn_mul (smoothPolyZSOn_C (smoothPolyOn_X i)) (smoothPolyZSOn_dZ i hF)

/-! ### Evaluation and `HasDerivAt` Compatibility for `PolyZS` -/

lemma evalZS_add {r m : ℕ} (F G : PolyZS r m) (y : Fin m → ℝ) (z : Fin r → ℂ) (s : ℂ) :
    evalZS (F + G) y z s = evalZS F y z s + evalZS G y z s := by
  simp [evalZS]

lemma evalZS_sub {r m : ℕ} (F G : PolyZS r m) (y : Fin m → ℝ) (z : Fin r → ℂ) (s : ℂ) :
    evalZS (F - G) y z s = evalZS F y z s - evalZS G y z s := by
  simp [evalZS]

lemma evalZS_mul {r m : ℕ} (F G : PolyZS r m) (y : Fin m → ℝ) (z : Fin r → ℂ) (s : ℂ) :
    evalZS (F * G) y z s = evalZS F y z s * evalZS G y z s := by
  simp [evalZS]

lemma evalZS_C {r m : ℕ} (P : MvPolynomial (Fin r) ((Fin m → ℝ) → ℝ))
    (y : Fin m → ℝ) (z : Fin r → ℂ) (s : ℂ) :
    evalZS (Polynomial.C P) y z s = evalAtC y z P := by
  simp [evalZS]

lemma evalZS_X {r m : ℕ} (y : Fin m → ℝ) (z : Fin r → ℂ) (s : ℂ) :
    evalZS (Polynomial.X : PolyZS r m) y z s = s := by
  simp [evalZS]

lemma evalZS_sum {r m : ℕ} {ι : Type*} (t : Finset ι) (f : ι → PolyZS r m)
    (y : Fin m → ℝ) (z : Fin r → ℂ) (s : ℂ) :
    evalZS (∑ i ∈ t, f i) y z s = ∑ i ∈ t, evalZS (f i) y z s := by
  unfold evalZS
  rw [Polynomial.map_sum, poly_eval_sum]

lemma polynomial_hasDerivAt_eval (p : Polynomial ℂ) (s : ℂ) :
    HasDerivAt (fun x => p.eval x) (p.derivative.eval s) s := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      have h := hp.add hq
      rw [Polynomial.derivative_add, Polynomial.eval_add]
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by simp)
  | monomial n a =>
      have h : HasDerivAt (fun x : ℂ => a * x ^ n) (a * ((n : ℂ) * s ^ (n - 1))) s :=
        (hasDerivAt_pow n s).const_mul a
      convert h using 1
      · funext x; simp [Polynomial.eval_monomial]
      · simp [Polynomial.derivative_monomial, mul_assoc]

lemma hasDerivAt_evalZS_s {r m : ℕ} (F : PolyZS r m) (y : Fin m → ℝ) (z : Fin r → ℂ) (s : ℂ) :
    HasDerivAt (fun x => evalZS F y z x) (evalZS (dS F) y z s) s := by
  have h := polynomial_hasDerivAt_eval (F.map (evalAtC y z)) s
  rw [Polynomial.derivative_map] at h
  exact h

lemma hasDerivAt_evalAtC_z {r m : ℕ} (P : MvPolynomial (Fin r) ((Fin m → ℝ) → ℝ))
    (y : Fin m → ℝ) (z : Fin r → ℂ) (i : Fin r) :
    HasDerivAt (fun w : ℂ => evalAtC y (Function.update z i w) P)
      (evalAtC y z (MvPolynomial.pderiv i P)) (z i) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
      simpa [evalAtC] using hasDerivAt_const (z i) (Complex.ofRealHom (a y))
  | add p q hp hq =>
      have h := hp.add hq
      rw [map_add, map_add]
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by simp [map_add])
  | mul_X p j hp =>
      have hX : HasDerivAt (fun w : ℂ => evalAtC y (Function.update z i w) (MvPolynomial.X j))
          (if j = i then 1 else 0) (z i) := by
        by_cases hji : j = i
        · subst hji
          have h1 : HasDerivAt (fun w : ℂ => w) 1 (z j) := hasDerivAt_id' (z j)
          simp only [↓reduceIte]
          exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by simp [evalAtC])
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hji)]
          exact (hasDerivAt_const (z i) (z j)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun w => by simp [evalAtC, hji])
      have hmul := hp.mul hX
      convert hmul using 1
      · funext w; simp [map_mul]
      · rw [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, smul_eq_mul, map_add,
          map_mul, map_mul]
        simp only [Function.update_eq_self]
        by_cases hji : j = i
        · subst hji
          simp only [↓reduceIte, Pi.single_eq_same, map_one, mul_one, evalAtC, MvPolynomial.eval₂Hom_X']
          ring
        · simp only [hji, ↓reduceIte, Pi.single_eq_of_ne hji, map_zero, mul_zero,
            add_zero, evalAtC, MvPolynomial.eval₂Hom_X']
          ring

lemma hasDerivAt_evalZS_z {r m : ℕ} (F : PolyZS r m) (y : Fin m → ℝ) (z : Fin r → ℂ)
    (s : ℂ) (i : Fin r) :
    HasDerivAt (fun w : ℂ => evalZS F y (Function.update z i w) s)
      (evalZS (dZ i F) y z s) (z i) := by
  have hsum : (fun w : ℂ => evalZS F y (Function.update z i w) s) =
      fun w => ∑ j ∈ F.support, evalAtC y (Function.update z i w) (F.coeff j) * s ^ j := by
    funext w
    rw [evalZS, Polynomial.eval_map, Polynomial.eval₂_eq_sum]
    rfl
  rw [hsum]
  have hderiv : HasDerivAt
      (fun w => ∑ j ∈ F.support, evalAtC y (Function.update z i w) (F.coeff j) * s ^ j)
      (∑ j ∈ F.support, evalAtC y z (MvPolynomial.pderiv i (F.coeff j)) * s ^ j) (z i) := by
    have h := HasDerivAt.sum (u := F.support) fun j _ =>
      (hasDerivAt_evalAtC_z (F.coeff j) y z i).mul_const (s ^ j)
    convert h using 1
    funext w; simp [Finset.sum_apply]
  convert hderiv using 1
  rw [dZ, evalZS_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [evalZS]

lemma hasDerivAt_ofReal_update {m : ℕ} {U : Set (Fin m → ℝ)} (hU : IsOpen U)
    {f : (Fin m → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    {y : Fin m → ℝ} (hy : y ∈ U) (p : Fin m) :
    HasDerivAt (fun u : ℝ => Complex.ofReal (f (Function.update y p u)))
      (Complex.ofReal (pderivY p f y)) (y p) := by
  have hf_diff : DifferentiableAt ℝ f y :=
    (hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hy)
  have hγ : HasDerivAt (fun u : ℝ => Function.update y p u) (Pi.single p (1 : ℝ)) (y p) := by
    refine hasDerivAt_pi.mpr fun k => ?_
    by_cases hkp : k = p
    · subst hkp
      rw [Pi.single_eq_same]
      exact (hasDerivAt_id' (y k)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u => Function.update_self k u y)
    · rw [Pi.single_eq_of_ne hkp]
      exact (hasDerivAt_const (y p) (y k)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u => Function.update_of_ne hkp u y)
  have hf_at : HasFDerivAt f (fderiv ℝ f y) (Function.update y p (y p)) := by
    rw [Function.update_eq_self]; exact hf_diff.hasFDerivAt
  have hreal : HasDerivAt (fun u : ℝ => f (Function.update y p u)) (pderivY p f y) (y p) :=
    hf_at.comp_hasDerivAt (y p) hγ
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (y p) hreal

lemma hasDerivAt_evalAtC_y {r m : ℕ} {U : Set (Fin m → ℝ)} (hU : IsOpen U)
    {P : MvPolynomial (Fin r) ((Fin m → ℝ) → ℝ)} (hP : SmoothPolyOn U P)
    {y : Fin m → ℝ} (hy : y ∈ U) (z : Fin r → ℂ) (p : Fin m) :
    HasDerivAt (fun u : ℝ => evalAtC (Function.update y p u) z P)
      (evalAtC y z (dYPoly p P)) (y p) := by
  have heq : (fun u : ℝ => evalAtC (Function.update y p u) z P) =
      fun u => ∑ d ∈ P.support,
        Complex.ofReal (P.coeff d (Function.update y p u)) * d.prod (fun i k => z i ^ k) := by
    funext u
    conv_lhs => rw [MvPolynomial.as_sum P]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [evalAtC, MvPolynomial.eval₂Hom_monomial]
  rw [heq]
  have hderiv : HasDerivAt
      (fun u : ℝ => ∑ d ∈ P.support,
        Complex.ofReal (P.coeff d (Function.update y p u)) * d.prod (fun i k => z i ^ k))
      (∑ d ∈ P.support,
        Complex.ofReal (pderivY p (fun y' => P.coeff d y') y) * d.prod (fun i k => z i ^ k))
      (y p) := by
    have h := HasDerivAt.sum (u := P.support) fun d _ =>
      (hasDerivAt_ofReal_update hU (hP d) hy p).mul_const (d.prod fun i k => z i ^ k)
    convert h using 1
    funext u; simp [Finset.sum_apply]
  convert hderiv using 1
  unfold dYPoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [evalAtC, MvPolynomial.eval₂Hom_monomial]

lemma hasDerivAt_evalZS_y {r m : ℕ} {U : Set (Fin m → ℝ)} (hU : IsOpen U)
    {F : PolyZS r m} (hF : SmoothPolyZSOn U F)
    {y : Fin m → ℝ} (hy : y ∈ U) (z : Fin r → ℂ) (s : ℂ) (p : Fin m) :
    HasDerivAt (fun u : ℝ => evalZS F (Function.update y p u) z s)
      (evalZS (dY p F) y z s) (y p) := by
  have heq : (fun u : ℝ => evalZS F (Function.update y p u) z s) =
      fun u => ∑ j ∈ F.support, evalAtC (Function.update y p u) z (F.coeff j) * s ^ j := by
    funext u
    rw [evalZS, Polynomial.eval_map, Polynomial.eval₂_eq_sum]
    rfl
  rw [heq]
  have hderiv : HasDerivAt
      (fun u : ℝ => ∑ j ∈ F.support, evalAtC (Function.update y p u) z (F.coeff j) * s ^ j)
      (∑ j ∈ F.support, evalAtC y z (dYPoly p (F.coeff j)) * s ^ j) (y p) := by
    have h := HasDerivAt.sum (u := F.support) fun j _ =>
      (hasDerivAt_evalAtC_y hU (hF j) hy z p).mul_const (s ^ j)
    convert h using 1
    funext u; simp [Finset.sum_apply]
  convert hderiv using 1
  rw [dY, evalZS_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [evalZS]

/-! ### Pullback of a Polynomial `v : MvPolynomial (Fin n) ℝ` to Normal Coordinates -/

def constFnRingHom (m : ℕ) : ℝ →+* ((Fin m → ℝ) → ℝ) where
  toFun a _ := a
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Pullback of `v : MvPolynomial (Fin n) ℝ` along `X(y, z) = σ(y) + ∑_i z_i ν_i(y)`
as a polynomial in `z` with `C^∞(y)` coefficients. -/
def vPullback {n r : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr)
    (v : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin r) ((Fin (n - r) → ℝ) → ℝ) :=
  MvPolynomial.eval₂Hom
    (MvPolynomial.C.comp (constFnRingHom (n - r)))
    (fun p : Fin n =>
      MvPolynomial.C (fun y => nc.σ y p) +
        ∑ i : Fin r, MvPolynomial.C (fun y => nc.ν i y p) * MvPolynomial.X i)
    v

/-- Pullback of `v` at a fixed real `y : Fin (n - r) → ℝ` as a real polynomial in `z`. -/
def vPullbackAt {n r : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr)
    (y : Fin (n - r) → ℝ) (v : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin r) ℝ :=
  MvPolynomial.map (Pi.evalRingHom (fun _ => ℝ) y) (vPullback nc v)

/-- Reduced normal-coordinate polynomial `A(y, z, s) = reduceModS (vPullback nc v)`. -/
def vReduced {n r : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr) (hr2 : 2 ≤ r)
    (v : MvPolynomial (Fin n) ℝ) : PolyZS r (n - r) :=
  reduceModS hr2 (vPullback nc v)

/-- Homogeneous `(j, b)` component `A_{jb}(y, z)` of `vReduced nc hr2 v`. -/
def vReducedComp {n r : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr) (hr2 : 2 ≤ r)
    (v : MvPolynomial (Fin n) ℝ) (j b : ℕ) : MvPolynomial (Fin r) ((Fin (n - r) → ℝ) → ℝ) :=
  ((vReduced nc hr2 v).coeff j).homogeneousComponent b

/-- Real polynomial `A_{jb}(y, ·) ∈ ℝ[z]` at fixed `y`. -/
def vReducedCompAt {n r : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr) (hr2 : 2 ≤ r)
    (v : MvPolynomial (Fin n) ℝ) (y : Fin (n - r) → ℝ) (j b : ℕ) : MvPolynomial (Fin r) ℝ :=
  MvPolynomial.map (Pi.evalRingHom (fun _ => ℝ) y) (vReducedComp nc hr2 v j b)

lemma vPullback_smooth {n r : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr)
    (v : MvPolynomial (Fin n) ℝ) :
    SmoothPolyOn nc.U₀ (vPullback nc v) := by
  induction v using MvPolynomial.induction_on with
  | C a =>
      rw [vPullback, MvPolynomial.eval₂Hom_C]
      exact smoothPolyOn_C contDiffOn_const
  | add p q hp hq =>
      simpa [vPullback, map_add] using smoothPolyOn_add hp hq
  | mul_X p k hp =>
      rw [vPullback, map_mul, MvPolynomial.eval₂Hom_X']
      refine smoothPolyOn_mul hp (smoothPolyOn_add ?_ ?_)
      · exact smoothPolyOn_C (contDiffOn_pi.mp nc.σ_smooth k)
      · exact smoothPolyOn_sum _ _ fun i _ =>
          smoothPolyOn_mul (smoothPolyOn_C (contDiffOn_pi.mp (nc.hν_smooth i) k))
            (smoothPolyOn_X i)

lemma vReduced_smooth {n r : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr) (hr2 : 2 ≤ r)
    (v : MvPolynomial (Fin n) ℝ) :
    SmoothPolyZSOn nc.U₀ (vReduced nc hr2 v) :=
  smoothPolyZSOn_reduceModS hr2 (vPullback_smooth nc v)

lemma evalAtC_vPullback {n r : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr)
    (v : MvPolynomial (Fin n) ℝ) (y : Fin (n - r) → ℝ) (z : Fin r → ℂ) :
    evalAtC y z (vPullback nc v) = MvPolynomial.eval (nc.Xℂ y z) (ofRealPoly v) := by
  induction v using MvPolynomial.induction_on with
  | C a =>
      simp only [vPullback, ofRealPoly, MvPolynomial.eval₂Hom_C, MvPolynomial.map_C,
        MvPolynomial.eval_C, RingHom.comp_apply, evalAtC]
      rfl
  | add p q hp hq =>
      have h1 : vPullback nc (p + q) = vPullback nc p + vPullback nc q := map_add _ p q
      have h2 : ofRealPoly (p + q) = ofRealPoly p + ofRealPoly q := map_add _ p q
      rw [h1, h2, map_add, map_add, hp, hq]
  | mul_X p k hp =>
      have h1 : vPullback nc (p * MvPolynomial.X k) =
          vPullback nc p *
            (MvPolynomial.C (fun y => nc.σ y k) +
              ∑ i : Fin r, MvPolynomial.C (fun y => nc.ν i y k) * MvPolynomial.X i) := by
        simp [vPullback]
      have h2 : ofRealPoly (p * MvPolynomial.X k) = ofRealPoly p * MvPolynomial.X k := by
        simp [ofRealPoly]
      rw [h1, h2, map_mul, map_mul, hp, MvPolynomial.eval_X]
      congr 1
      simp only [evalAtC, NormalCoords.Xℂ, map_add, map_sum, map_mul, MvPolynomial.eval₂Hom_C,
        MvPolynomial.eval₂Hom_X', RingHom.comp_apply, Pi.evalRingHom_apply, Complex.ofRealHom_eq_coe]
      congr 1
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma evalZS_vReduced_at_quad {n r : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr) (hr2 : 2 ≤ r)
    (v : MvPolynomial (Fin n) ℝ) (y : Fin (n - r) → ℝ) (z : Fin r → ℂ) :
    evalZS (vReduced nc hr2 v) y z (cdotC z z) = MvPolynomial.eval (nc.Xℂ y z) (ofRealPoly v) := by
  have hS : evalAtC y z (quadFull r) = cdotC z z := by
    simp [quadFull, evalAtC, cdotC, sq]
  rw [evalZS, vReduced, ← hS, Polynomial.eval_map, Polynomial.eval₂_hom, reduceModS_eval,
    evalAtC_vPullback]

lemma eval_ofRealPoly_vPullbackAt {n r : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr)
    (v : MvPolynomial (Fin n) ℝ) (y : Fin (n - r) → ℝ) (z : Fin r → ℂ) :
    MvPolynomial.eval z (ofRealPoly (vPullbackAt nc y v)) =
      MvPolynomial.eval (nc.Xℂ y z) (ofRealPoly v) := by
  rw [← evalAtC_vPullback nc v y z]
  unfold vPullbackAt ofRealPoly evalAtC
  rw [MvPolynomial.map_map, MvPolynomial.eval_map]
  rfl

end SmoothPolyZS

/-! ## Section 5: Algebraic Cone Rigidity, Lagrange Interpolation, Bilinear Operator `ℬ`, and Lemma 5.1 -/

section ConeRigidityAndInterpolation

/-- **Algebraic core of Lemma 5.1 (`avybc:cone`)**:
if `V ∈ ℂ[s]` has degree `D ≥ 1`, `β ∈ ℂ` satisfies `β ≠ 0, β ≠ 1`, and `L ∣ J₀`, then
`V = a * s ^ D` for some `a ≠ 0`. -/
lemma cone_poly_rigidity {D : ℕ} (hD : 1 ≤ D) {β : ℂ} (hβ0 : β ≠ 0) (hβ1 : β ≠ 1)
    {V : Polynomial ℂ} (hdeg : V.natDegree = D)
    (hdvd :
      let L : Polynomial ℂ :=
        Polynomial.C 4 * V.derivative *
          (Polynomial.C (β * (D : ℂ)) * V + Polynomial.C (1 - β) * Polynomial.X * V.derivative)
      let J₀ : Polynomial ℂ :=
        Polynomial.C 2 *
          (Polynomial.C (β * (D : ℂ)) * V +
            Polynomial.C (2 * (1 - β)) * Polynomial.X * V.derivative) * L.derivative +
          Polynomial.C (2 * β * (2 * (D : ℂ) - 1)) * V.derivative * L
      L ∣ J₀) :
    ∃ a : ℂ, a ≠ 0 ∧ V = Polynomial.C a * Polynomial.X ^ D := by
  set a : ℂ := V.leadingCoeff
  have hV0 : V ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  have ha : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hV0
  have hD_C : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hV'_coeff : V.derivative.coeff (D - 1) = (D : ℂ) * a := by
    rw [Polynomial.coeff_derivative]
    have hD1 : D - 1 + 1 = D := by omega
    rw [hD1]
    have hVcoeff : V.coeff D = a := by rw [← hdeg]; rfl
    rw [hVcoeff]
    have hcast : ((D - 1 : ℕ) : ℂ) + 1 = (D : ℂ) := by exact_mod_cast hD1
    rw [hcast, mul_comm]
  have hV'_ne : V.derivative ≠ 0 := by
    intro h0
    have := congr_arg (fun p : Polynomial ℂ => p.coeff (D - 1)) h0
    rw [Polynomial.coeff_zero, hV'_coeff] at this
    exact mul_ne_zero hD_C ha this
  have hV'_deg : V.derivative.natDegree = D - 1 := by
    apply le_antisymm
    · rw [← hdeg]; exact Polynomial.natDegree_derivative_le V
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [hV'_coeff]; exact mul_ne_zero hD_C ha)
  set W : Polynomial ℂ :=
    Polynomial.C (β * (D : ℂ)) * V + Polynomial.C (1 - β) * Polynomial.X * V.derivative
  set B : Polynomial ℂ :=
    Polynomial.C (β * (D : ℂ)) * V + Polynomial.C (2 * (1 - β)) * Polynomial.X * V.derivative
  set L : Polynomial ℂ := Polynomial.C 4 * V.derivative * W
  have hW_coeffD : W.coeff D = (D : ℂ) * a := by
    have hD1 : D = (D - 1) + 1 := by omega
    rw [show W = Polynomial.C (β * (D : ℂ)) * V +
        Polynomial.C (1 - β) * (V.derivative * Polynomial.X) by
      simp only [W]; ring]
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    have hVcoeff : V.coeff D = a := by rw [← hdeg]; rfl
    have hXV : (V.derivative * Polynomial.X).coeff D = V.derivative.coeff (D - 1) := by
      conv_lhs => rw [hD1]
      exact Polynomial.coeff_mul_X V.derivative (D - 1)
    rw [hVcoeff, hXV, hV'_coeff]
    ring
  have hW_ne : W ≠ 0 := by
    intro h0
    have := congr_arg (fun p : Polynomial ℂ => p.coeff D) h0
    rw [Polynomial.coeff_zero, hW_coeffD] at this
    exact mul_ne_zero hD_C ha this
  have hW_deg : W.natDegree = D := by
    apply le_antisymm
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by omega)
      · have h1 : (Polynomial.C (1 - β) * Polynomial.X * V.derivative).natDegree ≤
            (Polynomial.C (1 - β) * Polynomial.X).natDegree + V.derivative.natDegree :=
          Polynomial.natDegree_mul_le
        have h2 : (Polynomial.C (1 - β) * Polynomial.X).natDegree ≤ 1 :=
          le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
        omega
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [hW_coeffD]; exact mul_ne_zero hD_C ha)
  have h4V'_ne : Polynomial.C (4 : ℂ) * V.derivative ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr (by norm_num)) hV'_ne
  have hL_ne : L ≠ 0 := mul_ne_zero h4V'_ne hW_ne
  have hL_deg : L.natDegree = 2 * D - 1 := by
    have h4V'_deg : (Polynomial.C (4 : ℂ) * V.derivative).natDegree = D - 1 := by
      rw [Polynomial.natDegree_C_mul (by norm_num : (4 : ℂ) ≠ 0), hV'_deg]
    rw [show L = (Polynomial.C 4 * V.derivative) * W from rfl,
      Polynomial.natDegree_mul h4V'_ne hW_ne, h4V'_deg, hW_deg]
    omega
  have hL'_ne : L.derivative ≠ 0 := by
    intro h0
    have hcoeff := congr_arg (fun p : Polynomial ℂ => p.coeff (L.natDegree - 1)) h0
    rw [Polynomial.coeff_zero, Polynomial.coeff_derivative] at hcoeff
    have hpos : 1 ≤ L.natDegree := by omega
    have h1 : L.natDegree - 1 + 1 = L.natDegree := by omega
    rw [h1] at hcoeff
    have hcast : ((L.natDegree - 1 : ℕ) : ℂ) + 1 = (L.natDegree : ℂ) := by exact_mod_cast h1
    rw [hcast] at hcoeff
    have hLlc : L.coeff L.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hL_ne
    have hLdegC : (L.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero hLlc hLdegC hcoeff
  have hL_dvd_BL' : L ∣ B * L.derivative := by
    have hdvd2 : L ∣ Polynomial.C 2 * B * L.derivative := by
      have hterm : L ∣ Polynomial.C (2 * β * (2 * (D : ℂ) - 1)) * V.derivative * L :=
        dvd_mul_left L _
      have hsum : L ∣ Polynomial.C 2 * B * L.derivative +
          Polynomial.C (2 * β * (2 * (D : ℂ) - 1)) * V.derivative * L := hdvd
      exact (dvd_add_left hterm).mp hsum
    obtain ⟨Q, hQ⟩ := hdvd2
    refine ⟨Polynomial.C ((2 : ℂ)⁻¹) * Q, ?_⟩
    have h1 := congr_arg (fun p : Polynomial ℂ => Polynomial.C ((2 : ℂ)⁻¹) * p) hQ
    have h2inv : Polynomial.C ((2 : ℂ)⁻¹) * Polynomial.C (2 : ℂ) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
    calc
      B * L.derivative = (Polynomial.C ((2 : ℂ)⁻¹) * Polynomial.C (2 : ℂ)) * (B * L.derivative) := by
        rw [h2inv, one_mul]
      _ = Polynomial.C ((2 : ℂ)⁻¹) * (Polynomial.C 2 * B * L.derivative) := by ring
      _ = Polynomial.C ((2 : ℂ)⁻¹) * (L * Q) := by rw [hQ]
      _ = L * (Polynomial.C ((2 : ℂ)⁻¹) * Q) := by ring
  -- Every root of `L` is a root of `B`
  have hB_root_of_L : ∀ z : ℂ, L.IsRoot z → B.IsRoot z := by
    intro z hzL
    by_cases hB0 : B = 0
    · simp [Polynomial.IsRoot, hB0]
    · have hBL'_ne : B * L.derivative ≠ 0 := mul_ne_zero hB0 hL'_ne
      have hrm_le : L.rootMultiplicity z ≤ (B * L.derivative).rootMultiplicity z := by
        rw [Polynomial.le_rootMultiplicity_iff hBL'_ne]
        exact dvd_trans (Polynomial.pow_rootMultiplicity_dvd L z) hL_dvd_BL'
      rw [Polynomial.rootMultiplicity_mul hBL'_ne,
        Polynomial.derivative_rootMultiplicity_of_root hzL] at hrm_le
      have hrm_pos : 0 < L.rootMultiplicity z := (Polynomial.rootMultiplicity_pos hL_ne).mpr hzL
      have hB_pos : 0 < B.rootMultiplicity z := by omega
      exact (Polynomial.rootMultiplicity_pos hB0).mp hB_pos
  -- Every root of `V'` is a root of `V`
  have hV_root_of_V' : ∀ z : ℂ, V.derivative.IsRoot z → V.IsRoot z := by
    intro z hzV'
    have hzL : L.IsRoot z := by
      simp only [L, Polynomial.IsRoot, Polynomial.eval_mul, hzV'.eq_zero, mul_zero, zero_mul]
    have hzB := hB_root_of_L z hzL
    simp only [B, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, hzV'.eq_zero, mul_zero, add_zero] at hzB
    exact (mul_eq_zero.mp hzB).resolve_left (mul_ne_zero hβ0 hD_C)
  -- Root counting in `ℂ` (`IsAlgClosed ℂ`) forces `V` to have a single distinct root `b_*`
  have hV_splits : V.Splits := IsAlgClosed.splits V
  have hV'_splits : V.derivative.Splits := IsAlgClosed.splits V.derivative
  have hV_card : V.roots.card = D := by rw [← hdeg]; exact hV_splits.natDegree_eq_card_roots.symm
  have hV'_card : V.derivative.roots.card = D - 1 := by
    rw [← hV'_deg]; exact hV'_splits.natDegree_eq_card_roots.symm
  set S : Finset ℂ := V.roots.toFinset
  have hV'_sub : ∀ z ∈ V.derivative.roots, z ∈ S := by
    intro z hz
    have hzV' : V.derivative.IsRoot z := (Polynomial.mem_roots hV'_ne).mp hz
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hV0).mpr (hV_root_of_V' z hzV'))
  have hsum_V : ∑ z ∈ S, V.rootMultiplicity z = D := by
    have h1 := Multiset.toFinset_sum_count_eq V.roots
    simp only [Polynomial.count_roots] at h1
    rw [h1, hV_card]
  have hsum_V' : ∑ z ∈ S, V.derivative.rootMultiplicity z = D - 1 := by
    have h1 := Multiset.sum_count_eq_card hV'_sub
    simp only [Polynomial.count_roots] at h1
    rw [h1, hV'_card]
  have hsum_rel : (∑ z ∈ S, V.derivative.rootMultiplicity z) + S.card =
      ∑ z ∈ S, V.rootMultiplicity z := by
    have h1 : S.card = ∑ _z ∈ S, (1 : ℕ) := by simp
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hzV : V.IsRoot z := (Polynomial.mem_roots hV0).mp (Multiset.mem_toFinset.mp hz)
    rw [Polynomial.derivative_rootMultiplicity_of_root hzV]
    have hpos : 1 ≤ V.rootMultiplicity z := (Polynomial.rootMultiplicity_pos hV0).mpr hzV
    omega
  rw [hsum_V', hsum_V] at hsum_rel
  have hScard : S.card = 1 := by omega
  obtain ⟨bstar, hS_eq⟩ := Finset.card_eq_one.mp hScard
  have hroots_eq : V.roots = Multiset.replicate D bstar := by
    refine Multiset.eq_replicate.mpr ⟨hV_card, fun z hz => ?_⟩
    have : z ∈ S := Multiset.mem_toFinset.mpr hz
    rw [hS_eq] at this
    exact Finset.mem_singleton.mp this
  have hV_form : V = Polynomial.C a * (Polynomial.X - Polynomial.C bstar) ^ D := by
    have hprod := hV_splits.eq_prod_roots
    rw [hroots_eq, Multiset.map_replicate, Multiset.prod_replicate] at hprod
    exact hprod
  -- Evaluate at `z = β * bstar`: it is a root of `L`, hence of `B`, forcing `bstar = 0`
  have hV'_form : V.derivative =
      Polynomial.C (a * (D : ℂ)) * (Polynomial.X - Polynomial.C bstar) ^ (D - 1) := by
    rw [hV_form, Polynomial.derivative_C_mul, Polynomial.derivative_pow,
      Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
      mul_one, map_mul]
    ring
  have hD_succ : D = (D - 1) + 1 := by omega
  have hW_zero : W.eval (β * bstar) = 0 := by
    change (Polynomial.C (β * (D : ℂ)) * V +
      Polynomial.C (1 - β) * Polynomial.X * V.derivative).eval (β * bstar) = 0
    rw [hV'_form, hV_form]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_sub]
    have hpow : (β * bstar - bstar) ^ D = (β * bstar - bstar) ^ (D - 1) * (β * bstar - bstar) := by
      conv_lhs => rw [hD_succ, pow_succ]
    rw [hpow]
    ring
  have hL_root : L.IsRoot (β * bstar) := by
    simp only [L, Polynomial.IsRoot, Polynomial.eval_mul, hW_zero, mul_zero]
  have hB_zero : B.eval (β * bstar) = 0 := hB_root_of_L (β * bstar) hL_root
  have hB_calc : B.eval (β * bstar) =
      a * (D : ℂ) * (β - 1) ^ (D - 1) * β * (1 - β) * bstar ^ D := by
    change (Polynomial.C (β * (D : ℂ)) * V +
      Polynomial.C (2 * (1 - β)) * Polynomial.X * V.derivative).eval (β * bstar) = _
    rw [hV'_form, hV_form]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_sub]
    have hfac : β * bstar - bstar = (β - 1) * bstar := by ring
    have hpow1 : (β - 1) ^ D = (β - 1) ^ (D - 1) * (β - 1) := by
      conv_lhs => rw [hD_succ, pow_succ]
    have hpow2 : bstar ^ D = bstar ^ (D - 1) * bstar := by
      conv_lhs => rw [hD_succ, pow_succ]
    rw [hfac, mul_pow, mul_pow, hpow1, hpow2]
    ring
  rw [hB_calc] at hB_zero
  have hcoeff_ne : a * (D : ℂ) * (β - 1) ^ (D - 1) * β * (1 - β) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hD_C) ?_) hβ0) ?_
    · exact pow_ne_zero _ (sub_ne_zero.mpr hβ1)
    · exact sub_ne_zero.mpr hβ1.symm
  have hbpow : bstar ^ D = 0 := (mul_eq_zero.mp hB_zero).resolve_left hcoeff_ne
  have hb0 : bstar = 0 := by by_contra h; exact pow_ne_zero D h hbpow
  rw [hb0, map_zero, sub_zero] at hV_form
  exact ⟨a, ha, hV_form⟩

/-- **Lagrange interpolation limit lemma**:
if `L ≠ 0`, `P : ℝ → Polynomial ℂ` has uniformly bounded degree `≤ N`, and for every `s : ℂ`
we have `J_fun t s = (P t).eval s * C_fun t s` for small `t > 0`, with `C_fun t s → L.eval s`
and `J_fun t s → J₀.eval s` as `t ↓ 0`, then `L ∣ J₀` in `Polynomial ℂ`. -/
lemma dvd_of_tendsto_poly_quotient {N : ℕ} {L J₀ : Polynomial ℂ} (hL0 : L ≠ 0)
    (P : ℝ → Polynomial ℂ) (hdeg : ∀ t > 0, (P t).natDegree ≤ N)
    (C_fun J_fun : ℝ → ℂ → ℂ)
    (hC_lim : ∀ s : ℂ, Filter.Tendsto (fun t => C_fun t s) (𝓝[>] (0 : ℝ)) (𝓝 (L.eval s)))
    (hJ_lim : ∀ s : ℂ, Filter.Tendsto (fun t => J_fun t s) (𝓝[>] (0 : ℝ)) (𝓝 (J₀.eval s)))
    (hrel : ∀ s : ℂ, ∀ᶠ t : ℝ in 𝓝[>] 0, J_fun t s = (P t).eval s * C_fun t s) :
    L ∣ J₀ := by
  classical
  -- Find `N + 1` distinct points in `ℂ` where `L` does not vanish
  set F : Finset ℕ := Finset.range (N + 1 + L.natDegree)
  set good : Finset ℕ := F.filter (fun k : ℕ => L.eval (k : ℂ) ≠ 0)
  set bad : Finset ℕ := F.filter (fun k : ℕ => L.eval (k : ℂ) = 0)
  have hbad_card : bad.card ≤ L.natDegree := by
    have hsub : bad.image (fun k : ℕ => (k : ℂ)) ⊆ L.roots.toFinset := by
      intro z hz
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
      have hroot : L.IsRoot (k : ℂ) := (Finset.mem_filter.mp hk).2
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hL0).mpr hroot)
    calc
      bad.card = (bad.image (fun k : ℕ => (k : ℂ))).card :=
        (Finset.card_image_of_injective bad Nat.cast_injective).symm
      _ ≤ L.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ L.roots.card := Multiset.toFinset_card_le _
      _ ≤ L.natDegree := Polynomial.card_roots' L
  have hgood_plus_bad : good.card + bad.card = F.card := by
    have h := Finset.card_filter_add_card_filter_not (s := F) (p := fun k : ℕ => L.eval (k : ℂ) ≠ 0)
    simpa [good, bad] using h
  have hF_card : F.card = N + 1 + L.natDegree := Finset.card_range _
  have hgood_ge : N + 1 ≤ good.card := by omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hgood_ge
  let e : Fin (N + 1) ≃ S := (S.equivFinOfCardEq hS_card).symm
  let pts : Fin (N + 1) → ℂ := fun m => ((e m : ℕ) : ℂ)
  have hpts_inj : Function.Injective pts := fun m₁ m₂ h => by
    have hnat : (e m₁ : ℕ) = (e m₂ : ℕ) := Nat.cast_injective h
    exact e.injective (Subtype.ext hnat)
  have hpts_ne : ∀ m : Fin (N + 1), L.eval (pts m) ≠ 0 := fun m =>
    (Finset.mem_filter.mp (hS_sub (e m).2)).2
  -- Lagrange basis polynomials
  let basis : Fin (N + 1) → Polynomial ℂ := fun m =>
    ∏ k ∈ Finset.univ.erase m,
      Polynomial.C ((pts m - pts k)⁻¹) * (Polynomial.X - Polynomial.C (pts k))
  have hbasis_self : ∀ m : Fin (N + 1), (basis m).eval (pts m) = 1 := by
    intro m
    simp only [basis, Polynomial.eval_prod]
    refine Finset.prod_eq_one fun k hk => ?_
    have hne : pts m - pts k ≠ 0 :=
      sub_ne_zero.mpr (fun h => Finset.ne_of_mem_erase hk (hpts_inj h.symm))
    simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
      inv_mul_cancel₀ hne]
  have hbasis_other : ∀ m j : Fin (N + 1), j ≠ m → (basis m).eval (pts j) = 0 := by
    intro m j hjm
    simp only [basis, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjm, Finset.mem_univ j⟩) ?_
    simp
  have hbasis_deg : ∀ m : Fin (N + 1), (basis m).natDegree ≤ N := by
    intro m
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    have hterm : ∀ k ∈ Finset.univ.erase m,
        (Polynomial.C ((pts m - pts k)⁻¹) * (Polynomial.X - Polynomial.C (pts k))).natDegree ≤ 1 := by
      intro k _
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    have hle := Finset.sum_le_sum hterm
    simpa [Finset.card_erase_of_mem (Finset.mem_univ m)] using hle
  -- Interpolation identity for any polynomial of degree ≤ N
  have hlagrange : ∀ R : Polynomial ℂ, R.natDegree ≤ N →
      R = ∑ m : Fin (N + 1), Polynomial.C (R.eval (pts m)) * basis m := by
    intro R hRdeg
    set Diff : Polynomial ℂ := R - ∑ m : Fin (N + 1), Polynomial.C (R.eval (pts m)) * basis m
    suffices hD0 : Diff = 0 from sub_eq_zero.mp hD0
    by_contra hD_ne
    have hD_deg : Diff.natDegree ≤ N := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le hRdeg ?_)
      refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun m _ => ?_⟩
      dsimp only [Function.comp_apply]
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) (hbasis_deg m)
    have hD_root : ∀ j : Fin (N + 1), Diff.IsRoot (pts j) := by
      intro j
      simp only [Diff, Polynomial.IsRoot, Polynomial.eval_sub, poly_eval_sum, Polynomial.eval_mul,
        Polynomial.eval_C]
      rw [Finset.sum_eq_single j]
      · rw [hbasis_self j, mul_one, sub_self]
      · intro m _ hmj; rw [hbasis_other m j (Ne.symm hmj), mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hsub : (Finset.univ.image pts) ⊆ Diff.roots.toFinset := by
      intro z hz
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hD_ne).mpr (hD_root j))
    have hcard : N + 1 ≤ N := by
      calc
        N + 1 = (Finset.univ : Finset (Fin (N + 1))).card := by simp
        _ = (Finset.univ.image pts).card :=
          (Finset.card_image_of_injective Finset.univ hpts_inj).symm
        _ ≤ Diff.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ Diff.roots.card := Multiset.toFinset_card_le _
        _ ≤ Diff.natDegree := Polynomial.card_roots' Diff
        _ ≤ N := hD_deg
    omega
  -- Pointwise limits of `(P t).eval (pts m)`
  have hP_lim_pts : ∀ m : Fin (N + 1),
      Filter.Tendsto (fun t => (P t).eval (pts m)) (𝓝[>] (0 : ℝ))
        (𝓝 (J₀.eval (pts m) / L.eval (pts m))) := by
    intro m
    have hdiv := (hJ_lim (pts m)).div (hC_lim (pts m)) (hpts_ne m)
    have hC_ne : ∀ᶠ t : ℝ in 𝓝[>] 0, C_fun t (pts m) ≠ 0 :=
      (hC_lim (pts m)).eventually_ne (hpts_ne m)
    refine hdiv.congr' ?_
    filter_upwards [hrel (pts m), hC_ne] with t ht_rel ht_ne
    dsimp only [Pi.div_apply]
    rw [ht_rel, mul_div_cancel_right₀ _ ht_ne]
  -- Define limit quotient polynomial `Q`
  let Q : Polynomial ℂ :=
    ∑ m : Fin (N + 1), Polynomial.C (J₀.eval (pts m) / L.eval (pts m)) * basis m
  have hP_lim_all : ∀ s : ℂ,
      Filter.Tendsto (fun t => (P t).eval s) (𝓝[>] (0 : ℝ)) (𝓝 (Q.eval s)) := by
    intro s
    have hQ_eval : Q.eval s =
        ∑ m : Fin (N + 1), (J₀.eval (pts m) / L.eval (pts m)) * (basis m).eval s := by
      simp [Q, poly_eval_sum]
    rw [hQ_eval]
    have hsum := tendsto_finset_sum' (Finset.univ : Finset (Fin (N + 1))) fun m _ =>
      (hP_lim_pts m).mul_const ((basis m).eval s)
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hPt := hlagrange (P t) (hdeg t ht)
    conv_rhs => rw [hPt]
    simp [poly_eval_sum]
  -- Conclude `J₀.eval s = (L * Q).eval s` for all `s : ℂ`
  have heval_eq : ∀ s : ℂ, J₀.eval s = (L * Q).eval s := by
    intro s
    have hmul : Filter.Tendsto (fun t => (P t).eval s * C_fun t s) (𝓝[>] (0 : ℝ))
        (𝓝 (Q.eval s * L.eval s)) := (hP_lim_all s).mul (hC_lim s)
    have hJ' : Filter.Tendsto (fun t => (P t).eval s * C_fun t s) (𝓝[>] (0 : ℝ))
        (𝓝 (J₀.eval s)) := (hJ_lim s).congr' (hrel s)
    have huniq := tendsto_nhds_unique hJ' hmul
    rw [huniq, Polynomial.eval_mul, mul_comm]
  have hpoly_eq : J₀ = L * Q := by
    refine Polynomial.eq_of_infinite_eval_eq J₀ (L * Q) ?_
    have huniv : {x : ℂ | J₀.eval x = (L * Q).eval x} = Set.univ :=
      Set.eq_univ_of_forall heval_eq
    rw [huniv]
    exact Set.infinite_univ
  exact ⟨Q, hpoly_eq⟩

end ConeRigidityAndInterpolation

section BilinearAndScaling

/-! ### Metric Matrix as Smooth Polynomials in `z` -/

/-- Jacobian matrix `DX(y, z)` as a matrix of polynomials of degree `≤ 1` in `z`
with `C^∞(y)` coefficients. -/
def jacPoly {n r : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin r) ((Fin (n - r) → ℝ) → ℝ)) :=
  fun p k =>
    if hk : k.val < r then
      MvPolynomial.C (fun y => nc.ν ⟨k.val, hk⟩ y p)
    else
      MvPolynomial.C (fun y => nc.dσ ⟨k.val - r, by omega⟩ y p) +
        ∑ i : Fin r, MvPolynomial.C (fun y => nc.dν ⟨k.val - r, by omega⟩ i y p) *
          MvPolynomial.X i

/-- Metric tensor `g(y, z) = (DX)ᵀ DX` as a matrix of polynomials of degree `≤ 2` in `z`
with `C^∞(y)` coefficients. -/
def metricPoly {n r : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin r) ((Fin (n - r) → ℝ) → ℝ)) :=
  (jacPoly nc)ᵀ * jacPoly nc

/-- Determinant `Δ(y, z) = det g(y, z)` as a polynomial in `z` with `C^∞(y)` coefficients. -/
def detMetricPoly {n r : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr) :
    MvPolynomial (Fin r) ((Fin (n - r) → ℝ) → ℝ) :=
  (metricPoly nc).det

/-- Adjugate `M(y, z) = adjugate g(y, z)` as a matrix of polynomials in `z`
with `C^∞(y)` coefficients. -/
def adjMetricPoly {n r : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin r) ((Fin (n - r) → ℝ) → ℝ)) :=
  (metricPoly nc).adjugate

lemma smoothPolyOn_prod {r m : ℕ} {U : Set (Fin m → ℝ)} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin r) ((Fin m → ℝ) → ℝ))
    (hf : ∀ i ∈ s, SmoothPolyOn U (f i)) :
    SmoothPolyOn U (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using smoothPolyOn_one
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact smoothPolyOn_mul (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma smoothPolyOn_zsmul {r m : ℕ} {U : Set (Fin m → ℝ)} (k : ℤ)
    {P : MvPolynomial (Fin r) ((Fin m → ℝ) → ℝ)} (hP : SmoothPolyOn U P) :
    SmoothPolyOn U (k • P) := by
  rw [zsmul_eq_mul]
  have hk : (k : MvPolynomial (Fin r) ((Fin m → ℝ) → ℝ)) =
      MvPolynomial.C (fun _ => (k : ℝ)) := by
    rw [← map_intCast (MvPolynomial.C (σ := Fin r) (R := (Fin m → ℝ) → ℝ))]; rfl
  rw [hk]
  exact smoothPolyOn_mul (smoothPolyOn_C contDiffOn_const) hP

lemma smoothPolyOn_det {n r m : ℕ} {U : Set (Fin m → ℝ)}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin r) ((Fin m → ℝ) → ℝ)))
    (hM : ∀ i j, SmoothPolyOn U (M i j)) :
    SmoothPolyOn U M.det := by
  rw [Matrix.det_apply]
  refine smoothPolyOn_sum _ _ fun σ _ => ?_
  rw [Units.smul_def]
  exact smoothPolyOn_zsmul _ (smoothPolyOn_prod _ _ fun i _ => hM (σ i) i)

lemma jacPoly_smooth {n r : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr) (p k : Fin n) :
    SmoothPolyOn nc.U₀ (jacPoly nc p k) := by
  unfold jacPoly
  split_ifs with hk
  · exact smoothPolyOn_C (contDiffOn_pi.mp (nc.hν_smooth ⟨k.val, hk⟩) p)
  · refine smoothPolyOn_add (smoothPolyOn_C (contDiffOn_pi.mp (nc.dσ_smooth _) p)) ?_
    exact smoothPolyOn_sum _ _ fun i _ =>
      smoothPolyOn_mul (smoothPolyOn_C (contDiffOn_pi.mp (nc.dν_smooth _ i) p)) (smoothPolyOn_X i)

lemma metricPoly_smooth {n r : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr) (a b : Fin n) :
    SmoothPolyOn nc.U₀ (metricPoly nc a b) := by
  simp only [metricPoly, Matrix.mul_apply, Matrix.transpose_apply]
  exact smoothPolyOn_sum _ _ fun p _ =>
    smoothPolyOn_mul (jacPoly_smooth nc p a) (jacPoly_smooth nc p b)

lemma detMetricPoly_smooth {n r : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr) :
    SmoothPolyOn nc.U₀ (detMetricPoly nc) :=
  smoothPolyOn_det (metricPoly nc) (metricPoly_smooth nc)

lemma adjMetricPoly_smooth {n r : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr) (a b : Fin n) :
    SmoothPolyOn nc.U₀ (adjMetricPoly nc a b) := by
  rw [adjMetricPoly, Matrix.adjugate_apply]
  refine smoothPolyOn_det _ fun i j => ?_
  simp only [Matrix.updateRow_apply]
  split_ifs with h
  · simp only [Pi.single_apply]
    split_ifs
    · exact smoothPolyOn_one
    · exact smoothPolyOn_zero
  · exact metricPoly_smooth nc i j

lemma totalDegree_sum_le {σ R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) (N : ℕ) (hf : ∀ i ∈ s, (f i).totalDegree ≤ N) :
    (∑ i ∈ s, f i).totalDegree ≤ N := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact le_trans (MvPolynomial.totalDegree_add _ _)
        (max_le (hf a (Finset.mem_insert_self a s))
          (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma jacPoly_totalDegree_le_one {n r : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr) (p k : Fin n) :
    (jacPoly nc p k).totalDegree ≤ 1 := by
  unfold jacPoly
  split_ifs with hk
  · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1
  · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) ?_)
    refine totalDegree_sum_le _ _ _ fun i _ => ?_
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X]

lemma metricPoly_totalDegree_le_two {n r : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr) (a b : Fin n) :
    (metricPoly nc a b).totalDegree ≤ 2 := by
  simp only [metricPoly, Matrix.mul_apply, Matrix.transpose_apply]
  refine totalDegree_sum_le _ _ _ fun p _ => ?_
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  have h1 := jacPoly_totalDegree_le_one nc p a
  have h2 := jacPoly_totalDegree_le_one nc p b
  omega

lemma jacPoly_map_evalAtC {n r : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr)
    (y : Fin (n - r) → ℝ) (z : Fin r → ℂ) :
    (jacPoly nc).map (evalAtC y z) = nc.jacℂ y z := by
  ext p k
  simp only [Matrix.map_apply, jacPoly, NormalCoords.jacℂ]
  split_ifs with hk
  · simp [evalAtC]
  · simp only [map_add, map_sum, map_mul, evalAtC, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
      RingHom.comp_apply, Pi.evalRingHom_apply, Complex.ofRealHom_eq_coe]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma metricPoly_map_evalAtC {n r : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr)
    (y : Fin (n - r) → ℝ) (z : Fin r → ℂ) :
    (metricPoly nc).map (evalAtC y z) = nc.metricℂ y z := by
  rw [metricPoly, Matrix.map_mul, Matrix.transpose_map, jacPoly_map_evalAtC, NormalCoords.metricℂ]

lemma evalAtC_detMetricPoly {n r : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr)
    (y : Fin (n - r) → ℝ) (z : Fin r → ℂ) :
    evalAtC y z (detMetricPoly nc) = (nc.metricℂ y z).det := by
  rw [detMetricPoly, ← metricPoly_map_evalAtC nc y z]
  exact RingHom.map_det (evalAtC y z) (metricPoly nc)

lemma evalAtC_adjMetricPoly {n r : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr)
    (y : Fin (n - r) → ℝ) (z : Fin r → ℂ) (a b : Fin n) :
    evalAtC y z (adjMetricPoly nc a b) = (nc.metricℂ y z).adjugate a b := by
  have h := RingHom.map_adjugate (evalAtC y z) (metricPoly nc)
  change ((adjMetricPoly nc).map (evalAtC y z)) a b = _
  rw [show (adjMetricPoly nc).map (evalAtC y z) =
      (RingHom.mapMatrix (evalAtC y z)) (metricPoly nc).adjugate from rfl, h]
  rw [show (RingHom.mapMatrix (evalAtC y z)) (metricPoly nc) =
      (metricPoly nc).map (evalAtC y z) from rfl, metricPoly_map_evalAtC]

lemma continuous_evalAtC {r m : ℕ} (P : MvPolynomial (Fin r) ((Fin m → ℝ) → ℝ))
    (y : Fin m → ℝ) :
    Continuous (fun z : Fin r → ℂ => evalAtC y z P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
      have : (fun z : Fin r → ℂ => evalAtC y z (MvPolynomial.C a)) = fun _ => (a y : ℂ) := by
        funext z; simp [evalAtC]
      rw [this]; exact continuous_const
  | add p q hp hq =>
      have : (fun z : Fin r → ℂ => evalAtC y z (p + q)) =
          fun z => evalAtC y z p + evalAtC y z q := by funext z; simp [map_add]
      rw [this]; exact hp.add hq
  | mul_X p i hp =>
      have : (fun z : Fin r → ℂ => evalAtC y z (p * MvPolynomial.X i)) =
          fun z => evalAtC y z p * z i := by funext z; simp [evalAtC, map_mul]
      rw [this]; exact hp.mul (continuous_apply i)

/-! ### Polynomial Chain Rule in Complexified Normal Coordinates -/

lemma hasDerivAt_eval_ofRealPoly_z {n r : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr)
    (F : MvPolynomial (Fin n) ℝ) (y : Fin (n - r) → ℝ) (z : Fin r → ℂ) (i : Fin r) :
    HasDerivAt (fun w : ℂ => MvPolynomial.eval (nc.Xℂ y (Function.update z i w)) (ofRealPoly F))
      (∑ p : Fin n, MvPolynomial.eval (nc.Xℂ y z) (ofRealPoly (MvPolynomial.pderiv p F)) *
        (nc.ν i y p : ℂ)) (z i) := by
  have hXℂ_deriv : ∀ p : Fin n,
      HasDerivAt (fun w : ℂ => nc.Xℂ y (Function.update z i w) p) (nc.ν i y p : ℂ) (z i) := by
    intro p
    have heq : (fun w : ℂ => nc.Xℂ y (Function.update z i w) p) =
        fun w => ((nc.σ y p : ℂ) + ∑ l ∈ Finset.univ.erase i, z l * (nc.ν l y p : ℂ)) +
          w * (nc.ν i y p : ℂ) := by
      funext w
      unfold NormalCoords.Xℂ
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hother : ∑ l ∈ Finset.univ.erase i,
          Function.update z i w l * (nc.ν l y p : ℂ) =
          ∑ l ∈ Finset.univ.erase i, z l * (nc.ν l y p : ℂ) := by
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
      rw [Function.update_self, hother]
      ring
    rw [heq]
    have h1 := ((hasDerivAt_id' (z i)).mul_const (nc.ν i y p : ℂ)).const_add
      ((nc.σ y p : ℂ) + ∑ l ∈ Finset.univ.erase i, z l * (nc.ν l y p : ℂ))
    simpa using h1
  induction F using MvPolynomial.induction_on with
  | C a =>
      have h0 : (∑ p : Fin n, MvPolynomial.eval (nc.Xℂ y z)
          (ofRealPoly (MvPolynomial.pderiv p (MvPolynomial.C a))) * (nc.ν i y p : ℂ)) = 0 := by
        simp [ofRealPoly]
      rw [h0]
      exact (hasDerivAt_const (z i) (a : ℂ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w => by simp [ofRealPoly])
  | add f g hf hg =>
      have hsum : ∑ p : Fin n, MvPolynomial.eval (nc.Xℂ y z)
          (ofRealPoly (MvPolynomial.pderiv p (f + g))) * (nc.ν i y p : ℂ) =
          (∑ p : Fin n, MvPolynomial.eval (nc.Xℂ y z)
            (ofRealPoly (MvPolynomial.pderiv p f)) * (nc.ν i y p : ℂ)) +
          (∑ p : Fin n, MvPolynomial.eval (nc.Xℂ y z)
            (ofRealPoly (MvPolynomial.pderiv p g)) * (nc.ν i y p : ℂ)) := by
        simp only [ofRealPoly, map_add, add_mul, Finset.sum_add_distrib]
      rw [hsum]
      exact (hf.add hg).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w => by simp [ofRealPoly, map_add])
  | mul_X f k hf =>
      have hmul := hf.mul (hXℂ_deriv k)
      have hrhs : ∑ p : Fin n, MvPolynomial.eval (nc.Xℂ y z)
          (ofRealPoly (MvPolynomial.pderiv p (f * MvPolynomial.X k))) * (nc.ν i y p : ℂ) =
          (∑ p : Fin n, MvPolynomial.eval (nc.Xℂ y z)
            (ofRealPoly (MvPolynomial.pderiv p f)) * (nc.ν i y p : ℂ)) * nc.Xℂ y z k +
          MvPolynomial.eval (nc.Xℂ y z) (ofRealPoly f) * (nc.ν i y k : ℂ) := by
        have hterm : ∀ p : Fin n,
            MvPolynomial.eval (nc.Xℂ y z)
              (ofRealPoly (MvPolynomial.pderiv p (f * MvPolynomial.X k))) * (nc.ν i y p : ℂ) =
            (MvPolynomial.eval (nc.Xℂ y z) (ofRealPoly (MvPolynomial.pderiv p f)) *
              (nc.ν i y p : ℂ)) * nc.Xℂ y z k +
            (if p = k then MvPolynomial.eval (nc.Xℂ y z) (ofRealPoly f) * (nc.ν i y k : ℂ) else 0) := by
          intro p
          rw [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, smul_eq_mul]
          by_cases hpk : p = k
          · subst hpk
            simp only [Pi.single_eq_same, mul_one, ↓reduceIte, ofRealPoly, map_add, map_mul,
              MvPolynomial.map_X, MvPolynomial.eval_X]
            ring
          · simp only [Pi.single_eq_of_ne (Ne.symm hpk), mul_zero, zero_add, add_zero, hpk, ↓reduceIte,
              ofRealPoly]
            rw [map_mul, map_mul, MvPolynomial.map_X, MvPolynomial.eval_X]
            ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
        congr 1
        rw [Finset.sum_eq_single k]
        · simp
        · intro p _ hpk; simp [hpk]
        · intro h; exact absurd (Finset.mem_univ k) h
      rw [hrhs]
      have hfun : (fun w : ℂ => MvPolynomial.eval (nc.Xℂ y (Function.update z i w))
          (ofRealPoly (f * MvPolynomial.X k))) =
          fun w => MvPolynomial.eval (nc.Xℂ y (Function.update z i w)) (ofRealPoly f) *
            nc.Xℂ y (Function.update z i w) k := by
        funext w; simp [ofRealPoly, map_mul]
      rw [hfun]
      convert hmul using 1
      simp [Function.update_eq_self]

lemma hasDerivAt_eval_ofRealPoly_y {n r : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr)
    (F : MvPolynomial (Fin n) ℝ) {y : Fin (n - r) → ℝ} (hy : y ∈ nc.U₀)
    (z : Fin r → ℂ) (j : Fin (n - r)) :
    HasDerivAt (fun u : ℝ => MvPolynomial.eval (nc.Xℂ (Function.update y j u) z) (ofRealPoly F))
      (∑ p : Fin n, MvPolynomial.eval (nc.Xℂ y z) (ofRealPoly (MvPolynomial.pderiv p F)) *
        ((nc.dσ j y p : ℂ) + ∑ i : Fin r, z i * (nc.dν j i y p : ℂ))) (y j) := by
  have hXℂ_deriv : ∀ p : Fin n,
      HasDerivAt (fun u : ℝ => nc.Xℂ (Function.update y j u) z p)
        ((nc.dσ j y p : ℂ) + ∑ i : Fin r, z i * (nc.dν j i y p : ℂ)) (y j) := by
    intro p
    have hσp : HasDerivAt (fun u : ℝ => Complex.ofReal (nc.σ (Function.update y j u) p))
        (Complex.ofReal (nc.dσ j y p)) (y j) := by
      have h := hasDerivAt_ofReal_update nc.isOpen_U₀ (contDiffOn_pi.mp nc.σ_smooth p) hy j
      have hpderiv : pderivY j (fun y' => nc.σ y' p) y = nc.dσ j y p := by
        have hσ_diff : DifferentiableAt ℝ nc.σ y :=
          (nc.σ_smooth.differentiableOn (by simp)).differentiableAt (nc.isOpen_U₀.mem_nhds hy)
        have hcomp : HasFDerivAt (fun y' => nc.σ y' p)
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) p).comp
              (fderiv ℝ nc.σ y)) y :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) p).hasFDerivAt.comp y
            hσ_diff.hasFDerivAt
        rw [pderivY, hcomp.fderiv]
        rfl
      rwa [hpderiv] at h
    have hνp : ∀ i : Fin r,
        HasDerivAt (fun u : ℝ => z i * Complex.ofReal (nc.ν i (Function.update y j u) p))
          (z i * Complex.ofReal (nc.dν j i y p)) (y j) := by
      intro i
      have h := hasDerivAt_ofReal_update nc.isOpen_U₀ (contDiffOn_pi.mp (nc.hν_smooth i) p) hy j
      have hpderiv : pderivY j (fun y' => nc.ν i y' p) y = nc.dν j i y p := by
        have hν_diff : DifferentiableAt ℝ (nc.ν i) y :=
          ((nc.hν_smooth i).differentiableOn (by simp)).differentiableAt (nc.isOpen_U₀.mem_nhds hy)
        have hcomp : HasFDerivAt (fun y' => nc.ν i y' p)
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) p).comp
              (fderiv ℝ (nc.ν i) y)) y :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) p).hasFDerivAt.comp y
            hν_diff.hasFDerivAt
        rw [pderivY, hcomp.fderiv]
        rfl
      rw [hpderiv] at h
      exact h.const_mul (z i)
    have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Fin r))) fun i _ => hνp i
    have hadd := hσp.add hsum
    exact hadd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u => by simp [NormalCoords.Xℂ, Finset.sum_apply])
  induction F using MvPolynomial.induction_on with
  | C a =>
      have h0 : (∑ p : Fin n, MvPolynomial.eval (nc.Xℂ y z)
          (ofRealPoly (MvPolynomial.pderiv p (MvPolynomial.C a))) *
            ((nc.dσ j y p : ℂ) + ∑ i : Fin r, z i * (nc.dν j i y p : ℂ))) = 0 := by
        simp [ofRealPoly]
      rw [h0]
      exact (hasDerivAt_const (y j) (a : ℂ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u => by simp [ofRealPoly])
  | add f g hf hg =>
      have hsum : ∑ p : Fin n, MvPolynomial.eval (nc.Xℂ y z)
          (ofRealPoly (MvPolynomial.pderiv p (f + g))) *
            ((nc.dσ j y p : ℂ) + ∑ i : Fin r, z i * (nc.dν j i y p : ℂ)) =
          (∑ p : Fin n, MvPolynomial.eval (nc.Xℂ y z)
            (ofRealPoly (MvPolynomial.pderiv p f)) *
              ((nc.dσ j y p : ℂ) + ∑ i : Fin r, z i * (nc.dν j i y p : ℂ))) +
          (∑ p : Fin n, MvPolynomial.eval (nc.Xℂ y z)
            (ofRealPoly (MvPolynomial.pderiv p g)) *
              ((nc.dσ j y p : ℂ) + ∑ i : Fin r, z i * (nc.dν j i y p : ℂ))) := by
        simp only [ofRealPoly, map_add, add_mul, Finset.sum_add_distrib]
      rw [hsum]
      exact (hf.add hg).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u => by simp [ofRealPoly, map_add])
  | mul_X f k hf =>
      have hmul := hf.mul (hXℂ_deriv k)
      have hrhs : ∑ p : Fin n, MvPolynomial.eval (nc.Xℂ y z)
          (ofRealPoly (MvPolynomial.pderiv p (f * MvPolynomial.X k))) *
            ((nc.dσ j y p : ℂ) + ∑ i : Fin r, z i * (nc.dν j i y p : ℂ)) =
          (∑ p : Fin n, MvPolynomial.eval (nc.Xℂ y z)
            (ofRealPoly (MvPolynomial.pderiv p f)) *
              ((nc.dσ j y p : ℂ) + ∑ i : Fin r, z i * (nc.dν j i y p : ℂ))) * nc.Xℂ y z k +
          MvPolynomial.eval (nc.Xℂ y z) (ofRealPoly f) *
            ((nc.dσ j y k : ℂ) + ∑ i : Fin r, z i * (nc.dν j i y k : ℂ)) := by
        have hterm : ∀ p : Fin n,
            MvPolynomial.eval (nc.Xℂ y z)
              (ofRealPoly (MvPolynomial.pderiv p (f * MvPolynomial.X k))) *
                ((nc.dσ j y p : ℂ) + ∑ i : Fin r, z i * (nc.dν j i y p : ℂ)) =
            (MvPolynomial.eval (nc.Xℂ y z) (ofRealPoly (MvPolynomial.pderiv p f)) *
              ((nc.dσ j y p : ℂ) + ∑ i : Fin r, z i * (nc.dν j i y p : ℂ))) * nc.Xℂ y z k +
            (if p = k then MvPolynomial.eval (nc.Xℂ y z) (ofRealPoly f) *
              ((nc.dσ j y k : ℂ) + ∑ i : Fin r, z i * (nc.dν j i y k : ℂ)) else 0) := by
          intro p
          rw [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, smul_eq_mul]
          by_cases hpk : p = k
          · subst hpk
            simp only [Pi.single_eq_same, mul_one, ↓reduceIte, ofRealPoly, map_add, map_mul,
              MvPolynomial.map_X, MvPolynomial.eval_X]
            ring
          · simp only [Pi.single_eq_of_ne (Ne.symm hpk), mul_zero, zero_add, add_zero, hpk, ↓reduceIte,
              ofRealPoly]
            rw [map_mul, map_mul, MvPolynomial.map_X, MvPolynomial.eval_X]
            ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
        congr 1
        rw [Finset.sum_eq_single k]
        · simp
        · intro p _ hpk; simp [hpk]
        · intro h; exact absurd (Finset.mem_univ k) h
      rw [hrhs]
      have hfun : (fun u : ℝ => MvPolynomial.eval (nc.Xℂ (Function.update y j u) z)
          (ofRealPoly (f * MvPolynomial.X k))) =
          fun u => MvPolynomial.eval (nc.Xℂ (Function.update y j u) z) (ofRealPoly f) *
            nc.Xℂ (Function.update y j u) z k := by
        funext u; simp [ofRealPoly, map_mul]
      rw [hfun]
      convert hmul using 1
      simp [Function.update_eq_self]

/-- Chain rule for `w ↦ evalZS F y (update z i w) (cdotC (update z i w) (update z i w))`. -/
lemma hasDerivAt_evalZS_at_quad_z {r m : ℕ} (F : PolyZS r m)
    (y : Fin m → ℝ) (z : Fin r → ℂ) (i : Fin r) :
    HasDerivAt
      (fun w : ℂ => evalZS F y (Function.update z i w)
        (cdotC (Function.update z i w) (Function.update z i w)))
      (evalZS (dZ i F) y z (cdotC z z) + 2 * z i * evalZS (dS F) y z (cdotC z z)) (z i) := by
  have hS_deriv : HasDerivAt
      (fun w : ℂ => cdotC (Function.update z i w) (Function.update z i w)) (2 * z i) (z i) := by
    have heq : (fun w : ℂ => cdotC (Function.update z i w) (Function.update z i w)) =
        fun w => w ^ 2 + ∑ l ∈ Finset.univ.erase i, z l * z l := by
      funext w
      unfold cdotC
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self, sq]
      congr 1
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    rw [heq]
    have h := (hasDerivAt_pow 2 (z i)).add_const (∑ l ∈ Finset.univ.erase i, z l * z l)
    simpa using h
  have hsum : (fun w : ℂ => evalZS F y (Function.update z i w)
        (cdotC (Function.update z i w) (Function.update z i w))) =
      fun w => ∑ j ∈ F.support,
        evalAtC y (Function.update z i w) (F.coeff j) *
          (cdotC (Function.update z i w) (Function.update z i w)) ^ j := by
    funext w
    rw [evalZS, Polynomial.eval_map, Polynomial.eval₂_eq_sum]
    rfl
  rw [hsum]
  have hterm : ∀ j ∈ F.support,
      HasDerivAt
        (fun w : ℂ => evalAtC y (Function.update z i w) (F.coeff j) *
          (cdotC (Function.update z i w) (Function.update z i w)) ^ j)
        (evalAtC y z (MvPolynomial.pderiv i (F.coeff j)) * (cdotC z z) ^ j +
          evalAtC y z (F.coeff j) * ((j : ℂ) * (cdotC z z) ^ (j - 1) * (2 * z i))) (z i) := by
    intro j _
    have h1 := hasDerivAt_evalAtC_z (F.coeff j) y z i
    have h2 := hS_deriv.pow j
    have hmul := h1.mul h2
    dsimp only [Pi.pow_apply] at hmul
    rw [Function.update_eq_self] at hmul
    exact hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have htot := HasDerivAt.sum (u := F.support) hterm
  have hrhs : (∑ j ∈ F.support,
      (evalAtC y z (MvPolynomial.pderiv i (F.coeff j)) * (cdotC z z) ^ j +
        evalAtC y z (F.coeff j) * ((j : ℂ) * (cdotC z z) ^ (j - 1) * (2 * z i)))) =
      evalZS (dZ i F) y z (cdotC z z) + 2 * z i * evalZS (dS F) y z (cdotC z z) := by
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [dZ, evalZS_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [evalZS]
    · have hds : evalZS (dS F) y z (cdotC z z) =
          ∑ j ∈ F.support, evalAtC y z (F.coeff j) * ((j : ℂ) * (cdotC z z) ^ (j - 1)) := by
        rw [evalZS, dS, ← Polynomial.derivative_map]
        have hmap : F.map (evalAtC y z) =
            ∑ j ∈ F.support, Polynomial.monomial j (evalAtC y z (F.coeff j)) := by
          conv_lhs => rw [F.as_sum_support]
          rw [Polynomial.map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [Polynomial.map_monomial]
        rw [hmap, map_sum, poly_eval_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [Polynomial.derivative_monomial, mul_assoc]
      rw [hds, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
  rw [← hrhs]
  exact htot.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w => by simp [Finset.sum_apply])

/-! ### Bilinear Operator `ℬ` and Exact Identities for `C = ℬ(A, A)` and `J = ℬ(A, C)` -/

/-- The `(z, y)`-gradient vector of a `PolyZS` as a length-`n` vector of `PolyZS`. -/
def gradZYPoly {n r : ℕ} (hr : r ≤ n) (A : PolyZS r (n - r)) (k : Fin n) : PolyZS r (n - r) :=
  if hk : k.val < r then dZ ⟨k.val, hk⟩ A else dY ⟨k.val - r, by omega⟩ A

/-- Numerator of the metric bilinear term `(∇_{z,y} A)ᵀ (adjugate g) (∇_{z,y} B)`. -/
def metricQuadPoly {n r : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr)
    (A B : PolyZS r (n - r)) : PolyZS r (n - r) :=
  ∑ a : Fin n, ∑ b : Fin n,
    gradZYPoly hr A a * Polynomial.C (adjMetricPoly nc a b) * gradZYPoly hr B b

/-- Polynomial part `Q(A) = 4 (E A) A_s + 4 s A_s²` of `C = ℬ(A, A)`. -/
def polyQ {r m : ℕ} (A : PolyZS r m) : PolyZS r m :=
  Polynomial.C (MvPolynomial.C (fun _ => (4 : ℝ))) * eulerZ A * dS A +
    Polynomial.C (MvPolynomial.C (fun _ => (4 : ℝ))) * Polynomial.X * dS A * dS A

/-- Value of `C = ℬ(A, A) = N / Δ + Q` at `(y, z, s)`. -/
def evalC {n r : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr)
    (A : PolyZS r (n - r)) (y : Fin (n - r) → ℝ) (z : Fin r → ℂ) (s : ℂ) : ℂ :=
  evalZS (metricQuadPoly nc A A) y z s / evalAtC y z (detMetricPoly nc) +
    evalZS (polyQ A) y z s

/-- Explicit `∂_s C(y, z, s)`. -/
def evalC_dS {n r : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr)
    (A : PolyZS r (n - r)) (y : Fin (n - r) → ℝ) (z : Fin r → ℂ) (s : ℂ) : ℂ :=
  evalZS (dS (metricQuadPoly nc A A)) y z s / evalAtC y z (detMetricPoly nc) +
    evalZS (dS (polyQ A)) y z s

/-- Explicit `∂_{z_i} C(y, z, s)`. -/
def evalC_dZ {n r : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr)
    (A : PolyZS r (n - r)) (i : Fin r) (y : Fin (n - r) → ℝ) (z : Fin r → ℂ) (s : ℂ) : ℂ :=
  (evalZS (dZ i (metricQuadPoly nc A A)) y z s * evalAtC y z (detMetricPoly nc) -
    evalZS (metricQuadPoly nc A A) y z s * evalAtC y z (MvPolynomial.pderiv i (detMetricPoly nc))) /
    (evalAtC y z (detMetricPoly nc)) ^ 2 +
    evalZS (dZ i (polyQ A)) y z s

/-- Explicit `∂_{y_p} C(y, z, s)`. -/
def evalC_dY {n r : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr)
    (A : PolyZS r (n - r)) (p : Fin (n - r)) (y : Fin (n - r) → ℝ) (z : Fin r → ℂ) (s : ℂ) : ℂ :=
  (evalZS (dY p (metricQuadPoly nc A A)) y z s * evalAtC y z (detMetricPoly nc) -
    evalZS (metricQuadPoly nc A A) y z s * evalAtC y z (dYPoly p (detMetricPoly nc))) /
    (evalAtC y z (detMetricPoly nc)) ^ 2 +
    evalZS (dY p (polyQ A)) y z s

/-- Packed `(z, y)`-gradient of `C` at `(y, z, s)`. -/
def evalC_gradZY {n r : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr)
    (A : PolyZS r (n - r)) (k : Fin n) (y : Fin (n - r) → ℝ) (z : Fin r → ℂ) (s : ℂ) : ℂ :=
  if hk : k.val < r then evalC_dZ nc A ⟨k.val, hk⟩ y z s
  else evalC_dY nc A ⟨k.val - r, by omega⟩ y z s

/-- Euler derivative `E C = ∑_i z_i ∂_{z_i} C` at `(y, z, s)`. -/
def evalC_eulerZ {n r : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr)
    (A : PolyZS r (n - r)) (y : Fin (n - r) → ℝ) (z : Fin r → ℂ) (s : ℂ) : ℂ :=
  ∑ i : Fin r, z i * evalC_dZ nc A i y z s

/-- Value of `J = ℬ(A, C)` at `(y, z, s)`. -/
def evalJ {n r : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr)
    (A : PolyZS r (n - r)) (y : Fin (n - r) → ℝ) (z : Fin r → ℂ) (s : ℂ) : ℂ :=
  cdotC (fun a => evalZS (gradZYPoly hr A a) y z s)
    ((nc.metricℂ y z)⁻¹.mulVec (fun b => evalC_gradZY nc A b y z s)) +
    2 * evalZS (eulerZ A) y z s * evalC_dS nc A y z s +
    2 * evalC_eulerZ nc A y z s * evalZS (dS A) y z s +
    4 * s * evalZS (dS A) y z s * evalC_dS nc A y z s

lemma smoothPolyZSOn_gradZYPoly {n r : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr)
    {A : PolyZS r (n - r)} (hA : SmoothPolyZSOn nc.U₀ A) (k : Fin n) :
    SmoothPolyZSOn nc.U₀ (gradZYPoly hr A k) := by
  unfold gradZYPoly
  split_ifs with hk
  · exact smoothPolyZSOn_dZ _ hA
  · exact smoothPolyZSOn_dY nc.isOpen_U₀ _ hA

lemma smoothPolyZSOn_metricQuadPoly {n r : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr)
    {A B : PolyZS r (n - r)} (hA : SmoothPolyZSOn nc.U₀ A) (hB : SmoothPolyZSOn nc.U₀ B) :
    SmoothPolyZSOn nc.U₀ (metricQuadPoly nc A B) := by
  unfold metricQuadPoly
  refine smoothPolyZSOn_sum _ _ fun a _ => smoothPolyZSOn_sum _ _ fun b _ => ?_
  exact smoothPolyZSOn_mul
    (smoothPolyZSOn_mul (smoothPolyZSOn_gradZYPoly nc hA a)
      (smoothPolyZSOn_C (adjMetricPoly_smooth nc a b)))
    (smoothPolyZSOn_gradZYPoly nc hB b)

lemma smoothPolyZSOn_polyQ {r m : ℕ} {U : Set (Fin m → ℝ)} {A : PolyZS r m}
    (hA : SmoothPolyZSOn U A) : SmoothPolyZSOn U (polyQ A) := by
  unfold polyQ
  refine smoothPolyZSOn_add ?_ ?_
  · exact smoothPolyZSOn_mul
      (smoothPolyZSOn_mul (smoothPolyZSOn_C (smoothPolyOn_C contDiffOn_const))
        (smoothPolyZSOn_eulerZ hA))
      (smoothPolyZSOn_dS hA)
  · exact smoothPolyZSOn_mul
      (smoothPolyZSOn_mul
        (smoothPolyZSOn_mul (smoothPolyZSOn_C (smoothPolyOn_C contDiffOn_const)) smoothPolyZSOn_X)
        (smoothPolyZSOn_dS hA))
      (smoothPolyZSOn_dS hA)

/-- Algebraic bilinear pairing identity: if `v_a = Jᵀ grad_a` (`a = 1, 2`) and `v_a = w_a + ds_a (2z, 0)`,
then `ℬ(w_1, ds_1; w_2, ds_2) = grad_1 · grad_2`. -/
lemma bilinear_pairing_identity {n r : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr)
    {y : Fin (n - r) → ℝ} (hy : y ∈ nc.U₀) {z : Fin r → ℂ} (hdet : (nc.metricℂ y z).det ≠ 0)
    (grad₁ grad₂ : Fin n → ℂ)
    (dz₁ dz₂ : Fin r → ℂ) (dy₁ dy₂ : Fin (n - r) → ℂ) (ds₁ ds₂ : ℂ)
    (h1 : (nc.jacℂ y z)ᵀ.mulVec grad₁ = combine hr dz₁ dy₁ + ds₁ • combine hr ((2 : ℂ) • z) 0)
    (h2 : (nc.jacℂ y z)ᵀ.mulVec grad₂ = combine hr dz₂ dy₂ + ds₂ • combine hr ((2 : ℂ) • z) 0) :
    cdotC (combine hr dz₁ dy₁) ((nc.metricℂ y z)⁻¹.mulVec (combine hr dz₂ dy₂)) +
      2 * (∑ i : Fin r, z i * dz₁ i) * ds₂ +
      2 * (∑ i : Fin r, z i * dz₂ i) * ds₁ +
      4 * cdotC z z * ds₁ * ds₂ =
      cdotC grad₁ grad₂ := by
  have hJ_det : (nc.jacℂ y z).det ≠ 0 := by
    intro h0
    apply hdet
    rw [NormalCoords.metricℂ, Matrix.det_mul, Matrix.det_transpose, h0, mul_zero]
  have hJt_det : (nc.jacℂ y z)ᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; exact hJ_det
  have hJgJt : nc.jacℂ y z * (nc.metricℂ y z)⁻¹ * (nc.jacℂ y z)ᵀ = 1 := by
    have hmul : (nc.jacℂ y z)ᵀ * (nc.jacℂ y z * (nc.metricℂ y z)⁻¹ * (nc.jacℂ y z)ᵀ) =
        (nc.jacℂ y z)ᵀ := by
      calc
        (nc.jacℂ y z)ᵀ * (nc.jacℂ y z * (nc.metricℂ y z)⁻¹ * (nc.jacℂ y z)ᵀ)
            = ((nc.jacℂ y z)ᵀ * nc.jacℂ y z) * (nc.metricℂ y z)⁻¹ * (nc.jacℂ y z)ᵀ := by
              simp [Matrix.mul_assoc]
        _ = (nc.metricℂ y z * (nc.metricℂ y z)⁻¹) * (nc.jacℂ y z)ᵀ := rfl
        _ = (nc.jacℂ y z)ᵀ := by
              rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mul]
    calc
      nc.jacℂ y z * (nc.metricℂ y z)⁻¹ * (nc.jacℂ y z)ᵀ
          = ((nc.jacℂ y z)ᵀ)⁻¹ *
              ((nc.jacℂ y z)ᵀ * (nc.jacℂ y z * (nc.metricℂ y z)⁻¹ * (nc.jacℂ y z)ᵀ)) := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hJt_det),
              Matrix.one_mul]
      _ = ((nc.jacℂ y z)ᵀ)⁻¹ * (nc.jacℂ y z)ᵀ := by rw [hmul]
      _ = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hJt_det)
  have hgrad_eq : cdotC ((nc.jacℂ y z)ᵀ.mulVec grad₁)
      ((nc.metricℂ y z)⁻¹.mulVec ((nc.jacℂ y z)ᵀ.mulVec grad₂)) = cdotC grad₁ grad₂ := by
    have htrans : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ),
        cdotC (Mᵀ.mulVec u) v = cdotC u (M.mulVec v) := by
      intro M u v
      unfold cdotC
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [htrans (nc.jacℂ y z), Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hJgJt, Matrix.one_mulVec]
  rw [← hgrad_eq, h1, h2]
  have hsym : ((nc.metricℂ y z)⁻¹)ᵀ = (nc.metricℂ y z)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, nc.metricℂ_transpose]
  have hsym_dot : ∀ u v : Fin n → ℂ,
      cdotC u ((nc.metricℂ y z)⁻¹.mulVec v) = cdotC v ((nc.metricℂ y z)⁻¹.mulVec u) := by
    intro u v
    unfold cdotC
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have hij : (nc.metricℂ y z)⁻¹ i j = (nc.metricℂ y z)⁻¹ j i := by
      have := congr_fun (congr_fun hsym i) j
      exact this.symm
    rw [hij]; ring
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, cdotC_add_left, cdotC_add_right, cdotC_add_right,
    cdotC_smul_left, cdotC_smul_left, cdotC_smul_right, cdotC_smul_right]
  rw [hsym_dot (combine hr dz₁ dy₁) (combine hr ((2 : ℂ) • z) 0),
    nc.normal_gradS_dot_grad_C hy z hdet dz₁ dy₁,
    nc.normal_gradS_dot_grad_C hy z hdet dz₂ dy₂,
    nc.normal_gradS_dot_gradS_C hy z hdet]
  ring

lemma evalZS_metricQuadPoly_div_det {n r : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr)
    (A B : PolyZS r (n - r)) (y : Fin (n - r) → ℝ) (z : Fin r → ℂ) (s : ℂ) :
    evalZS (metricQuadPoly nc A B) y z s / evalAtC y z (detMetricPoly nc) =
      cdotC (fun a => evalZS (gradZYPoly hr A a) y z s)
        ((nc.metricℂ y z)⁻¹.mulVec (fun b => evalZS (gradZYPoly hr B b) y z s)) := by
  rw [evalAtC_detMetricPoly nc y z, metricQuadPoly, evalZS_sum]
  simp_rw [evalZS_sum, evalZS_mul, evalZS_C, evalAtC_adjMetricPoly nc y z]
  unfold cdotC
  simp only [Matrix.mulVec, dotProduct, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => by ring

/-- Exact identity `C(y, z, S(z)) = G(v)(X_ℂ(y, z))` whenever `y ∈ U₀` and `det gℂ(y, z) ≠ 0`. -/
lemma evalC_at_quad_eq_gradSq {n r : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr) (hr2 : 2 ≤ r)
    (v : MvPolynomial (Fin n) ℝ) {y : Fin (n - r) → ℝ} (hy : y ∈ nc.U₀)
    {z : Fin r → ℂ} (hdet : (nc.metricℂ y z).det ≠ 0) :
    evalC nc (vReduced nc hr2 v) y z (cdotC z z) =
      MvPolynomial.eval (nc.Xℂ y z) (ofRealPoly (gradSq v)) := by
  set A := vReduced nc hr2 v
  have hA_sm : SmoothPolyZSOn nc.U₀ A := vReduced_smooth nc hr2 v
  let gradV : Fin n → ℂ := fun p => MvPolynomial.eval (nc.Xℂ y z) (ofRealPoly (MvPolynomial.pderiv p v))
  let dzA : Fin r → ℂ := fun i => evalZS (dZ i A) y z (cdotC z z)
  let dyA : Fin (n - r) → ℂ := fun j => evalZS (dY j A) y z (cdotC z z)
  let dsA : ℂ := evalZS (dS A) y z (cdotC z z)
  have hgrad_rel : (nc.jacℂ y z)ᵀ.mulVec gradV =
      combine hr dzA dyA + dsA • combine hr ((2 : ℂ) • z) 0 := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, NormalCoords.jacℂ, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, combine]
    by_cases hk : k.val < r
    · simp only [hk, ↓reduceDIte]
      let i : Fin r := ⟨k.val, hk⟩
      have h1 := hasDerivAt_eval_ofRealPoly_z nc v y z i
      have h2 := hasDerivAt_evalZS_at_quad_z A y z i
      have heq : (fun w : ℂ => MvPolynomial.eval (nc.Xℂ y (Function.update z i w)) (ofRealPoly v)) =
          fun w => evalZS A y (Function.update z i w)
            (cdotC (Function.update z i w) (Function.update z i w)) := by
        funext w; exact (evalZS_vReduced_at_quad nc hr2 v y (Function.update z i w)).symm
      rw [heq] at h1
      have hu := h1.unique h2
      calc
        ∑ x : Fin n, (nc.ν i y x : ℂ) * gradV x
            = ∑ x : Fin n, gradV x * (nc.ν i y x : ℂ) :=
              Finset.sum_congr rfl fun x _ => mul_comm _ _
        _ = dzA i + 2 * z i * dsA := hu
        _ = dzA i + dsA * (2 * z i) := by ring
    · simp only [hk, ↓reduceDIte, Pi.zero_apply, mul_zero, add_zero]
      let j : Fin (n - r) := ⟨k.val - r, by omega⟩
      have h1 := hasDerivAt_eval_ofRealPoly_y nc v hy z j
      have h2 := hasDerivAt_evalZS_y nc.isOpen_U₀ hA_sm hy z (cdotC z z) j
      have heq : (fun u : ℝ => MvPolynomial.eval (nc.Xℂ (Function.update y j u) z) (ofRealPoly v)) =
          fun u => evalZS A (Function.update y j u) z (cdotC z z) := by
        funext u; exact (evalZS_vReduced_at_quad nc hr2 v (Function.update y j u) z).symm
      rw [heq] at h1
      have hu := h1.unique h2
      calc
        ∑ x : Fin n, ((nc.dσ j y x : ℂ) + ∑ i : Fin r, z i * (nc.dν j i y x : ℂ)) * gradV x
            = ∑ x : Fin n, gradV x *
                ((nc.dσ j y x : ℂ) + ∑ i : Fin r, z i * (nc.dν j i y x : ℂ)) :=
              Finset.sum_congr rfl fun x _ => mul_comm _ _
        _ = dyA j := hu
  have hpair := bilinear_pairing_identity nc hy hdet gradV gradV dzA dzA dyA dyA dsA dsA
    hgrad_rel hgrad_rel
  have hgradSq_eq : cdotC gradV gradV = MvPolynomial.eval (nc.Xℂ y z) (ofRealPoly (gradSq v)) := by
    simp [cdotC, gradV, gradSq, ofRealPoly, map_sum, sq]
  have hcomb_eq : combine hr dzA dyA = fun k => evalZS (gradZYPoly hr A k) y z (cdotC z z) := by
    ext k; simp only [combine, gradZYPoly]; split_ifs <;> rfl
  have heuler_eq : evalZS (eulerZ A) y z (cdotC z z) = ∑ i : Fin r, z i * dzA i := by
    rw [eulerZ, evalZS_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [evalZS, evalAtC, dzA]
  have hQ_eq : evalZS (polyQ A) y z (cdotC z z) =
      4 * (∑ i : Fin r, z i * dzA i) * dsA + 4 * cdotC z z * dsA * dsA := by
    simp only [polyQ, evalZS_add, evalZS_mul, evalZS_C, evalZS_X, heuler_eq, dsA]
    simp [evalAtC]
  rw [evalC, evalZS_metricQuadPoly_div_det nc A A y z (cdotC z z), ← hcomb_eq, hQ_eq,
    ← hgradSq_eq, ← hpair]
  ring

/-- Exact identity `J(y, z, S(z)) = 2 q(v)(X_ℂ(y, z))` whenever `y ∈ U₀` and `det gℂ(y, z) ≠ 0`. -/
lemma evalJ_at_quad_eq_two_infLap {n r : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr) (hr2 : 2 ≤ r)
    (v : MvPolynomial (Fin n) ℝ) {y : Fin (n - r) → ℝ} (hy : y ∈ nc.U₀)
    {z : Fin r → ℂ} (hdet : (nc.metricℂ y z).det ≠ 0) :
    evalJ nc (vReduced nc hr2 v) y z (cdotC z z) =
      MvPolynomial.eval (nc.Xℂ y z) (ofRealPoly (2 * infLap v)) := by
  set A := vReduced nc hr2 v
  have hA_sm : SmoothPolyZSOn nc.U₀ A := vReduced_smooth nc hr2 v
  have hN_sm : SmoothPolyZSOn nc.U₀ (metricQuadPoly nc A A) :=
    smoothPolyZSOn_metricQuadPoly nc hA_sm hA_sm
  have hQ_sm : SmoothPolyZSOn nc.U₀ (polyQ A) := smoothPolyZSOn_polyQ hA_sm
  have hΔ_sm : SmoothPolyOn nc.U₀ (detMetricPoly nc) := detMetricPoly_smooth nc
  have hΔ_ne : evalAtC y z (detMetricPoly nc) ≠ 0 := by
    rw [evalAtC_detMetricPoly]; exact hdet
  let gradV : Fin n → ℂ := fun p => MvPolynomial.eval (nc.Xℂ y z) (ofRealPoly (MvPolynomial.pderiv p v))
  let gradG : Fin n → ℂ :=
    fun p => MvPolynomial.eval (nc.Xℂ y z) (ofRealPoly (MvPolynomial.pderiv p (gradSq v)))
  let dzA : Fin r → ℂ := fun i => evalZS (dZ i A) y z (cdotC z z)
  let dyA : Fin (n - r) → ℂ := fun j => evalZS (dY j A) y z (cdotC z z)
  let dsA : ℂ := evalZS (dS A) y z (cdotC z z)
  let dzC : Fin r → ℂ := fun i => evalC_dZ nc A i y z (cdotC z z)
  let dyC : Fin (n - r) → ℂ := fun j => evalC_dY nc A j y z (cdotC z z)
  let dsC : ℂ := evalC_dS nc A y z (cdotC z z)
  have hgradV_rel : (nc.jacℂ y z)ᵀ.mulVec gradV =
      combine hr dzA dyA + dsA • combine hr ((2 : ℂ) • z) 0 := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, NormalCoords.jacℂ, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, combine]
    by_cases hk : k.val < r
    · simp only [hk, ↓reduceDIte]
      let i : Fin r := ⟨k.val, hk⟩
      have h1 := hasDerivAt_eval_ofRealPoly_z nc v y z i
      have h2 := hasDerivAt_evalZS_at_quad_z A y z i
      have heq : (fun w : ℂ => MvPolynomial.eval (nc.Xℂ y (Function.update z i w)) (ofRealPoly v)) =
          fun w => evalZS A y (Function.update z i w)
            (cdotC (Function.update z i w) (Function.update z i w)) := by
        funext w; exact (evalZS_vReduced_at_quad nc hr2 v y (Function.update z i w)).symm
      rw [heq] at h1
      have hu := h1.unique h2
      calc
        ∑ x : Fin n, (nc.ν i y x : ℂ) * gradV x
            = ∑ x : Fin n, gradV x * (nc.ν i y x : ℂ) :=
              Finset.sum_congr rfl fun x _ => mul_comm _ _
        _ = dzA i + 2 * z i * dsA := hu
        _ = dzA i + dsA * (2 * z i) := by ring
    · simp only [hk, ↓reduceDIte, Pi.zero_apply, mul_zero, add_zero]
      let j : Fin (n - r) := ⟨k.val - r, by omega⟩
      have h1 := hasDerivAt_eval_ofRealPoly_y nc v hy z j
      have h2 := hasDerivAt_evalZS_y nc.isOpen_U₀ hA_sm hy z (cdotC z z) j
      have heq : (fun u : ℝ => MvPolynomial.eval (nc.Xℂ (Function.update y j u) z) (ofRealPoly v)) =
          fun u => evalZS A (Function.update y j u) z (cdotC z z) := by
        funext u; exact (evalZS_vReduced_at_quad nc hr2 v (Function.update y j u) z).symm
      rw [heq] at h1
      have hu := h1.unique h2
      calc
        ∑ x : Fin n, ((nc.dσ j y x : ℂ) + ∑ i : Fin r, z i * (nc.dν j i y x : ℂ)) * gradV x
            = ∑ x : Fin n, gradV x *
                ((nc.dσ j y x : ℂ) + ∑ i : Fin r, z i * (nc.dν j i y x : ℂ)) :=
              Finset.sum_congr rfl fun x _ => mul_comm _ _
        _ = dyA j := hu
  have hgradG_rel : (nc.jacℂ y z)ᵀ.mulVec gradG =
      combine hr dzC dyC + dsC • combine hr ((2 : ℂ) • z) 0 := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, NormalCoords.jacℂ, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, combine]
    by_cases hk : k.val < r
    · simp only [hk, ↓reduceDIte]
      let i : Fin r := ⟨k.val, hk⟩
      have h1 := hasDerivAt_eval_ofRealPoly_z nc (gradSq v) y z i
      have hN := hasDerivAt_evalZS_at_quad_z (metricQuadPoly nc A A) y z i
      have hΔ := hasDerivAt_evalAtC_z (detMetricPoly nc) y z i
      have hQ := hasDerivAt_evalZS_at_quad_z (polyQ A) y z i
      have hC_deriv := (hN.div hΔ (by simpa [Function.update_eq_self] using hΔ_ne)).add hQ
      have hC_at : HasDerivAt
          (fun w : ℂ => evalC nc A y (Function.update z i w)
            (cdotC (Function.update z i w) (Function.update z i w)))
          (dzC i + 2 * z i * dsC) (z i) := by
        have hval :
            ((evalZS (dZ i (metricQuadPoly nc A A)) y z (cdotC z z) +
                2 * z i * evalZS (dS (metricQuadPoly nc A A)) y z (cdotC z z)) *
                evalAtC y (Function.update z i (z i)) (detMetricPoly nc) -
              evalZS (metricQuadPoly nc A A) y (Function.update z i (z i))
                (cdotC (Function.update z i (z i)) (Function.update z i (z i))) *
                evalAtC y z (MvPolynomial.pderiv i (detMetricPoly nc))) /
              (evalAtC y (Function.update z i (z i)) (detMetricPoly nc)) ^ 2 +
            (evalZS (dZ i (polyQ A)) y z (cdotC z z) + 2 * z i * evalZS (dS (polyQ A)) y z (cdotC z z)) =
            dzC i + 2 * z i * dsC := by
          simp only [Function.update_eq_self, dzC, dsC, evalC_dZ, evalC_dS]
          field_simp [hΔ_ne]
          ring
        rw [← hval]
        exact hC_deriv.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun w => by simp [evalC])
      have hev : (fun w : ℂ => MvPolynomial.eval (nc.Xℂ y (Function.update z i w))
          (ofRealPoly (gradSq v))) =ᶠ[𝓝 (z i)]
          fun w => evalC nc A y (Function.update z i w)
            (cdotC (Function.update z i w) (Function.update z i w)) := by
        have hcont : ContinuousAt (fun w : ℂ => evalAtC y (Function.update z i w) (detMetricPoly nc)) (z i) :=
          hΔ.continuousAt
        have hne_ev : ∀ᶠ w in 𝓝 (z i),
            evalAtC y (Function.update z i w) (detMetricPoly nc) ≠ 0 :=
          hcont.eventually_ne (by simpa [Function.update_eq_self] using hΔ_ne)
        filter_upwards [hne_ev] with w hw
        rw [evalAtC_detMetricPoly] at hw
        exact (evalC_at_quad_eq_gradSq nc hr2 v hy hw).symm
      have hu := (h1.congr_of_eventuallyEq hev.symm).unique hC_at
      calc
        ∑ x : Fin n, (nc.ν i y x : ℂ) * gradG x
            = ∑ x : Fin n, gradG x * (nc.ν i y x : ℂ) :=
              Finset.sum_congr rfl fun x _ => mul_comm _ _
        _ = dzC i + 2 * z i * dsC := hu
        _ = dzC i + dsC * (2 * z i) := by ring
    · simp only [hk, ↓reduceDIte, Pi.zero_apply, mul_zero, add_zero]
      let j : Fin (n - r) := ⟨k.val - r, by omega⟩
      have h1 := hasDerivAt_eval_ofRealPoly_y nc (gradSq v) hy z j
      have hN := hasDerivAt_evalZS_y nc.isOpen_U₀ hN_sm hy z (cdotC z z) j
      have hΔ := hasDerivAt_evalAtC_y nc.isOpen_U₀ hΔ_sm hy z j
      have hQ := hasDerivAt_evalZS_y nc.isOpen_U₀ hQ_sm hy z (cdotC z z) j
      have hC_deriv := (hN.div hΔ (by simpa [Function.update_eq_self] using hΔ_ne)).add hQ
      have hC_at : HasDerivAt
          (fun u : ℝ => evalC nc A (Function.update y j u) z (cdotC z z))
          (dyC j) (y j) := by
        have hval :
            (evalZS (dY j (metricQuadPoly nc A A)) y z (cdotC z z) *
                evalAtC (Function.update y j (y j)) z (detMetricPoly nc) -
              evalZS (metricQuadPoly nc A A) (Function.update y j (y j)) z (cdotC z z) *
                evalAtC y z (dYPoly j (detMetricPoly nc))) /
              (evalAtC (Function.update y j (y j)) z (detMetricPoly nc)) ^ 2 +
            evalZS (dY j (polyQ A)) y z (cdotC z z) = dyC j := by
          simp [Function.update_eq_self, dyC, evalC_dY]
        rw [← hval]
        exact hC_deriv.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun u => by simp [evalC])
      have hev : (fun u : ℝ => MvPolynomial.eval (nc.Xℂ (Function.update y j u) z)
          (ofRealPoly (gradSq v))) =ᶠ[𝓝 (y j)]
          fun u => evalC nc A (Function.update y j u) z (cdotC z z) := by
        have hγ_cont : Continuous (fun u : ℝ => Function.update y j u) :=
          continuous_pi fun l => by
            by_cases hlj : l = j
            · subst hlj; simpa using continuous_id'
            · simpa [hlj] using continuous_const
        have hmem_ev : ∀ᶠ u in 𝓝 (y j), Function.update y j u ∈ nc.U₀ := by
          have h0 : Function.update y j (y j) ∈ nc.U₀ := by simpa [Function.update_eq_self] using hy
          exact hγ_cont.continuousAt.preimage_mem_nhds (nc.isOpen_U₀.mem_nhds h0)
        have hne_ev : ∀ᶠ u in 𝓝 (y j),
            evalAtC (Function.update y j u) z (detMetricPoly nc) ≠ 0 :=
          hΔ.continuousAt.eventually_ne (by simpa [Function.update_eq_self] using hΔ_ne)
        filter_upwards [hmem_ev, hne_ev] with u hu_mem hu_ne
        rw [evalAtC_detMetricPoly] at hu_ne
        exact (evalC_at_quad_eq_gradSq nc hr2 v hu_mem hu_ne).symm
      have hu := (h1.congr_of_eventuallyEq hev.symm).unique hC_at
      calc
        ∑ x : Fin n, ((nc.dσ j y x : ℂ) + ∑ i : Fin r, z i * (nc.dν j i y x : ℂ)) * gradG x
            = ∑ x : Fin n, gradG x *
                ((nc.dσ j y x : ℂ) + ∑ i : Fin r, z i * (nc.dν j i y x : ℂ)) :=
              Finset.sum_congr rfl fun x _ => mul_comm _ _
        _ = dyC j := hu
  have hpair := bilinear_pairing_identity nc hy hdet gradV gradG dzA dzC dyA dyC dsA dsC
    hgradV_rel hgradG_rel
  have hgradDir_eq : cdotC gradV gradG =
      MvPolynomial.eval (nc.Xℂ y z) (ofRealPoly (2 * infLap v)) := by
    rw [← gradDir_gradSq v]
    simp [cdotC, gradV, gradG, gradDir, ofRealPoly, map_sum, map_mul]
  have hcombA : combine hr dzA dyA = fun k => evalZS (gradZYPoly hr A k) y z (cdotC z z) := by
    ext k; simp only [combine, gradZYPoly]; split_ifs <;> rfl
  have hcombC : combine hr dzC dyC = fun k => evalC_gradZY nc A k y z (cdotC z z) := by
    ext k; simp only [combine, evalC_gradZY]; split_ifs <;> rfl
  have heulerA : evalZS (eulerZ A) y z (cdotC z z) = ∑ i : Fin r, z i * dzA i := by
    rw [eulerZ, evalZS_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [evalZS, evalAtC, dzA]
  have heulerC : evalC_eulerZ nc A y z (cdotC z z) = ∑ i : Fin r, z i * dzC i := rfl
  rw [evalJ, ← hcombA, ← hcombC, heulerA, heulerC, ← hgradDir_eq, ← hpair]

/-! ### Weighted Lower Bound, Leading Part, and `t ↓ 0` Scaling Limits -/

/-- Weighted lower bound on `U`: every `(j, b)` homogeneous component of `F` with
`b + β j < α` vanishes identically for all `y ∈ U`. -/
def HasWeightLowerBound {r m : ℕ} (α β : ℝ) (U : Set (Fin m → ℝ)) (F : PolyZS r m) : Prop :=
  ∀ j b : ℕ, (b : ℝ) + β * (j : ℝ) < α → ∀ y ∈ U,
    MvPolynomial.map (Pi.evalRingHom (fun _ => ℝ) y) ((F.coeff j).homogeneousComponent b) = 0

/-- Leading weighted part `F₀` retaining only `(j, b)` terms with `b + β j = α`. -/
def leadingPart {r m : ℕ} (α β : ℝ) (F : PolyZS r m) : PolyZS r m :=
  ∑ j ∈ F.support,
    Polynomial.C
      (∑ b ∈ Finset.range ((F.coeff j).totalDegree + 1),
        if (b : ℝ) + β * (j : ℝ) = α then (F.coeff j).homogeneousComponent b else 0) *
      Polynomial.X ^ j

/-- Scaled evaluation `t^(-α) F(y, t z, t^β s)` for `t > 0`. -/
def evalScaled {r m : ℕ} (α β : ℝ) (F : PolyZS r m) (t : ℝ)
    (y : Fin m → ℝ) (z : Fin r → ℂ) (s : ℂ) : ℂ :=
  ((t ^ (-α) : ℝ) : ℂ) * evalZS F y ((t : ℂ) • z) (((t ^ β : ℝ) : ℂ) * s)

lemma evalAtC_smul_homogeneous {r m : ℕ} {b : ℕ}
    {P : MvPolynomial (Fin r) ((Fin m → ℝ) → ℝ)} (hP : P.IsHomogeneous b)
    (y : Fin m → ℝ) (c : ℂ) (z : Fin r → ℂ) :
    evalAtC y (c • z) P = c ^ b * evalAtC y z P := by
  conv_lhs => rw [MvPolynomial.as_sum P]
  conv_rhs => rw [MvPolynomial.as_sum P]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_sum : d.sum (fun _ k => k) = b := by
    rw [← finsupp_weight_one_eq_sum]
    exact hP (MvPolynomial.mem_support_iff.mp hd)
  simp only [evalAtC, MvPolynomial.eval₂Hom_monomial, Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [Finsupp.prod_mul]
  have hpow : (d.prod fun _ k => c ^ k) = c ^ b := by
    rw [← hd_sum, Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
  rw [hpow]
  ring

lemma evalAtC_eq_zero_of_map_eq_zero {r m : ℕ}
    {P : MvPolynomial (Fin r) ((Fin m → ℝ) → ℝ)} {y : Fin m → ℝ}
    (h0 : MvPolynomial.map (Pi.evalRingHom (fun _ => ℝ) y) P = 0) (z : Fin r → ℂ) :
    evalAtC y z P = 0 := by
  have heq : evalAtC y z P =
      MvPolynomial.eval z (ofRealPoly (MvPolynomial.map (Pi.evalRingHom (fun _ => ℝ) y) P)) := by
    unfold evalAtC ofRealPoly
    rw [MvPolynomial.map_map, MvPolynomial.eval_map]
    rfl
  rw [heq, h0]
  simp [ofRealPoly]

lemma tendsto_rpow_pos_nhdsGT_zero {e : ℝ} (he : 0 < e) :
    Filter.Tendsto (fun t : ℝ => t ^ e) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have h : Filter.Tendsto (fun t : ℝ => t ^ e) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ e)) :=
    (Real.continuousAt_rpow_const 0 e (Or.inr (le_of_lt he))).tendsto.mono_left
      nhdsWithin_le_nhds
  rwa [Real.zero_rpow (ne_of_gt he)] at h

lemma tendsto_ofReal_rpow_pos {e : ℝ} (he : 0 < e) :
    Filter.Tendsto (fun t : ℝ => ((t ^ e : ℝ) : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
  have h : Filter.Tendsto (Complex.ofReal ∘ fun t : ℝ => t ^ e) (𝓝[>] (0 : ℝ)) (𝓝 (Complex.ofReal 0)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_rpow_pos_nhdsGT_zero he)
  simpa [Function.comp_def] using h

lemma tendsto_ofReal_id_nhdsGT_zero :
    Filter.Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
  have h : Filter.Tendsto (Complex.ofReal ∘ id) (𝓝[>] (0 : ℝ)) (𝓝 (Complex.ofReal 0)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_id.mono_left nhdsWithin_le_nhds)
  simpa [Function.comp_def] using h

/-- Core scaling limit theorem for any `PolyZS` with `HasWeightLowerBound α β U F`:
as `t ↓ 0` and `z_t → ξ`, `t^(-α) F(y, t z_t, t^β s) → F₀(y, ξ, s)`. -/
lemma hasWeightLowerBound_tendsto {r m : ℕ} {α β : ℝ} {U : Set (Fin m → ℝ)}
    {F : PolyZS r m} (hF : HasWeightLowerBound α β U F)
    {y : Fin m → ℝ} (hy : y ∈ U) {ξ : Fin r → ℂ} {z_t : ℝ → Fin r → ℂ}
    (hz : Filter.Tendsto z_t (𝓝[>] (0 : ℝ)) (𝓝 ξ)) (s : ℂ) :
    Filter.Tendsto (fun t => evalScaled α β F t y (z_t t) s) (𝓝[>] (0 : ℝ))
      (𝓝 (evalZS (leadingPart α β F) y ξ s)) := by
  classical
  have hlead_eq : evalZS (leadingPart α β F) y ξ s =
      ∑ j ∈ F.support,
        (∑ b ∈ Finset.range ((F.coeff j).totalDegree + 1),
          if (b : ℝ) + β * (j : ℝ) = α then
            evalAtC y ξ ((F.coeff j).homogeneousComponent b) * s ^ j
          else 0) := by
    rw [leadingPart, evalZS_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [evalZS_mul, evalZS_C, map_sum, Finset.sum_mul]
    have hXpow : evalZS (Polynomial.X ^ j : PolyZS r m) y ξ s = s ^ j := by
      simp [evalZS]
    rw [hXpow]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  rw [hlead_eq]
  have hterm : ∀ j ∈ F.support, ∀ b ∈ Finset.range ((F.coeff j).totalDegree + 1),
      Filter.Tendsto
        (fun t : ℝ => ((t ^ ((b : ℝ) + β * (j : ℝ) - α) : ℝ) : ℂ) *
          (evalAtC y (z_t t) ((F.coeff j).homogeneousComponent b) * s ^ j))
        (𝓝[>] (0 : ℝ))
        (𝓝 (if (b : ℝ) + β * (j : ℝ) = α then
              evalAtC y ξ ((F.coeff j).homogeneousComponent b) * s ^ j
            else 0)) := by
    intro j _ b _
    rcases lt_trichotomy ((b : ℝ) + β * (j : ℝ)) α with hlt | heq | hgt
    · have hne : (b : ℝ) + β * (j : ℝ) ≠ α := ne_of_lt hlt
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
      have h0 : ∀ t : ℝ, evalAtC y (z_t t) ((F.coeff j).homogeneousComponent b) = 0 := fun t =>
        evalAtC_eq_zero_of_map_eq_zero (hF j b hlt y hy) (z_t t)
      simp only [h0, zero_mul, mul_zero]
      exact tendsto_const_nhds
    · simp only [heq, ↓reduceIte]
      have hcont : Filter.Tendsto
          (fun t => evalAtC y (z_t t) ((F.coeff j).homogeneousComponent b) * s ^ j)
          (𝓝[>] (0 : ℝ))
          (𝓝 (evalAtC y ξ ((F.coeff j).homogeneousComponent b) * s ^ j)) :=
        ((continuous_evalAtC _ y).continuousAt.tendsto.comp hz).mul_const (s ^ j)
      refine hcont.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      rw [sub_self, Real.rpow_zero, Complex.ofReal_one, one_mul]
    · have hne : (b : ℝ) + β * (j : ℝ) ≠ α := ne_of_gt hgt
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
      have hpow := tendsto_ofReal_rpow_pos (sub_pos.mpr hgt)
      have hcont : Filter.Tendsto
          (fun t => evalAtC y (z_t t) ((F.coeff j).homogeneousComponent b) * s ^ j)
          (𝓝[>] (0 : ℝ))
          (𝓝 (evalAtC y ξ ((F.coeff j).homogeneousComponent b) * s ^ j)) :=
        ((continuous_evalAtC _ y).continuousAt.tendsto.comp hz).mul_const (s ^ j)
      simpa using hpow.mul hcont
  have hsum := tendsto_finset_sum' F.support fun j hj =>
    tendsto_finset_sum' (Finset.range ((F.coeff j).totalDegree + 1)) fun b hb => hterm j hj b hb
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  unfold evalScaled
  have hF_eval : evalZS F y ((t : ℂ) • z_t t) (((t ^ β : ℝ) : ℂ) * s) =
      ∑ j ∈ F.support,
        (∑ b ∈ Finset.range ((F.coeff j).totalDegree + 1),
          ((t ^ (b : ℝ) : ℝ) : ℂ) * evalAtC y (z_t t) ((F.coeff j).homogeneousComponent b)) *
        (((t ^ (β * (j : ℝ)) : ℝ) : ℂ) * s ^ j) := by
    rw [evalZS, Polynomial.eval_map, Polynomial.eval₂_eq_sum]
    change ∑ j ∈ F.support, evalAtC y ((t : ℂ) • z_t t) (F.coeff j) *
        ((((t ^ β : ℝ) : ℂ) * s) ^ j) = _
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    · conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent (F.coeff j)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [evalAtC_smul_homogeneous (MvPolynomial.homogeneousComponent_isHomogeneous b (F.coeff j))]
      rw [← Complex.ofReal_pow, Real.rpow_natCast]
    · rw [mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast (t ^ β) j, ← Real.rpow_mul (le_of_lt ht)]
  rw [hF_eval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hrpow : t ^ (-α) * t ^ (b : ℝ) * t ^ (β * (j : ℝ)) = t ^ ((b : ℝ) + β * (j : ℝ) - α) := by
    rw [← Real.rpow_add ht, ← Real.rpow_add ht]
    congr 1; ring
  have hC : ((t ^ (-α) : ℝ) : ℂ) * ((t ^ (b : ℝ) : ℝ) : ℂ) * ((t ^ (β * (j : ℝ)) : ℝ) : ℂ) =
      ((t ^ ((b : ℝ) + β * (j : ℝ) - α) : ℝ) : ℂ) := by
    exact_mod_cast hrpow
  calc
    ((t ^ ((b : ℝ) + β * (j : ℝ) - α) : ℝ) : ℂ) *
        (evalAtC y (z_t t) ((F.coeff j).homogeneousComponent b) * s ^ j)
        = (((t ^ (-α) : ℝ) : ℂ) * ((t ^ (b : ℝ) : ℝ) : ℂ) * ((t ^ (β * (j : ℝ)) : ℝ) : ℂ)) *
            (evalAtC y (z_t t) ((F.coeff j).homogeneousComponent b) * s ^ j) := by rw [hC]
    _ = ((t ^ (-α) : ℝ) : ℂ) *
          (((t ^ (b : ℝ) : ℝ) : ℂ) * evalAtC y (z_t t) ((F.coeff j).homogeneousComponent b) *
            (((t ^ (β * (j : ℝ)) : ℝ) : ℂ) * s ^ j)) := by ring

lemma hasWeightLowerBound_iff {r m : ℕ} (α β : ℝ) (U : Set (Fin m → ℝ)) (F : PolyZS r m) :
    HasWeightLowerBound α β U F ↔
      ∀ (j : ℕ) (d : Fin r →₀ ℕ),
        ((d.sum fun _ k => k : ℕ) : ℝ) + β * (j : ℝ) < α → ∀ y ∈ U, (F.coeff j).coeff d y = 0 := by
  constructor
  · intro hF j d hlt y hy
    have h0 := hF j (d.sum fun _ k => k) hlt y hy
    have hc := congr_arg (fun q : MvPolynomial (Fin r) ℝ => q.coeff d) h0
    simp only [MvPolynomial.coeff_map, Pi.evalRingHom_apply, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply, MvPolynomial.coeff_homogeneousComponent, finsupp_degree_eq_sum,
      ↓reduceIte] at hc
    exact hc
  · intro h j b hlt y hy
    ext d
    simp only [MvPolynomial.coeff_map, Pi.evalRingHom_apply, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply, MvPolynomial.coeff_homogeneousComponent, finsupp_degree_eq_sum]
    by_cases hd : d.sum (fun _ k => k) = b
    · simp only [hd, ↓reduceIte]; subst hd; exact h j d hlt y hy
    · simp only [hd, ↓reduceIte, Pi.zero_apply]

lemma coeff_coeff_leadingPart {r m : ℕ} (α β : ℝ) (F : PolyZS r m) (j : ℕ) (d : Fin r →₀ ℕ) :
    ((leadingPart α β F).coeff j).coeff d =
      if ((d.sum fun _ k => k : ℕ) : ℝ) + β * (j : ℝ) = α then (F.coeff j).coeff d else 0 := by
  unfold leadingPart
  rw [poly_sum_coeff]
  by_cases hj : j ∈ F.support
  · rw [Finset.sum_eq_single j]
    · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one,
        MvPolynomial.coeff_sum]
      by_cases hmem : d.sum (fun _ k => k) ∈ Finset.range ((F.coeff j).totalDegree + 1)
      · rw [Finset.sum_eq_single (d.sum fun _ k => k)]
        · split_ifs with heq
          · simp only [MvPolynomial.coeff_homogeneousComponent, finsupp_degree_eq_sum, ↓reduceIte]
          · simp
        · intro b _ hbd
          split_ifs with heq
          · rw [MvPolynomial.coeff_homogeneousComponent, finsupp_degree_eq_sum,
              ite_eq_right_iff.mpr (fun h => absurd h.symm hbd)]
          · simp
        · intro h; exact absurd hmem h
      · have h0 : (F.coeff j).coeff d = 0 := by
          by_contra hne
          have hle : d.sum (fun _ k => k) ≤ (F.coeff j).totalDegree :=
            MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
          exact hmem (Finset.mem_range.mpr (by omega))
        rw [h0, ite_self]
        refine Finset.sum_eq_zero fun b hb => ?_
        split_ifs with heq
        · rw [MvPolynomial.coeff_homogeneousComponent]
          split_ifs with hdb
          · exact h0
          · rfl
        · simp
    · intro k _ hkj
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr (fun h => absurd h.symm hkj), mul_zero]
    · intro h; exact absurd hj h
  · have h0 : F.coeff j = 0 := Polynomial.notMem_support_iff.mp hj
    rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, ite_self]
    have hsum0 : (∑ k ∈ F.support,
        (Polynomial.C
          (∑ b ∈ Finset.range ((F.coeff k).totalDegree + 1),
            if (b : ℝ) + β * (k : ℝ) = α then (F.coeff k).homogeneousComponent b else 0) *
          Polynomial.X ^ k).coeff j) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkj : k ≠ j := fun h => hj (h ▸ hk)
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr (fun h => absurd h.symm hkj), mul_zero]
    rw [hsum0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

lemma coeff_coeff_dY {r m : ℕ} (p : Fin m) (F : PolyZS r m) (j : ℕ) (d : Fin r →₀ ℕ) :
    ((dY p F).coeff j).coeff d = pderivY p (fun y => (F.coeff j).coeff d y) := by
  have hdY_coeff : (dY p F).coeff j = dYPoly p (F.coeff j) := by
    rw [dY, poly_sum_coeff]
    by_cases hj : j ∈ F.support
    · rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hkj]
      · intro h; exact absurd hj h
    · have h0 : F.coeff j = 0 := Polynomial.notMem_support_iff.mp hj
      rw [h0, dYPoly, MvPolynomial.support_zero, Finset.sum_empty]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkj : k ≠ j := fun h => hj (h ▸ hk)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hkj]
  rw [hdY_coeff, dYPoly, MvPolynomial.coeff_sum]
  by_cases hd : d ∈ (F.coeff j).support
  · rw [Finset.sum_eq_single d]
    · simp
    · intro x _ hxd; simp [MvPolynomial.coeff_monomial, hxd]
    · intro h; exact absurd hd h
  · have h0 : (F.coeff j).coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd
    have hp0 : pderivY p (fun y => (F.coeff j).coeff d y) = 0 := by
      funext y
      simp only [h0, Pi.zero_apply, pderivY, fderiv_const_apply, zero_apply]
    rw [hp0]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hxd : x ≠ d := fun h => hd (h ▸ hx)
    simp [MvPolynomial.coeff_monomial, hxd]

lemma coeff_coeff_dZ {r m : ℕ} (i : Fin r) (F : PolyZS r m) (j : ℕ) (d : Fin r →₀ ℕ) :
    ((dZ i F).coeff j).coeff d =
      (F.coeff j).coeff (d + Finsupp.single i 1) * ((d i + 1 : ℕ) : (Fin m → ℝ) → ℝ) := by
  have hdZ_coeff : (dZ i F).coeff j = MvPolynomial.pderiv i (F.coeff j) := by
    rw [dZ, poly_sum_coeff]
    by_cases hj : j ∈ F.support
    · rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hkj]
      · intro h; exact absurd hj h
    · have h0 : F.coeff j = 0 := Polynomial.notMem_support_iff.mp hj
      rw [h0, map_zero]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkj : k ≠ j := fun h => hj (h ▸ hk)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hkj]
  rw [hdZ_coeff, MvPolynomial.coeff_pderiv, Nat.cast_add, Nat.cast_one]

lemma coeff_coeff_dS {r m : ℕ} (F : PolyZS r m) (j : ℕ) (d : Fin r →₀ ℕ) :
    ((dS F).coeff j).coeff d =
      (F.coeff (j + 1)).coeff d * ((j + 1 : ℕ) : (Fin m → ℝ) → ℝ) := by
  rw [dS, Polynomial.coeff_derivative]
  have hnat : ((j : MvPolynomial (Fin r) ((Fin m → ℝ) → ℝ)) + 1) =
      MvPolynomial.C ((j + 1 : ℕ) : (Fin m → ℝ) → ℝ) := by
    rw [← MvPolynomial.C_eq_natCast, Nat.cast_add, Nat.cast_one, map_add, map_one]
  rw [hnat, mul_comm, MvPolynomial.coeff_C_mul, mul_comm]

lemma coeff_coeff_eulerZ {r m : ℕ} (F : PolyZS r m) (j : ℕ) (d : Fin r →₀ ℕ) :
    ((eulerZ F).coeff j).coeff d =
      (F.coeff j).coeff d * ((d.sum fun _ k => k : ℕ) : (Fin m → ℝ) → ℝ) := by
  rw [eulerZ, poly_sum_coeff, MvPolynomial.coeff_sum]
  have hterm : ∀ i : Fin r,
      ((Polynomial.C (MvPolynomial.X i) * dZ i F).coeff j).coeff d =
        (F.coeff j).coeff d * ((d i : ℕ) : (Fin m → ℝ) → ℝ) := by
    intro i
    rw [Polynomial.coeff_C_mul, MvPolynomial.coeff_X_mul']
    split_ifs with hdi
    · rw [coeff_coeff_dZ]
      have hdi_pos : 0 < d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hdi)
      have hadd : d - Finsupp.single i 1 + Finsupp.single i 1 = d := by
        ext k
        by_cases hk : k = i
        · subst hk; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        · simp [Finsupp.single_eq_of_ne hk]
      have hval : (d - Finsupp.single i 1 : Fin r →₀ ℕ) i + 1 = d i := by
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      rw [hadd, hval]
    · have h0 : d i = 0 := Finsupp.notMem_support_iff.mp hdi
      simp [h0]
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  rw [Finsupp.sum]
  have hsub : ∑ i ∈ d.support, d i = ∑ i : Fin r, d i :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi
  rw [hsub, Nat.cast_sum]

lemma hasWeightLowerBound_dY {r m : ℕ} {α β : ℝ} {U : Set (Fin m → ℝ)} (hU : IsOpen U)
    {F : PolyZS r m} (hF : HasWeightLowerBound α β U F) (p : Fin m) :
    HasWeightLowerBound α β U (dY p F) ∧ leadingPart α β (dY p F) = dY p (leadingPart α β F) := by
  rw [hasWeightLowerBound_iff] at hF ⊢
  constructor
  · intro j d hlt y hy
    rw [coeff_coeff_dY]
    exact pderivY_eq_zero_of_const hU (c := (0 : ℝ)) (hF j d hlt) hy p
  · ext j d
    rw [coeff_coeff_leadingPart, coeff_coeff_dY, coeff_coeff_dY, coeff_coeff_leadingPart]
    split_ifs with heq
    · rfl
    · simp [pderivY, fderiv_const_apply]

lemma hasWeightLowerBound_dZ {r m : ℕ} {α β : ℝ} {U : Set (Fin m → ℝ)}
    {F : PolyZS r m} (hF : HasWeightLowerBound α β U F) (i : Fin r) :
    HasWeightLowerBound (α - 1) β U (dZ i F) ∧
      leadingPart (α - 1) β (dZ i F) = dZ i (leadingPart α β F) := by
  have hsum_add : ∀ d : Fin r →₀ ℕ,
      (d + Finsupp.single i 1).sum (fun _ k => k) = d.sum (fun _ k => k) + 1 := by
    intro d
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  rw [hasWeightLowerBound_iff] at hF ⊢
  constructor
  · intro j d hlt y hy
    rw [coeff_coeff_dZ]
    have hlt' : (((d + Finsupp.single i 1).sum fun _ k => k : ℕ) : ℝ) + β * (j : ℝ) < α := by
      rw [hsum_add, Nat.cast_add, Nat.cast_one]; linarith
    simp [hF j (d + Finsupp.single i 1) hlt' y hy]
  · ext j d
    rw [coeff_coeff_leadingPart, coeff_coeff_dZ, coeff_coeff_dZ, coeff_coeff_leadingPart]
    have hiff : ((d.sum fun _ k => k : ℕ) : ℝ) + β * (j : ℝ) = α - 1 ↔
        (((d + Finsupp.single i 1).sum fun _ k => k : ℕ) : ℝ) + β * (j : ℝ) = α := by
      rw [hsum_add, Nat.cast_add, Nat.cast_one]; constructor <;> intro h <;> linarith
    by_cases h1 : ((d.sum fun _ k => k : ℕ) : ℝ) + β * (j : ℝ) = α - 1
    · have h2 := hiff.mp h1; simp only [h1, h2, ↓reduceIte]
    · have h2 : ¬ (((d + Finsupp.single i 1).sum fun _ k => k : ℕ) : ℝ) + β * (j : ℝ) = α :=
        fun h => h1 (hiff.mpr h)
      simp only [h1, h2, ↓reduceIte, zero_mul]

lemma hasWeightLowerBound_dS {r m : ℕ} {α β : ℝ} {U : Set (Fin m → ℝ)}
    {F : PolyZS r m} (hF : HasWeightLowerBound α β U F) :
    HasWeightLowerBound (α - β) β U (dS F) ∧
      leadingPart (α - β) β (dS F) = dS (leadingPart α β F) := by
  rw [hasWeightLowerBound_iff] at hF ⊢
  constructor
  · intro j d hlt y hy
    rw [coeff_coeff_dS]
    have hlt' : ((d.sum fun _ k => k : ℕ) : ℝ) + β * ((j + 1 : ℕ) : ℝ) < α := by
      rw [Nat.cast_add, Nat.cast_one]; linarith
    simp [hF (j + 1) d hlt' y hy]
  · ext j d
    rw [coeff_coeff_leadingPart, coeff_coeff_dS, coeff_coeff_dS, coeff_coeff_leadingPart]
    have hiff : ((d.sum fun _ k => k : ℕ) : ℝ) + β * (j : ℝ) = α - β ↔
        ((d.sum fun _ k => k : ℕ) : ℝ) + β * ((j + 1 : ℕ) : ℝ) = α := by
      rw [Nat.cast_add, Nat.cast_one]; constructor <;> intro h <;> linarith
    by_cases h1 : ((d.sum fun _ k => k : ℕ) : ℝ) + β * (j : ℝ) = α - β
    · have h2 := hiff.mp h1; simp only [h1, h2, ↓reduceIte]
    · have h2 : ¬ ((d.sum fun _ k => k : ℕ) : ℝ) + β * ((j + 1 : ℕ) : ℝ) = α :=
        fun h => h1 (hiff.mpr h)
      simp only [h1, h2, ↓reduceIte, zero_mul]

lemma hasWeightLowerBound_eulerZ {r m : ℕ} {α β : ℝ} {U : Set (Fin m → ℝ)}
    {F : PolyZS r m} (hF : HasWeightLowerBound α β U F) :
    HasWeightLowerBound α β U (eulerZ F) ∧
      leadingPart α β (eulerZ F) = eulerZ (leadingPart α β F) := by
  rw [hasWeightLowerBound_iff] at hF ⊢
  constructor
  · intro j d hlt y hy
    rw [coeff_coeff_eulerZ]
    simp [hF j d hlt y hy]
  · ext j d
    rw [coeff_coeff_leadingPart, coeff_coeff_eulerZ, coeff_coeff_eulerZ, coeff_coeff_leadingPart]
    split_ifs
    · rfl
    · simp

/-- Weighted Euler identity on `leadingPart α β F`:
`E F₀ + β s (F₀)_s = α F₀` at every `(y, z, s)`. -/
lemma evalZS_weighted_euler_leadingPart {r m : ℕ} (α β : ℝ) (F : PolyZS r m)
    (y : Fin m → ℝ) (z : Fin r → ℂ) (s : ℂ) :
    evalZS (eulerZ (leadingPart α β F)) y z s +
      (β : ℂ) * s * evalZS (dS (leadingPart α β F)) y z s =
      (α : ℂ) * evalZS (leadingPart α β F) y z s := by
  set F₀ := leadingPart α β F
  have h1 : evalZS (eulerZ F₀) y z s =
      ∑ j ∈ F₀.support, (∑ d ∈ (F₀.coeff j).support,
        (((F₀.coeff j).coeff d y : ℝ) : ℂ) * ((d.sum fun _ k => k : ℕ) : ℂ) *
          d.prod (fun i k => z i ^ k)) * s ^ j := by
    have hsupp : (eulerZ F₀).support ⊆ F₀.support := by
      intro j hj
      rw [Polynomial.mem_support_iff] at hj ⊢
      intro h0
      apply hj
      ext d
      rw [coeff_coeff_eulerZ, h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, zero_mul]
    rw [evalZS, Polynomial.eval_map, Polynomial.eval₂_eq_sum]
    change ∑ j ∈ (eulerZ F₀).support, evalAtC y z ((eulerZ F₀).coeff j) * s ^ j = _
    rw [Finset.sum_subset hsupp (fun j _ hj => by
      have h0 := Polynomial.notMem_support_iff.mp hj; simp [h0])]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have hd_sub : ((eulerZ F₀).coeff j).support ⊆ (F₀.coeff j).support := by
      intro d hd
      rw [MvPolynomial.mem_support_iff] at hd ⊢
      rw [coeff_coeff_eulerZ] at hd
      intro h0; exact hd (by rw [h0, zero_mul])
    conv_lhs => rw [MvPolynomial.as_sum ((eulerZ F₀).coeff j)]
    rw [map_sum, Finset.sum_subset hd_sub (fun d _ hd => by
      have h0 := MvPolynomial.notMem_support_iff.mp hd; simp [h0])]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [evalAtC, MvPolynomial.eval₂Hom_monomial, RingHom.comp_apply, Pi.evalRingHom_apply,
      Complex.ofRealHom_eq_coe, coeff_coeff_eulerZ, Pi.mul_apply, Pi.natCast_apply,
      Complex.ofReal_mul, Complex.ofReal_natCast]
  have h2 : (β : ℂ) * s * evalZS (dS F₀) y z s =
      ∑ j ∈ F₀.support, (∑ d ∈ (F₀.coeff j).support,
        (((F₀.coeff j).coeff d y : ℝ) : ℂ) * ((β : ℂ) * (j : ℂ)) *
          d.prod (fun i k => z i ^ k)) * s ^ j := by
    rw [evalZS, dS, ← Polynomial.derivative_map]
    have hmap : F₀.map (evalAtC y z) =
        ∑ j ∈ F₀.support, Polynomial.monomial j (evalAtC y z (F₀.coeff j)) := by
      conv_lhs => rw [F₀.as_sum_support]
      rw [Polynomial.map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Polynomial.map_monomial]
    rw [hmap, map_sum, poly_eval_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Polynomial.derivative_monomial, Polynomial.eval_monomial]
    conv_lhs => rw [MvPolynomial.as_sum (F₀.coeff j)]
    rw [map_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [evalAtC, MvPolynomial.eval₂Hom_monomial, RingHom.comp_apply, Pi.evalRingHom_apply,
      Complex.ofRealHom_eq_coe]
    cases j with
    | zero => simp
    | succ j =>
        simp only [Nat.add_sub_cancel, pow_succ]
        ring
  have h3 : (α : ℂ) * evalZS F₀ y z s =
      ∑ j ∈ F₀.support, (∑ d ∈ (F₀.coeff j).support,
        (((F₀.coeff j).coeff d y : ℝ) : ℂ) * (α : ℂ) *
          d.prod (fun i k => z i ^ k)) * s ^ j := by
    rw [evalZS, Polynomial.eval_map, Polynomial.eval₂_eq_sum]
    change (α : ℂ) * ∑ j ∈ F₀.support, evalAtC y z (F₀.coeff j) * s ^ j = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [MvPolynomial.as_sum (F₀.coeff j)]
    rw [map_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [evalAtC, MvPolynomial.eval₂Hom_monomial, RingHom.comp_apply, Pi.evalRingHom_apply,
      Complex.ofRealHom_eq_coe]
    ring
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← add_mul, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun d hd => ?_
  have hne : (F₀.coeff j).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  have hwt : ((d.sum fun _ k => k : ℕ) : ℝ) + β * (j : ℝ) = α := by
    by_contra hneq
    apply hne
    rw [show F₀ = leadingPart α β F from rfl, coeff_coeff_leadingPart,
      ite_eq_right_iff.mpr (fun h => absurd h hneq)]
  have hwtC : ((d.sum fun _ k => k : ℕ) : ℂ) + (β : ℂ) * (j : ℂ) = (α : ℂ) := by
    have h := congr_arg Complex.ofReal hwt
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast] at h
    exact h
  calc
    (((F₀.coeff j).coeff d y : ℝ) : ℂ) * ((d.sum fun _ k => k : ℕ) : ℂ) *
          d.prod (fun i k => z i ^ k) +
        (((F₀.coeff j).coeff d y : ℝ) : ℂ) * ((β : ℂ) * (j : ℂ)) *
          d.prod (fun i k => z i ^ k)
        = (((F₀.coeff j).coeff d y : ℝ) : ℂ) *
            (((d.sum fun _ k => k : ℕ) : ℂ) + (β : ℂ) * (j : ℂ)) *
            d.prod (fun i k => z i ^ k) := by ring
    _ = (((F₀.coeff j).coeff d y : ℝ) : ℂ) * (α : ℂ) * d.prod (fun i k => z i ^ k) := by
          rw [hwtC]

/-! ### Leibniz Rules for `evalZS (dS/dZ/dY)` via `HasDerivAt.unique` -/

lemma evalZS_dS_add {r m : ℕ} (F G : PolyZS r m) (y : Fin m → ℝ) (z : Fin r → ℂ) (s : ℂ) :
    evalZS (dS (F + G)) y z s = evalZS (dS F) y z s + evalZS (dS G) y z s := by
  simp [dS, evalZS]

lemma evalZS_dS_mul {r m : ℕ} (F G : PolyZS r m) (y : Fin m → ℝ) (z : Fin r → ℂ) (s : ℂ) :
    evalZS (dS (F * G)) y z s =
      evalZS (dS F) y z s * evalZS G y z s + evalZS F y z s * evalZS (dS G) y z s := by
  simp [dS, evalZS]

lemma evalZS_dS_C {r m : ℕ} (P : MvPolynomial (Fin r) ((Fin m → ℝ) → ℝ))
    (y : Fin m → ℝ) (z : Fin r → ℂ) (s : ℂ) :
    evalZS (dS (Polynomial.C P)) y z s = 0 := by
  simp [dS, evalZS]

lemma evalZS_dS_X {r m : ℕ} (y : Fin m → ℝ) (z : Fin r → ℂ) (s : ℂ) :
    evalZS (dS (Polynomial.X : PolyZS r m)) y z s = 1 := by
  simp [dS, evalZS]

lemma evalZS_dS_sum {r m : ℕ} {ι : Type*} (t : Finset ι) (f : ι → PolyZS r m)
    (y : Fin m → ℝ) (z : Fin r → ℂ) (s : ℂ) :
    evalZS (dS (∑ i ∈ t, f i)) y z s = ∑ i ∈ t, evalZS (dS (f i)) y z s := by
  simp [dS, map_sum, evalZS_sum]

lemma evalZS_dZ_add {r m : ℕ} (i : Fin r) (F G : PolyZS r m) (y : Fin m → ℝ) (z : Fin r → ℂ) (s : ℂ) :
    evalZS (dZ i (F + G)) y z s = evalZS (dZ i F) y z s + evalZS (dZ i G) y z s := by
  have h1 := hasDerivAt_evalZS_z (F + G) y z s i
  have h2 := (hasDerivAt_evalZS_z F y z s i).add (hasDerivAt_evalZS_z G y z s i)
  exact h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by simp [evalZS_add]))

lemma evalZS_dZ_mul {r m : ℕ} (i : Fin r) (F G : PolyZS r m) (y : Fin m → ℝ) (z : Fin r → ℂ) (s : ℂ) :
    evalZS (dZ i (F * G)) y z s =
      evalZS (dZ i F) y z s * evalZS G y z s + evalZS F y z s * evalZS (dZ i G) y z s := by
  have h1 := hasDerivAt_evalZS_z (F * G) y z s i
  have h2 := (hasDerivAt_evalZS_z F y z s i).mul (hasDerivAt_evalZS_z G y z s i)
  have h3 : HasDerivAt (fun w => evalZS (F * G) y (Function.update z i w) s)
      (evalZS (dZ i F) y z s * evalZS G y z s + evalZS F y z s * evalZS (dZ i G) y z s) (z i) := by
    convert h2 using 1
    · funext w; simp [evalZS_mul]
    · simp [Function.update_eq_self]
  exact h1.unique h3

lemma evalZS_dZ_C {r m : ℕ} (i : Fin r) (P : MvPolynomial (Fin r) ((Fin m → ℝ) → ℝ))
    (y : Fin m → ℝ) (z : Fin r → ℂ) (s : ℂ) :
    evalZS (dZ i (Polynomial.C P)) y z s = evalAtC y z (MvPolynomial.pderiv i P) := by
  have h1 := hasDerivAt_evalZS_z (Polynomial.C P) y z s i
  have h2 := hasDerivAt_evalAtC_z P y z i
  exact h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by simp [evalZS_C]))

lemma evalZS_dZ_X {r m : ℕ} (i : Fin r) (y : Fin m → ℝ) (z : Fin r → ℂ) (s : ℂ) :
    evalZS (dZ i (Polynomial.X : PolyZS r m)) y z s = 0 := by
  have h1 := hasDerivAt_evalZS_z (Polynomial.X : PolyZS r m) y z s i
  have h2 := hasDerivAt_const (z i) s
  exact h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by simp [evalZS_X]))

lemma evalZS_dZ_sum {r m : ℕ} {ι : Type*} (t : Finset ι) (i : Fin r) (f : ι → PolyZS r m)
    (y : Fin m → ℝ) (z : Fin r → ℂ) (s : ℂ) :
    evalZS (dZ i (∑ k ∈ t, f k)) y z s = ∑ k ∈ t, evalZS (dZ i (f k)) y z s := by
  classical
  induction t using Finset.induction with
  | empty =>
      have h1 := hasDerivAt_evalZS_z (0 : PolyZS r m) y z s i
      have h2 := hasDerivAt_const (z i) (0 : ℂ)
      simpa using h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by simp [evalZS]))
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, evalZS_dZ_add, ih]

lemma evalZS_dY_add {r m : ℕ} {U : Set (Fin m → ℝ)} (hU : IsOpen U) (p : Fin m)
    {F G : PolyZS r m} (hF : SmoothPolyZSOn U F) (hG : SmoothPolyZSOn U G)
    {y : Fin m → ℝ} (hy : y ∈ U) (z : Fin r → ℂ) (s : ℂ) :
    evalZS (dY p (F + G)) y z s = evalZS (dY p F) y z s + evalZS (dY p G) y z s := by
  have h1 := hasDerivAt_evalZS_y hU (smoothPolyZSOn_add hF hG) hy z s p
  have h2 := (hasDerivAt_evalZS_y hU hF hy z s p).add (hasDerivAt_evalZS_y hU hG hy z s p)
  exact h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by simp [evalZS_add]))

lemma evalZS_dY_mul {r m : ℕ} {U : Set (Fin m → ℝ)} (hU : IsOpen U) (p : Fin m)
    {F G : PolyZS r m} (hF : SmoothPolyZSOn U F) (hG : SmoothPolyZSOn U G)
    {y : Fin m → ℝ} (hy : y ∈ U) (z : Fin r → ℂ) (s : ℂ) :
    evalZS (dY p (F * G)) y z s =
      evalZS (dY p F) y z s * evalZS G y z s + evalZS F y z s * evalZS (dY p G) y z s := by
  have h1 := hasDerivAt_evalZS_y hU (smoothPolyZSOn_mul hF hG) hy z s p
  have h2 := (hasDerivAt_evalZS_y hU hF hy z s p).mul (hasDerivAt_evalZS_y hU hG hy z s p)
  have h3 : HasDerivAt (fun u => evalZS (F * G) (Function.update y p u) z s)
      (evalZS (dY p F) y z s * evalZS G y z s + evalZS F y z s * evalZS (dY p G) y z s) (y p) := by
    convert h2 using 1
    · funext u; simp [evalZS_mul]
    · simp [Function.update_eq_self]
  exact h1.unique h3

lemma evalZS_dY_C {r m : ℕ} {U : Set (Fin m → ℝ)} (hU : IsOpen U) (p : Fin m)
    {P : MvPolynomial (Fin r) ((Fin m → ℝ) → ℝ)} (hP : SmoothPolyOn U P)
    {y : Fin m → ℝ} (hy : y ∈ U) (z : Fin r → ℂ) (s : ℂ) :
    evalZS (dY p (Polynomial.C P)) y z s = evalAtC y z (dYPoly p P) := by
  have h1 := hasDerivAt_evalZS_y hU (smoothPolyZSOn_C hP) hy z s p
  have h2 := hasDerivAt_evalAtC_y hU hP hy z p
  exact h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by simp [evalZS_C]))

lemma evalZS_dY_X {r m : ℕ} {U : Set (Fin m → ℝ)} (hU : IsOpen U) (p : Fin m)
    {y : Fin m → ℝ} (hy : y ∈ U) (z : Fin r → ℂ) (s : ℂ) :
    evalZS (dY p (Polynomial.X : PolyZS r m)) y z s = 0 := by
  have h1 := hasDerivAt_evalZS_y hU smoothPolyZSOn_X hy z s p
  have h2 := hasDerivAt_const (y p) s
  exact h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by simp [evalZS_X]))

lemma evalZS_dY_sum {r m : ℕ} {U : Set (Fin m → ℝ)} (hU : IsOpen U) {ι : Type*} (t : Finset ι)
    (p : Fin m) (f : ι → PolyZS r m) (hf : ∀ k ∈ t, SmoothPolyZSOn U (f k))
    {y : Fin m → ℝ} (hy : y ∈ U) (z : Fin r → ℂ) (s : ℂ) :
    evalZS (dY p (∑ k ∈ t, f k)) y z s = ∑ k ∈ t, evalZS (dY p (f k)) y z s := by
  classical
  induction t using Finset.induction with
  | empty =>
      have h1 := hasDerivAt_evalZS_y hU smoothPolyZSOn_zero hy z s p
      have h2 := hasDerivAt_const (y p) (0 : ℂ)
      simpa using h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by simp [evalZS]))
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        evalZS_dY_add hU p (hf a (Finset.mem_insert_self a t))
          (smoothPolyZSOn_sum t f fun k hk => hf k (Finset.mem_insert_of_mem hk)) hy,
        ih fun k hk => hf k (Finset.mem_insert_of_mem hk)]

/-- Helper: shifting scaling exponent downwards by a positive amount sends `evalScaled` to `0`. -/
lemma tendsto_evalScaled_shift {r m : ℕ} {α α' β : ℝ} (hα : α' < α)
    {F : PolyZS r m} {y : Fin m → ℝ} {z_t : ℝ → Fin r → ℂ} {s L : ℂ}
    (hlim : Filter.Tendsto (fun t => evalScaled α β F t y (z_t t) s) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    Filter.Tendsto (fun t => evalScaled α' β F t y (z_t t) s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hpow := tendsto_ofReal_rpow_pos (sub_pos.mpr hα)
  have hprod : Filter.Tendsto
      (fun t => ((t ^ (α - α') : ℝ) : ℂ) * evalScaled α β F t y (z_t t) s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hpow.mul hlim
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  unfold evalScaled
  rw [← mul_assoc]
  congr 1
  have hrpow : t ^ (α - α') * t ^ (-α) = t ^ (-α') := by
    rw [← Real.rpow_add ht]; congr 1; ring
  exact_mod_cast hrpow

/-- Helper: univariate polynomial degree bound when substituting degree `≤ 1` polynomials into
an `MvPolynomial`. -/
lemma natDegree_eval₂Hom_linear {n : ℕ} (f : ℝ →+* ℂ) (g : Fin n → Polynomial ℂ)
    (hg : ∀ p : Fin n, (g p).natDegree ≤ 1) (K : MvPolynomial (Fin n) ℝ) :
    (MvPolynomial.eval₂Hom (Polynomial.C.comp f) g K).natDegree ≤ K.totalDegree := by
  conv_lhs => rw [MvPolynomial.as_sum K]
  rw [map_sum]
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun d hd => ?_⟩
  dsimp only [Function.comp_apply]
  rw [MvPolynomial.eval₂Hom_monomial, RingHom.comp_apply]
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  have hprod : (d.prod fun p k => g p ^ k).natDegree ≤ d.sum fun _ k => k := by
    rw [Finsupp.prod, Finsupp.sum]
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    refine Finset.sum_le_sum fun p _ => ?_
    exact le_trans Polynomial.natDegree_pow_le (by have := hg p; nlinarith)
  exact le_trans hprod (MvPolynomial.le_totalDegree hd)

private lemma tendsto_gradZY_limits {n r : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr)
    {α β : ℝ} {A : PolyZS r (n - r)} (hwt : HasWeightLowerBound α β nc.U₀ A)
    {y : Fin (n - r) → ℝ} (hy : y ∈ nc.U₀)
    {ξ : Fin r → ℂ} {ζ : ℝ → Fin r → ℂ} (hζ : Filter.Tendsto ζ (𝓝[>] (0 : ℝ)) (𝓝 ξ)) (s : ℂ) :
    (∀ a : Fin n, ∃ L : ℂ,
      Filter.Tendsto (fun t => evalScaled (α - 1) β (gradZYPoly hr A a) t y (ζ t) s)
        (𝓝[>] (0 : ℝ)) (𝓝 L)) ∧
    (∀ a : Fin n, ∃ L : ℂ,
      Filter.Tendsto (fun t => evalScaled (α - 1 - β) β (dS (gradZYPoly hr A a)) t y (ζ t) s)
        (𝓝[>] (0 : ℝ)) (𝓝 L)) ∧
    (∀ (i : Fin r) (a : Fin n), ∃ L : ℂ,
      Filter.Tendsto (fun t => evalScaled (α - 2) β (dZ i (gradZYPoly hr A a)) t y (ζ t) s)
        (𝓝[>] (0 : ℝ)) (𝓝 L)) ∧
    (∀ (p : Fin (n - r)) (a : Fin n), ∃ L : ℂ,
      Filter.Tendsto (fun t => evalScaled (α - 1) β (dY p (gradZYPoly hr A a)) t y (ζ t) s)
        (𝓝[>] (0 : ℝ)) (𝓝 L)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    unfold gradZYPoly
    split_ifs with ha
    · exact ⟨_, hasWeightLowerBound_tendsto (hasWeightLowerBound_dZ hwt ⟨a.val, ha⟩).1 hy hζ s⟩
    · refine ⟨0, tendsto_evalScaled_shift (by linarith : α - 1 < α)
        (hasWeightLowerBound_tendsto (hasWeightLowerBound_dY nc.isOpen_U₀ hwt ⟨a.val - r, by omega⟩).1
          hy hζ s)⟩
  · intro a
    unfold gradZYPoly
    split_ifs with ha
    · exact ⟨_, hasWeightLowerBound_tendsto
        (hasWeightLowerBound_dS (hasWeightLowerBound_dZ hwt ⟨a.val, ha⟩).1).1 hy hζ s⟩
    · refine ⟨0, tendsto_evalScaled_shift (by linarith : α - 1 - β < α - β)
        (hasWeightLowerBound_tendsto
          (hasWeightLowerBound_dS (hasWeightLowerBound_dY nc.isOpen_U₀ hwt ⟨a.val - r, by omega⟩).1).1
          hy hζ s)⟩
  · intro i a
    unfold gradZYPoly
    split_ifs with ha
    · have hw := (hasWeightLowerBound_dZ (hasWeightLowerBound_dZ hwt ⟨a.val, ha⟩).1 i).1
      have heq : α - 1 - 1 = α - 2 := by ring
      rw [heq] at hw
      exact ⟨_, hasWeightLowerBound_tendsto hw hy hζ s⟩
    · refine ⟨0, tendsto_evalScaled_shift (by linarith : α - 2 < α - 1)
        (hasWeightLowerBound_tendsto
          (hasWeightLowerBound_dZ (hasWeightLowerBound_dY nc.isOpen_U₀ hwt ⟨a.val - r, by omega⟩).1 i).1
          hy hζ s)⟩
  · intro p a
    unfold gradZYPoly
    split_ifs with ha
    · exact ⟨_, hasWeightLowerBound_tendsto
        (hasWeightLowerBound_dY nc.isOpen_U₀ (hasWeightLowerBound_dZ hwt ⟨a.val, ha⟩).1 p).1
        hy hζ s⟩
    · refine ⟨0, tendsto_evalScaled_shift (by linarith : α - 1 < α)
        (hasWeightLowerBound_tendsto
          (hasWeightLowerBound_dY nc.isOpen_U₀
            (hasWeightLowerBound_dY nc.isOpen_U₀ hwt ⟨a.val - r, by omega⟩).1 p).1
          hy hζ s)⟩

private lemma tendsto_metricQuad_limits {n r : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr)
    {α β : ℝ} {A : PolyZS r (n - r)} (hA_sm : SmoothPolyZSOn nc.U₀ A)
    (hwt : HasWeightLowerBound α β nc.U₀ A)
    {y : Fin (n - r) → ℝ} (hy : y ∈ nc.U₀)
    {ξ : Fin r → ℂ} {ζ : ℝ → Fin r → ℂ} (hζ : Filter.Tendsto ζ (𝓝[>] (0 : ℝ)) (𝓝 ξ)) (s : ℂ) :
    (∃ LN : ℂ,
      Filter.Tendsto (fun t => evalScaled (2 * α - 2) β (metricQuadPoly nc A A) t y (ζ t) s)
        (𝓝[>] (0 : ℝ)) (𝓝 LN)) ∧
    (∃ LNS : ℂ,
      Filter.Tendsto (fun t => evalScaled (2 * α - 2 - β) β (dS (metricQuadPoly nc A A)) t y (ζ t) s)
        (𝓝[>] (0 : ℝ)) (𝓝 LNS)) ∧
    (∀ i : Fin r, ∃ LNZ : ℂ,
      Filter.Tendsto (fun t => evalScaled (2 * α - 3) β (dZ i (metricQuadPoly nc A A)) t y (ζ t) s)
        (𝓝[>] (0 : ℝ)) (𝓝 LNZ)) ∧
    (∀ p : Fin (n - r), ∃ LNY : ℂ,
      Filter.Tendsto (fun t => evalScaled (2 * α - 2) β (dY p (metricQuadPoly nc A A)) t y (ζ t) s)
        (𝓝[>] (0 : ℝ)) (𝓝 LNY)) := by
  obtain ⟨hgrad_lim, hgrad_dS_lim, hgrad_dZ_lim, hgrad_dY_lim⟩ :=
    tendsto_gradZY_limits nc hwt hy hζ s
  let z_t : ℝ → Fin r → ℂ := fun t => (t : ℂ) • ζ t
  have hz_lim : Filter.Tendsto z_t (𝓝[>] (0 : ℝ)) (𝓝 (0 : Fin r → ℂ)) := by
    simpa [z_t] using tendsto_ofReal_id_nhdsGT_zero.smul hζ
  refine ⟨?_, ?_, ?_, ?_⟩
  · choose La hLa using hgrad_lim
    refine ⟨∑ a : Fin n, ∑ b : Fin n, La a * evalAtC y 0 (adjMetricPoly nc a b) * La b, ?_⟩
    have hsum := tendsto_finset_sum' (Finset.univ : Finset (Fin n)) fun a _ =>
      tendsto_finset_sum' (Finset.univ : Finset (Fin n)) fun b _ =>
        ((hLa a).mul ((continuous_evalAtC (adjMetricPoly nc a b) y).continuousAt.tendsto.comp
          hz_lim)).mul (hLa b)
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    dsimp only [Function.comp_apply, z_t]
    unfold evalScaled metricQuadPoly
    rw [evalZS_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [evalZS_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [evalZS_mul, evalZS_mul, evalZS_C]
    have hrpow : t ^ (-(2 * α - 2)) = t ^ (-(α - 1)) * t ^ (-(α - 1)) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    have hC : ((t ^ (-(2 * α - 2)) : ℝ) : ℂ) =
        ((t ^ (-(α - 1)) : ℝ) : ℂ) * ((t ^ (-(α - 1)) : ℝ) : ℂ) := by exact_mod_cast hrpow
    rw [hC]; ring
  · choose La hLa using hgrad_lim
    choose Las hLas using hgrad_dS_lim
    refine ⟨∑ a : Fin n, ∑ b : Fin n,
        (Las a * evalAtC y 0 (adjMetricPoly nc a b) * La b +
          La a * evalAtC y 0 (adjMetricPoly nc a b) * Las b), ?_⟩
    have hsum := tendsto_finset_sum' (Finset.univ : Finset (Fin n)) fun a _ =>
      tendsto_finset_sum' (Finset.univ : Finset (Fin n)) fun b _ =>
        (((hLas a).mul ((continuous_evalAtC (adjMetricPoly nc a b) y).continuousAt.tendsto.comp
          hz_lim)).mul (hLa b)).add
        (((hLa a).mul ((continuous_evalAtC (adjMetricPoly nc a b) y).continuousAt.tendsto.comp
          hz_lim)).mul (hLas b))
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    dsimp only [Function.comp_apply, z_t]
    unfold evalScaled metricQuadPoly
    rw [evalZS_dS_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [evalZS_dS_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [evalZS_dS_mul, evalZS_dS_mul, evalZS_dS_C, mul_zero, add_zero, evalZS_mul, evalZS_C]
    have hrpow : t ^ (-(2 * α - 2 - β)) = t ^ (-(α - 1 - β)) * t ^ (-(α - 1)) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    have hC : ((t ^ (-(2 * α - 2 - β)) : ℝ) : ℂ) =
        ((t ^ (-(α - 1 - β)) : ℝ) : ℂ) * ((t ^ (-(α - 1)) : ℝ) : ℂ) := by exact_mod_cast hrpow
    rw [hC]; ring
  · intro i
    choose La hLa using hgrad_lim
    choose Laz hLaz using hgrad_dZ_lim i
    refine ⟨∑ a : Fin n, ∑ b : Fin n,
        (Laz a * evalAtC y 0 (adjMetricPoly nc a b) * La b +
          0 +
          La a * evalAtC y 0 (adjMetricPoly nc a b) * Laz b), ?_⟩
    have ht0 := tendsto_ofReal_id_nhdsGT_zero
    have hsum := tendsto_finset_sum' (Finset.univ : Finset (Fin n)) fun a _ =>
      tendsto_finset_sum' (Finset.univ : Finset (Fin n)) fun b _ =>
        ((((hLaz a).mul ((continuous_evalAtC (adjMetricPoly nc a b) y).continuousAt.tendsto.comp
          hz_lim)).mul (hLa b)).add
        (by
          have hmid := ((ht0.mul (hLa a)).mul
            ((continuous_evalAtC (MvPolynomial.pderiv i (adjMetricPoly nc a b)) y).continuousAt.tendsto.comp
              hz_lim)).mul (hLa b)
          simpa using hmid)).add
        (((hLa a).mul ((continuous_evalAtC (adjMetricPoly nc a b) y).continuousAt.tendsto.comp
          hz_lim)).mul (hLaz b))
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    dsimp only [Function.comp_apply, z_t]
    unfold evalScaled metricQuadPoly
    rw [evalZS_dZ_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [evalZS_dZ_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [evalZS_dZ_mul, evalZS_dZ_mul, evalZS_dZ_C, evalZS_mul, evalZS_C]
    have hrpow1 : t ^ (-(2 * α - 3)) = t ^ (-(α - 2)) * t ^ (-(α - 1)) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    have hrpow2 : t ^ (-(2 * α - 3)) = t * (t ^ (-(α - 1)) * t ^ (-(α - 1))) := by
      conv_rhs => arg 1; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht, ← Real.rpow_add ht]; congr 1; ring
    have hC1 : ((t ^ (-(2 * α - 3)) : ℝ) : ℂ) =
        ((t ^ (-(α - 2)) : ℝ) : ℂ) * ((t ^ (-(α - 1)) : ℝ) : ℂ) := by exact_mod_cast hrpow1
    have hC2 : ((t ^ (-(2 * α - 3)) : ℝ) : ℂ) =
        (t : ℂ) * (((t ^ (-(α - 1)) : ℝ) : ℂ) * ((t ^ (-(α - 1)) : ℝ) : ℂ)) := by exact_mod_cast hrpow2
    have hT1 : ((t ^ (-(α - 2)) : ℝ) : ℂ) * ((t ^ (-(α - 1)) : ℝ) : ℂ) =
        ((t ^ (-(2 * α - 3)) : ℝ) : ℂ) := hC1.symm
    have hT2 : (t : ℂ) * (((t ^ (-(α - 1)) : ℝ) : ℂ) * ((t ^ (-(α - 1)) : ℝ) : ℂ)) =
        ((t ^ (-(2 * α - 3)) : ℝ) : ℂ) := hC2.symm
    linear_combination
      evalZS (dZ i (gradZYPoly hr A a)) y ((t : ℂ) • ζ t) (((t ^ β : ℝ) : ℂ) * s) *
        evalAtC y ((t : ℂ) • ζ t) (adjMetricPoly nc a b) *
        evalZS (gradZYPoly hr A b) y ((t : ℂ) • ζ t) (((t ^ β : ℝ) : ℂ) * s) * hT1 +
      evalZS (gradZYPoly hr A a) y ((t : ℂ) • ζ t) (((t ^ β : ℝ) : ℂ) * s) *
        evalAtC y ((t : ℂ) • ζ t) (MvPolynomial.pderiv i (adjMetricPoly nc a b)) *
        evalZS (gradZYPoly hr A b) y ((t : ℂ) • ζ t) (((t ^ β : ℝ) : ℂ) * s) * hT2 +
      evalZS (gradZYPoly hr A a) y ((t : ℂ) • ζ t) (((t ^ β : ℝ) : ℂ) * s) *
        evalAtC y ((t : ℂ) • ζ t) (adjMetricPoly nc a b) *
        evalZS (dZ i (gradZYPoly hr A b)) y ((t : ℂ) • ζ t) (((t ^ β : ℝ) : ℂ) * s) * hT1
  · intro p
    choose La hLa using hgrad_lim
    choose Lay hLay using hgrad_dY_lim p
    refine ⟨∑ a : Fin n, ∑ b : Fin n,
        (Lay a * evalAtC y 0 (adjMetricPoly nc a b) * La b +
          La a * evalAtC y 0 (dYPoly p (adjMetricPoly nc a b)) * La b +
          La a * evalAtC y 0 (adjMetricPoly nc a b) * Lay b), ?_⟩
    have hsum := tendsto_finset_sum' (Finset.univ : Finset (Fin n)) fun a _ =>
      tendsto_finset_sum' (Finset.univ : Finset (Fin n)) fun b _ =>
        ((((hLay a).mul ((continuous_evalAtC (adjMetricPoly nc a b) y).continuousAt.tendsto.comp
          hz_lim)).mul (hLa b)).add
        (((hLa a).mul ((continuous_evalAtC (dYPoly p (adjMetricPoly nc a b)) y).continuousAt.tendsto.comp
          hz_lim)).mul (hLa b))).add
        (((hLa a).mul ((continuous_evalAtC (adjMetricPoly nc a b) y).continuousAt.tendsto.comp
          hz_lim)).mul (hLay b))
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    dsimp only [Function.comp_apply, z_t]
    unfold evalScaled metricQuadPoly
    rw [evalZS_dY_sum nc.isOpen_U₀ _ p _ (fun a _ =>
      smoothPolyZSOn_sum _ _ fun b _ =>
        smoothPolyZSOn_mul (smoothPolyZSOn_mul (smoothPolyZSOn_gradZYPoly nc hA_sm a)
          (smoothPolyZSOn_C (adjMetricPoly_smooth nc a b))) (smoothPolyZSOn_gradZYPoly nc hA_sm b)) hy,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [evalZS_dY_sum nc.isOpen_U₀ _ p _ (fun b _ =>
      smoothPolyZSOn_mul (smoothPolyZSOn_mul (smoothPolyZSOn_gradZYPoly nc hA_sm a)
        (smoothPolyZSOn_C (adjMetricPoly_smooth nc a b))) (smoothPolyZSOn_gradZYPoly nc hA_sm b)) hy,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [evalZS_dY_mul nc.isOpen_U₀ p
      (smoothPolyZSOn_mul (smoothPolyZSOn_gradZYPoly nc hA_sm a)
        (smoothPolyZSOn_C (adjMetricPoly_smooth nc a b)))
      (smoothPolyZSOn_gradZYPoly nc hA_sm b) hy,
      evalZS_dY_mul nc.isOpen_U₀ p (smoothPolyZSOn_gradZYPoly nc hA_sm a)
        (smoothPolyZSOn_C (adjMetricPoly_smooth nc a b)) hy,
      evalZS_dY_C nc.isOpen_U₀ p (adjMetricPoly_smooth nc a b) hy,
      evalZS_mul, evalZS_C]
    have hrpow : t ^ (-(2 * α - 2)) = t ^ (-(α - 1)) * t ^ (-(α - 1)) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    have hC : ((t ^ (-(2 * α - 2)) : ℝ) : ℂ) =
        ((t ^ (-(α - 1)) : ℝ) : ℂ) * ((t ^ (-(α - 1)) : ℝ) : ℂ) := by exact_mod_cast hrpow
    rw [hC]; ring

private lemma tendsto_polyQ_limits {n r : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr)
    {α β : ℝ} {A : PolyZS r (n - r)} (hA_sm : SmoothPolyZSOn nc.U₀ A)
    (hwt : HasWeightLowerBound α β nc.U₀ A)
    {y : Fin (n - r) → ℝ} (hy : y ∈ nc.U₀)
    {ξ : Fin r → ℂ} {ζ : ℝ → Fin r → ℂ} (hζ : Filter.Tendsto ζ (𝓝[>] (0 : ℝ)) (𝓝 ξ)) (s : ℂ) :
    Filter.Tendsto (fun t => evalScaled (2 * α - β) β (polyQ A) t y (ζ t) s)
      (𝓝[>] (0 : ℝ)) (𝓝 (evalZS (polyQ (leadingPart α β A)) y ξ s)) ∧
    Filter.Tendsto (fun t => evalScaled (2 * α - 2 * β) β (dS (polyQ A)) t y (ζ t) s)
      (𝓝[>] (0 : ℝ)) (𝓝 (evalZS (dS (polyQ (leadingPart α β A))) y ξ s)) ∧
    (∀ i : Fin r,
      Filter.Tendsto (fun t => evalScaled (2 * α - β - 1) β (dZ i (polyQ A)) t y (ζ t) s)
        (𝓝[>] (0 : ℝ)) (𝓝 (evalZS (dZ i (polyQ (leadingPart α β A))) y ξ s))) ∧
    (∀ p : Fin (n - r), ∃ Lq : ℂ,
      Filter.Tendsto (fun t => evalScaled (2 * α - β) β (dY p (polyQ A)) t y (ζ t) s)
        (𝓝[>] (0 : ℝ)) (𝓝 Lq)) := by
  set A₀ : PolyZS r (n - r) := leadingPart α β A
  have hA_dS_wt := hasWeightLowerBound_dS hwt
  have hA_E_wt := hasWeightLowerBound_eulerZ hwt
  have hE := hasWeightLowerBound_tendsto hA_E_wt.1 hy hζ s
  have hS := hasWeightLowerBound_tendsto hA_dS_wt.1 hy hζ s
  rw [hA_E_wt.2] at hE
  rw [hA_dS_wt.2] at hS
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hlim := (((tendsto_const_nhds (x := (4 : ℂ))).mul hE).mul hS).add
      (((tendsto_const_nhds (x := (4 : ℂ) * s)).mul hS).mul hS)
    have hrhs : (4 : ℂ) * evalZS (eulerZ A₀) y ξ s * evalZS (dS A₀) y ξ s +
        ((4 : ℂ) * s) * evalZS (dS A₀) y ξ s * evalZS (dS A₀) y ξ s = evalZS (polyQ A₀) y ξ s := by
      simp [polyQ, evalZS_add, evalZS_mul, evalZS_C, evalZS_X, evalAtC]
    rw [hrhs] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    unfold evalScaled
    simp only [polyQ, evalZS_add, evalZS_mul, evalZS_C, evalZS_X, evalAtC, MvPolynomial.eval₂Hom_C,
      RingHom.comp_apply, Pi.evalRingHom_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_ofNat]
    have hr1 : t ^ (-(2 * α - β)) = t ^ (-α) * t ^ (-(α - β)) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    have hr2 : t ^ (-(2 * α - β)) * t ^ β = t ^ (-(α - β)) * t ^ (-(α - β)) := by
      rw [← Real.rpow_add ht, ← Real.rpow_add ht]; congr 1; ring
    have hT1 : ((t ^ (-α) : ℝ) : ℂ) * ((t ^ (-(α - β)) : ℝ) : ℂ) =
        ((t ^ (-(2 * α - β)) : ℝ) : ℂ) := by exact_mod_cast hr1.symm
    have hT2 : ((t ^ (-(α - β)) : ℝ) : ℂ) * ((t ^ (-(α - β)) : ℝ) : ℂ) =
        ((t ^ (-(2 * α - β)) : ℝ) : ℂ) * ((t ^ β : ℝ) : ℂ) := by exact_mod_cast hr2.symm
    linear_combination
      4 * evalZS (eulerZ A) y ((t : ℂ) • ζ t) (((t ^ β : ℝ) : ℂ) * s) *
        evalZS (dS A) y ((t : ℂ) • ζ t) (((t ^ β : ℝ) : ℂ) * s) * hT1 +
      4 * s * evalZS (dS A) y ((t : ℂ) • ζ t) (((t ^ β : ℝ) : ℂ) * s) ^ 2 * hT2
  · have hES := hasWeightLowerBound_tendsto (hasWeightLowerBound_dS hA_E_wt.1).1 hy hζ s
    have hSS := hasWeightLowerBound_tendsto (hasWeightLowerBound_dS hA_dS_wt.1).1 hy hζ s
    rw [(hasWeightLowerBound_dS hA_E_wt.1).2, hA_E_wt.2] at hES
    rw [(hasWeightLowerBound_dS hA_dS_wt.1).2, hA_dS_wt.2] at hSS
    have hlim :=
      ((((tendsto_const_nhds (x := (4 : ℂ))).mul hES).mul hS).add
        (((tendsto_const_nhds (x := (4 : ℂ))).mul hE).mul hSS)).add
      ((((tendsto_const_nhds (x := (4 : ℂ))).mul hS).mul hS).add
        (((tendsto_const_nhds (x := (8 : ℂ) * s)).mul hS).mul hSS))
    have hrhs :
        (4 : ℂ) * evalZS (dS (eulerZ A₀)) y ξ s * evalZS (dS A₀) y ξ s +
          (4 : ℂ) * evalZS (eulerZ A₀) y ξ s * evalZS (dS (dS A₀)) y ξ s +
          ((4 : ℂ) * evalZS (dS A₀) y ξ s * evalZS (dS A₀) y ξ s +
            ((8 : ℂ) * s) * evalZS (dS A₀) y ξ s * evalZS (dS (dS A₀)) y ξ s) =
        evalZS (dS (polyQ A₀)) y ξ s := by
      simp only [polyQ, evalZS_dS_add, evalZS_dS_mul, evalZS_dS_C, evalZS_dS_X, evalZS_mul,
        evalZS_C, evalZS_X, evalAtC, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
        Pi.evalRingHom_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_ofNat]
      ring
    rw [hrhs] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    unfold evalScaled
    simp only [polyQ, evalZS_dS_add, evalZS_dS_mul, evalZS_dS_C, evalZS_dS_X, evalZS_mul,
      evalZS_C, evalZS_X, evalAtC, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
      Pi.evalRingHom_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_ofNat]
    have hr1 : t ^ (-(2 * α - 2 * β)) = t ^ (-(α - β)) * t ^ (-(α - β)) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    have hr2 : t ^ (-(2 * α - 2 * β)) = t ^ (-α) * t ^ (-(α - β - β)) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    have hr3 : t ^ (-(2 * α - 2 * β)) * t ^ β = t ^ (-(α - β)) * t ^ (-(α - β - β)) := by
      rw [← Real.rpow_add ht, ← Real.rpow_add ht]; congr 1; ring
    have hT1 : ((t ^ (-(α - β)) : ℝ) : ℂ) * ((t ^ (-(α - β)) : ℝ) : ℂ) =
        ((t ^ (-(2 * α - 2 * β)) : ℝ) : ℂ) := by exact_mod_cast hr1.symm
    have hT2 : ((t ^ (-α) : ℝ) : ℂ) * ((t ^ (-(α - β - β)) : ℝ) : ℂ) =
        ((t ^ (-(2 * α - 2 * β)) : ℝ) : ℂ) := by exact_mod_cast hr2.symm
    have hT3 : ((t ^ (-(α - β)) : ℝ) : ℂ) * ((t ^ (-(α - β - β)) : ℝ) : ℂ) =
        ((t ^ (-(2 * α - 2 * β)) : ℝ) : ℂ) * ((t ^ β : ℝ) : ℂ) := by exact_mod_cast hr3.symm
    linear_combination
      4 * evalZS (dS (eulerZ A)) y ((t : ℂ) • ζ t) (((t ^ β : ℝ) : ℂ) * s) *
          evalZS (dS A) y ((t : ℂ) • ζ t) (((t ^ β : ℝ) : ℂ) * s) * hT1 +
      4 * evalZS (eulerZ A) y ((t : ℂ) • ζ t) (((t ^ β : ℝ) : ℂ) * s) *
          evalZS (dS (dS A)) y ((t : ℂ) • ζ t) (((t ^ β : ℝ) : ℂ) * s) * hT2 +
      4 * evalZS (dS A) y ((t : ℂ) • ζ t) (((t ^ β : ℝ) : ℂ) * s) ^ 2 * hT1 +
      8 * s * evalZS (dS A) y ((t : ℂ) • ζ t) (((t ^ β : ℝ) : ℂ) * s) *
          evalZS (dS (dS A)) y ((t : ℂ) • ζ t) (((t ^ β : ℝ) : ℂ) * s) * hT3
  · intro i
    have hEZ := hasWeightLowerBound_tendsto (hasWeightLowerBound_dZ hA_E_wt.1 i).1 hy hζ s
    have hSZ := hasWeightLowerBound_tendsto (hasWeightLowerBound_dZ hA_dS_wt.1 i).1 hy hζ s
    rw [(hasWeightLowerBound_dZ hA_E_wt.1 i).2, hA_E_wt.2] at hEZ
    rw [(hasWeightLowerBound_dZ hA_dS_wt.1 i).2, hA_dS_wt.2] at hSZ
    have hlim :=
      ((((tendsto_const_nhds (x := (4 : ℂ))).mul hEZ).mul hS).add
        (((tendsto_const_nhds (x := (4 : ℂ))).mul hE).mul hSZ)).add
      (((tendsto_const_nhds (x := (8 : ℂ) * s)).mul hS).mul hSZ)
    have hrhs :
        (4 : ℂ) * evalZS (dZ i (eulerZ A₀)) y ξ s * evalZS (dS A₀) y ξ s +
          (4 : ℂ) * evalZS (eulerZ A₀) y ξ s * evalZS (dZ i (dS A₀)) y ξ s +
          ((8 : ℂ) * s) * evalZS (dS A₀) y ξ s * evalZS (dZ i (dS A₀)) y ξ s =
        evalZS (dZ i (polyQ A₀)) y ξ s := by
      simp only [polyQ, evalZS_dZ_add, evalZS_dZ_mul, evalZS_dZ_C, evalZS_dZ_X, evalZS_mul,
        evalZS_C, evalZS_X, MvPolynomial.pderiv_C, map_zero, evalAtC, MvPolynomial.eval₂Hom_C,
        RingHom.comp_apply, Pi.evalRingHom_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_ofNat]
      ring
    rw [hrhs] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    unfold evalScaled
    simp only [polyQ, evalZS_dZ_add, evalZS_dZ_mul, evalZS_dZ_C, evalZS_dZ_X, evalZS_mul,
      evalZS_C, evalZS_X, MvPolynomial.pderiv_C, map_zero, evalAtC, MvPolynomial.eval₂Hom_C,
      RingHom.comp_apply, Pi.evalRingHom_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_ofNat]
    have hr1 : t ^ (-(2 * α - β - 1)) = t ^ (-(α - 1)) * t ^ (-(α - β)) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    have hr2 : t ^ (-(2 * α - β - 1)) = t ^ (-α) * t ^ (-(α - β - 1)) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    have hr3 : t ^ (-(2 * α - β - 1)) * t ^ β = t ^ (-(α - β)) * t ^ (-(α - β - 1)) := by
      rw [← Real.rpow_add ht, ← Real.rpow_add ht]; congr 1; ring
    have hT1 : ((t ^ (-(α - 1)) : ℝ) : ℂ) * ((t ^ (-(α - β)) : ℝ) : ℂ) =
        ((t ^ (-(2 * α - β - 1)) : ℝ) : ℂ) := by exact_mod_cast hr1.symm
    have hT2 : ((t ^ (-α) : ℝ) : ℂ) * ((t ^ (-(α - β - 1)) : ℝ) : ℂ) =
        ((t ^ (-(2 * α - β - 1)) : ℝ) : ℂ) := by exact_mod_cast hr2.symm
    have hT3 : ((t ^ (-(α - β)) : ℝ) : ℂ) * ((t ^ (-(α - β - 1)) : ℝ) : ℂ) =
        ((t ^ (-(2 * α - β - 1)) : ℝ) : ℂ) * ((t ^ β : ℝ) : ℂ) := by exact_mod_cast hr3.symm
    linear_combination
      4 * evalZS (dZ i (eulerZ A)) y ((t : ℂ) • ζ t) (((t ^ β : ℝ) : ℂ) * s) *
          evalZS (dS A) y ((t : ℂ) • ζ t) (((t ^ β : ℝ) : ℂ) * s) * hT1 +
      4 * evalZS (eulerZ A) y ((t : ℂ) • ζ t) (((t ^ β : ℝ) : ℂ) * s) *
          evalZS (dZ i (dS A)) y ((t : ℂ) • ζ t) (((t ^ β : ℝ) : ℂ) * s) * hT2 +
      8 * s * evalZS (dS A) y ((t : ℂ) • ζ t) (((t ^ β : ℝ) : ℂ) * s) *
          evalZS (dZ i (dS A)) y ((t : ℂ) • ζ t) (((t ^ β : ℝ) : ℂ) * s) * hT3
  · intro p
    have hEY := hasWeightLowerBound_tendsto
      (hasWeightLowerBound_dY nc.isOpen_U₀ hA_E_wt.1 p).1 hy hζ s
    have hSY := hasWeightLowerBound_tendsto
      (hasWeightLowerBound_dY nc.isOpen_U₀ hA_dS_wt.1 p).1 hy hζ s
    have hlim :=
      ((((tendsto_const_nhds (x := (4 : ℂ))).mul hEY).mul hS).add
        (((tendsto_const_nhds (x := (4 : ℂ))).mul hE).mul hSY)).add
      (((tendsto_const_nhds (x := (8 : ℂ) * s)).mul hS).mul hSY)
    refine ⟨_, hlim.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    unfold evalScaled
    have h4_sm : SmoothPolyOn nc.U₀
        (MvPolynomial.C (fun _ : Fin (n - r) → ℝ => (4 : ℝ)) :
          MvPolynomial (Fin r) ((Fin (n - r) → ℝ) → ℝ)) := smoothPolyOn_C contDiffOn_const
    have hdY4 : evalAtC y ((t : ℂ) • ζ t)
        (dYPoly p (MvPolynomial.C (fun _ : Fin (n - r) → ℝ => (4 : ℝ)))) = 0 := by
      have h0 : dYPoly p (MvPolynomial.C (fun _ : Fin (n - r) → ℝ => (4 : ℝ)) :
          MvPolynomial (Fin r) ((Fin (n - r) → ℝ) → ℝ)) = 0 := by
        apply MvPolynomial.ext
        intro d
        unfold dYPoly
        rw [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [MvPolynomial.coeff_monomial]
        split_ifs with hxd
        · subst hxd
          funext y'
          have hconst : (fun y'' : Fin (n - r) → ℝ =>
              (MvPolynomial.C (fun _ : Fin (n - r) → ℝ => (4 : ℝ)) :
                MvPolynomial (Fin r) ((Fin (n - r) → ℝ) → ℝ)).coeff x y'') =
              fun _ => if 0 = x then 4 else 0 := by
            funext y''; rw [MvPolynomial.coeff_C]; split_ifs <;> rfl
          rw [hconst]
          simp only [pderivY, fderiv_const_apply, zero_apply, Pi.zero_apply]
        · rfl
      rw [h0, map_zero]
    rw [polyQ, evalZS_dY_add nc.isOpen_U₀ p
      (smoothPolyZSOn_mul (smoothPolyZSOn_mul (smoothPolyZSOn_C h4_sm) (smoothPolyZSOn_eulerZ hA_sm))
        (smoothPolyZSOn_dS hA_sm))
      (smoothPolyZSOn_mul (smoothPolyZSOn_mul
        (smoothPolyZSOn_mul (smoothPolyZSOn_C h4_sm) smoothPolyZSOn_X)
        (smoothPolyZSOn_dS hA_sm)) (smoothPolyZSOn_dS hA_sm)) hy,
      evalZS_dY_mul nc.isOpen_U₀ p
        (smoothPolyZSOn_mul (smoothPolyZSOn_C h4_sm) (smoothPolyZSOn_eulerZ hA_sm))
        (smoothPolyZSOn_dS hA_sm) hy,
      evalZS_dY_mul nc.isOpen_U₀ p (smoothPolyZSOn_C h4_sm) (smoothPolyZSOn_eulerZ hA_sm) hy,
      evalZS_dY_mul nc.isOpen_U₀ p
        (smoothPolyZSOn_mul (smoothPolyZSOn_mul (smoothPolyZSOn_C h4_sm) smoothPolyZSOn_X)
          (smoothPolyZSOn_dS hA_sm))
        (smoothPolyZSOn_dS hA_sm) hy,
      evalZS_dY_mul nc.isOpen_U₀ p
        (smoothPolyZSOn_mul (smoothPolyZSOn_C h4_sm) smoothPolyZSOn_X)
        (smoothPolyZSOn_dS hA_sm) hy,
      evalZS_dY_mul nc.isOpen_U₀ p (smoothPolyZSOn_C h4_sm) smoothPolyZSOn_X hy,
      evalZS_dY_C nc.isOpen_U₀ p h4_sm hy, evalZS_dY_X nc.isOpen_U₀ p hy, hdY4]
    simp only [evalZS_mul, evalZS_C, evalZS_X, evalAtC, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
      Pi.evalRingHom_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_ofNat]
    have hr1 : t ^ (-(2 * α - β)) = t ^ (-α) * t ^ (-(α - β)) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    have hr2 : t ^ (-(2 * α - β)) * t ^ β = t ^ (-(α - β)) * t ^ (-(α - β)) := by
      rw [← Real.rpow_add ht, ← Real.rpow_add ht]; congr 1; ring
    have hT1 : ((t ^ (-α) : ℝ) : ℂ) * ((t ^ (-(α - β)) : ℝ) : ℂ) =
        ((t ^ (-(2 * α - β)) : ℝ) : ℂ) := by exact_mod_cast hr1.symm
    have hT2 : ((t ^ (-(α - β)) : ℝ) : ℂ) * ((t ^ (-(α - β)) : ℝ) : ℂ) =
        ((t ^ (-(2 * α - β)) : ℝ) : ℂ) * ((t ^ β : ℝ) : ℂ) := by exact_mod_cast hr2.symm
    linear_combination
      4 * evalZS (dY p (eulerZ A)) y ((t : ℂ) • ζ t) (((t ^ β : ℝ) : ℂ) * s) *
          evalZS (dS A) y ((t : ℂ) • ζ t) (((t ^ β : ℝ) : ℂ) * s) * hT1 +
      4 * evalZS (eulerZ A) y ((t : ℂ) • ζ t) (((t ^ β : ℝ) : ℂ) * s) *
          evalZS (dY p (dS A)) y ((t : ℂ) • ζ t) (((t ^ β : ℝ) : ℂ) * s) * hT1 +
      8 * s * evalZS (dS A) y ((t : ℂ) • ζ t) (((t ^ β : ℝ) : ℂ) * s) *
          evalZS (dY p (dS A)) y ((t : ℂ) • ζ t) (((t ^ β : ℝ) : ℂ) * s) * hT2

private lemma polyQ_leadingPart_identities {r m D : ℕ} {U : Set (Fin m → ℝ)}
    (β : ℝ) {A : PolyZS r m} (hwt : HasWeightLowerBound (β * (D : ℝ)) β U A)
    (y : Fin m → ℝ) (ξ : Fin r → ℂ) (s : ℂ) :
    let α := β * (D : ℝ)
    let A₀ := leadingPart α β A
    let V : Polynomial ℂ := A₀.map (evalAtC y ξ)
    let L : Polynomial ℂ :=
      Polynomial.C 4 * V.derivative *
        (Polynomial.C ((β : ℂ) * (D : ℂ)) * V +
          Polynomial.C (1 - (β : ℂ)) * Polynomial.X * V.derivative)
    evalZS (polyQ A₀) y ξ s = L.eval s ∧
    evalZS (dS (polyQ A₀)) y ξ s = L.derivative.eval s ∧
    evalZS (eulerZ (polyQ A₀)) y ξ s =
      (β : ℂ) * (2 * (D : ℂ) - 1) * L.eval s - (β : ℂ) * s * L.derivative.eval s := by
  set α : ℝ := β * (D : ℝ)
  set A₀ : PolyZS r m := leadingPart α β A
  set V : Polynomial ℂ := A₀.map (evalAtC y ξ)
  set L : Polynomial ℂ :=
    Polynomial.C 4 * V.derivative *
      (Polynomial.C ((β : ℂ) * (D : ℂ)) * V +
        Polynomial.C (1 - (β : ℂ)) * Polynomial.X * V.derivative)
  have hQ₀_eq_L : ∀ s' : ℂ, evalZS (polyQ A₀) y ξ s' = L.eval s' := by
    intro s'
    have heul := evalZS_weighted_euler_leadingPart α β A y ξ s'
    have hV_ev : evalZS A₀ y ξ s' = V.eval s' := rfl
    have hV'_ev : evalZS (dS A₀) y ξ s' = V.derivative.eval s' := by
      rw [evalZS, dS, ← Polynomial.derivative_map]
    have hE_ev : evalZS (eulerZ A₀) y ξ s' = (β : ℂ) * (D : ℂ) * V.eval s' -
        (β : ℂ) * s' * V.derivative.eval s' := by
      have hαC : (α : ℂ) = (β : ℂ) * (D : ℂ) := by simp [α]
      rw [hV_ev, hV'_ev, hαC] at heul
      linear_combination heul
    simp only [polyQ, L, evalZS_add, evalZS_mul, evalZS_C, evalZS_X, evalAtC, MvPolynomial.eval₂Hom_C,
      RingHom.comp_apply, Pi.evalRingHom_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_ofNat,
      hE_ev, hV'_ev, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    ring
  have hQ₀_dS_eq_L' : evalZS (dS (polyQ A₀)) y ξ s = L.derivative.eval s := by
    have h1 := hasDerivAt_evalZS_s (polyQ A₀) y ξ s
    have h2 := polynomial_hasDerivAt_eval L s
    exact h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall hQ₀_eq_L))
  refine ⟨hQ₀_eq_L s, hQ₀_dS_eq_L', ?_⟩
  have hA_dS_wt := hasWeightLowerBound_dS hwt
  have hA_E_wt := hasWeightLowerBound_eulerZ hwt
  have heulE := evalZS_weighted_euler_leadingPart α β (eulerZ A) y ξ s
  rw [hA_E_wt.2] at heulE
  have heulS := evalZS_weighted_euler_leadingPart (α - β) β (dS A) y ξ s
  rw [hA_dS_wt.2] at heulS
  have hcomm : evalZS (dS (eulerZ A₀)) y ξ s = evalZS (eulerZ (dS A₀)) y ξ s := by
    have heq : dS (eulerZ A₀) = eulerZ (dS A₀) := by
      ext j d
      rw [coeff_coeff_dS, coeff_coeff_eulerZ, coeff_coeff_eulerZ, coeff_coeff_dS]
      simp only [Pi.mul_apply]
      ring
    rw [heq]
  have hEQ₀ : evalZS (eulerZ (polyQ A₀)) y ξ s =
      4 * evalZS (eulerZ (eulerZ A₀)) y ξ s * evalZS (dS A₀) y ξ s +
      4 * evalZS (eulerZ A₀) y ξ s * evalZS (eulerZ (dS A₀)) y ξ s +
      8 * s * evalZS (dS A₀) y ξ s * evalZS (eulerZ (dS A₀)) y ξ s := by
    rw [eulerZ, evalZS_sum]
    have hterm : ∀ i : Fin r,
        evalZS (Polynomial.C (MvPolynomial.X i) * dZ i (polyQ A₀)) y ξ s =
          4 * (ξ i * evalZS (dZ i (eulerZ A₀)) y ξ s) * evalZS (dS A₀) y ξ s +
          4 * evalZS (eulerZ A₀) y ξ s * (ξ i * evalZS (dZ i (dS A₀)) y ξ s) +
          8 * s * evalZS (dS A₀) y ξ s * (ξ i * evalZS (dZ i (dS A₀)) y ξ s) := by
      intro i
      rw [evalZS_mul, evalZS_C]
      simp only [polyQ, evalZS_dZ_add, evalZS_dZ_mul, evalZS_dZ_C, evalZS_dZ_X, evalZS_mul,
        evalZS_C, evalZS_X, MvPolynomial.pderiv_C, map_zero, evalAtC, MvPolynomial.eval₂Hom_C,
        MvPolynomial.eval₂Hom_X', RingHom.comp_apply, Pi.evalRingHom_apply,
        Complex.ofRealHom_eq_coe, Complex.ofReal_ofNat]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have hsum1 : ∑ i : Fin r, ξ i * evalZS (dZ i (eulerZ A₀)) y ξ s =
        evalZS (eulerZ (eulerZ A₀)) y ξ s := by
      conv_rhs => rw [eulerZ, evalZS_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [evalZS_mul, evalZS_C]; simp [evalAtC]
    have hsum2 : ∑ i : Fin r, ξ i * evalZS (dZ i (dS A₀)) y ξ s =
        evalZS (eulerZ (dS A₀)) y ξ s := by
      conv_rhs => rw [eulerZ, evalZS_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [evalZS_mul, evalZS_C]; simp [evalAtC]
    rw [hsum1, hsum2]
  have hSQ₀ : evalZS (dS (polyQ A₀)) y ξ s =
      4 * evalZS (eulerZ (dS A₀)) y ξ s * evalZS (dS A₀) y ξ s +
      4 * evalZS (eulerZ A₀) y ξ s * evalZS (dS (dS A₀)) y ξ s +
      4 * evalZS (dS A₀) y ξ s * evalZS (dS A₀) y ξ s +
      8 * s * evalZS (dS A₀) y ξ s * evalZS (dS (dS A₀)) y ξ s := by
    simp only [polyQ, evalZS_dS_add, evalZS_dS_mul, evalZS_dS_C, evalZS_dS_X, evalZS_mul,
      evalZS_C, evalZS_X, evalAtC, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
      Pi.evalRingHom_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_ofNat, hcomm]
    ring
  have hPQ₀ : evalZS (polyQ A₀) y ξ s =
      4 * evalZS (eulerZ A₀) y ξ s * evalZS (dS A₀) y ξ s +
      4 * s * evalZS (dS A₀) y ξ s * evalZS (dS A₀) y ξ s := by
    simp only [polyQ, evalZS_add, evalZS_mul, evalZS_C, evalZS_X, evalAtC, MvPolynomial.eval₂Hom_C,
      RingHom.comp_apply, Pi.evalRingHom_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_ofNat]
  rw [← hQ₀_eq_L s, ← hQ₀_dS_eq_L', hEQ₀, hSQ₀, hPQ₀]
  rw [hcomm] at heulE
  have hαC : (α : ℂ) = (β : ℂ) * (D : ℂ) := by simp [α]
  have hαβC : ((α - β : ℝ) : ℂ) = (β : ℂ) * (D : ℂ) - (β : ℂ) := by simp [α]
  rw [hαC] at heulE
  rw [hαβC] at heulS
  linear_combination
    4 * evalZS (dS A₀) y ξ s * heulE +
    4 * evalZS (eulerZ A₀) y ξ s * heulS +
    8 * s * evalZS (dS A₀) y ξ s * heulS

private lemma tendsto_evalC_limits {n r D : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr)
    {β : ℝ} (hβ : 2 < β) {A : PolyZS r (n - r)} (hA_sm : SmoothPolyZSOn nc.U₀ A)
    (hwt : HasWeightLowerBound (β * (D : ℝ)) β nc.U₀ A)
    {y : Fin (n - r) → ℝ} (hy : y ∈ nc.U₀)
    {ξ : Fin r → ℂ} {ζ : ℝ → Fin r → ℂ} (hζ : Filter.Tendsto ζ (𝓝[>] (0 : ℝ)) (𝓝 ξ)) (s : ℂ) :
    let α := β * (D : ℝ)
    let A₀ := leadingPart α β A
    let V : Polynomial ℂ := A₀.map (evalAtC y ξ)
    let L : Polynomial ℂ :=
      Polynomial.C 4 * V.derivative *
        (Polynomial.C ((β : ℂ) * (D : ℂ)) * V +
          Polynomial.C (1 - (β : ℂ)) * Polynomial.X * V.derivative)
    Filter.Tendsto
      (fun t => ((t ^ (-(2 * α - β)) : ℝ) : ℂ) *
        evalC nc A y ((t : ℂ) • ζ t) (((t ^ β : ℝ) : ℂ) * s))
      (𝓝[>] (0 : ℝ)) (𝓝 (L.eval s)) ∧
    Filter.Tendsto
      (fun t => ((t ^ (-(2 * α - 2 * β)) : ℝ) : ℂ) *
        evalC_dS nc A y ((t : ℂ) • ζ t) (((t ^ β : ℝ) : ℂ) * s))
      (𝓝[>] (0 : ℝ)) (𝓝 (L.derivative.eval s)) ∧
    (∀ i : Fin r,
      Filter.Tendsto
        (fun t => ((t ^ (-(2 * α - β - 1)) : ℝ) : ℂ) *
          evalC_dZ nc A i y ((t : ℂ) • ζ t) (((t ^ β : ℝ) : ℂ) * s))
        (𝓝[>] (0 : ℝ)) (𝓝 (evalZS (dZ i (polyQ A₀)) y ξ s))) ∧
    (∀ p : Fin (n - r),
      Filter.Tendsto
        (fun t => ((t ^ (-(2 * α - β - 1)) : ℝ) : ℂ) *
          evalC_dY nc A p y ((t : ℂ) • ζ t) (((t ^ β : ℝ) : ℂ) * s))
        (𝓝[>] (0 : ℝ)) (𝓝 0)) := by
  set α : ℝ := β * (D : ℝ)
  let z_t : ℝ → Fin r → ℂ := fun t => (t : ℂ) • ζ t
  have hz_lim : Filter.Tendsto z_t (𝓝[>] (0 : ℝ)) (𝓝 (0 : Fin r → ℂ)) := by
    simpa [z_t] using tendsto_ofReal_id_nhdsGT_zero.smul hζ
  have hΔ_lim_val : Filter.Tendsto (fun t => evalAtC y (z_t t) (detMetricPoly nc))
      (𝓝[>] (0 : ℝ)) (𝓝 ((nc.metricℂ y 0).det)) := by
    have h := (continuous_evalAtC (detMetricPoly nc) y).continuousAt.tendsto.comp hz_lim
    rwa [evalAtC_detMetricPoly] at h
  have hΔ0_ne : (nc.metricℂ y 0).det ≠ 0 := nc.metricℂ_det_zero_ne_zero hy
  have hpow := tendsto_ofReal_rpow_pos (sub_pos.mpr hβ)
  have ht0 := tendsto_ofReal_id_nhdsGT_zero
  obtain ⟨hN_lim, hN_dS_lim, hN_dZ_lim, hN_dY_lim⟩ :=
    tendsto_metricQuad_limits nc hA_sm hwt hy hζ s
  obtain ⟨hQ_lim, hQ_dS_lim, hQ_dZ_lim, hQ_dY_lim⟩ :=
    tendsto_polyQ_limits nc hA_sm hwt hy hζ s
  obtain ⟨hQ₀_eq_L, hQ₀_dS_eq_L', _⟩ := polyQ_leadingPart_identities β hwt y ξ s
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨LN, hLN⟩ := hN_lim
    have hN_part : Filter.Tendsto
        (fun t => ((t ^ (β - 2) : ℝ) : ℂ) *
          (evalScaled (2 * α - 2) β (metricQuadPoly nc A A) t y (ζ t) s /
            evalAtC y (z_t t) (detMetricPoly nc)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hpow.mul (hLN.div hΔ_lim_val hΔ0_ne)
    have htot := hN_part.add hQ_lim
    rw [zero_add, hQ₀_eq_L] at htot
    refine htot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    dsimp only [z_t]
    simp only [evalC, evalScaled]
    have hr : t ^ (β - 2) * t ^ (-(2 * α - 2)) = t ^ (-(2 * α - β)) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    have hC : ((t ^ (β - 2) : ℝ) : ℂ) * ((t ^ (-(2 * α - 2)) : ℝ) : ℂ) =
        ((t ^ (-(2 * α - β)) : ℝ) : ℂ) := by exact_mod_cast hr
    rw [mul_add, ← mul_div_assoc, ← mul_assoc, hC, mul_div_assoc]
  · obtain ⟨LN, hLN⟩ := hN_dS_lim
    have hN_part : Filter.Tendsto
        (fun t => ((t ^ (β - 2) : ℝ) : ℂ) *
          (evalScaled (2 * α - 2 - β) β (dS (metricQuadPoly nc A A)) t y (ζ t) s /
            evalAtC y (z_t t) (detMetricPoly nc)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hpow.mul (hLN.div hΔ_lim_val hΔ0_ne)
    have htot := hN_part.add hQ_dS_lim
    rw [zero_add, hQ₀_dS_eq_L'] at htot
    refine htot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    dsimp only [z_t]
    simp only [evalC_dS, evalScaled]
    have hr : t ^ (β - 2) * t ^ (-(2 * α - 2 - β)) = t ^ (-(2 * α - 2 * β)) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    have hC : ((t ^ (β - 2) : ℝ) : ℂ) * ((t ^ (-(2 * α - 2 - β)) : ℝ) : ℂ) =
        ((t ^ (-(2 * α - 2 * β)) : ℝ) : ℂ) := by exact_mod_cast hr
    rw [mul_add, ← mul_div_assoc, ← mul_assoc, hC, mul_div_assoc]
  · intro i
    obtain ⟨LN, hLN⟩ := hN_lim
    obtain ⟨LNZ, hLNZ⟩ := hN_dZ_lim i
    have hΔZ := (continuous_evalAtC (MvPolynomial.pderiv i (detMetricPoly nc)) y).continuousAt.tendsto.comp
      hz_lim
    have hΔsq := hΔ_lim_val.pow 2
    have hΔsq_ne : (nc.metricℂ y 0).det ^ 2 ≠ 0 := pow_ne_zero 2 hΔ0_ne
    have hfrac : Filter.Tendsto
        (fun t => ((evalScaled (2 * α - 3) β (dZ i (metricQuadPoly nc A A)) t y (ζ t) s *
            evalAtC y (z_t t) (detMetricPoly nc) -
          (t : ℂ) * evalScaled (2 * α - 2) β (metricQuadPoly nc A A) t y (ζ t) s *
            evalAtC y (z_t t) (MvPolynomial.pderiv i (detMetricPoly nc))) /
          evalAtC y (z_t t) (detMetricPoly nc) ^ 2))
        (𝓝[>] (0 : ℝ))
        (𝓝 ((LNZ * (nc.metricℂ y 0).det -
            0 * LN * evalAtC y 0 (MvPolynomial.pderiv i (detMetricPoly nc))) /
          (nc.metricℂ y 0).det ^ 2)) :=
      ((hLNZ.mul hΔ_lim_val).sub ((ht0.mul hLN).mul hΔZ)).div hΔsq hΔsq_ne
    have hN_part : Filter.Tendsto
        (fun t => ((t ^ (β - 2) : ℝ) : ℂ) *
          ((evalScaled (2 * α - 3) β (dZ i (metricQuadPoly nc A A)) t y (ζ t) s *
              evalAtC y (z_t t) (detMetricPoly nc) -
            (t : ℂ) * evalScaled (2 * α - 2) β (metricQuadPoly nc A A) t y (ζ t) s *
              evalAtC y (z_t t) (MvPolynomial.pderiv i (detMetricPoly nc))) /
            evalAtC y (z_t t) (detMetricPoly nc) ^ 2))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hpow.mul hfrac
    have htot := hN_part.add (hQ_dZ_lim i)
    rw [zero_add] at htot
    refine htot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    dsimp only [z_t]
    simp only [evalC_dZ, evalScaled]
    have hr1 : t ^ (β - 2) * t ^ (-(2 * α - 3)) = t ^ (-(2 * α - β - 1)) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    have hr2 : t ^ (β - 2) * (t * t ^ (-(2 * α - 2))) = t ^ (-(2 * α - β - 1)) := by
      conv_lhs => arg 2; arg 1; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht, ← Real.rpow_add ht]; congr 1; ring
    have hC1 : ((t ^ (β - 2) : ℝ) : ℂ) * ((t ^ (-(2 * α - 3)) : ℝ) : ℂ) =
        ((t ^ (-(2 * α - β - 1)) : ℝ) : ℂ) := by exact_mod_cast hr1
    have hC2 : ((t ^ (β - 2) : ℝ) : ℂ) * ((t : ℂ) * ((t ^ (-(2 * α - 2)) : ℝ) : ℂ)) =
        ((t ^ (-(2 * α - β - 1)) : ℝ) : ℂ) := by exact_mod_cast hr2
    rw [mul_add]
    refine congrArg₂ (· + ·) ?_ rfl
    rw [← mul_div_assoc, ← mul_div_assoc]
    refine congrArg₂ (· / ·) ?_ rfl
    linear_combination
      evalZS (dZ i (metricQuadPoly nc A A)) y ((t : ℂ) • ζ t) (((t ^ β : ℝ) : ℂ) * s) *
        evalAtC y ((t : ℂ) • ζ t) (detMetricPoly nc) * hC1 -
      evalZS (metricQuadPoly nc A A) y ((t : ℂ) • ζ t) (((t ^ β : ℝ) : ℂ) * s) *
        evalAtC y ((t : ℂ) • ζ t) (MvPolynomial.pderiv i (detMetricPoly nc)) * hC2
  · intro p
    obtain ⟨LN, hLN⟩ := hN_lim
    obtain ⟨LNY, hLNY⟩ := hN_dY_lim p
    obtain ⟨LQY, hLQY⟩ := hQ_dY_lim p
    have hΔY := (continuous_evalAtC (dYPoly p (detMetricPoly nc)) y).continuousAt.tendsto.comp
      hz_lim
    have hΔsq := hΔ_lim_val.pow 2
    have hΔsq_ne : (nc.metricℂ y 0).det ^ 2 ≠ 0 := pow_ne_zero 2 hΔ0_ne
    have hfrac : Filter.Tendsto
        (fun t => ((evalScaled (2 * α - 2) β (dY p (metricQuadPoly nc A A)) t y (ζ t) s *
            evalAtC y (z_t t) (detMetricPoly nc) -
          evalScaled (2 * α - 2) β (metricQuadPoly nc A A) t y (ζ t) s *
            evalAtC y (z_t t) (dYPoly p (detMetricPoly nc))) /
          evalAtC y (z_t t) (detMetricPoly nc) ^ 2))
        (𝓝[>] (0 : ℝ))
        (𝓝 ((LNY * (nc.metricℂ y 0).det -
            LN * evalAtC y 0 (dYPoly p (detMetricPoly nc))) /
          (nc.metricℂ y 0).det ^ 2)) :=
      ((hLNY.mul hΔ_lim_val).sub (hLN.mul hΔY)).div hΔsq hΔsq_ne
    have hN_part : Filter.Tendsto
        (fun t : ℝ => ((t ^ (β - 2) : ℝ) : ℂ) *
            ((evalScaled (2 * α - 2) β (dY p (metricQuadPoly nc A A)) t y (ζ t) s *
                evalAtC y (z_t t) (detMetricPoly nc) -
              evalScaled (2 * α - 2) β (metricQuadPoly nc A A) t y (ζ t) s *
                evalAtC y (z_t t) (dYPoly p (detMetricPoly nc))) /
              evalAtC y (z_t t) (detMetricPoly nc) ^ 2))
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
      simpa using hpow.mul hfrac
    have hinner := hN_part.add hLQY
    have htot : Filter.Tendsto
        (fun t : ℝ => (t : ℂ) *
          (((t ^ (β - 2) : ℝ) : ℂ) *
              ((evalScaled (2 * α - 2) β (dY p (metricQuadPoly nc A A)) t y (ζ t) s *
                  evalAtC y (z_t t) (detMetricPoly nc) -
                evalScaled (2 * α - 2) β (metricQuadPoly nc A A) t y (ζ t) s *
                  evalAtC y (z_t t) (dYPoly p (detMetricPoly nc))) /
                evalAtC y (z_t t) (detMetricPoly nc) ^ 2) +
            evalScaled (2 * α - β) β (dY p (polyQ A)) t y (ζ t) s))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using ht0.mul hinner
    refine htot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    dsimp only [z_t]
    simp only [evalC_dY, evalScaled]
    have hr1 : t * (t ^ (β - 2) * t ^ (-(2 * α - 2))) = t ^ (-(2 * α - β - 1)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht, ← Real.rpow_add ht]; congr 1; ring
    have hr2 : t * t ^ (-(2 * α - β)) = t ^ (-(2 * α - β - 1)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht]; congr 1; ring
    have hC1 : (t : ℂ) * (((t ^ (β - 2) : ℝ) : ℂ) * ((t ^ (-(2 * α - 2)) : ℝ) : ℂ)) =
        ((t ^ (-(2 * α - β - 1)) : ℝ) : ℂ) := by exact_mod_cast hr1
    have hC2 : (t : ℂ) * ((t ^ (-(2 * α - β)) : ℝ) : ℂ) =
        ((t ^ (-(2 * α - β - 1)) : ℝ) : ℂ) := by exact_mod_cast hr2
    rw [mul_add, mul_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc]
      refine congrArg₂ (· / ·) ?_ rfl
      linear_combination
        evalZS (dY p (metricQuadPoly nc A A)) y ((t : ℂ) • ζ t) (((t ^ β : ℝ) : ℂ) * s) *
          evalAtC y ((t : ℂ) • ζ t) (detMetricPoly nc) * hC1 -
        evalZS (metricQuadPoly nc A A) y ((t : ℂ) • ζ t) (((t ^ β : ℝ) : ℂ) * s) *
          evalAtC y ((t : ℂ) • ζ t) (dYPoly p (detMetricPoly nc)) * hC1
    · rw [← mul_assoc, hC2]

/-- **Lemma 5.1 (`avybc:cone`, local normal-coordinate case `t ↓ 0`, `β > 2`)**:
Let `v : MvPolynomial (Fin n) ℝ` satisfy `G(v) ∣ q(v)`, `2 ≤ r ≤ n`, `D ≥ 1`, `β > 2`.
Suppose `A = vReduced nc hr2 v` has weighted lower bound `b + β j ≥ β D` throughout `nc.U₀`
(so `t^(-β D) A(y, t z, t^β s) → A₀(y, z, s)` term by term on `nc.U₀`).
Then for any `y ∈ nc.U₀` and any nonzero complex null vector `ξ ∈ ℂʳ` (`ξ · ξ = 0`),
if `V(s) := A₀(y, ξ, s) ∈ ℂ[s]` has degree `D`, then `V(s) = a * s ^ D` for some `a ≠ 0`. -/
theorem lemma_cone_local {n r D : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr)
    (hr2 : 2 ≤ r) (hD : 1 ≤ D) {β : ℝ} (hβ : 2 < β)
    {v : MvPolynomial (Fin n) ℝ} (hdvd : gradSq v ∣ infLap v)
    (hwt : HasWeightLowerBound (β * (D : ℝ)) β nc.U₀ (vReduced nc hr2 v))
    {y : Fin (n - r) → ℝ} (hy : y ∈ nc.U₀)
    {ξ : Fin r → ℂ} (hξ0 : ξ ≠ 0) (hξ_null : cdotC ξ ξ = 0)
    (hVdeg : ((leadingPart (β * (D : ℝ)) β (vReduced nc hr2 v)).map (evalAtC y ξ)).natDegree = D) :
    ∃ a : ℂ, a ≠ 0 ∧
      (leadingPart (β * (D : ℝ)) β (vReduced nc hr2 v)).map (evalAtC y ξ) =
        Polynomial.C a * Polynomial.X ^ D := by
  set α : ℝ := β * (D : ℝ)
  set A : PolyZS r (n - r) := vReduced nc hr2 v
  set A₀ : PolyZS r (n - r) := leadingPart α β A
  set V : Polynomial ℂ := A₀.map (evalAtC y ξ)
  have hA_sm : SmoothPolyZSOn nc.U₀ A := vReduced_smooth nc hr2 v
  have hβ_C0 : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hβ_C1 : (β : ℂ) ≠ 1 := by
    intro h
    have : β = 1 := Complex.ofReal_injective (by simpa using h)
    linarith
  have hD_C : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  -- Define `L` and `J₀` in `Polynomial ℂ`
  set L : Polynomial ℂ :=
    Polynomial.C 4 * V.derivative *
      (Polynomial.C ((β : ℂ) * (D : ℂ)) * V +
        Polynomial.C (1 - (β : ℂ)) * Polynomial.X * V.derivative)
  set J₀ : Polynomial ℂ :=
    Polynomial.C 2 *
      (Polynomial.C ((β : ℂ) * (D : ℂ)) * V +
        Polynomial.C (2 * (1 - (β : ℂ))) * Polynomial.X * V.derivative) * L.derivative +
      Polynomial.C (2 * (β : ℂ) * (2 * (D : ℂ) - 1)) * V.derivative * L
  -- Verify `L ≠ 0`
  have hL_ne : L ≠ 0 := by
    have hV0 : V ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hVdeg; omega
    set a := V.leadingCoeff
    have ha : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hV0
    have hV'_coeff : V.derivative.coeff (D - 1) = (D : ℂ) * a := by
      rw [Polynomial.coeff_derivative]
      have hD1 : D - 1 + 1 = D := by omega
      rw [hD1, show V.coeff D = a by rw [← hVdeg]; rfl]
      have hcast : ((D - 1 : ℕ) : ℂ) + 1 = (D : ℂ) := by exact_mod_cast hD1
      rw [hcast, mul_comm]
    have hV'_ne : V.derivative ≠ 0 := by
      intro h0
      have := congr_arg (fun p : Polynomial ℂ => p.coeff (D - 1)) h0
      rw [Polynomial.coeff_zero, hV'_coeff] at this
      exact mul_ne_zero hD_C ha this
    have hW_ne : Polynomial.C ((β : ℂ) * (D : ℂ)) * V +
        Polynomial.C (1 - (β : ℂ)) * Polynomial.X * V.derivative ≠ 0 := by
      intro h0
      have hc := congr_arg (fun p : Polynomial ℂ => p.coeff D) h0
      have hD1 : D = (D - 1) + 1 := by omega
      have heq : Polynomial.C ((β : ℂ) * (D : ℂ)) * V +
          Polynomial.C (1 - (β : ℂ)) * Polynomial.X * V.derivative =
          Polynomial.C ((β : ℂ) * (D : ℂ)) * V +
            Polynomial.C (1 - (β : ℂ)) * (V.derivative * Polynomial.X) := by ring
      rw [heq, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_zero] at hc
      have hXV : (V.derivative * Polynomial.X).coeff D = V.derivative.coeff (D - 1) := by
        conv_lhs => rw [hD1]; exact Polynomial.coeff_mul_X V.derivative (D - 1)
      rw [show V.coeff D = a by rw [← hVdeg]; rfl, hXV, hV'_coeff] at hc
      have hsimp : (β : ℂ) * (D : ℂ) * a + (1 - (β : ℂ)) * ((D : ℂ) * a) = (D : ℂ) * a := by ring
      rw [hsimp] at hc
      exact mul_ne_zero hD_C ha hc
    exact mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr (by norm_num)) hV'_ne) hW_ne
  -- Apply `cone_poly_rigidity` once we prove `L ∣ J₀`
  refine cone_poly_rigidity hD hβ_C0 hβ_C1 hVdeg ?_
  -- Construct dual vector `η`, curve `ζ_t(s) → ξ`, and `z_t(s) = t • ζ_t(s)` with `z_t · z_t = t^β s`
  have hnorm_pos : 0 < normSqC ξ := normSqC_pos_of_ne_zero hξ0
  let η : Fin r → ℂ := ((2 * (normSqC ξ : ℂ))⁻¹) • fun i => star (ξ i)
  have hξη : cdotC ξ η = (2 : ℂ)⁻¹ := by
    simp only [η, cdotC_smul_right, cdotC_conj_self]
    have hns : (normSqC ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hnorm_pos)
    field_simp [hns]
  have hηη : cdotC η η = 0 := by
    simp only [η, cdotC_smul_left, cdotC_smul_right]
    have hstar : cdotC (fun i => star (ξ i)) (fun i => star (ξ i)) = 0 := by
      have h : cdotC (fun i => star (ξ i)) (fun i => star (ξ i)) = star (cdotC ξ ξ) := by
        simp [cdotC]
      rw [h, hξ_null, star_zero]
    rw [hstar, mul_zero, mul_zero]
  let ζ_t : ℂ → ℝ → Fin r → ℂ := fun s t => ξ + (((t ^ (β - 2) : ℝ) : ℂ) * s) • η
  let z_t : ℂ → ℝ → Fin r → ℂ := fun s t => (t : ℂ) • ζ_t s t
  have hζ_lim : ∀ s : ℂ, Filter.Tendsto (ζ_t s) (𝓝[>] (0 : ℝ)) (𝓝 ξ) := by
    intro s
    have hpow : Filter.Tendsto (fun t : ℝ => ((t ^ (β - 2) : ℝ) : ℂ) * s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_ofReal_rpow_pos (sub_pos.mpr hβ)).mul_const s
    have hsm : Filter.Tendsto (fun t : ℝ => (((t ^ (β - 2) : ℝ) : ℂ) * s) • η)
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : Fin r → ℂ)) := by
      simpa using hpow.smul_const η
    simpa [ζ_t] using tendsto_const_nhds.add hsm
  have hz_lim : ∀ s : ℂ, Filter.Tendsto (z_t s) (𝓝[>] (0 : ℝ)) (𝓝 (0 : Fin r → ℂ)) := by
    intro s
    simpa [z_t] using tendsto_ofReal_id_nhdsGT_zero.smul (hζ_lim s)
  have hz_quad : ∀ (s : ℂ) {t : ℝ}, 0 < t →
      cdotC (z_t s t) (z_t s t) = ((t ^ β : ℝ) : ℂ) * s := by
    intro s t ht
    have h1 : cdotC (z_t s t) (z_t s t) =
        (t : ℂ) ^ 2 * cdotC (ζ_t s t) (ζ_t s t) := by
      simp only [z_t, cdotC_smul_left, cdotC_smul_right, sq]; ring
    rw [h1]
    have h2 : cdotC (ζ_t s t) (ζ_t s t) = ((t ^ (β - 2) : ℝ) : ℂ) * s := by
      simp only [ζ_t, cdotC_add_left, cdotC_add_right, cdotC_smul_left, cdotC_smul_right,
        hξ_null, hηη, hξη, cdotC_comm η ξ]
      ring
    rw [h2]
    have hrpow : t ^ 2 * t ^ (β - 2) = t ^ β := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht]
      congr 1; norm_num
    have hC : (t : ℂ) ^ 2 * ((t ^ (β - 2) : ℝ) : ℂ) = ((t ^ β : ℝ) : ℂ) := by
      exact_mod_cast hrpow
    rw [← mul_assoc, hC]
  -- Extract quotient polynomial `K` with `2 * infLap v = (2 * K) * gradSq v`
  obtain ⟨K₀, hK₀⟩ := hdvd
  set K : MvPolynomial (Fin n) ℝ := 2 * K₀
  have hK_eq : 2 * infLap v = K * gradSq v := by
    rw [hK₀]; simp only [K]; ring
  -- Define `P t : Polynomial ℂ` of uniform degree `≤ K.totalDegree`
  let P : ℝ → Polynomial ℂ := fun t =>
    Polynomial.C (((t ^ (-(α - β)) : ℝ) : ℂ)) *
      MvPolynomial.eval₂Hom (Polynomial.C.comp Complex.ofRealHom)
        (fun p : Fin n =>
          Polynomial.C ((nc.σ y p : ℂ) + ∑ i : Fin r, (t : ℂ) * ξ i * (nc.ν i y p : ℂ)) +
            Polynomial.C (∑ i : Fin r, (((t ^ (β - 1) : ℝ) : ℂ) * η i) * (nc.ν i y p : ℂ)) *
              Polynomial.X) K
  have hP_deg : ∀ t > 0, (P t).natDegree ≤ K.totalDegree := by
    intro t _
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    refine natDegree_eval₂Hom_linear Complex.ofRealHom _ (fun p => ?_) K
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · rw [Polynomial.natDegree_C]; exact Nat.zero_le 1
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  have hP_eval : ∀ (s : ℂ) {t : ℝ}, 0 < t →
      (P t).eval s = ((t ^ (-(α - β)) : ℝ) : ℂ) * MvPolynomial.eval (nc.Xℂ y (z_t s t)) (ofRealPoly K) := by
    intro s t ht
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    congr 1
    have hXℂ : ∀ p : Fin n,
        ((nc.σ y p : ℂ) + ∑ i : Fin r, (t : ℂ) * ξ i * (nc.ν i y p : ℂ)) +
          (∑ i : Fin r, (((t ^ (β - 1) : ℝ) : ℂ) * η i) * (nc.ν i y p : ℂ)) * s =
        nc.Xℂ y (z_t s t) p := by
      intro p
      simp only [NormalCoords.Xℂ, z_t, ζ_t, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      rw [add_assoc, Finset.sum_mul, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hrpow : t * t ^ (β - 2) = t ^ (β - 1) := by
        conv_lhs => arg 1; rw [← Real.rpow_one t]
        rw [← Real.rpow_add ht]
        congr 1; ring
      have hC : (t : ℂ) * ((t ^ (β - 2) : ℝ) : ℂ) = ((t ^ (β - 1) : ℝ) : ℂ) := by
        exact_mod_cast hrpow
      calc
        (t : ℂ) * ξ i * (nc.ν i y p : ℂ) + ((t ^ (β - 1) : ℝ) : ℂ) * η i * (nc.ν i y p : ℂ) * s
            = (t : ℂ) * ξ i * (nc.ν i y p : ℂ) +
                ((t : ℂ) * ((t ^ (β - 2) : ℝ) : ℂ)) * η i * (nc.ν i y p : ℂ) * s := by rw [hC]
        _ = (t : ℂ) * (ξ i + ((t ^ (β - 2) : ℝ) : ℂ) * s * η i) * (nc.ν i y p : ℂ) := by ring
    induction K using MvPolynomial.induction_on with
    | C a => simp [ofRealPoly]
    | add f g hf hg =>
        have h1 : ofRealPoly (f + g) = ofRealPoly f + ofRealPoly g := map_add _ _ _
        rw [map_add, Polynomial.eval_add, h1, map_add, hf, hg]
    | mul_X f p hf =>
        have h1 : ofRealPoly (f * MvPolynomial.X p) = ofRealPoly f * MvPolynomial.X p := by
          simp [ofRealPoly, map_mul]
        rw [map_mul, Polynomial.eval_mul, h1, map_mul, hf, MvPolynomial.eval₂Hom_X',
          MvPolynomial.eval_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_C, Polynomial.eval_X, hXℂ p]
  -- Define `C_fun` and `J_fun`
  let C_fun : ℝ → ℂ → ℂ := fun t s =>
    ((t ^ (-(2 * α - β)) : ℝ) : ℂ) * evalC nc A y (z_t s t) (((t ^ β : ℝ) : ℂ) * s)
  let J_fun : ℝ → ℂ → ℂ := fun t s =>
    ((t ^ (-(3 * α - 2 * β)) : ℝ) : ℂ) * evalJ nc A y (z_t s t) (((t ^ β : ℝ) : ℂ) * s)
  -- Quotient relation holds eventually in `𝓝[>] 0` for every `s`
  have hrel : ∀ s : ℂ, ∀ᶠ t : ℝ in 𝓝[>] 0, J_fun t s = (P t).eval s * C_fun t s := by
    intro s
    have hΔ_lim : Filter.Tendsto (fun t => evalAtC y (z_t s t) (detMetricPoly nc))
        (𝓝[>] (0 : ℝ)) (𝓝 ((nc.metricℂ y 0).det)) := by
      have h := (continuous_evalAtC (detMetricPoly nc) y).continuousAt.tendsto.comp (hz_lim s)
      rwa [evalAtC_detMetricPoly] at h
    have hΔ_ne_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, evalAtC y (z_t s t) (detMetricPoly nc) ≠ 0 :=
      hΔ_lim.eventually_ne (nc.metricℂ_det_zero_ne_zero hy)
    filter_upwards [self_mem_nhdsWithin, hΔ_ne_ev] with t (ht : 0 < t) hΔt
    rw [evalAtC_detMetricPoly] at hΔt
    have hS_eq := hz_quad s ht
    simp only [J_fun, C_fun]
    rw [hP_eval s ht, ← hS_eq, evalC_at_quad_eq_gradSq nc hr2 v hy hΔt,
      evalJ_at_quad_eq_two_infLap nc hr2 v hy hΔt, hK_eq]
    have hmap : MvPolynomial.eval (nc.Xℂ y (z_t s t)) (ofRealPoly (K * gradSq v)) =
        MvPolynomial.eval (nc.Xℂ y (z_t s t)) (ofRealPoly K) *
          MvPolynomial.eval (nc.Xℂ y (z_t s t)) (ofRealPoly (gradSq v)) := by
      simp [ofRealPoly, map_mul]
    rw [hmap]
    have hrpow : t ^ (-(3 * α - 2 * β)) = t ^ (-(α - β)) * t ^ (-(2 * α - β)) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    have hC : ((t ^ (-(3 * α - 2 * β)) : ℝ) : ℂ) =
        ((t ^ (-(α - β)) : ℝ) : ℂ) * ((t ^ (-(2 * α - β)) : ℝ) : ℂ) := by exact_mod_cast hrpow
    rw [hC]; ring
  -- Limit 1: `C_fun t s → L.eval s`
  have hC_lim : ∀ s : ℂ, Filter.Tendsto (fun t => C_fun t s) (𝓝[>] (0 : ℝ)) (𝓝 (L.eval s)) := fun s =>
    (tendsto_evalC_limits nc hβ hA_sm hwt hy (hζ_lim s) s).1
  -- Limit 2: `J_fun t s → J₀.eval s`
  have hJ_lim : ∀ s : ℂ, Filter.Tendsto (fun t => J_fun t s) (𝓝[>] (0 : ℝ)) (𝓝 (J₀.eval s)) := by
    intro s
    have hΔ_lim_val : Filter.Tendsto (fun t => evalAtC y (z_t s t) (detMetricPoly nc))
        (𝓝[>] (0 : ℝ)) (𝓝 ((nc.metricℂ y 0).det)) := by
      have h := (continuous_evalAtC (detMetricPoly nc) y).continuousAt.tendsto.comp (hz_lim s)
      rwa [evalAtC_detMetricPoly] at h
    have hΔ0_ne : (nc.metricℂ y 0).det ≠ 0 := nc.metricℂ_det_zero_ne_zero hy
    obtain ⟨_, hC_dS_lim, hC_dZ_lim, hC_dY_lim⟩ :=
      tendsto_evalC_limits nc hβ hA_sm hwt hy (hζ_lim s) s
    have hgrad_lim := (tendsto_gradZY_limits nc hwt hy (hζ_lim s) s).1
    have hQ₀_euler_eq := (polyQ_leadingPart_identities β hwt y ξ s).2.2
    -- (a) Metric term of `J_fun` tends to `0`
    have hgradC_lim : ∀ b : Fin n, ∃ Lb : ℂ,
        Filter.Tendsto
          (fun t => ((t ^ (-(2 * α - β - 1)) : ℝ) : ℂ) *
            evalC_gradZY nc A b y (z_t s t) (((t ^ β : ℝ) : ℂ) * s))
          (𝓝[>] (0 : ℝ)) (𝓝 Lb) := by
      intro b
      unfold evalC_gradZY
      split_ifs with hb
      · exact ⟨_, hC_dZ_lim ⟨b.val, hb⟩⟩
      · exact ⟨0, hC_dY_lim ⟨b.val - r, by omega⟩⟩
    choose La hLa using hgrad_lim
    choose Lb hLb using hgradC_lim
    have hpow := tendsto_ofReal_rpow_pos (sub_pos.mpr hβ)
    have hmet_inner : Filter.Tendsto
        (fun t => (∑ a : Fin n, ∑ b : Fin n,
          evalScaled (α - 1) β (gradZYPoly hr A a) t y (ζ_t s t) s *
            evalAtC y (z_t s t) (adjMetricPoly nc a b) *
            (((t ^ (-(2 * α - β - 1)) : ℝ) : ℂ) *
              evalC_gradZY nc A b y (z_t s t) (((t ^ β : ℝ) : ℂ) * s))) /
          evalAtC y (z_t s t) (detMetricPoly nc))
        (𝓝[>] (0 : ℝ))
        (𝓝 ((∑ a : Fin n, ∑ b : Fin n,
          La a * evalAtC y 0 (adjMetricPoly nc a b) * Lb b) / (nc.metricℂ y 0).det)) := by
      refine (tendsto_finset_sum' (Finset.univ : Finset (Fin n)) fun a _ =>
        tendsto_finset_sum' (Finset.univ : Finset (Fin n)) fun b _ => ?_).div
        hΔ_lim_val hΔ0_ne
      exact ((hLa a).mul ((continuous_evalAtC (adjMetricPoly nc a b) y).continuousAt.tendsto.comp
        (hz_lim s))).mul (hLb b)
    have hmet_lim : Filter.Tendsto
        (fun t => ((t ^ (-(3 * α - 2 * β)) : ℝ) : ℂ) *
          cdotC (fun a => evalZS (gradZYPoly hr A a) y (z_t s t) (((t ^ β : ℝ) : ℂ) * s))
            ((nc.metricℂ y (z_t s t))⁻¹.mulVec
              (fun b => evalC_gradZY nc A b y (z_t s t) (((t ^ β : ℝ) : ℂ) * s))))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 : Filter.Tendsto
          (fun t => ((t ^ (β - 2) : ℝ) : ℂ) *
            ((∑ a : Fin n, ∑ b : Fin n,
              evalScaled (α - 1) β (gradZYPoly hr A a) t y (ζ_t s t) s *
                evalAtC y (z_t s t) (adjMetricPoly nc a b) *
                (((t ^ (-(2 * α - β - 1)) : ℝ) : ℂ) *
                  evalC_gradZY nc A b y (z_t s t) (((t ^ β : ℝ) : ℂ) * s))) /
              evalAtC y (z_t s t) (detMetricPoly nc)))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using hpow.mul hmet_inner
      refine h0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      unfold cdotC evalScaled
      simp only [Matrix.mulVec, dotProduct, Matrix.inv_def, Ring.inverse_eq_inv',
        Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, evalAtC_detMetricPoly,
        evalAtC_adjMetricPoly]
      have hrpow : t ^ (β - 2) * (t ^ (-(α - 1)) * t ^ (-(2 * α - β - 1))) =
          t ^ (-(3 * α - 2 * β)) := by
        rw [← Real.rpow_add ht, ← Real.rpow_add ht]; congr 1; ring
      have hC : ((t ^ (β - 2) : ℝ) : ℂ) *
          (((t ^ (-(α - 1)) : ℝ) : ℂ) * ((t ^ (-(2 * α - β - 1)) : ℝ) : ℂ)) =
          ((t ^ (-(3 * α - 2 * β)) : ℝ) : ℂ) := by exact_mod_cast hrpow
      rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      linear_combination
        evalZS (gradZYPoly hr A a) y (z_t s t) (((t ^ β : ℝ) : ℂ) * s) *
          (nc.metricℂ y (z_t s t)).adjugate a b *
          evalC_gradZY nc A b y (z_t s t) (((t ^ β : ℝ) : ℂ) * s) *
          (nc.metricℂ y (z_t s t)).det⁻¹ * hC
    -- (b) Three remaining terms of `J_fun`
    have hA_dS_wt := hasWeightLowerBound_dS hwt
    have hA_E_wt := hasWeightLowerBound_eulerZ hwt
    have hE_A := hasWeightLowerBound_tendsto hA_E_wt.1 hy (hζ_lim s) s
    have hS_A := hasWeightLowerBound_tendsto hA_dS_wt.1 hy (hζ_lim s) s
    rw [hA_E_wt.2] at hE_A
    rw [hA_dS_wt.2] at hS_A
    have hE_C : Filter.Tendsto
        (fun t => ((t ^ (-(2 * α - β)) : ℝ) : ℂ) *
          evalC_eulerZ nc A y (z_t s t) (((t ^ β : ℝ) : ℂ) * s))
        (𝓝[>] (0 : ℝ)) (𝓝 (evalZS (eulerZ (polyQ A₀)) y ξ s)) := by
      have hsum : Filter.Tendsto
          (fun t => ∑ i : Fin r, ζ_t s t i *
            (((t ^ (-(2 * α - β - 1)) : ℝ) : ℂ) *
              evalC_dZ nc A i y (z_t s t) (((t ^ β : ℝ) : ℂ) * s)))
          (𝓝[>] (0 : ℝ))
          (𝓝 (∑ i : Fin r, ξ i * evalZS (dZ i (polyQ A₀)) y ξ s)) :=
        tendsto_finset_sum' (Finset.univ : Finset (Fin r)) fun i _ =>
          ((continuous_apply i).continuousAt.tendsto.comp (hζ_lim s)).mul (hC_dZ_lim i)
      have hrhs : ∑ i : Fin r, ξ i * evalZS (dZ i (polyQ A₀)) y ξ s =
          evalZS (eulerZ (polyQ A₀)) y ξ s := by
        rw [eulerZ, evalZS_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [evalZS_mul, evalZS_C]; simp [evalAtC]
      rw [hrhs] at hsum
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      unfold evalC_eulerZ
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [z_t, Pi.smul_apply, smul_eq_mul]
      have hrpow : t * t ^ (-(2 * α - β)) = t ^ (-(2 * α - β - 1)) := by
        conv_lhs => arg 1; rw [← Real.rpow_one t]
        rw [← Real.rpow_add ht]; congr 1; ring
      have hC : (t : ℂ) * ((t ^ (-(2 * α - β)) : ℝ) : ℂ) =
          ((t ^ (-(2 * α - β - 1)) : ℝ) : ℂ) := by exact_mod_cast hrpow
      linear_combination
        -(ζ_t s t i * evalC_dZ nc A i y ((t : ℂ) • ζ_t s t) (((t ^ β : ℝ) : ℂ) * s) * hC)
    have hterm1 : Filter.Tendsto
        (fun t => ((t ^ (-(3 * α - 2 * β)) : ℝ) : ℂ) *
          (2 * evalZS (eulerZ A) y (z_t s t) (((t ^ β : ℝ) : ℂ) * s) *
            evalC_dS nc A y (z_t s t) (((t ^ β : ℝ) : ℂ) * s)))
        (𝓝[>] (0 : ℝ)) (𝓝 (2 * evalZS (eulerZ A₀) y ξ s * L.derivative.eval s)) := by
      have h := ((tendsto_const_nhds (x := (2 : ℂ))).mul hE_A).mul hC_dS_lim
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      unfold evalScaled
      have hrpow : t ^ (-α) * t ^ (-(2 * α - 2 * β)) = t ^ (-(3 * α - 2 * β)) := by
        rw [← Real.rpow_add ht]; congr 1; ring
      have hC : ((t ^ (-α) : ℝ) : ℂ) * ((t ^ (-(2 * α - 2 * β)) : ℝ) : ℂ) =
          ((t ^ (-(3 * α - 2 * β)) : ℝ) : ℂ) := by exact_mod_cast hrpow
      linear_combination
        2 * evalZS (eulerZ A) y (z_t s t) (((t ^ β : ℝ) : ℂ) * s) *
          evalC_dS nc A y (z_t s t) (((t ^ β : ℝ) : ℂ) * s) * hC
    have hterm2 : Filter.Tendsto
        (fun t => ((t ^ (-(3 * α - 2 * β)) : ℝ) : ℂ) *
          (2 * evalC_eulerZ nc A y (z_t s t) (((t ^ β : ℝ) : ℂ) * s) *
            evalZS (dS A) y (z_t s t) (((t ^ β : ℝ) : ℂ) * s)))
        (𝓝[>] (0 : ℝ)) (𝓝 (2 * evalZS (eulerZ (polyQ A₀)) y ξ s * evalZS (dS A₀) y ξ s)) := by
      have h := ((tendsto_const_nhds (x := (2 : ℂ))).mul hE_C).mul hS_A
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      unfold evalScaled
      have hrpow : t ^ (-(2 * α - β)) * t ^ (-(α - β)) = t ^ (-(3 * α - 2 * β)) := by
        rw [← Real.rpow_add ht]; congr 1; ring
      have hC : ((t ^ (-(2 * α - β)) : ℝ) : ℂ) * ((t ^ (-(α - β)) : ℝ) : ℂ) =
          ((t ^ (-(3 * α - 2 * β)) : ℝ) : ℂ) := by exact_mod_cast hrpow
      linear_combination
        2 * evalC_eulerZ nc A y (z_t s t) (((t ^ β : ℝ) : ℂ) * s) *
          evalZS (dS A) y (z_t s t) (((t ^ β : ℝ) : ℂ) * s) * hC
    have hterm3 : Filter.Tendsto
        (fun t => ((t ^ (-(3 * α - 2 * β)) : ℝ) : ℂ) *
          (4 * (((t ^ β : ℝ) : ℂ) * s) *
            evalZS (dS A) y (z_t s t) (((t ^ β : ℝ) : ℂ) * s) *
            evalC_dS nc A y (z_t s t) (((t ^ β : ℝ) : ℂ) * s)))
        (𝓝[>] (0 : ℝ)) (𝓝 (((4 : ℂ) * s) * evalZS (dS A₀) y ξ s * L.derivative.eval s)) := by
      have h := ((tendsto_const_nhds (x := (4 : ℂ) * s)).mul hS_A).mul hC_dS_lim
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      unfold evalScaled
      have hrpow : t ^ (-(α - β)) * t ^ (-(2 * α - 2 * β)) = t ^ (-(3 * α - 2 * β)) * t ^ β := by
        rw [← Real.rpow_add ht, ← Real.rpow_add ht]; congr 1; ring
      have hC : ((t ^ (-(α - β)) : ℝ) : ℂ) * ((t ^ (-(2 * α - 2 * β)) : ℝ) : ℂ) =
          ((t ^ (-(3 * α - 2 * β)) : ℝ) : ℂ) * ((t ^ β : ℝ) : ℂ) := by exact_mod_cast hrpow
      linear_combination
        4 * s * evalZS (dS A) y (z_t s t) (((t ^ β : ℝ) : ℂ) * s) *
          evalC_dS nc A y (z_t s t) (((t ^ β : ℝ) : ℂ) * s) * hC
    have hsum := ((hmet_lim.add hterm1).add hterm2).add hterm3
    have hlim_eq : 0 + 2 * evalZS (eulerZ A₀) y ξ s * L.derivative.eval s +
        2 * evalZS (eulerZ (polyQ A₀)) y ξ s * evalZS (dS A₀) y ξ s +
        ((4 : ℂ) * s) * evalZS (dS A₀) y ξ s * L.derivative.eval s = J₀.eval s := by
      have heul := evalZS_weighted_euler_leadingPart α β A y ξ s
      have hV_ev : evalZS A₀ y ξ s = V.eval s := rfl
      have hV'_ev : evalZS (dS A₀) y ξ s = V.derivative.eval s := by
        rw [evalZS, dS, ← Polynomial.derivative_map]
      have hE_ev : evalZS (eulerZ A₀) y ξ s = (β : ℂ) * (D : ℂ) * V.eval s -
          (β : ℂ) * s * V.derivative.eval s := by
        have hαC : (α : ℂ) = (β : ℂ) * (D : ℂ) := by simp [α]
        rw [hV_ev, hV'_ev, hαC] at heul
        linear_combination heul
      change evalZS (eulerZ (polyQ A₀)) y ξ s =
          (β : ℂ) * (2 * (D : ℂ) - 1) * L.eval s - (β : ℂ) * s * L.derivative.eval s at hQ₀_euler_eq
      rw [hE_ev, hV'_ev, hQ₀_euler_eq]
      simp only [J₀, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      ring
    rw [hlim_eq] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    dsimp only [J_fun, evalJ]
    ring
  exact dvd_of_tendsto_poly_quotient hL_ne P hP_deg C_fun J_fun hC_lim hJ_lim hrel

end BilinearAndScaling

/-! ## Section 6: Lemma 5.4 (`avybc:lines`) — Complex Null Normal Lines Lie in `{u = M}` -/

section ComplexNullNormalLines

lemma gradSq_sub_C {n : ℕ} (u : MvPolynomial (Fin n) ℝ) (M : ℝ) :
    gradSq (u - MvPolynomial.C M) = gradSq u := by
  simp only [gradSq, map_sub, MvPolynomial.pderiv_C, sub_zero]

lemma infLap_sub_C {n : ℕ} (u : MvPolynomial (Fin n) ℝ) (M : ℝ) :
    infLap (u - MvPolynomial.C M) = infLap u := by
  simp only [infLap, map_sub, MvPolynomial.pderiv_C, sub_zero]

lemma vReducedCompAt_eq_reduceModS_homogeneousComponent {n r : ℕ} {hr : r ≤ n}
    (nc : NormalCoords n r hr) (hr2 : 2 ≤ r) (v : MvPolynomial (Fin n) ℝ)
    (y : Fin (n - r) → ℝ) (j b : ℕ) :
    vReducedCompAt nc hr2 v y j b =
      (reduceModS hr2 ((vPullbackAt nc y v).homogeneousComponent (2 * j + b))).coeff j := by
  unfold vReducedCompAt vReducedComp vReduced vPullbackAt
  have h1 : MvPolynomial.map (Pi.evalRingHom (fun _ => ℝ) y)
      (((reduceModS hr2 (vPullback nc v)).coeff j).homogeneousComponent b) =
      (MvPolynomial.map (Pi.evalRingHom (fun _ => ℝ) y)
        ((reduceModS hr2 (vPullback nc v)).coeff j)).homogeneousComponent b := by
    ext d
    simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_homogeneousComponent]
    split_ifs <;> simp
  rw [h1, ← Polynomial.coeff_map, reduceModS_map, reduceModS_homogeneousComponent]

/-- **Divisibility core of Lemma 5.4 (`avybc:lines`)**:
if `gradSq u ∣ infLap u`, `2 ≤ r ≤ n`, `2 ≤ k`, and on `nc.U₀` the pullback `u(X(y, z)) - M`
has lowest `z`-degree `2 k` with leading term `(c(y) / (2 k)) * (z · z)^k` (`c(y) < 0`),
then `(z · z)^k` divides `u(X(y, z)) - M` as a polynomial in `z` for every `y ∈ nc.U₀`. -/
theorem lemma_quad_pow_dvd_pullback {n r k : ℕ} {hr : r ≤ n} (nc : NormalCoords n r hr)
    (hr2 : 2 ≤ r) (hk : 2 ≤ k) {u : MvPolynomial (Fin n) ℝ} (hdvd : gradSq u ∣ infLap u)
    (M : ℝ) (c : (Fin (n - r) → ℝ) → ℝ) (hc : ∀ y ∈ nc.U₀, c y < 0)
    (hlow : ∀ y ∈ nc.U₀, ∀ d < 2 * k,
      (vPullbackAt nc y (u - MvPolynomial.C M)).homogeneousComponent d = 0)
    (hlead : ∀ y ∈ nc.U₀,
      (vPullbackAt nc y (u - MvPolynomial.C M)).homogeneousComponent (2 * k) =
        MvPolynomial.C (c y / (2 * (k : ℝ))) * (quadFull r) ^ k) :
    ∀ y ∈ nc.U₀, (quadFull r) ^ k ∣ vPullbackAt nc y (u - MvPolynomial.C M) := by
  classical
  set v : MvPolynomial (Fin n) ℝ := u - MvPolynomial.C M
  have hdvd_v : gradSq v ∣ infLap v := by
    rw [gradSq_sub_C, infLap_sub_C]; exact hdvd
  set A : PolyZS r (n - r) := vReduced nc hr2 v
  -- Low-degree vanishing and exact `(k, 0)` leading term of `A` on `nc.U₀`
  have hcomp_lt : ∀ y ∈ nc.U₀, ∀ j b : ℕ, 2 * j + b < 2 * k →
      vReducedCompAt nc hr2 v y j b = 0 := by
    intro y hy j b hlt
    rw [vReducedCompAt_eq_reduceModS_homogeneousComponent, hlow y hy (2 * j + b) hlt,
      reduceModS_zero, Polynomial.coeff_zero]
  have hcomp_eq : ∀ y ∈ nc.U₀, ∀ j b : ℕ, 2 * j + b = 2 * k →
      vReducedCompAt nc hr2 v y j b =
        if j = k then MvPolynomial.C (c y / (2 * (k : ℝ))) else 0 := by
    intro y hy j b heq
    rw [vReducedCompAt_eq_reduceModS_homogeneousComponent, heq, hlead y hy,
      reduceModS_C_mul_quadFull_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs <;> simp
  -- Prove that ALL components with `j < k` vanish identically on `nc.U₀`
  have hvanish : ∀ j < k, ∀ b : ℕ, ∀ y ∈ nc.U₀, vReducedCompAt nc hr2 v y j b = 0 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨j₀, hj₀k, b₀, y₀, hy₀, hne₀⟩ := hnot
    set Bmax : ℕ := (Finset.range k).sup (fun j => (A.coeff j).totalDegree)
    set Sbad : Finset (ℕ × ℕ) :=
      ((Finset.range k) ×ˢ (Finset.range (Bmax + 1))).filter
        (fun p => ∃ y ∈ nc.U₀, vReducedCompAt nc hr2 v y p.1 p.2 ≠ 0)
    have hmem_of_ne : ∀ j < k, ∀ b : ℕ, (∃ y ∈ nc.U₀, vReducedCompAt nc hr2 v y j b ≠ 0) →
        (j, b) ∈ Sbad := by
      intro j hjk b ⟨y, hy, hne⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hjk, ?_⟩,
        ⟨y, hy, hne⟩⟩
      have hcomp_ne : ((A.coeff j).homogeneousComponent b) ≠ 0 := by
        intro h0
        apply hne
        unfold vReducedCompAt vReducedComp
        change MvPolynomial.map (Pi.evalRingHom (fun _ => ℝ) y) ((A.coeff j).homogeneousComponent b) = 0
        rw [h0, map_zero]
      have hle_deg : b ≤ (A.coeff j).totalDegree := by
        by_contra hgt
        exact hcomp_ne (MvPolynomial.homogeneousComponent_eq_zero b (A.coeff j) (by omega))
      have hle_max : (A.coeff j).totalDegree ≤ Bmax :=
        Finset.le_sup (f := fun j => (A.coeff j).totalDegree) (Finset.mem_range.mpr hjk)
      exact Finset.mem_range.mpr (by omega)
    have hSbad_ne : Sbad.Nonempty := ⟨(j₀, b₀), hmem_of_ne j₀ hj₀k b₀ ⟨y₀, hy₀, hne₀⟩⟩
    let ratio : ℕ × ℕ → ℝ := fun p => (p.2 : ℝ) / ((k : ℝ) - (p.1 : ℝ))
    obtain ⟨pstar, hpstar_mem, hpstar_min⟩ := Finset.exists_min_image Sbad ratio hSbad_ne
    set jstar : ℕ := pstar.1
    set bstar : ℕ := pstar.2
    set β : ℝ := ratio pstar
    have hjstar_lt : jstar < k :=
      Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpstar_mem).1).1
    obtain ⟨ystar, hystar, hstar_ne⟩ := (Finset.mem_filter.mp hpstar_mem).2
    have hgt2k : 2 * k < 2 * jstar + bstar := by
      by_contra hle
      rcases lt_or_eq_of_le (Nat.not_lt.mp hle) with hlt | heq
      · exact hstar_ne (hcomp_lt ystar hystar jstar bstar hlt)
      · have h0 := hcomp_eq ystar hystar jstar bstar heq
        rw [ite_eq_right_iff.mpr (fun h => by omega)] at h0
        exact hstar_ne h0
    have hβ_gt2 : 2 < β := by
      have hkj_pos : (0 : ℝ) < (k : ℝ) - (jstar : ℝ) := by
        have : (jstar : ℝ) < (k : ℝ) := by exact_mod_cast hjstar_lt
        linarith
      have hb_gt : 2 * ((k : ℝ) - (jstar : ℝ)) < (bstar : ℝ) := by
        have : (2 * k : ℝ) < (2 * jstar + bstar : ℝ) := by exact_mod_cast hgt2k
        linarith
      change 2 < (bstar : ℝ) / ((k : ℝ) - (jstar : ℝ))
      rwa [lt_div_iff₀ hkj_pos]
    have hβ_pos : 0 < β := by linarith
    -- Verify `HasWeightLowerBound (β * k) β nc.U₀ A`
    have hwt : HasWeightLowerBound (β * (k : ℝ)) β nc.U₀ A := by
      intro j b hlt y hy
      change vReducedCompAt nc hr2 v y j b = 0
      by_contra hne
      by_cases hjk : j < k
      · have hmem : (j, b) ∈ Sbad := hmem_of_ne j hjk b ⟨y, hy, hne⟩
        have hle : β ≤ (b : ℝ) / ((k : ℝ) - (j : ℝ)) := hpstar_min (j, b) hmem
        have hkj_pos : (0 : ℝ) < (k : ℝ) - (j : ℝ) := by
          have : (j : ℝ) < (k : ℝ) := by exact_mod_cast hjk
          linarith
        have hmul := (le_div_iff₀ hkj_pos).mp hle
        linarith
      · have hge : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.not_lt.mp hjk
        have hb_nonneg : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
        nlinarith
    -- Pick a complex null vector `ξ` on which `vReducedCompAt nc hr2 v ystar jstar bstar` is nonzero
    have hdeg_star : DegLastLe hr2 1 (vReducedCompAt nc hr2 v ystar jstar bstar) := by
      rw [vReducedCompAt_eq_reduceModS_homogeneousComponent]
      exact reduceModS_degLastLe_one hr2 _ jstar
    obtain ⟨ξ, hξ0, hξ_null, hξ_eval⟩ := cone_nonvanishing hr2 hstar_ne hdeg_star
    -- Compute `V := (leadingPart (β * k) β A).map (evalAtC ystar ξ)`
    set V : Polynomial ℂ := (leadingPart (β * (k : ℝ)) β A).map (evalAtC ystar ξ)
    have hV_coeff : ∀ j : ℕ, V.coeff j =
        ∑ b ∈ Finset.range ((A.coeff j).totalDegree + 1),
          if (b : ℝ) + β * (j : ℝ) = β * (k : ℝ) then
            MvPolynomial.eval ξ (ofRealPoly (vReducedCompAt nc hr2 v ystar j b))
          else 0 := by
      intro j
      rw [Polynomial.coeff_map, leadingPart, poly_sum_coeff]
      by_cases hj : j ∈ A.support
      · rw [Finset.sum_eq_single j]
        · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          simp only [↓reduceIte, mul_one, map_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          split_ifs
          · unfold evalAtC ofRealPoly vReducedCompAt vReducedComp
            rw [MvPolynomial.map_map, MvPolynomial.eval_map]; rfl
          · simp
        · intro l _ hlj
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            ite_eq_right_iff.mpr (fun h => absurd h.symm hlj), mul_zero]
        · intro h; exact absurd hj h
      · have hA0 : A.coeff j = 0 := Polynomial.notMem_support_iff.mp hj
        have hsumL : (∑ l ∈ A.support,
            (Polynomial.C (∑ b ∈ Finset.range ((A.coeff l).totalDegree + 1),
              if (b : ℝ) + β * (l : ℝ) = β * (k : ℝ) then (A.coeff l).homogeneousComponent b else 0) *
              Polynomial.X ^ l).coeff j) = 0 := by
          refine Finset.sum_eq_zero fun l hl => ?_
          have hlj : l ≠ j := fun h => hj (h ▸ hl)
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            ite_eq_right_iff.mpr (fun h => absurd h.symm hlj), mul_zero]
        rw [hsumL, map_zero]
        symm
        refine Finset.sum_eq_zero fun b _ => ?_
        split_ifs
        · unfold vReducedCompAt vReducedComp
          change MvPolynomial.eval ξ (ofRealPoly (MvPolynomial.map _ ((A.coeff j).homogeneousComponent b))) = 0
          rw [hA0, map_zero, map_zero, ofRealPoly, map_zero, map_zero]
        · rfl
    have hV_coeff_gt : ∀ j : ℕ, k < j → V.coeff j = 0 := by
      intro j hkj
      rw [hV_coeff j]
      refine Finset.sum_eq_zero fun b _ => ?_
      have hne : (b : ℝ) + β * (j : ℝ) ≠ β * (k : ℝ) := by
        have hj_gt : (k : ℝ) < (j : ℝ) := by exact_mod_cast hkj
        have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
        nlinarith
      exact ite_eq_right_iff.mpr (fun h => absurd h hne)
    have hV_coeff_k : V.coeff k = ((c ystar / (2 * (k : ℝ)) : ℝ) : ℂ) := by
      rw [hV_coeff k]
      rw [Finset.sum_eq_single 0]
      · simp only [Nat.cast_zero, zero_add, ↓reduceIte]
        have hck := hcomp_eq ystar hystar k 0 (by omega)
        simp only [↓reduceIte] at hck
        rw [hck]
        simp [ofRealPoly]
      · intro b _ hb0
        have hne : (b : ℝ) + β * (k : ℝ) ≠ β * (k : ℝ) := by
          have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb0)
          linarith
        exact ite_eq_right_iff.mpr (fun h => absurd h hne)
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h
    have hV_coeff_k_ne : V.coeff k ≠ 0 := by
      rw [hV_coeff_k]
      apply Complex.ofReal_ne_zero.mpr
      have hcy : c ystar < 0 := hc ystar hystar
      have h2k : (0 : ℝ) < 2 * (k : ℝ) := by
        have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      exact div_ne_zero (ne_of_lt hcy) (ne_of_gt h2k)
    have hVdeg : V.natDegree = k := by
      apply le_antisymm
      · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hkj => hV_coeff_gt j hkj
      · exact Polynomial.le_natDegree_of_ne_zero hV_coeff_k_ne
    -- Apply Lemma 5.1 (`lemma_cone_local`)!
    obtain ⟨a, _, hV_mono⟩ :=
      lemma_cone_local nc hr2 (by omega : 1 ≤ k) hβ_gt2 hdvd_v hwt hystar hξ0 hξ_null hVdeg
    -- Contradict `V.coeff jstar = 0` vs `V.coeff jstar = eval ξ (ofRealPoly (vReducedCompAt ...)) ≠ 0`
    have hVjstar_zero : V.coeff jstar = 0 := by
      change V = Polynomial.C a * Polynomial.X ^ k at hV_mono
      rw [hV_mono, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr (fun h => by omega), mul_zero]
    have hVjstar_val : V.coeff jstar =
        MvPolynomial.eval ξ (ofRealPoly (vReducedCompAt nc hr2 v ystar jstar bstar)) := by
      rw [hV_coeff jstar]
      have hbstar_mem : bstar ∈ Finset.range ((A.coeff jstar).totalDegree + 1) := by
        have hcomp_ne : ((A.coeff jstar).homogeneousComponent bstar) ≠ 0 := by
          intro h0
          apply hstar_ne
          unfold vReducedCompAt vReducedComp
          change MvPolynomial.map (Pi.evalRingHom (fun _ => ℝ) ystar)
            ((A.coeff jstar).homogeneousComponent bstar) = 0
          rw [h0, map_zero]
        have hle : bstar ≤ (A.coeff jstar).totalDegree := by
          by_contra hgt
          exact hcomp_ne (MvPolynomial.homogeneousComponent_eq_zero bstar (A.coeff jstar) (by omega))
        exact Finset.mem_range.mpr (by omega)
      have hwt_star : (bstar : ℝ) + β * (jstar : ℝ) = β * (k : ℝ) := by
        have hkj_ne : (k : ℝ) - (jstar : ℝ) ≠ 0 := by
          have : (jstar : ℝ) < (k : ℝ) := by exact_mod_cast hjstar_lt
          linarith
        dsimp [β, ratio, jstar, bstar] at hkj_ne ⊢
        field_simp [hkj_ne]
        ring
      rw [Finset.sum_eq_single bstar]
      · simp only [hwt_star, ↓reduceIte]
      · intro b _ hbne
        have hne : (b : ℝ) + β * (jstar : ℝ) ≠ β * (k : ℝ) := by
          intro heq
          have hb_eq : (b : ℝ) = (bstar : ℝ) := by linarith
          exact hbne (Nat.cast_injective hb_eq)
        exact ite_eq_right_iff.mpr (fun h => absurd h hne)
      · intro h; exact absurd hbstar_mem h
    rw [hVjstar_val] at hVjstar_zero
    exact hξ_eval hVjstar_zero
  -- Deduce `(quadFull r) ^ k ∣ vPullbackAt nc y v` for every `y ∈ nc.U₀`
  intro y hy
  set Ay : Polynomial (MvPolynomial (Fin r) ℝ) := reduceModS hr2 (vPullbackAt nc y v)
  have hAy_low : ∀ j < k, Ay.coeff j = 0 := by
    intro j hjk
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent (Ay.coeff j)]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hcomp := hvanish j hjk b y hy
    rwa [vReducedCompAt_eq_reduceModS_homogeneousComponent, ← reduceModS_homogeneousComponent] at hcomp
  have hXk_dvd : Polynomial.X ^ k ∣ Ay := by
    refine ⟨∑ j ∈ Finset.range (Ay.natDegree + 1),
      if k ≤ j then Polynomial.C (Ay.coeff j) * Polynomial.X ^ (j - k) else 0, ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [Ay.as_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hkj
    · rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hkj, Polynomial.C_mul_X_pow_eq_monomial]
    · rw [mul_zero, hAy_low j (by omega), map_zero]
  obtain ⟨Q, hQ⟩ := hXk_dvd
  refine ⟨Q.eval (quadFull r), ?_⟩
  have hev := congr_arg (Polynomial.eval (quadFull r)) hQ
  rw [reduceModS_eval, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at hev
  exact hev

/-- **Lemma 5.4 (`avybc:lines`, full patch version)**:
for every `y ∈ nc.U₀`, every complex null vector `ζ ∈ ℂʳ` (`ζ · ζ = 0`), and every `t ∈ ℂ`,
`u(σ(y) + t ∑_i ζ_i ν_i(y)) = M`. -/
theorem lemma_complex_null_normal_lines_on_patch {n r k : ℕ} {hr : r ≤ n}
    (nc : NormalCoords n r hr) (hr2 : 2 ≤ r) (hk : 2 ≤ k)
    {u : MvPolynomial (Fin n) ℝ} (hdvd : gradSq u ∣ infLap u)
    (M : ℝ) (c : (Fin (n - r) → ℝ) → ℝ) (hc : ∀ y ∈ nc.U₀, c y < 0)
    (hlow : ∀ y ∈ nc.U₀, ∀ d < 2 * k,
      (vPullbackAt nc y (u - MvPolynomial.C M)).homogeneousComponent d = 0)
    (hlead : ∀ y ∈ nc.U₀,
      (vPullbackAt nc y (u - MvPolynomial.C M)).homogeneousComponent (2 * k) =
        MvPolynomial.C (c y / (2 * (k : ℝ))) * (quadFull r) ^ k)
    {y : Fin (n - r) → ℝ} (hy : y ∈ nc.U₀)
    {ζ : Fin r → ℂ} (hζ : cdotC ζ ζ = 0) (t : ℂ) :
    MvPolynomial.eval (fun j => (nc.σ y j : ℂ) + t * liftNormal (fun i => nc.ν i y) ζ j)
      (ofRealPoly u) = (M : ℂ) := by
  obtain ⟨Q, hQ⟩ := lemma_quad_pow_dvd_pullback nc hr2 hk hdvd M c hc hlow hlead y hy
  have hev : MvPolynomial.eval (t • ζ) (ofRealPoly (vPullbackAt nc y (u - MvPolynomial.C M))) = 0 := by
    rw [hQ]
    simp only [ofRealPoly, map_mul, map_pow]
    have hS0 : MvPolynomial.eval (t • ζ) (MvPolynomial.map Complex.ofRealHom (quadFull r)) = 0 := by
      simp only [quadFull, map_sum, map_pow, MvPolynomial.map_X, MvPolynomial.eval_X,
        Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      have : ∑ i : Fin r, ζ i ^ 2 = cdotC ζ ζ := by simp [cdotC, sq]
      rw [this, hζ, mul_zero]
    rw [hS0, zero_pow (by omega : k ≠ 0), zero_mul]
  rw [eval_ofRealPoly_vPullbackAt] at hev
  have hXeq : nc.Xℂ y (t • ζ) = fun j => (nc.σ y j : ℂ) + t * liftNormal (fun i => nc.ν i y) ζ j := by
    ext j
    simp only [NormalCoords.Xℂ, liftNormal, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [hXeq] at hev
  simp only [ofRealPoly, map_sub, MvPolynomial.map_C, MvPolynomial.eval_C,
    Complex.ofRealHom_eq_coe] at hev
  exact sub_eq_zero.mp hev

/-- **Lemma 5.4 (`avybc:lines`, at `b = 0`)**:
for every `ζ : Fin r → ℂ` with `∑ i, (ζ i)² = 0` and every `t : ℂ`,
`u(t * liftNormal (ν · 0) ζ) = M`. -/
theorem lemma_complex_null_normal_lines {n r k : ℕ} {hr : r ≤ n}
    (nc : NormalCoords n r hr) (hr2 : 2 ≤ r) (hk : 2 ≤ k)
    {u : MvPolynomial (Fin n) ℝ} (hdvd : gradSq u ∣ infLap u)
    (M : ℝ) (c : (Fin (n - r) → ℝ) → ℝ) (hc : ∀ y ∈ nc.U₀, c y < 0)
    (hlow : ∀ y ∈ nc.U₀, ∀ d < 2 * k,
      (vPullbackAt nc y (u - MvPolynomial.C M)).homogeneousComponent d = 0)
    (hlead : ∀ y ∈ nc.U₀,
      (vPullbackAt nc y (u - MvPolynomial.C M)).homogeneousComponent (2 * k) =
        MvPolynomial.C (c y / (2 * (k : ℝ))) * (quadFull r) ^ k)
    {ζ : Fin r → ℂ} (hζ : cdotC ζ ζ = 0) (t : ℂ) :
    MvPolynomial.eval (fun j => t * liftNormal (fun i => nc.ν i 0) ζ j) (ofRealPoly u) = (M : ℂ) := by
  have h := lemma_complex_null_normal_lines_on_patch nc hr2 hk hdvd M c hc hlow hlead
    nc.zero_mem_U₀ hζ t
  simpa [nc.σ_zero] using h

/-- **Lemma 5.4 (`avybc:lines`, point case `r = n`)**:
if `b = 0` is an isolated maximum where `u(z) - M` has lowest degree `2 k` with leading term
`(c₀ / (2 k)) * (z · z)^k` (`c₀ < 0`) and `2 ≤ n`, then `(z · z)^k ∣ u - M`, and
`u(t ζ) = M` for every `ζ : Fin n → ℂ` with `ζ · ζ = 0` and every `t : ℂ`. -/
theorem lemma_complex_null_normal_lines_point {n k : ℕ} (hn2 : 2 ≤ n) (hk : 2 ≤ k)
    {u : MvPolynomial (Fin n) ℝ} (hdvd : gradSq u ∣ infLap u)
    (M c₀ : ℝ) (hc₀ : c₀ < 0)
    (hlow : ∀ d < 2 * k, (u - MvPolynomial.C M).homogeneousComponent d = 0)
    (hlead : (u - MvPolynomial.C M).homogeneousComponent (2 * k) =
      MvPolynomial.C (c₀ / (2 * (k : ℝ))) * (quadFull n) ^ k)
    {ζ : Fin n → ℂ} (hζ : cdotC ζ ζ = 0) (t : ℂ) :
    MvPolynomial.eval (fun j => t * ζ j) (ofRealPoly u) = (M : ℂ) := by
  let nc := pointNormalCoords n
  have hpull_eq : ∀ y : Fin (n - n) → ℝ, ∀ w : MvPolynomial (Fin n) ℝ,
      vPullbackAt nc y w = w := by
    intro y w
    induction w using MvPolynomial.induction_on with
    | C a =>
        simp only [vPullbackAt, vPullback, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
          MvPolynomial.map_C]
        rfl
    | add p q hp hq =>
        have h1 : vPullbackAt nc y (p + q) = vPullbackAt nc y p + vPullbackAt nc y q := by
          simp [vPullbackAt, vPullback, map_add]
        rw [h1, hp, hq]
    | mul_X p j hp =>
        have h1 : vPullbackAt nc y (p * MvPolynomial.X j) =
            vPullbackAt nc y p * vPullbackAt nc y (MvPolynomial.X j) := by
          simp [vPullbackAt, vPullback, map_mul]
        rw [h1, hp]
        congr 1
        simp only [vPullbackAt, vPullback, MvPolynomial.eval₂Hom_X', map_add, map_sum, map_mul,
          MvPolynomial.map_C, MvPolynomial.map_X, Pi.evalRingHom_apply, nc, pointNormalCoords,
          NormalCoords.σ, combine, j.isLt, ↓reduceDIte, Pi.zero_apply, map_zero, zero_add]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
        · intro h; exact absurd (Finset.mem_univ j) h
  have h := lemma_complex_null_normal_lines nc hn2 hk hdvd M (fun _ => c₀) (fun _ _ => hc₀)
    (fun y _ d hd => by rw [hpull_eq y]; exact hlow d hd)
    (fun y _ => by rw [hpull_eq y]; exact hlead) hζ t
  have hlift : liftNormal (fun i => nc.ν i 0) ζ = ζ := by
    ext j
    simp only [liftNormal, nc, pointNormalCoords]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
    · intro h; exact absurd (Finset.mem_univ j) h
  simpa [hlift] using h

end ComplexNullNormalLines

end PHarmonicPoly.TheoremCLines
