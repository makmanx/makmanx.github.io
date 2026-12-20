import LewisContact
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Theorem C — Setup, Exponent & Factorization, Converse Construction, and Strict Monotonicity

This module formalizes Section 5 (Part 2: *The exponent and the first term at an extremum*,
lines 1785–1904) and the converse construction & strict-monotonicity uniqueness (lines 2098–2130)
of `AVY_Dec20.tex`:

1. **Taylor shift & local order helpers**:
   `shiftPoly`, commutation with `pderiv`, `gradSq`, `laplacian`, `infLap`, `pLapPoly`;
   `HasOrderAtLeast`, `polyOrder`, `lowestHomog`; homogeneous component calculus at lowest and
   highest degrees; real identity principle on nonempty open sets; even order `≥ 2` at interior
   local extrema.
2. **Nonvanishing of `F_p(P)`** (`pLapPoly_ne_zero_of_isHomogeneous`,
   `exists_eval_pLapPoly_ne_zero_and_gradSq_pos`):
   For any nonzero homogeneous polynomial `P` of degree `d ≥ 2` and `1 < p`, `p ≠ 2`,
   `pLapPoly p P ≠ 0` and there exists `v ∈ ℝⁿ` with `eval v (pLapPoly p P) ≠ 0` and
   `0 < eval v (gradSq P)`.
3. **Exponent & Factorization Theorem (`theoremC_exponent_and_factorization`)**:
   Under the pointwise `p`-Poisson PDE identity on `{x ∈ Ω | 0 < eval x (gradSq u)}` with `f > 0`
   on `Ω` and `u = 0` on `∂Ω`, proves `p = 2k / (2k - 1)` for some `k ≥ 2`, `order = 2k` at every
   interior local extremum, `(-pLapPoly p u)^(2ℓ) = f^(2ℓ) * (gradSq u)^(3ℓ - 1)` (`ℓ = 2k - 1`),
   UFD root `L ≥ 0` with `gradSq u = L^ℓ`, `gradSq u ∣ -pLapPoly p u`, `gradSq u ∣ infLap u`,
   `gradSq ∣ infLap` for both lowest homogeneous parts at extrema and the top homogeneous part,
   the local normal form `orthSubst Q P_{2k} = radialModel r (c / (2k)) k` with `c = -(f(b)/r)^ℓ < 0`
   and `lowestHomog (orthSubst Q (shiftPoly b L)) = C h * radialQuad n r` (`h^ℓ = c^2`, `h > 0`),
   no interior local minimum, and `u > 0` throughout `Ω`.
4. **Converse Construction & Strict Monotonicity (`theoremC_converse_poly`, `pFlux_strict_mono`)**:
   Explicit polynomial construction on `B_R(a)` for `p = 2k / (2k - 1)` and `f(x) = P(|x - a|²)`,
   everywhere flux identity, classical divergence identity, and strict monotonicity of
   `ξ ↦ |ξ|^{p-2} ξ` for `1 < p`.
-/

noncomputable section

open scoped BigOperators Matrix Topology
open MvPolynomial LewisContact Filter Set

namespace PHarmonicPoly.TheoremCSetup

noncomputable local instance instNormalizationMonoidMvPolynomialReal (n : ℕ) :
    NormalizationMonoid (MvPolynomial (Fin n) ℝ) :=
  UniqueFactorizationMonoid.strongNormalizationMonoid.toNormalizationMonoid

/-! ### Section 1: Taylor shift `shiftPoly` and orthogonal / model helpers -/

section ShiftAndOrth

/-- Translation of variables `X i ↦ X i + C (b i)` on `ℝ[x₁,…,xₙ]`. -/
def shiftPoly {n : ℕ} (b : Fin n → ℝ) :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval (fun i => X i + C (b i))

@[simp]
lemma shiftPoly_C {n : ℕ} (b : Fin n → ℝ) (r : ℝ) :
    shiftPoly b (C r) = C r :=
  AlgHom.commutes (shiftPoly b) r

@[simp]
lemma shiftPoly_X {n : ℕ} (b : Fin n → ℝ) (i : Fin n) :
    shiftPoly b (X i) = X i + C (b i) :=
  MvPolynomial.aeval_X _ i

lemma eval_shiftPoly {n : ℕ} (b x : Fin n → ℝ) (u : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval x (shiftPoly b u) = MvPolynomial.eval (b + x) u := by
  induction u using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, map_add, hp, add_comm]

lemma shiftPoly_zero {n : ℕ} (u : MvPolynomial (Fin n) ℝ) :
    shiftPoly (0 : Fin n → ℝ) u = u := by
  induction u using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

lemma shiftPoly_add {n : ℕ} (b₁ b₂ : Fin n → ℝ) (u : MvPolynomial (Fin n) ℝ) :
    shiftPoly b₂ (shiftPoly b₁ u) = shiftPoly (b₁ + b₂) u := by
  induction u using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
      simp only [map_mul, shiftPoly_X, map_add, shiftPoly_C, hp, Pi.add_apply]
      congr 1
      ring

lemma shiftPoly_neg_shiftPoly {n : ℕ} (b : Fin n → ℝ) (u : MvPolynomial (Fin n) ℝ) :
    shiftPoly (-b) (shiftPoly b u) = u := by
  rw [shiftPoly_add, add_neg_cancel, shiftPoly_zero]

lemma shiftPoly_shiftPoly_neg {n : ℕ} (b : Fin n → ℝ) (u : MvPolynomial (Fin n) ℝ) :
    shiftPoly b (shiftPoly (-b) u) = u := by
  rw [shiftPoly_add, neg_add_cancel, shiftPoly_zero]

lemma shiftPoly_injective {n : ℕ} (b : Fin n → ℝ) :
    Function.Injective (shiftPoly b) :=
  fun _ _ h => by
    have := congr_arg (shiftPoly (-b)) h
    simpa [shiftPoly_neg_shiftPoly] using this

lemma shiftPoly_eq_zero_iff {n : ℕ} (b : Fin n → ℝ) (u : MvPolynomial (Fin n) ℝ) :
    shiftPoly b u = 0 ↔ u = 0 := by
  rw [← map_zero (shiftPoly b)]
  exact (shiftPoly_injective b).eq_iff

lemma shiftPoly_dvd_iff {n : ℕ} (b : Fin n → ℝ) (u v : MvPolynomial (Fin n) ℝ) :
    shiftPoly b u ∣ shiftPoly b v ↔ u ∣ v := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨shiftPoly (-b) q, ?_⟩
    have := congr_arg (shiftPoly (-b)) hq
    simpa [map_mul, shiftPoly_neg_shiftPoly] using this
  · rintro ⟨q, hq⟩
    exact ⟨shiftPoly b q, by rw [hq, map_mul]⟩

lemma pderiv_shiftPoly {n : ℕ} (b : Fin n → ℝ) (i : Fin n) (u : MvPolynomial (Fin n) ℝ) :
    pderiv i (shiftPoly b u) = shiftPoly b (pderiv i u) := by
  classical
  induction u using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
      simp only [map_mul, shiftPoly_X, pderiv_mul, map_add, pderiv_C, add_zero,
        pderiv_X, Pi.single_apply, hp]
      split_ifs <;> simp

lemma gradSq_shiftPoly {n : ℕ} (b : Fin n → ℝ) (u : MvPolynomial (Fin n) ℝ) :
    gradSq (shiftPoly b u) = shiftPoly b (gradSq u) := by
  simp only [gradSq, map_sum, map_pow, pderiv_shiftPoly]

lemma laplacian_shiftPoly {n : ℕ} (b : Fin n → ℝ) (u : MvPolynomial (Fin n) ℝ) :
    laplacian (shiftPoly b u) = shiftPoly b (laplacian u) := by
  simp only [laplacian, map_sum, pderiv_shiftPoly]

lemma infLap_shiftPoly {n : ℕ} (b : Fin n → ℝ) (u : MvPolynomial (Fin n) ℝ) :
    infLap (shiftPoly b u) = shiftPoly b (infLap u) := by
  simp only [infLap, map_sum, map_mul, pderiv_shiftPoly]

lemma pLapPoly_shiftPoly {n : ℕ} (b : Fin n → ℝ) (p : ℝ) (u : MvPolynomial (Fin n) ℝ) :
    pLapPoly p (shiftPoly b u) = shiftPoly b (pLapPoly p u) := by
  simp only [pLapPoly, map_add, map_mul, shiftPoly_C,
    gradSq_shiftPoly, laplacian_shiftPoly, infLap_shiftPoly]

lemma pderiv_sub_C {n : ℕ} (c : ℝ) (i : Fin n) (u : MvPolynomial (Fin n) ℝ) :
    pderiv i (u - C c) = pderiv i u := by
  simp [map_sub]

lemma gradSq_sub_C {n : ℕ} (c : ℝ) (u : MvPolynomial (Fin n) ℝ) :
    gradSq (u - C c) = gradSq u := by
  simp only [gradSq, pderiv_sub_C]

lemma laplacian_sub_C {n : ℕ} (c : ℝ) (u : MvPolynomial (Fin n) ℝ) :
    laplacian (u - C c) = laplacian u := by
  simp only [laplacian, pderiv_sub_C]

lemma infLap_sub_C {n : ℕ} (c : ℝ) (u : MvPolynomial (Fin n) ℝ) :
    infLap (u - C c) = infLap u := by
  simp only [infLap, pderiv_sub_C]

lemma pLapPoly_sub_C {n : ℕ} (c p : ℝ) (u : MvPolynomial (Fin n) ℝ) :
    pLapPoly p (u - C c) = pLapPoly p u := by
  simp only [pLapPoly, gradSq_sub_C, laplacian_sub_C, infLap_sub_C]

private lemma totalDegree_finset_sum_le {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) ℝ) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup (fun i => (f i).totalDegree) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sup_insert]
      exact le_trans (totalDegree_add _ _) (max_le_max le_rfl ih)

private lemma totalDegree_finset_prod_le {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) ℝ) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact le_trans (totalDegree_mul _ _) (Nat.add_le_add_left ih _)

private lemma totalDegree_pow_le {n : ℕ} (u : MvPolynomial (Fin n) ℝ) (m : ℕ) :
    (u ^ m).totalDegree ≤ m * u.totalDegree := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ, Nat.succ_mul]
      exact le_trans (totalDegree_mul _ _) (Nat.add_le_add_right ih _)

private lemma totalDegree_shiftPoly_le {n : ℕ} (b : Fin n → ℝ) (u : MvPolynomial (Fin n) ℝ) :
    (shiftPoly b u).totalDegree ≤ u.totalDegree := by
  conv_lhs => rw [u.as_sum, map_sum]
  refine le_trans (totalDegree_finset_sum_le _ _) (Finset.sup_le fun d hd => ?_)
  rw [MvPolynomial.monomial_eq, map_mul, shiftPoly_C, Finsupp.prod, map_prod]
  refine le_trans (totalDegree_mul _ _) ?_
  rw [totalDegree_C, zero_add]
  refine le_trans (totalDegree_finset_prod_le _ _) ?_
  have hterm : ∑ i ∈ d.support, (shiftPoly b (X i ^ d i)).totalDegree ≤
      ∑ i ∈ d.support, d i := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [map_pow, shiftPoly_X]
    have h1 : (X i + C (b i) : MvPolynomial (Fin n) ℝ).totalDegree ≤ 1 := by
      refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
      · simp [totalDegree_X]
      · simp
    exact le_trans (totalDegree_pow_le _ _) (by simpa using Nat.mul_le_mul_left (d i) h1)
  exact le_trans hterm (MvPolynomial.le_totalDegree hd)

lemma totalDegree_shiftPoly {n : ℕ} (b : Fin n → ℝ) (u : MvPolynomial (Fin n) ℝ) :
    (shiftPoly b u).totalDegree = u.totalDegree := by
  refine le_antisymm (totalDegree_shiftPoly_le b u) ?_
  simpa [shiftPoly_neg_shiftPoly] using totalDegree_shiftPoly_le (-b) (shiftPoly b u)

lemma eval_orthSubst {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (u : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval x (orthSubst Q u) = MvPolynomial.eval (Q.mulVec x) u := by
  induction u using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
      simp only [map_mul, orthSubst_X, hp, map_sum, eval_C, eval_X, Matrix.mulVec, dotProduct]

lemma homogeneousComponent_orthSubst {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (k : ℕ)
    (u : MvPolynomial (Fin n) ℝ) :
    homogeneousComponent k (orthSubst Q u) = orthSubst Q (homogeneousComponent k u) := by
  conv_lhs => rw [← sum_homogeneousComponent u, map_sum, map_sum]
  have hterm : ∀ d ∈ Finset.range (u.totalDegree + 1),
      homogeneousComponent k (orthSubst Q (homogeneousComponent d u)) =
        if k = d then orthSubst Q (homogeneousComponent d u) else 0 := by
    intro d _
    exact homogeneousComponent_of_mem
      (isHomogeneous_orthSubst Q (homogeneousComponent_isHomogeneous d u))
  rw [Finset.sum_congr rfl hterm]
  by_cases hk : k ∈ Finset.range (u.totalDegree + 1)
  · rw [Finset.sum_eq_single k]
    · simp
    · intro d _ hdk
      simp [Ne.symm hdk]
    · intro hmem
      exact False.elim (hmem hk)
  · rw [Finset.sum_eq_zero]
    · have hgt : u.totalDegree < k := by
        rw [Finset.mem_range] at hk
        omega
      rw [homogeneousComponent_eq_zero k u hgt, map_zero]
    · intro d hd
      have hne : k ≠ d := fun h => hk (h ▸ hd)
      simp [hne]

lemma radialQuad_one {n : ℕ} [NeZero n] {R : Type*} [CommRing R] :
    (radialQuad n 1 : MvPolynomial (Fin n) R) = X 0 ^ 2 := by
  have h0lt : (0 : Fin n).val < 1 := by simp
  rw [radialQuad]
  rw [Finset.sum_eq_single (0 : Fin n)]
  · intro i hi hne
    have hlt : i.val < 1 := (Finset.mem_filter.mp hi).2
    exact False.elim (hne (Fin.ext (by omega)))
  · intro hnot
    exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0lt⟩))

lemma radialModel_one {n : ℕ} [NeZero n] {R : Type*} [CommRing R] (A : R) (k : ℕ) :
    (radialModel (n := n) 1 A k : MvPolynomial (Fin n) R) = planeModel A (2 * k) := by
  rw [radialModel, radialQuad_one, planeModel, ← pow_mul]

lemma eval_pi_single_radialQuad {n r : ℕ} [NeZero n] (hr : 1 ≤ r) :
    MvPolynomial.eval (Pi.single (0 : Fin n) (1 : ℝ))
      (radialQuad n r : MvPolynomial (Fin n) ℝ) = 1 := by
  have h0lt : (0 : Fin n).val < 1 := by simp
  rw [radialQuad, map_sum]
  rw [Finset.sum_eq_single (0 : Fin n)]
  · simp [map_pow, eval_X, Pi.single_eq_same]
  · intro i _ hi
    simp [map_pow, eval_X, Pi.single_eq_of_ne hi]
  · intro hnot
    exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩))

end ShiftAndOrth

/-! ### Section 2: Order of vanishing, lowest/highest homogeneous parts, and local extrema -/

section OrderAndHomogeneous

/-- `u` vanishes to order at least `j` at the origin: all homogeneous components of degree `< j`
are zero. -/
def HasOrderAtLeast {n : ℕ} (j : ℕ) (u : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ d < j, homogeneousComponent d u = 0

/-- Minimum homogeneous degree of `u` (with `polyOrder 0 = 0`). -/
def polyOrder {n : ℕ} (u : MvPolynomial (Fin n) ℝ) : ℕ :=
  if h : u.support.Nonempty then
    (u.support.image Finsupp.degree).min' (h.image _)
  else 0

/-- Lowest nonzero homogeneous part of `u` (and `0` when `u = 0`). -/
def lowestHomog {n : ℕ} (u : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  homogeneousComponent (polyOrder u) u

lemma lowestHomog_isHomogeneous {n : ℕ} (u : MvPolynomial (Fin n) ℝ) :
    (lowestHomog u).IsHomogeneous (polyOrder u) :=
  homogeneousComponent_isHomogeneous (polyOrder u) u

lemma homogeneousComponent_ne_zero_of_mem_image {n : ℕ} {u : MvPolynomial (Fin n) ℝ} {k : ℕ}
    (hk : k ∈ u.support.image Finsupp.degree) :
    homogeneousComponent k u ≠ 0 := by
  rw [← MvPolynomial.support_nonempty, support_homogeneousComponent]
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
  exact ⟨m, Finset.mem_filter.mpr ⟨hm, rfl⟩⟩

lemma mem_image_of_homogeneousComponent_ne_zero {n : ℕ} {u : MvPolynomial (Fin n) ℝ} {k : ℕ}
    (hk : homogeneousComponent k u ≠ 0) :
    k ∈ u.support.image Finsupp.degree := by
  rw [← MvPolynomial.support_nonempty, support_homogeneousComponent] at hk
  obtain ⟨m, hm⟩ := hk
  rw [Finset.mem_filter] at hm
  exact Finset.mem_image.mpr ⟨m, hm.1, hm.2⟩

lemma lowestHomog_ne_zero {n : ℕ} {u : MvPolynomial (Fin n) ℝ} (hu : u ≠ 0) :
    lowestHomog u ≠ 0 := by
  have hne : u.support.Nonempty := MvPolynomial.support_nonempty.mpr hu
  have hord : polyOrder u = (u.support.image Finsupp.degree).min' (hne.image _) := by
    simp [polyOrder, hne]
  rw [lowestHomog, hord]
  exact homogeneousComponent_ne_zero_of_mem_image (Finset.min'_mem _ _)

lemma hasOrderAtLeast_polyOrder {n : ℕ} (u : MvPolynomial (Fin n) ℝ) :
    HasOrderAtLeast (polyOrder u) u := by
  intro d hd
  by_cases hu : u = 0
  · subst hu; simp
  · have hne : u.support.Nonempty := MvPolynomial.support_nonempty.mpr hu
    have hord : polyOrder u = (u.support.image Finsupp.degree).min' (hne.image _) := by
      simp [polyOrder, hne]
    by_contra h0
    have hle := Finset.min'_le (u.support.image Finsupp.degree) d
      (mem_image_of_homogeneousComponent_ne_zero h0)
    omega

lemma polyOrder_le_of_homogeneousComponent_ne_zero {n : ℕ} {u : MvPolynomial (Fin n) ℝ} {k : ℕ}
    (hk : homogeneousComponent k u ≠ 0) :
    polyOrder u ≤ k := by
  by_contra hlt
  push Not at hlt
  exact hk (hasOrderAtLeast_polyOrder u k hlt)

lemma polyOrder_eq_of_hasOrderAtLeast {n : ℕ} {u : MvPolynomial (Fin n) ℝ} {j : ℕ}
    (hord : HasOrderAtLeast j u) (hne : homogeneousComponent j u ≠ 0) :
    polyOrder u = j := by
  refine le_antisymm (polyOrder_le_of_homogeneousComponent_ne_zero hne) ?_
  have hu0 : u ≠ 0 := fun h => hne (by simp [h])
  by_contra hlt
  push Not at hlt
  exact lowestHomog_ne_zero hu0 (hord (polyOrder u) hlt)

lemma polyOrder_le_totalDegree {n : ℕ} {u : MvPolynomial (Fin n) ℝ} (hu : u ≠ 0) :
    polyOrder u ≤ u.totalDegree := by
  by_contra hgt
  push Not at hgt
  exact lowestHomog_ne_zero hu (homogeneousComponent_eq_zero (polyOrder u) u hgt)

lemma polyOrder_neg {n : ℕ} (u : MvPolynomial (Fin n) ℝ) :
    polyOrder (-u) = polyOrder u := by
  simp only [polyOrder, MvPolynomial.support_neg]

lemma lowestHomog_neg {n : ℕ} (u : MvPolynomial (Fin n) ℝ) :
    lowestHomog (-u) = -lowestHomog u := by
  rw [lowestHomog, polyOrder_neg, map_neg, lowestHomog]

lemma polyOrder_of_isHomogeneous {n m : ℕ} {u : MvPolynomial (Fin n) ℝ}
    (hu0 : u ≠ 0) (hu : u.IsHomogeneous m) :
    polyOrder u = m := by
  refine polyOrder_eq_of_hasOrderAtLeast (fun d hd => ?_) ?_
  · rw [homogeneousComponent_of_mem hu]
    simp [Nat.ne_of_lt hd]
  · rwa [homogeneousComponent_eq_self hu]

lemma lowestHomog_of_isHomogeneous {n m : ℕ} {u : MvPolynomial (Fin n) ℝ}
    (hu0 : u ≠ 0) (hu : u.IsHomogeneous m) :
    lowestHomog u = u := by
  rw [lowestHomog, polyOrder_of_isHomogeneous hu0 hu, homogeneousComponent_eq_self hu]

lemma homogeneousComponent_mul {n : ℕ} (m : ℕ) (f g : MvPolynomial (Fin n) ℝ) :
    homogeneousComponent m (f * g) =
      ∑ i ∈ Finset.range (f.totalDegree + 1),
        ∑ j ∈ Finset.range (g.totalDegree + 1),
          if m = i + j then homogeneousComponent i f * homogeneousComponent j g else 0 := by
  conv_lhs => rw [← sum_homogeneousComponent f, ← sum_homogeneousComponent g]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact homogeneousComponent_of_mem
    ((homogeneousComponent_isHomogeneous i f).mul (homogeneousComponent_isHomogeneous j g))

lemma hasOrderAtLeast_add {n j : ℕ} {f g : MvPolynomial (Fin n) ℝ}
    (hf : HasOrderAtLeast j f) (hg : HasOrderAtLeast j g) :
    HasOrderAtLeast j (f + g) := by
  intro d hd
  rw [map_add, hf d hd, hg d hd, add_zero]

lemma hasOrderAtLeast_sum {n j : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) ℝ) (hf : ∀ i ∈ s, HasOrderAtLeast j (f i)) :
    HasOrderAtLeast j (∑ i ∈ s, f i) := by
  intro d hd
  rw [map_sum]
  exact Finset.sum_eq_zero fun i hi => hf i hi d hd

lemma hasOrderAtLeast_C_mul {n j : ℕ} (c : ℝ) {f : MvPolynomial (Fin n) ℝ}
    (hf : HasOrderAtLeast j f) :
    HasOrderAtLeast j (C c * f) := by
  intro d hd
  have hsmul : C c * f = c • f := (MvPolynomial.smul_eq_C_mul f c).symm
  rw [hsmul, map_smul, hf d hd, smul_zero]

lemma hasOrderAtLeast_mul {n a b : ℕ} {f g : MvPolynomial (Fin n) ℝ}
    (hf : HasOrderAtLeast a f) (hg : HasOrderAtLeast b g) :
    HasOrderAtLeast (a + b) (f * g) := by
  intro m hm
  rw [homogeneousComponent_mul]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs with heq
  · by_cases hi : i < a
    · rw [hf i hi, zero_mul]
    · have hj : j < b := by omega
      rw [hg j hj, mul_zero]
  · rfl

lemma homogeneousComponent_mul_low {n a b : ℕ} {f g : MvPolynomial (Fin n) ℝ}
    (hf : HasOrderAtLeast a f) (hg : HasOrderAtLeast b g) :
    homogeneousComponent (a + b) (f * g) =
      homogeneousComponent a f * homogeneousComponent b g := by
  rw [homogeneousComponent_mul]
  by_cases ha : a ∈ Finset.range (f.totalDegree + 1)
  · by_cases hb : b ∈ Finset.range (g.totalDegree + 1)
    · rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro j _ hjb
          split_ifs with heq
          · exfalso; exact hjb (by omega)
          · rfl
        · intro hnot; exact False.elim (hnot hb)
      · intro i _ hia
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs with heq
        · by_cases hi : i < a
          · rw [hf i hi, zero_mul]
          · have hj : j < b := by omega
            rw [hg j hj, mul_zero]
        · rfl
      · intro hnot; exact False.elim (hnot ha)
    · have hgt : g.totalDegree < b := by rw [Finset.mem_range] at hb; omega
      rw [homogeneousComponent_eq_zero b g hgt, mul_zero]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
      have hjb : j < b := by rw [Finset.mem_range] at hj; omega
      rw [hg j hjb, mul_zero, ite_self]
  · have hgt : f.totalDegree < a := by rw [Finset.mem_range] at ha; omega
    rw [homogeneousComponent_eq_zero a f hgt, zero_mul]
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => ?_
    have hia : i < a := by rw [Finset.mem_range] at hi; omega
    rw [hf i hia, zero_mul, ite_self]

lemma homogeneousComponent_mul_top {n a b : ℕ} {f g : MvPolynomial (Fin n) ℝ}
    (hf : f.totalDegree ≤ a) (hg : g.totalDegree ≤ b) :
    homogeneousComponent (a + b) (f * g) =
      homogeneousComponent a f * homogeneousComponent b g := by
  rw [homogeneousComponent_mul]
  by_cases ha : a ∈ Finset.range (f.totalDegree + 1)
  · by_cases hb : b ∈ Finset.range (g.totalDegree + 1)
    · rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro j _ hjb
          split_ifs with heq
          · exfalso; exact hjb (by omega)
          · rfl
        · intro hnot; exact False.elim (hnot hb)
      · intro i hi hia
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_range] at hi hj
        split_ifs with heq
        · exfalso; omega
        · rfl
      · intro hnot; exact False.elim (hnot ha)
    · have hgt : g.totalDegree < b := by rw [Finset.mem_range] at hb; omega
      rw [homogeneousComponent_eq_zero b g hgt, mul_zero]
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hi hj
      split_ifs with heq
      · exfalso; omega
      · rfl
  · have hgt : f.totalDegree < a := by rw [Finset.mem_range] at ha; omega
    rw [homogeneousComponent_eq_zero a f hgt, zero_mul]
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hi hj
    split_ifs with heq
    · exfalso; omega
    · rfl

lemma polyOrder_mul {n : ℕ} {f g : MvPolynomial (Fin n) ℝ} (hf : f ≠ 0) (hg : g ≠ 0) :
    polyOrder (f * g) = polyOrder f + polyOrder g := by
  refine polyOrder_eq_of_hasOrderAtLeast
    (hasOrderAtLeast_mul (hasOrderAtLeast_polyOrder f) (hasOrderAtLeast_polyOrder g)) ?_
  rw [homogeneousComponent_mul_low (hasOrderAtLeast_polyOrder f) (hasOrderAtLeast_polyOrder g)]
  exact mul_ne_zero (lowestHomog_ne_zero hf) (lowestHomog_ne_zero hg)

lemma lowestHomog_mul {n : ℕ} {f g : MvPolynomial (Fin n) ℝ} (hf : f ≠ 0) (hg : g ≠ 0) :
    lowestHomog (f * g) = lowestHomog f * lowestHomog g := by
  rw [lowestHomog, polyOrder_mul hf hg]
  exact homogeneousComponent_mul_low (hasOrderAtLeast_polyOrder f) (hasOrderAtLeast_polyOrder g)

lemma polyOrder_pow {n : ℕ} {f : MvPolynomial (Fin n) ℝ} (hf : f ≠ 0) (m : ℕ) :
    polyOrder (f ^ m) = m * polyOrder f := by
  induction m with
  | zero =>
      simp only [pow_zero, zero_mul]
      exact polyOrder_of_isHomogeneous one_ne_zero (MvPolynomial.isHomogeneous_one (Fin n) ℝ)
  | succ m ih =>
      rw [pow_succ, polyOrder_mul (pow_ne_zero m hf) hf, ih]
      ring

lemma lowestHomog_pow {n : ℕ} {f : MvPolynomial (Fin n) ℝ} (hf : f ≠ 0) (m : ℕ) :
    lowestHomog (f ^ m) = (lowestHomog f) ^ m := by
  induction m with
  | zero =>
      simp only [pow_zero]
      exact lowestHomog_of_isHomogeneous one_ne_zero (MvPolynomial.isHomogeneous_one (Fin n) ℝ)
  | succ m ih =>
      rw [pow_succ, pow_succ, lowestHomog_mul (pow_ne_zero m hf) hf, ih]

lemma polyOrder_orthSubst {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q * Qᵀ = 1)
    (u : MvPolynomial (Fin n) ℝ) :
    polyOrder (orthSubst Q u) = polyOrder u := by
  by_cases hu : u = 0
  · subst hu; simp
  · refine polyOrder_eq_of_hasOrderAtLeast ?_ ?_
    · intro d hd
      rw [homogeneousComponent_orthSubst, hasOrderAtLeast_polyOrder u d hd, map_zero]
    · rw [homogeneousComponent_orthSubst]
      intro h0
      exact lowestHomog_ne_zero hu (orthSubst_injective hQ (by simpa [lowestHomog] using h0))

lemma lowestHomog_orthSubst {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q * Qᵀ = 1)
    (u : MvPolynomial (Fin n) ℝ) :
    lowestHomog (orthSubst Q u) = orthSubst Q (lowestHomog u) := by
  rw [lowestHomog, polyOrder_orthSubst hQ, homogeneousComponent_orthSubst, lowestHomog]

lemma homogeneousComponent_pderiv {n : ℕ} (k : ℕ) (i : Fin n) (w : MvPolynomial (Fin n) ℝ) :
    homogeneousComponent k (pderiv i w) = pderiv i (homogeneousComponent (k + 1) w) := by
  conv_lhs => rw [← sum_homogeneousComponent w, map_sum, map_sum]
  have hterm : ∀ d ∈ Finset.range (w.totalDegree + 1),
      homogeneousComponent k (pderiv i (homogeneousComponent d w)) =
        if d = k + 1 then pderiv i (homogeneousComponent d w) else 0 := by
    intro d _
    cases d with
    | zero =>
        have h0deg : (homogeneousComponent 0 w).totalDegree = 0 :=
          Nat.eq_zero_of_le_zero (homogeneousComponent_isHomogeneous 0 w).totalDegree_le
        rw [totalDegree_eq_zero_iff_eq_C.mp h0deg, pderiv_C, map_zero]
        simp
    | succ d' =>
        have hhom : (pderiv i (homogeneousComponent (d' + 1) w)).IsHomogeneous d' := by
          simpa using isHomogeneous_pderiv (homogeneousComponent_isHomogeneous (d' + 1) w) i
        rw [homogeneousComponent_of_mem hhom]
        by_cases hdk : d' = k
        · subst hdk; simp
        · simp [hdk, Ne.symm hdk]
  rw [Finset.sum_congr rfl hterm]
  by_cases hk : k + 1 ∈ Finset.range (w.totalDegree + 1)
  · rw [Finset.sum_eq_single (k + 1)]
    · simp
    · intro d _ hdk; simp [hdk]
    · intro hnot; exact False.elim (hnot hk)
  · rw [Finset.sum_eq_zero]
    · have hgt : w.totalDegree < k + 1 := by rw [Finset.mem_range] at hk; omega
      rw [homogeneousComponent_eq_zero (k + 1) w hgt, map_zero]
    · intro d hd
      have hne : d ≠ k + 1 := fun h => hk (h ▸ hd)
      simp [hne]

lemma hasOrderAtLeast_pderiv {n j : ℕ} {w : MvPolynomial (Fin n) ℝ}
    (hw : HasOrderAtLeast j w) (i : Fin n) :
    HasOrderAtLeast (j - 1) (pderiv i w) := by
  intro d hd
  rw [homogeneousComponent_pderiv, hw (d + 1) (by omega), map_zero]

lemma homogeneousComponent_pderiv_low {n j : ℕ} (hj : 1 ≤ j) (i : Fin n)
    (w : MvPolynomial (Fin n) ℝ) :
    homogeneousComponent (j - 1) (pderiv i w) = pderiv i (homogeneousComponent j w) := by
  rw [homogeneousComponent_pderiv, Nat.sub_add_cancel hj]

lemma hasOrderAtLeast_gradSq {n j : ℕ} (hj : 1 ≤ j) {w : MvPolynomial (Fin n) ℝ}
    (hw : HasOrderAtLeast j w) :
    HasOrderAtLeast (2 * j - 2) (gradSq w) := by
  refine hasOrderAtLeast_sum _ _ fun i _ => ?_
  have h2 : (j - 1) + (j - 1) = 2 * j - 2 := by omega
  rw [pow_two, ← h2]
  exact hasOrderAtLeast_mul (hasOrderAtLeast_pderiv hw i) (hasOrderAtLeast_pderiv hw i)

lemma homogeneousComponent_gradSq_low {n j : ℕ} (hj : 1 ≤ j) {w : MvPolynomial (Fin n) ℝ}
    (hw : HasOrderAtLeast j w) :
    homogeneousComponent (2 * j - 2) (gradSq w) = gradSq (homogeneousComponent j w) := by
  simp only [gradSq, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : (j - 1) + (j - 1) = 2 * j - 2 := by omega
  rw [pow_two, pow_two, ← h2,
    homogeneousComponent_mul_low (hasOrderAtLeast_pderiv hw i) (hasOrderAtLeast_pderiv hw i),
    homogeneousComponent_pderiv_low hj i w]

lemma hasOrderAtLeast_laplacian {n j : ℕ} (hj : 2 ≤ j) {w : MvPolynomial (Fin n) ℝ}
    (hw : HasOrderAtLeast j w) :
    HasOrderAtLeast (j - 2) (laplacian w) := by
  refine hasOrderAtLeast_sum _ _ fun i _ => ?_
  have h2 : j - 1 - 1 = j - 2 := by omega
  rw [← h2]
  exact hasOrderAtLeast_pderiv (hasOrderAtLeast_pderiv hw i) i

lemma homogeneousComponent_laplacian_low {n j : ℕ} (hj : 2 ≤ j) {w : MvPolynomial (Fin n) ℝ} :
    homogeneousComponent (j - 2) (laplacian w) = laplacian (homogeneousComponent j w) := by
  simp only [laplacian, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : j - 2 + 1 = j - 1 := by omega
  rw [homogeneousComponent_pderiv, h2, homogeneousComponent_pderiv_low (by omega) i w]

lemma hasOrderAtLeast_infLap {n j : ℕ} (hj : 2 ≤ j) {w : MvPolynomial (Fin n) ℝ}
    (hw : HasOrderAtLeast j w) :
    HasOrderAtLeast (3 * j - 4) (infLap w) := by
  refine hasOrderAtLeast_sum _ _ fun i _ => hasOrderAtLeast_sum _ _ fun k _ => ?_
  have h3 : (j - 1) + (j - 1) + (j - 2) = 3 * j - 4 := by omega
  have h2 : j - 1 - 1 = j - 2 := by omega
  rw [← h3]
  refine hasOrderAtLeast_mul
    (hasOrderAtLeast_mul (hasOrderAtLeast_pderiv hw i) (hasOrderAtLeast_pderiv hw k)) ?_
  rw [← h2]
  exact hasOrderAtLeast_pderiv (hasOrderAtLeast_pderiv hw k) i

lemma homogeneousComponent_infLap_low {n j : ℕ} (hj : 2 ≤ j) {w : MvPolynomial (Fin n) ℝ}
    (hw : HasOrderAtLeast j w) :
    homogeneousComponent (3 * j - 4) (infLap w) = infLap (homogeneousComponent j w) := by
  simp only [infLap, map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  have h3 : ((j - 1) + (j - 1)) + (j - 2) = 3 * j - 4 := by omega
  have h2 : j - 1 - 1 = j - 2 := by omega
  have h2' : j - 2 + 1 = j - 1 := by omega
  rw [← h3,
    homogeneousComponent_mul_low
      (hasOrderAtLeast_mul (hasOrderAtLeast_pderiv hw i) (hasOrderAtLeast_pderiv hw k))
      (h2 ▸ hasOrderAtLeast_pderiv (hasOrderAtLeast_pderiv hw k) i),
    homogeneousComponent_mul_low (hasOrderAtLeast_pderiv hw i) (hasOrderAtLeast_pderiv hw k),
    homogeneousComponent_pderiv_low (by omega) i w,
    homogeneousComponent_pderiv_low (by omega) k w,
    homogeneousComponent_pderiv, h2', homogeneousComponent_pderiv_low (by omega) k w]

lemma hasOrderAtLeast_pLapPoly {n j : ℕ} (hj : 2 ≤ j) (p : ℝ) {w : MvPolynomial (Fin n) ℝ}
    (hw : HasOrderAtLeast j w) :
    HasOrderAtLeast (3 * j - 4) (pLapPoly p w) := by
  have hadd : (2 * j - 2) + (j - 2) = 3 * j - 4 := by omega
  exact hasOrderAtLeast_add
    (hadd ▸ hasOrderAtLeast_mul (hasOrderAtLeast_gradSq (by omega) hw)
      (hasOrderAtLeast_laplacian hj hw))
    (hasOrderAtLeast_C_mul (p - 2) (hasOrderAtLeast_infLap hj hw))

lemma homogeneousComponent_pLapPoly_low {n j : ℕ} (hj : 2 ≤ j) (p : ℝ)
    {w : MvPolynomial (Fin n) ℝ} (hw : HasOrderAtLeast j w) :
    homogeneousComponent (3 * j - 4) (pLapPoly p w) = pLapPoly p (homogeneousComponent j w) := by
  have hadd : (2 * j - 2) + (j - 2) = 3 * j - 4 := by omega
  simp only [pLapPoly, map_add]
  congr 1
  · rw [← hadd,
      homogeneousComponent_mul_low (hasOrderAtLeast_gradSq (by omega) hw)
        (hasOrderAtLeast_laplacian hj hw),
      homogeneousComponent_gradSq_low (by omega) hw,
      homogeneousComponent_laplacian_low hj]
  · have hsmul : C (p - 2) * infLap w = (p - 2) • infLap w :=
      (MvPolynomial.smul_eq_C_mul _ _).symm
    have hsmul' : C (p - 2) * infLap (homogeneousComponent j w) =
        (p - 2) • infLap (homogeneousComponent j w) :=
      (MvPolynomial.smul_eq_C_mul _ _).symm
    rw [hsmul, map_smul, homogeneousComponent_infLap_low hj hw, ← hsmul']

private lemma totalDegree_pderiv_le_real {n : ℕ} (i : Fin n) (u : MvPolynomial (Fin n) ℝ) :
    (pderiv i u).totalDegree ≤ u.totalDegree - 1 := by
  rw [← totalDegree_ofRealPoly (pderiv i u), ← pderiv_ofRealPoly, ← totalDegree_ofRealPoly u]
  exact totalDegree_pderiv_le i (ofRealPoly u)

lemma totalDegree_mul_eq_add_real {n : ℕ} {f g : MvPolynomial (Fin n) ℝ}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).totalDegree = f.totalDegree + g.totalDegree := by
  rw [← totalDegree_ofRealPoly (f * g), map_mul,
    totalDegree_mul_eq_add_of_ne_zero (ofRealPoly_ne_zero_iff.mpr hf) (ofRealPoly_ne_zero_iff.mpr hg),
    totalDegree_ofRealPoly, totalDegree_ofRealPoly]

lemma totalDegree_eq_zero_of_isUnit_real {n : ℕ} {u : MvPolynomial (Fin n) ℝ}
    (hu : IsUnit u) : u.totalDegree = 0 := by
  rw [← totalDegree_ofRealPoly u]
  exact totalDegree_eq_zero_of_isUnit (hu.map ofRealPoly)

lemma gradSq_ne_zero_of_isHomogeneous {n m : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (hP0 : P ≠ 0) (hm : 1 ≤ m) (hP : P.IsHomogeneous m) :
    gradSq P ≠ 0 := by
  intro h0
  apply gradSq_ofRealPoly_ne_zero hP0 hm hP
  rw [gradSq_ofRealPoly, h0, map_zero]

lemma homogeneousComponent_gradSq_top {n d : ℕ} (hd : 1 ≤ d) {u : MvPolynomial (Fin n) ℝ}
    (hu : u.totalDegree ≤ d) :
    homogeneousComponent (2 * d - 2) (gradSq u) = gradSq (homogeneousComponent d u) := by
  simp only [gradSq, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : (d - 1) + (d - 1) = 2 * d - 2 := by omega
  have hpd : (pderiv i u).totalDegree ≤ d - 1 :=
    le_trans (totalDegree_pderiv_le_real i u) (by omega)
  rw [pow_two, pow_two, ← h2, homogeneousComponent_mul_top hpd hpd,
    homogeneousComponent_pderiv_low hd i u]

lemma homogeneousComponent_infLap_top {n d : ℕ} (hd : 2 ≤ d) {u : MvPolynomial (Fin n) ℝ}
    (hu : u.totalDegree ≤ d) :
    homogeneousComponent (3 * d - 4) (infLap u) = infLap (homogeneousComponent d u) := by
  simp only [infLap, map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  have h3 : ((d - 1) + (d - 1)) + (d - 2) = 3 * d - 4 := by omega
  have h2' : d - 2 + 1 = d - 1 := by omega
  have hpdi : (pderiv i u).totalDegree ≤ d - 1 :=
    le_trans (totalDegree_pderiv_le_real i u) (by omega)
  have hpdk : (pderiv k u).totalDegree ≤ d - 1 :=
    le_trans (totalDegree_pderiv_le_real k u) (by omega)
  have hpdik : (pderiv i (pderiv k u)).totalDegree ≤ d - 2 :=
    le_trans (totalDegree_pderiv_le_real i (pderiv k u)) (by omega)
  have hmul : (pderiv i u * pderiv k u).totalDegree ≤ (d - 1) + (d - 1) :=
    le_trans (totalDegree_mul _ _) (Nat.add_le_add hpdi hpdk)
  rw [← h3, homogeneousComponent_mul_top hmul hpdik, homogeneousComponent_mul_top hpdi hpdk,
    homogeneousComponent_pderiv_low (by omega) i u,
    homogeneousComponent_pderiv_low (by omega) k u,
    homogeneousComponent_pderiv, h2', homogeneousComponent_pderiv_low (by omega) k u]

lemma totalDegree_gradSq_le_real {n d : ℕ} (hd : 1 ≤ d) {u : MvPolynomial (Fin n) ℝ}
    (hu : u.totalDegree ≤ d) :
    (gradSq u).totalDegree ≤ 2 * d - 2 := by
  rw [gradSq]
  refine le_trans (totalDegree_finset_sum_le _ _) (Finset.sup_le fun i _ => ?_)
  rw [pow_two]
  have hp : (pderiv i u).totalDegree ≤ d - 1 :=
    le_trans (totalDegree_pderiv_le_real i u) (by omega)
  exact le_trans (totalDegree_mul _ _) (by omega)

lemma totalDegree_infLap_le_real {n d : ℕ} (hd : 2 ≤ d) {u : MvPolynomial (Fin n) ℝ}
    (hu : u.totalDegree ≤ d) :
    (infLap u).totalDegree ≤ 3 * d - 4 := by
  rw [infLap]
  refine le_trans (totalDegree_finset_sum_le _ _) (Finset.sup_le fun i _ => ?_)
  refine le_trans (totalDegree_finset_sum_le _ _) (Finset.sup_le fun k _ => ?_)
  have hpdi : (pderiv i u).totalDegree ≤ d - 1 :=
    le_trans (totalDegree_pderiv_le_real i u) (by omega)
  have hpdk : (pderiv k u).totalDegree ≤ d - 1 :=
    le_trans (totalDegree_pderiv_le_real k u) (by omega)
  have hpdik : (pderiv i (pderiv k u)).totalDegree ≤ d - 2 :=
    le_trans (totalDegree_pderiv_le_real i (pderiv k u)) (by omega)
  exact le_trans (totalDegree_mul _ _)
    (le_trans (Nat.add_le_add_right (le_trans (totalDegree_mul _ _) (Nat.add_le_add hpdi hpdk)) _)
      (by omega))

/-- If `gradSq u ∣ infLap u`, then the lowest homogeneous part `P` of `shiftPoly b u - C (eval b u)`
also satisfies `gradSq P ∣ infLap P` whenever `2 ≤ polyOrder (shiftPoly b u - C (eval b u))`. -/
theorem gradSq_dvd_infLap_lowestHomog {n : ℕ} (b : Fin n → ℝ) {u : MvPolynomial (Fin n) ℝ}
    (hdvd : gradSq u ∣ infLap u)
    (hw0 : shiftPoly b u - C (MvPolynomial.eval b u) ≠ 0)
    (hj : 2 ≤ polyOrder (shiftPoly b u - C (MvPolynomial.eval b u))) :
    gradSq (lowestHomog (shiftPoly b u - C (MvPolynomial.eval b u))) ∣
      infLap (lowestHomog (shiftPoly b u - C (MvPolynomial.eval b u))) := by
  set w := shiftPoly b u - C (MvPolynomial.eval b u)
  set j := polyOrder w
  set P := lowestHomog w
  have hw_ord : HasOrderAtLeast j w := hasOrderAtLeast_polyOrder w
  have hP0 : P ≠ 0 := lowestHomog_ne_zero hw0
  have hP_hom : P.IsHomogeneous j := lowestHomog_isHomogeneous w
  have hGP0 : gradSq P ≠ 0 := gradSq_ne_zero_of_isHomogeneous hP0 (by omega) hP_hom
  have hGw_ord : HasOrderAtLeast (2 * j - 2) (gradSq w) := hasOrderAtLeast_gradSq (by omega) hw_ord
  have hGw_low : homogeneousComponent (2 * j - 2) (gradSq w) = gradSq P :=
    homogeneousComponent_gradSq_low (by omega) hw_ord
  have hGw_ne : gradSq w ≠ 0 := fun h => hGP0 (by rw [← hGw_low, h, map_zero])
  have hGw_polyOrd : polyOrder (gradSq w) = 2 * j - 2 :=
    polyOrder_eq_of_hasOrderAtLeast hGw_ord (hGw_low ▸ hGP0)
  have hqw_ord : HasOrderAtLeast (3 * j - 4) (infLap w) := hasOrderAtLeast_infLap hj hw_ord
  have hqw_low : homogeneousComponent (3 * j - 4) (infLap w) = infLap P :=
    homogeneousComponent_infLap_low hj hw_ord
  obtain ⟨K, hK⟩ := hdvd
  let Kb := shiftPoly b K
  have hEq : infLap w = Kb * gradSq w := by
    have h1 := congr_arg (shiftPoly b) hK
    rw [← infLap_shiftPoly, map_mul, ← gradSq_shiftPoly] at h1
    rw [← infLap_sub_C (MvPolynomial.eval b u), ← gradSq_sub_C (MvPolynomial.eval b u)] at h1
    simpa [w, Kb, mul_comm] using h1
  by_cases hKb : Kb = 0
  · rw [hKb, zero_mul] at hEq
    rw [← hqw_low, hEq, map_zero]
    exact dvd_zero _
  · have hKb_ord : HasOrderAtLeast (j - 2) Kb := by
      have hprod_ord : polyOrder (Kb * gradSq w) = polyOrder Kb + (2 * j - 2) := by
        rw [polyOrder_mul hKb hGw_ne, hGw_polyOrd]
      have hge : 3 * j - 4 ≤ polyOrder (Kb * gradSq w) := by
        by_contra hlt
        push Not at hlt
        have hne_prod : lowestHomog (Kb * gradSq w) ≠ 0 :=
          lowestHomog_ne_zero (mul_ne_zero hKb hGw_ne)
        rw [lowestHomog, ← hEq] at hne_prod
        rw [← hEq] at hlt
        exact hne_prod (hqw_ord _ hlt)
      intro d hd
      exact hasOrderAtLeast_polyOrder Kb d (by omega)
    have hadd : (j - 2) + (2 * j - 2) = 3 * j - 4 := by omega
    have hcomp := congr_arg (homogeneousComponent (3 * j - 4)) hEq
    rw [hqw_low, ← hadd, homogeneousComponent_mul_low hKb_ord hGw_ord, hGw_low] at hcomp
    exact ⟨homogeneousComponent (j - 2) Kb, by rw [hcomp, mul_comm]⟩

/-- If `gradSq u ∣ infLap u` and `2 ≤ u.totalDegree`, then the highest homogeneous part
`u_d = homogeneousComponent u.totalDegree u` satisfies `gradSq u_d ∣ infLap u_d`. -/
theorem gradSq_dvd_infLap_topHomog {n : ℕ} {u : MvPolynomial (Fin n) ℝ}
    (hd : 2 ≤ u.totalDegree) (hdvd : gradSq u ∣ infLap u) :
    gradSq (homogeneousComponent u.totalDegree u) ∣
      infLap (homogeneousComponent u.totalDegree u) := by
  set d := u.totalDegree
  set ud := homogeneousComponent d u
  have hu0 : u ≠ 0 := by
    intro h0
    have : d = 0 := by simp [d, h0]
    omega
  have hud0 : ud ≠ 0 := by
    rw [← MvPolynomial.support_nonempty, support_homogeneousComponent]
    have hsup : u.support.Nonempty := MvPolynomial.support_nonempty.mpr hu0
    obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup u.support hsup Finsupp.degree
    refine ⟨m, Finset.mem_filter.mpr ⟨hm, ?_⟩⟩
    exact hmax.symm
  have hud_hom : ud.IsHomogeneous d := homogeneousComponent_isHomogeneous d u
  have hGud0 : gradSq ud ≠ 0 := gradSq_ne_zero_of_isHomogeneous hud0 (by omega) hud_hom
  have hGu_top : homogeneousComponent (2 * d - 2) (gradSq u) = gradSq ud :=
    homogeneousComponent_gradSq_top (by omega) le_rfl
  have hGu_ne : gradSq u ≠ 0 := fun h => hGud0 (by rw [← hGu_top, h, map_zero])
  have hGu_deg : (gradSq u).totalDegree = 2 * d - 2 := by
    refine le_antisymm (totalDegree_gradSq_le_real (by omega) le_rfl) ?_
    by_contra hlt
    push Not at hlt
    exact hGud0 (hGu_top ▸ homogeneousComponent_eq_zero (2 * d - 2) (gradSq u) hlt)
  have hqu_top : homogeneousComponent (3 * d - 4) (infLap u) = infLap ud :=
    homogeneousComponent_infLap_top hd le_rfl
  obtain ⟨K, hK⟩ := hdvd
  by_cases hK0 : K = 0
  · rw [hK0, mul_zero] at hK
    rw [← hqu_top, hK, map_zero]
    exact dvd_zero _
  · have hK_deg : K.totalDegree ≤ d - 2 := by
      have h1 : (gradSq u * K).totalDegree = (gradSq u).totalDegree + K.totalDegree :=
        totalDegree_mul_eq_add_real hGu_ne hK0
      have h2 : (infLap u).totalDegree ≤ 3 * d - 4 := totalDegree_infLap_le_real hd le_rfl
      rw [← hK, hGu_deg] at h1
      omega
    have hadd : (2 * d - 2) + (d - 2) = 3 * d - 4 := by omega
    have hcomp := congr_arg (homogeneousComponent (3 * d - 4)) hK
    rw [hqu_top, ← hadd,
      homogeneousComponent_mul_top (le_of_eq hGu_deg) hK_deg, hGu_top] at hcomp
    exact ⟨homogeneousComponent (d - 2) K, hcomp⟩

lemma eval_ofRealPoly {n : ℕ} (x : Fin n → ℝ) (P : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval (fun i => (x i : ℂ)) (ofRealPoly P) = (MvPolynomial.eval x P : ℂ) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

/-- Every nonzero real multivariate polynomial is nonzero at some real point. -/
theorem exists_eval_ne_zero_real {n : ℕ} {P : MvPolynomial (Fin n) ℝ} (hP : P ≠ 0) :
    ∃ x : Fin n → ℝ, MvPolynomial.eval x P ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_eval_real_ne_zero (ofRealPoly_ne_zero_iff.mpr hP)
  refine ⟨x, fun h0 => hx ?_⟩
  rw [eval_ofRealPoly, h0, Complex.ofReal_zero]

lemma eq_of_eval_eq_real {n : ℕ} {P Q : MvPolynomial (Fin n) ℝ}
    (h : ∀ x : Fin n → ℝ, MvPolynomial.eval x P = MvPolynomial.eval x Q) : P = Q := by
  by_contra hne
  obtain ⟨x, hx⟩ := exists_eval_ne_zero_real (sub_ne_zero.mpr hne)
  exact hx (by simp [h x])

lemma continuous_eval_mvPoly {n : ℕ} (u : MvPolynomial (Fin n) ℝ) :
    Continuous (fun x : Fin n → ℝ => MvPolynomial.eval x u) := by
  induction u using MvPolynomial.induction_on with
  | C r => simpa using continuous_const
  | add p q hp hq =>
      have h : (fun x : Fin n → ℝ => MvPolynomial.eval x (p + q)) =
          (fun x => MvPolynomial.eval x p) + (fun x => MvPolynomial.eval x q) := by
        ext x; simp [map_add]
      rw [h]
      exact hp.add hq
  | mul_X p i hp =>
      have h : (fun x : Fin n → ℝ => MvPolynomial.eval x (p * X i)) =
          (fun x => MvPolynomial.eval x p) * (fun x => x i) := by
        ext x; simp [map_mul, eval_X]
      rw [h]
      exact hp.mul (continuous_apply i)

/-- Higher-order remainder along a ray `t • v` after factoring out `t^j`. -/
def radialRem {n : ℕ} (j : ℕ) (u : MvPolynomial (Fin n) ℝ) (v : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ d ∈ Finset.Ico (j + 1) (u.totalDegree + 1),
    t ^ (d - (j + 1)) * MvPolynomial.eval v (homogeneousComponent d u)

lemma continuous_radialRem {n : ℕ} (j : ℕ) (u : MvPolynomial (Fin n) ℝ) (v : Fin n → ℝ) :
    Continuous (radialRem j u v) := by
  classical
  have hsum : ∀ (s : Finset ℕ),
      Continuous (fun t : ℝ => ∑ d ∈ s, t ^ (d - (j + 1)) * MvPolynomial.eval v (homogeneousComponent d u)) := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
        have h : (fun t : ℝ => ∑ d ∈ insert a s, t ^ (d - (j + 1)) * MvPolynomial.eval v (homogeneousComponent d u)) =
            (fun t : ℝ => t ^ (a - (j + 1)) * MvPolynomial.eval v (homogeneousComponent a u)) +
            (fun t : ℝ => ∑ d ∈ s, t ^ (d - (j + 1)) * MvPolynomial.eval v (homogeneousComponent d u)) := by
          ext t; simp [Finset.sum_insert ha]
        rw [h]
        exact ((continuous_pow _).mul continuous_const).add ih
  exact hsum _

lemma eval_smul_eq_pow_mul_add {n j : ℕ} {u : MvPolynomial (Fin n) ℝ}
    (hu : HasOrderAtLeast j u) (v : Fin n → ℝ) (t : ℝ) :
    MvPolynomial.eval (t • v) u =
      t ^ j * (MvPolynomial.eval v (homogeneousComponent j u) + t * radialRem j u v t) := by
  conv_lhs => rw [← sum_homogeneousComponent u]
  rw [map_sum]
  have hterm : ∀ d, MvPolynomial.eval (t • v) (homogeneousComponent d u) =
      t ^ d * MvPolynomial.eval v (homogeneousComponent d u) :=
    fun d => (homogeneousComponent_isHomogeneous d u).eval_smul t v
  simp_rw [hterm]
  by_cases hj : j ≤ u.totalDegree
  · rw [← Finset.sum_range_add_sum_Ico _ (by omega : j + 1 ≤ u.totalDegree + 1),
      Finset.sum_range_succ]
    have hlow : ∑ d ∈ Finset.range j, t ^ d * MvPolynomial.eval v (homogeneousComponent d u) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [hu d (Finset.mem_range.mp hd), map_zero, mul_zero]
    rw [hlow, zero_add, mul_add, radialRem, ← mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : j + 1 ≤ d := (Finset.mem_Ico.mp hd).1
    have hpow : t ^ d = t ^ j * t * t ^ (d - (j + 1)) := by
      calc t ^ d = t ^ ((j + 1) + (d - (j + 1))) := by congr 1; omega
        _ = t ^ (j + 1) * t ^ (d - (j + 1)) := pow_add _ _ _
        _ = t ^ j * t * t ^ (d - (j + 1)) := by rw [pow_succ]
    rw [hpow, mul_assoc]
  · have hlt : u.totalDegree < j := by omega
    have h0 : ∑ d ∈ Finset.range (u.totalDegree + 1),
        t ^ d * MvPolynomial.eval v (homogeneousComponent d u) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      have hdj : d < j := by rw [Finset.mem_range] at hd; omega
      rw [hu d hdj, map_zero, mul_zero]
    rw [h0, homogeneousComponent_eq_zero j u hlt, map_zero, radialRem,
      Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    ring

/-- Real polynomial identity principle: a polynomial vanishing on a nonempty open set is `0`. -/
theorem eq_zero_of_eval_eq_zero_on_open {n : ℕ} {U : Set (Fin n → ℝ)}
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) {P : MvPolynomial (Fin n) ℝ}
    (hP : ∀ x ∈ U, MvPolynomial.eval x P = 0) : P = 0 := by
  by_contra hP0
  obtain ⟨b, hb⟩ := hU_ne
  let Q := shiftPoly b P
  have hQ0 : Q ≠ 0 := (shiftPoly_eq_zero_iff b P).not.mpr hP0
  let j := polyOrder Q
  let R := lowestHomog Q
  have hR0 : R ≠ 0 := lowestHomog_ne_zero hQ0
  obtain ⟨v, hv⟩ := exists_eval_ne_zero_real hR0
  have hray_cont : Continuous (fun t : ℝ => b + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hray_mem : ∀ᶠ t in 𝓝 (0 : ℝ), b + t • v ∈ U := by
    have htend : Tendsto (fun t : ℝ => b + t • v) (𝓝 0) (𝓝 b) := by
      simpa using hray_cont.tendsto 0
    exact htend.eventually (hU_open.mem_nhds hb)
  obtain ⟨δ₁, hδ₁, hU_ball⟩ := Metric.eventually_nhds_iff.mp hray_mem
  have herr_cont : Continuous (fun t : ℝ => t * radialRem j Q v t) :=
    continuous_id.mul (continuous_radialRem j Q v)
  have herr_tend : Tendsto (fun t : ℝ => t * radialRem j Q v t) (𝓝 0) (𝓝 0) := by
    simpa using herr_cont.tendsto 0
  have hε : 0 < |MvPolynomial.eval v R| / 2 := half_pos (abs_pos.mpr hv)
  obtain ⟨δ₂, hδ₂, herr_ball⟩ := Metric.eventually_nhds_iff.mp
    (herr_tend.eventually (Metric.ball_mem_nhds 0 hε))
  let t : ℝ := min δ₁ δ₂ / 2
  have ht_pos : 0 < t := half_pos (lt_min hδ₁ hδ₂)
  have ht1 : dist t 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_left _ _)
  have ht2 : dist t 0 < δ₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_right _ _)
  have hzero : MvPolynomial.eval (t • v) Q = 0 := by
    rw [eval_shiftPoly]
    exact hP (b + t • v) (hU_ball ht1)
  rw [eval_smul_eq_pow_mul_add (hasOrderAtLeast_polyOrder Q)] at hzero
  have hsum0 : MvPolynomial.eval v R + t * radialRem j Q v t = 0 :=
    (mul_eq_zero.mp hzero).resolve_left (ne_of_gt (pow_pos ht_pos j))
  have herr_lt : |t * radialRem j Q v t| < |MvPolynomial.eval v R| / 2 := by
    simpa [Metric.mem_ball, Real.dist_eq] using herr_ball ht2
  have heq_abs : |MvPolynomial.eval v R| = |t * radialRem j Q v t| := by
    have : MvPolynomial.eval v R = -(t * radialRem j Q v t) := eq_neg_of_add_eq_zero_left hsum0
    rw [this, abs_neg]
  linarith

lemma eq_of_eval_eq_on_open {n : ℕ} {U : Set (Fin n → ℝ)}
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) {P Q : MvPolynomial (Fin n) ℝ}
    (h : ∀ x ∈ U, MvPolynomial.eval x P = MvPolynomial.eval x Q) : P = Q := by
  have h0 : P - Q = 0 :=
    eq_zero_of_eval_eq_zero_on_open hU_open hU_ne fun x hx => by simp [h x hx]
  exact sub_eq_zero.mp h0

private lemma eval_zero_eq_coeff_zero {n : ℕ} (w : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval (0 : Fin n → ℝ) w = w.coeff 0 := by
  rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]

private lemma exists_small_pos_radialRem {n : ℕ} (j : ℕ) (w : MvPolynomial (Fin n) ℝ)
    (v : Fin n → ℝ) {δ₁ ε : ℝ} (hδ₁ : 0 < δ₁) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < δ₁ ∧
      |t * radialRem j w v t| < ε ∧ |(-t) * radialRem j w v (-t)| < ε := by
  have herr_cont : Continuous (fun t : ℝ => t * radialRem j w v t) :=
    continuous_id.mul (continuous_radialRem j w v)
  have herr_tend : Tendsto (fun t : ℝ => t * radialRem j w v t) (𝓝 0) (𝓝 0) := by
    have ht := herr_cont.tendsto 0
    rw [zero_mul] at ht
    exact ht
  obtain ⟨δ₂, hδ₂, herr_ball⟩ := Metric.eventually_nhds_iff.mp
    (herr_tend.eventually (Metric.ball_mem_nhds 0 hε))
  let t : ℝ := min δ₁ δ₂ / 2
  have ht_pos : 0 < t := half_pos (lt_min hδ₁ hδ₂)
  have ht_lt1 : t < δ₁ := lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_left _ _)
  have ht_lt2 : t < δ₂ := lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_right _ _)
  have ht_dist : dist t 0 < δ₂ := by rwa [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
  have hnt_dist : dist (-t) 0 < δ₂ := by rwa [Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht_pos]
  have h1 : |t * radialRem j w v t| < ε := by
    have hb := herr_ball ht_dist
    rwa [Real.dist_eq, sub_zero] at hb
  have h2 : |(-t) * radialRem j w v (-t)| < ε := by
    have hb := herr_ball hnt_dist
    rwa [Real.dist_eq, sub_zero] at hb
  exact ⟨t, ht_pos, ht_lt1, h1, h2⟩

private lemma ray_nonpos_order_even {n j : ℕ} {w P : MvPolynomial (Fin n) ℝ}
    (hj_pos : 1 ≤ j) (hw_ord : HasOrderAtLeast j w) (hP_eq : homogeneousComponent j w = P)
    (hP0 : P ≠ 0)
    (hray_le : ∀ v : Fin n → ℝ, ∃ δ₁ > 0, ∀ t : ℝ, |t| < δ₁ → MvPolynomial.eval (t • v) w ≤ 0) :
    Even j ∧ 2 ≤ j ∧ ∀ v : Fin n → ℝ, MvPolynomial.eval v P ≤ 0 := by
  have hP_nonpos : ∀ v : Fin n → ℝ, MvPolynomial.eval v P ≤ 0 := by
    intro v
    by_contra hgt
    push Not at hgt
    obtain ⟨δ₁, hδ₁, hle⟩ := hray_le v
    obtain ⟨t, ht_pos, ht_lt1, herr_lt, _⟩ :=
      exists_small_pos_radialRem j w v hδ₁ (half_pos hgt)
    have ht1 : |t| < δ₁ := by rwa [abs_of_pos ht_pos]
    have herr_lt1 : -(MvPolynomial.eval v P / 2) < t * radialRem j w v t := (abs_lt.mp herr_lt).1
    have hpos_fac : 0 < MvPolynomial.eval v P + t * radialRem j w v t := by
      have hhalf : 0 < MvPolynomial.eval v P + -(MvPolynomial.eval v P / 2) := by
        have h1 : MvPolynomial.eval v P + -(MvPolynomial.eval v P / 2) = MvPolynomial.eval v P / 2 := by ring
        rw [h1]
        exact half_pos hgt
      exact lt_trans hhalf (add_lt_add_of_le_of_lt (le_refl (MvPolynomial.eval v P)) herr_lt1)
    have hpos_w : 0 < MvPolynomial.eval (t • v) w := by
      rw [eval_smul_eq_pow_mul_add hw_ord, hP_eq]
      exact mul_pos (pow_pos ht_pos j) hpos_fac
    exact not_le_of_gt hpos_w (hle t ht1)
  have hj_even : Even j := by
    by_contra hnot_even
    have hj_odd : Odd j := Nat.not_even_iff_odd.mp hnot_even
    obtain ⟨v, hv⟩ := exists_eval_ne_zero_real hP0
    have hv_neg : MvPolynomial.eval v P < 0 := lt_of_le_of_ne (hP_nonpos v) hv
    obtain ⟨δ₁, hδ₁, hle⟩ := hray_le v
    obtain ⟨t, ht_pos, ht_lt1, _, herr_lt⟩ :=
      exists_small_pos_radialRem j w v hδ₁ (half_pos (neg_pos.mpr hv_neg))
    have hnt1 : |-t| < δ₁ := by rwa [abs_neg, abs_of_pos ht_pos]
    have herr_lt2 : (-t) * radialRem j w v (-t) < (-MvPolynomial.eval v P) / 2 := (abs_lt.mp herr_lt).2
    have hneg_fac : MvPolynomial.eval v P + (-t) * radialRem j w v (-t) < 0 := by
      have hhalf : MvPolynomial.eval v P + (-MvPolynomial.eval v P) / 2 < 0 := by
        have h1 : MvPolynomial.eval v P + (-MvPolynomial.eval v P) / 2 = MvPolynomial.eval v P / 2 := by ring
        rw [h1]
        exact div_neg_of_neg_of_pos hv_neg two_pos
      exact lt_trans (add_lt_add_of_le_of_lt (le_refl (MvPolynomial.eval v P)) herr_lt2) hhalf
    have hneg_pow : (-t) ^ j < 0 := by
      rw [hj_odd.neg_pow]
      exact neg_neg_of_pos (pow_pos ht_pos j)
    have hpos_w : 0 < MvPolynomial.eval ((-t) • v) w := by
      rw [eval_smul_eq_pow_mul_add hw_ord, hP_eq]
      exact mul_pos_of_neg_of_neg hneg_pow hneg_fac
    exact not_le_of_gt hpos_w (hle (-t) hnt1)
  have hj2 : 2 ≤ j := by
    obtain ⟨m, hm⟩ := hj_even
    omega
  exact ⟨hj_even, hj2, hP_nonpos⟩

/-- At a local maximum `b` of `u`, the shifted polynomial `w = shiftPoly b u - C (eval b u)` (when
nonzero) has even lowest order `≥ 2` and nonpositive lowest homogeneous part `P`. -/
theorem localMax_order_even {n : ℕ} (b : Fin n → ℝ) {u : MvPolynomial (Fin n) ℝ}
    (hw0 : shiftPoly b u - C (MvPolynomial.eval b u) ≠ 0)
    (hmax : IsLocalMax (fun x => MvPolynomial.eval x u) b) :
    Even (polyOrder (shiftPoly b u - C (MvPolynomial.eval b u))) ∧
      2 ≤ polyOrder (shiftPoly b u - C (MvPolynomial.eval b u)) ∧
      ∀ v : Fin n → ℝ,
        MvPolynomial.eval v (lowestHomog (shiftPoly b u - C (MvPolynomial.eval b u))) ≤ 0 := by
  set w := shiftPoly b u - C (MvPolynomial.eval b u)
  have hw_c0 : w.coeff 0 = 0 := by
    rw [← eval_zero_eq_coeff_zero]
    dsimp [w]
    rw [map_sub, eval_shiftPoly, add_zero, eval_C, sub_self]
  have hcomp0 : homogeneousComponent 0 w = 0 := by
    by_contra hne
    change homogeneousComponent 0 w ≠ 0 at hne
    rw [← MvPolynomial.support_nonempty, support_homogeneousComponent] at hne
    obtain ⟨m, hm⟩ := hne
    rw [Finset.mem_filter] at hm
    have hm0 : m = 0 := by
      ext i
      have hle : m i ≤ m.degree := by
        rw [Finsupp.degree]
        by_cases hi : i ∈ m.support
        · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
        · simp [Finsupp.notMem_support_iff.mp hi]
      have hdeg0 : m.degree = 0 := hm.2
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
    subst hm0
    exact (MvPolynomial.mem_support_iff.mp hm.1) hw_c0
  have hj_pos : 1 ≤ polyOrder w := by
    by_contra h0
    have hj0 : polyOrder w = 0 := by omega
    have hP0 : lowestHomog w ≠ 0 := lowestHomog_ne_zero hw0
    have : lowestHomog w = 0 := by
      rw [lowestHomog, hj0, hcomp0]
    exact hP0 this
  have hray_le : ∀ v : Fin n → ℝ, ∃ δ₁ > 0, ∀ t : ℝ, |t| < δ₁ →
      MvPolynomial.eval (t • v) w ≤ 0 := by
    intro v
    have hray_cont : Continuous (fun t : ℝ => b + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have htend : Tendsto (fun t : ℝ => b + t • v) (𝓝 0) (𝓝 b) := by
      have ht := hray_cont.tendsto 0
      rw [zero_smul, add_zero] at ht
      exact ht
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), MvPolynomial.eval (b + t • v) u ≤ MvPolynomial.eval b u :=
      htend.eventually hmax
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨δ₁, hδ₁, fun t ht => ?_⟩
    have h1 : MvPolynomial.eval (b + t • v) u ≤ MvPolynomial.eval b u :=
      hball (by rwa [Real.dist_eq, sub_zero])
    have h2 : MvPolynomial.eval (t • v) w = MvPolynomial.eval (b + t • v) u - MvPolynomial.eval b u := by
      dsimp [w]
      rw [map_sub, eval_shiftPoly, eval_C]
    rw [h2]
    exact sub_nonpos.mpr h1
  exact ray_nonpos_order_even hj_pos (hasOrderAtLeast_polyOrder w) rfl (lowestHomog_ne_zero hw0) hray_le

/-- At a local minimum `b` of `u`, the shifted polynomial `w = shiftPoly b u - C (eval b u)` (when
nonzero) has even lowest order `≥ 2` and nonnegative lowest homogeneous part `P`. -/
theorem localMin_order_even {n : ℕ} (b : Fin n → ℝ) {u : MvPolynomial (Fin n) ℝ}
    (hw0 : shiftPoly b u - C (MvPolynomial.eval b u) ≠ 0)
    (hmin : IsLocalMin (fun x => MvPolynomial.eval x u) b) :
    Even (polyOrder (shiftPoly b u - C (MvPolynomial.eval b u))) ∧
      2 ≤ polyOrder (shiftPoly b u - C (MvPolynomial.eval b u)) ∧
      ∀ v : Fin n → ℝ,
        0 ≤ MvPolynomial.eval v (lowestHomog (shiftPoly b u - C (MvPolynomial.eval b u))) := by
  have hmax_neg : IsLocalMax (fun x => MvPolynomial.eval x (-u)) b :=
    hmin.mono fun x hx => by simpa [map_neg] using neg_le_neg hx
  have hw_eq : shiftPoly b (-u) - C (MvPolynomial.eval b (-u)) =
      -(shiftPoly b u - C (MvPolynomial.eval b u)) := by
    simp only [map_neg]
    ring
  have hw0_neg : shiftPoly b (-u) - C (MvPolynomial.eval b (-u)) ≠ 0 := by
    rw [hw_eq, neg_ne_zero]
    exact hw0
  obtain ⟨heven, hge, hnonpos⟩ := localMax_order_even b hw0_neg hmax_neg
  rw [hw_eq, polyOrder_neg] at heven hge
  rw [hw_eq, lowestHomog_neg] at hnonpos
  refine ⟨heven, hge, fun v => ?_⟩
  have := hnonpos v
  rw [map_neg] at this
  linarith

/-- At any local extremum `b` of `u`, `shiftPoly b u - C (eval b u)` (when nonzero) has even lowest
order `≥ 2`. -/
theorem localExtremum_order_even {n : ℕ} (b : Fin n → ℝ) {u : MvPolynomial (Fin n) ℝ}
    (hw0 : shiftPoly b u - C (MvPolynomial.eval b u) ≠ 0)
    (hextr : IsLocalMax (fun x => MvPolynomial.eval x u) b ∨
      IsLocalMin (fun x => MvPolynomial.eval x u) b) :
    Even (polyOrder (shiftPoly b u - C (MvPolynomial.eval b u))) ∧
      2 ≤ polyOrder (shiftPoly b u - C (MvPolynomial.eval b u)) := by
  rcases hextr with hmax | hmin
  · exact ⟨(localMax_order_even b hw0 hmax).1, (localMax_order_even b hw0 hmax).2.1⟩
  · exact ⟨(localMin_order_even b hw0 hmin).1, (localMin_order_even b hw0 hmin).2.1⟩

end OrderAndHomogeneous

/-! ### Section 3: Nonvanishing of `F_p(P)` (`avybc:forms` consequence) -/

section NonvanishingFp

/-- For `1 < p`, `p ≠ 2`, and any nonzero homogeneous real polynomial `P` of degree `d ≥ 2`,
the cleared `p`-Laplace operator `pLapPoly p P` does not vanish identically. -/
theorem pLapPoly_ne_zero_of_isHomogeneous {n d : ℕ} {p : ℝ}
    (hp : 1 < p) (hp2 : p ≠ 2) (hd : 2 ≤ d)
    {P : MvPolynomial (Fin n) ℝ} (hP0 : P ≠ 0) (hP : P.IsHomogeneous d) :
    pLapPoly p P ≠ 0 := by
  intro h0
  have hle := LewisContact.p_harmonic_polynomial_affine hp hp2 P h0
  have hdeg : P.totalDegree = d := hP.totalDegree hP0
  omega

/-- At any point `v ∈ ℝⁿ` where `pLapPoly p u` is nonzero, `gradSq u` is strictly positive. -/
lemma gradSq_pos_of_pLapPoly_ne_zero {n : ℕ} {p : ℝ} {u : MvPolynomial (Fin n) ℝ}
    {v : Fin n → ℝ} (hv : MvPolynomial.eval v (pLapPoly p u) ≠ 0) :
    0 < MvPolynomial.eval v (gradSq u) := by
  have hnonneg : 0 ≤ MvPolynomial.eval v (gradSq u) := by
    simp only [gradSq, map_sum, map_pow]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine lt_of_le_of_ne hnonneg ?_
  intro h0
  apply hv
  have hsum0 : ∑ i : Fin n, MvPolynomial.eval v (pderiv i u) ^ 2 = 0 := by
    simpa [gradSq, map_sum, map_pow] using h0.symm
  have hpd0 : ∀ i : Fin n, MvPolynomial.eval v (pderiv i u) = 0 := by
    intro i
    have hi : MvPolynomial.eval v (pderiv i u) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  have hq0 : MvPolynomial.eval v (infLap u) = 0 := by
    simp only [infLap, map_sum, map_mul, hpd0, zero_mul, Finset.sum_const_zero]
  simp [pLapPoly, map_add, map_mul, ← h0, hq0]

/-- For `1 < p`, `p ≠ 2`, and any nonzero real homogeneous polynomial `P` of degree `d ≥ 2`,
there exists `v ∈ ℝⁿ` with `eval v (pLapPoly p P) ≠ 0` and `0 < eval v (gradSq P)`. -/
theorem exists_eval_pLapPoly_ne_zero_and_gradSq_pos {n d : ℕ} {p : ℝ}
    (hp : 1 < p) (hp2 : p ≠ 2) (hd : 2 ≤ d)
    {P : MvPolynomial (Fin n) ℝ} (hP0 : P ≠ 0) (hP : P.IsHomogeneous d) :
    ∃ v : Fin n → ℝ, MvPolynomial.eval v (pLapPoly p P) ≠ 0 ∧ 0 < MvPolynomial.eval v (gradSq P) := by
  obtain ⟨v, hv⟩ := exists_eval_ne_zero_real (pLapPoly_ne_zero_of_isHomogeneous hp hp2 hd hP0 hP)
  exact ⟨v, hv, gradSq_pos_of_pLapPoly_ne_zero hv⟩

end NonvanishingFp

/-! ### Section 4: Theorem C — Exponent, Factorization, and Local Normal Form at Extrema -/

section ExponentAndFactorization

lemma frontier_nonempty_of_isBounded_isOpen_nonempty {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (Fin n → ℝ)} (hΩ_ne : Ω.Nonempty) (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) : (frontier Ω).Nonempty := by
  have hne_univ : Ω ≠ Set.univ := by
    intro huniv
    obtain ⟨R, hR⟩ := hΩ_bdd.subset_ball (0 : Fin n → ℝ)
    let y : Fin n → ℝ := fun _ => max R 0 + 1
    have hy : y ∈ Metric.ball (0 : Fin n → ℝ) R := hR (by rw [huniv]; trivial)
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hi : ‖y ⟨0, by omega⟩‖ ≤ ‖y‖ := norm_le_pi_norm y ⟨0, by omega⟩
    have hy0 : ‖y ⟨0, by omega⟩‖ = max R 0 + 1 := by
      simp only [y, Real.norm_eq_abs, abs_of_pos (by linarith [le_max_right R 0] : 0 < max R 0 + 1)]
    linarith [le_max_left R 0]
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hcl : closure Ω ⊆ Ω := by
    intro x hx
    by_contra hnx
    have hmem : x ∈ frontier Ω := ⟨hx, by rwa [hΩ_open.interior_eq]⟩
    rw [hemp] at hmem
    exact hmem
  have hclopen : IsClopen Ω := ⟨isClosed_of_closure_subset hcl, hΩ_open⟩
  rcases isClopen_iff.mp hclopen with h0 | hu
  · exact hΩ_ne.ne_empty h0
  · exact hne_univ hu

lemma shiftPoly_sub_eval_ne_zero_of_bdry_zero {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (Fin n → ℝ)} (hΩ_ne : Ω.Nonempty) (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {u : MvPolynomial (Fin n) ℝ} (hu_ne : u ≠ 0)
    (hu_bdry : ∀ x ∈ frontier Ω, MvPolynomial.eval x u = 0) (b : Fin n → ℝ) :
    shiftPoly b u - C (MvPolynomial.eval b u) ≠ 0 := by
  intro h0
  have heq : shiftPoly b u = shiftPoly b (C (MvPolynomial.eval b u)) := by
    rw [shiftPoly_C]
    exact sub_eq_zero.mp h0
  have huC : u = C (MvPolynomial.eval b u) := shiftPoly_injective b heq
  obtain ⟨y, hy⟩ := frontier_nonempty_of_isBounded_isOpen_nonempty hn hΩ_ne hΩ_open hΩ_bdd
  have hcb : MvPolynomial.eval b u = 0 := by
    have := hu_bdry y hy
    rw [huC, eval_C] at this
    exact this
  rw [hcb, map_zero] at huC
  exact hu_ne huC

/-- A nonzero polynomial vanishing on `frontier Ω` (for nonempty open bounded `Ω ⊆ ℝⁿ`) attains an
interior local extremum in `Ω`. -/
theorem exists_interior_extremum_of_bdry_zero {n : ℕ} (_hn : 1 ≤ n)
    {Ω : Set (Fin n → ℝ)} (hΩ_ne : Ω.Nonempty) (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {u : MvPolynomial (Fin n) ℝ} (hu_ne : u ≠ 0)
    (hu_bdry : ∀ x ∈ frontier Ω, MvPolynomial.eval x u = 0) :
    ∃ b ∈ Ω, IsLocalMax (fun x => MvPolynomial.eval x u) b ∨
      IsLocalMin (fun x => MvPolynomial.eval x u) b := by
  have hx1 : ∃ x ∈ Ω, MvPolynomial.eval x u ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hu_ne (eq_zero_of_eval_eq_zero_on_open hΩ_open hΩ_ne hall)
  obtain ⟨x₁, hx₁_mem, hx₁_ne⟩ := hx1
  have hcomp : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  have hcl_ne : (closure Ω).Nonempty := hΩ_ne.mono subset_closure
  have hcont : ContinuousOn (fun x => |MvPolynomial.eval x u|) (closure Ω) :=
    (continuous_abs.comp (continuous_eval_mvPoly u)).continuousOn
  obtain ⟨b, hb_cl, hb_max⟩ := hcomp.exists_isMaxOn hcl_ne hcont
  have hb_ne : MvPolynomial.eval b u ≠ 0 := by
    have hle : |MvPolynomial.eval x₁ u| ≤ |MvPolynomial.eval b u| :=
      hb_max (subset_closure hx₁_mem)
    have hpos : 0 < |MvPolynomial.eval b u| := lt_of_lt_of_le (abs_pos.mpr hx₁_ne) hle
    exact abs_pos.mp hpos
  have hb_Ω : b ∈ Ω := by
    by_contra hnb
    have hfr : b ∈ frontier Ω := ⟨hb_cl, by rwa [hΩ_open.interior_eq]⟩
    exact hb_ne (hu_bdry b hfr)
  refine ⟨b, hb_Ω, ?_⟩
  rcases lt_or_gt_of_ne hb_ne with hneg | hpos
  · right
    refine Filter.eventually_of_mem (hΩ_open.mem_nhds hb_Ω) fun x hx => ?_
    have hle : |MvPolynomial.eval x u| ≤ |MvPolynomial.eval b u| := hb_max (subset_closure hx)
    rw [abs_of_neg hneg] at hle
    linarith [neg_le_abs (MvPolynomial.eval x u)]
  · left
    refine Filter.eventually_of_mem (hΩ_open.mem_nhds hb_Ω) fun x hx => ?_
    have hle : |MvPolynomial.eval x u| ≤ |MvPolynomial.eval b u| := hb_max (subset_closure hx)
    rw [abs_of_pos hpos] at hle
    linarith [le_abs_self (MvPolynomial.eval x u)]

private lemma rpow_coeff_eq_of_eq_on_Ioo {α β L₀ R₀ δ : ℝ} (hδ : 0 < δ)
    (hL₀ : L₀ ≠ 0) (hR₀ : R₀ ≠ 0) {L R : ℝ → ℝ}
    (hL : ContinuousAt L 0) (hL_val : L 0 = L₀)
    (hR : ContinuousAt R 0) (hR_val : R 0 = R₀)
    (heq : ∀ t ∈ Set.Ioo (0 : ℝ) δ, t ^ α * L t = t ^ β * R t) :
    α = β ∧ L₀ = R₀ := by
  have hmem : Set.Ioo (0 : ℝ) δ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ
  have htL : Tendsto L (𝓝[>] 0) (𝓝 L₀) := hL_val ▸ hL.tendsto.mono_left nhdsWithin_le_nhds
  have htR : Tendsto R (𝓝[>] 0) (𝓝 R₀) := hR_val ▸ hR.tendsto.mono_left nhdsWithin_le_nhds
  have hle : α ≤ β := by
    by_contra hgt
    push Not at hgt
    have hpos : 0 < α - β := sub_pos.mpr hgt
    have ht_pow : Tendsto (fun t : ℝ => t ^ (α - β)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => t ^ (α - β)) := Real.continuous_rpow_const (le_of_lt hpos)
      have h0 : (0 : ℝ) ^ (α - β) = 0 := Real.zero_rpow (ne_of_gt hpos)
      simpa [h0] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hprod : Tendsto (fun t : ℝ => t ^ (α - β) * L t) (𝓝[>] 0) (𝓝 (0 * L₀)) :=
      ht_pow.mul htL
    have hev : (fun t : ℝ => t ^ (α - β) * L t) =ᶠ[𝓝[>] 0] R := by
      filter_upwards [hmem] with t ht
      have h1 := heq t ht
      have htb : t ^ β ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos ht.1 β)
      have hsub : t ^ (α - β) = t ^ α * (t ^ β)⁻¹ := by
        rw [Real.rpow_sub ht.1, div_eq_mul_inv]
      calc t ^ (α - β) * L t = (t ^ β)⁻¹ * (t ^ α * L t) := by rw [hsub]; ring
        _ = (t ^ β)⁻¹ * (t ^ β * R t) := by rw [h1]
        _ = R t := by rw [← mul_assoc, inv_mul_cancel₀ htb, one_mul]
    have hR0_eq : R₀ = 0 * L₀ := tendsto_nhds_unique htR (hprod.congr' hev)
    rw [zero_mul] at hR0_eq
    exact hR₀ hR0_eq
  have hge : β ≤ α := by
    by_contra hgt
    push Not at hgt
    have hpos : 0 < β - α := sub_pos.mpr hgt
    have ht_pow : Tendsto (fun t : ℝ => t ^ (β - α)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => t ^ (β - α)) := Real.continuous_rpow_const (le_of_lt hpos)
      have h0 : (0 : ℝ) ^ (β - α) = 0 := Real.zero_rpow (ne_of_gt hpos)
      simpa [h0] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hprod : Tendsto (fun t : ℝ => t ^ (β - α) * R t) (𝓝[>] 0) (𝓝 (0 * R₀)) :=
      ht_pow.mul htR
    have hev : (fun t : ℝ => t ^ (β - α) * R t) =ᶠ[𝓝[>] 0] L := by
      filter_upwards [hmem] with t ht
      have h1 := heq t ht
      have hta : t ^ α ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos ht.1 α)
      have hsub : t ^ (β - α) = t ^ β * (t ^ α)⁻¹ := by
        rw [Real.rpow_sub ht.1, div_eq_mul_inv]
      calc t ^ (β - α) * R t = (t ^ α)⁻¹ * (t ^ β * R t) := by rw [hsub]; ring
        _ = (t ^ α)⁻¹ * (t ^ α * L t) := by rw [← h1]
        _ = L t := by rw [← mul_assoc, inv_mul_cancel₀ hta, one_mul]
    have hL0_eq : L₀ = 0 * R₀ := tendsto_nhds_unique htL (hprod.congr' hev)
    rw [zero_mul] at hL0_eq
    exact hL₀ hL0_eq
  have hab : α = β := le_antisymm hle hge
  refine ⟨hab, ?_⟩
  subst hab
  have hev : L =ᶠ[𝓝[>] 0] R := by
    filter_upwards [hmem] with t ht
    exact mul_left_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos ht.1 α)) (heq t ht)
  exact tendsto_nhds_unique htL (htR.congr' hev.symm)

private lemma ray_pde_identity_at_point {n j : ℕ} {p : ℝ} {Ω : Set (Fin n → ℝ)}
    (hΩ_open : IsOpen Ω) {u f : MvPolynomial (Fin n) ℝ}
    (hpde : ∀ x ∈ Ω, 0 < MvPolynomial.eval x (gradSq u) →
      -MvPolynomial.eval x (pLapPoly p u) =
        MvPolynomial.eval x f * (MvPolynomial.eval x (gradSq u)) ^ ((4 - p) / 2))
    {b : Fin n → ℝ} (hb : b ∈ Ω) (hj : 2 ≤ j)
    (hw_ord : HasOrderAtLeast j (shiftPoly b u - C (MvPolynomial.eval b u)))
    {v : Fin n → ℝ}
    (hvG : 0 < MvPolynomial.eval v
      (gradSq (homogeneousComponent j (shiftPoly b u - C (MvPolynomial.eval b u))))) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ,
      t ^ ((3 * j - 4 : ℕ) : ℝ) *
          (-MvPolynomial.eval v (pLapPoly p
              (homogeneousComponent j (shiftPoly b u - C (MvPolynomial.eval b u)))) -
            t * radialRem (3 * j - 4) (pLapPoly p (shiftPoly b u - C (MvPolynomial.eval b u))) v t) =
        t ^ (((j : ℝ) - 1) * (4 - p)) *
          (MvPolynomial.eval (b + t • v) f *
            (MvPolynomial.eval v (gradSq
                (homogeneousComponent j (shiftPoly b u - C (MvPolynomial.eval b u)))) +
              t * radialRem (2 * j - 2) (gradSq (shiftPoly b u - C (MvPolynomial.eval b u))) v t) ^
              ((4 - p) / 2)) := by
  set w := shiftPoly b u - C (MvPolynomial.eval b u)
  set P := homogeneousComponent j w
  have hGw_ord : HasOrderAtLeast (2 * j - 2) (gradSq w) := hasOrderAtLeast_gradSq (by omega) hw_ord
  have hGw_low : homogeneousComponent (2 * j - 2) (gradSq w) = gradSq P :=
    homogeneousComponent_gradSq_low (by omega) hw_ord
  have hFw_ord : HasOrderAtLeast (3 * j - 4) (pLapPoly p w) := hasOrderAtLeast_pLapPoly hj p hw_ord
  have hFw_low : homogeneousComponent (3 * j - 4) (pLapPoly p w) = pLapPoly p P :=
    homogeneousComponent_pLapPoly_low hj p hw_ord
  have hray_cont : Continuous (fun t : ℝ => b + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hray_mem : ∀ᶠ t in 𝓝 (0 : ℝ), b + t • v ∈ Ω := by
    have htend : Tendsto (fun t : ℝ => b + t • v) (𝓝 0) (𝓝 b) := by
      simpa using hray_cont.tendsto 0
    exact htend.eventually (hΩ_open.mem_nhds hb)
  obtain ⟨δ₁, hδ₁, hΩ_ball⟩ := Metric.eventually_nhds_iff.mp hray_mem
  have herrG_cont : Continuous (fun t : ℝ => t * radialRem (2 * j - 2) (gradSq w) v t) :=
    continuous_id.mul (continuous_radialRem (2 * j - 2) (gradSq w) v)
  have herrG_tend : Tendsto (fun t : ℝ => t * radialRem (2 * j - 2) (gradSq w) v t) (𝓝 0) (𝓝 0) := by
    simpa using herrG_cont.tendsto 0
  obtain ⟨δ₂, hδ₂, herrG_ball⟩ := Metric.eventually_nhds_iff.mp
    (herrG_tend.eventually (Metric.ball_mem_nhds 0 (half_pos hvG)))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht => ?_⟩
  have ht_pos : 0 < t := ht.1
  have ht1 : dist t 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact lt_of_lt_of_le ht.2 (min_le_left _ _)
  have ht2 : dist t 0 < δ₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact lt_of_lt_of_le ht.2 (min_le_right _ _)
  have herrG_lt : |t * radialRem (2 * j - 2) (gradSq w) v t| < MvPolynomial.eval v (gradSq P) / 2 := by
    simpa [Metric.mem_ball, Real.dist_eq] using herrG_ball ht2
  have hGfac_pos : 0 < MvPolynomial.eval v (gradSq P) + t * radialRem (2 * j - 2) (gradSq w) v t := by
    linarith [(abs_lt.mp herrG_lt).1]
  have hG_eval : MvPolynomial.eval (b + t • v) (gradSq u) =
      t ^ (2 * j - 2) * (MvPolynomial.eval v (gradSq P) + t * radialRem (2 * j - 2) (gradSq w) v t) := by
    have h1 : MvPolynomial.eval (b + t • v) (gradSq u) = MvPolynomial.eval (t • v) (gradSq w) := by
      rw [← eval_shiftPoly, ← gradSq_shiftPoly, ← gradSq_sub_C (MvPolynomial.eval b u)]
    rw [h1, eval_smul_eq_pow_mul_add hGw_ord, hGw_low]
  have hF_eval : MvPolynomial.eval (b + t • v) (pLapPoly p u) =
      t ^ (3 * j - 4) *
        (MvPolynomial.eval v (pLapPoly p P) + t * radialRem (3 * j - 4) (pLapPoly p w) v t) := by
    have h1 : MvPolynomial.eval (b + t • v) (pLapPoly p u) = MvPolynomial.eval (t • v) (pLapPoly p w) := by
      rw [← eval_shiftPoly, ← pLapPoly_shiftPoly, ← pLapPoly_sub_C (MvPolynomial.eval b u)]
    rw [h1, eval_smul_eq_pow_mul_add hFw_ord, hFw_low]
  have hG_pos : 0 < MvPolynomial.eval (b + t • v) (gradSq u) := by
    rw [hG_eval]
    exact mul_pos (pow_pos ht_pos _) hGfac_pos
  have hpde_t := hpde (b + t • v) (hΩ_ball ht1) hG_pos
  rw [hF_eval, hG_eval] at hpde_t
  have hlhs : -(t ^ (3 * j - 4) *
        (MvPolynomial.eval v (pLapPoly p P) + t * radialRem (3 * j - 4) (pLapPoly p w) v t)) =
      t ^ ((3 * j - 4 : ℕ) : ℝ) *
        (-MvPolynomial.eval v (pLapPoly p P) - t * radialRem (3 * j - 4) (pLapPoly p w) v t) := by
    rw [Real.rpow_natCast]
    ring
  have hrhs_pow : (t ^ (2 * j - 2) *
        (MvPolynomial.eval v (gradSq P) + t * radialRem (2 * j - 2) (gradSq w) v t)) ^
        ((4 - p) / 2) =
      t ^ (((j : ℝ) - 1) * (4 - p)) *
        (MvPolynomial.eval v (gradSq P) + t * radialRem (2 * j - 2) (gradSq w) v t) ^
          ((4 - p) / 2) := by
    rw [Real.mul_rpow (le_of_lt (pow_pos ht_pos _)) (le_of_lt hGfac_pos),
      ← Real.rpow_natCast t (2 * j - 2), ← Real.rpow_mul (le_of_lt ht_pos)]
    congr 2
    have hcast : ((2 * j - 2 : ℕ) : ℝ) = 2 * ((j : ℝ) - 1) := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [hcast]
    ring
  rw [hlhs, hrhs_pow] at hpde_t
  calc t ^ ((3 * j - 4 : ℕ) : ℝ) *
          (-MvPolynomial.eval v (pLapPoly p P) - t * radialRem (3 * j - 4) (pLapPoly p w) v t)
      = MvPolynomial.eval (b + t • v) f *
          (t ^ (((j : ℝ) - 1) * (4 - p)) *
            (MvPolynomial.eval v (gradSq P) + t * radialRem (2 * j - 2) (gradSq w) v t) ^
              ((4 - p) / 2)) := hpde_t
    _ = t ^ (((j : ℝ) - 1) * (4 - p)) *
          (MvPolynomial.eval (b + t • v) f *
            (MvPolynomial.eval v (gradSq P) + t * radialRem (2 * j - 2) (gradSq w) v t) ^
              ((4 - p) / 2)) := by ring

lemma theoremC_ray_limit_of_exponent {n j : ℕ} {p : ℝ} {Ω : Set (Fin n → ℝ)}
    (hΩ_open : IsOpen Ω) {u f : MvPolynomial (Fin n) ℝ}
    (hpde : ∀ x ∈ Ω, 0 < MvPolynomial.eval x (gradSq u) →
      -MvPolynomial.eval x (pLapPoly p u) =
        MvPolynomial.eval x f * (MvPolynomial.eval x (gradSq u)) ^ ((4 - p) / 2))
    {b : Fin n → ℝ} (hb : b ∈ Ω) (hj : 2 ≤ j)
    (hw_ord : HasOrderAtLeast j (shiftPoly b u - C (MvPolynomial.eval b u)))
    (hexp : ((3 * j - 4 : ℕ) : ℝ) = ((j : ℝ) - 1) * (4 - p))
    {v : Fin n → ℝ}
    (hvG : 0 < MvPolynomial.eval v
      (gradSq (homogeneousComponent j (shiftPoly b u - C (MvPolynomial.eval b u))))) :
    -MvPolynomial.eval v
        (pLapPoly p (homogeneousComponent j (shiftPoly b u - C (MvPolynomial.eval b u)))) =
      MvPolynomial.eval b f *
        (MvPolynomial.eval v
          (gradSq (homogeneousComponent j (shiftPoly b u - C (MvPolynomial.eval b u))))) ^
          ((4 - p) / 2) := by
  set w := shiftPoly b u - C (MvPolynomial.eval b u)
  set P := homogeneousComponent j w
  obtain ⟨δ, hδ, heq⟩ := ray_pde_identity_at_point hΩ_open hpde hb hj hw_ord hvG
  let L : ℝ → ℝ := fun t =>
    -MvPolynomial.eval v (pLapPoly p P) - t * radialRem (3 * j - 4) (pLapPoly p w) v t
  let R : ℝ → ℝ := fun t =>
    MvPolynomial.eval (b + t • v) f *
      (MvPolynomial.eval v (gradSq P) + t * radialRem (2 * j - 2) (gradSq w) v t) ^ ((4 - p) / 2)
  have hL_cont : ContinuousAt L 0 :=
    (continuous_const.sub (continuous_id.mul (continuous_radialRem _ _ _))).continuousAt
  have hR_cont : ContinuousAt R 0 := by
    have h1 : ContinuousAt (fun t : ℝ => MvPolynomial.eval (b + t • v) f) 0 :=
      ((continuous_eval_mvPoly f).comp (continuous_const.add (continuous_id.smul continuous_const))).continuousAt
    have h2 : ContinuousAt (fun t : ℝ =>
        MvPolynomial.eval v (gradSq P) + t * radialRem (2 * j - 2) (gradSq w) v t) 0 :=
      (continuous_const.add (continuous_id.mul (continuous_radialRem _ _ _))).continuousAt
    have h2_ne : MvPolynomial.eval v (gradSq P) + (0 : ℝ) * radialRem (2 * j - 2) (gradSq w) v 0 ≠ 0 := by
      simpa using ne_of_gt hvG
    exact h1.mul (h2.rpow continuousAt_const (Or.inl h2_ne))
  have htL : Tendsto L (𝓝[>] 0) (𝓝 (-MvPolynomial.eval v (pLapPoly p P))) := by
    have : L 0 = -MvPolynomial.eval v (pLapPoly p P) := by simp [L]
    exact this ▸ hL_cont.tendsto.mono_left nhdsWithin_le_nhds
  have htR : Tendsto R (𝓝[>] 0)
      (𝓝 (MvPolynomial.eval b f * (MvPolynomial.eval v (gradSq P)) ^ ((4 - p) / 2))) := by
    have : R 0 = MvPolynomial.eval b f * (MvPolynomial.eval v (gradSq P)) ^ ((4 - p) / 2) := by
      simp [R]
    exact this ▸ hR_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hev : L =ᶠ[𝓝[>] 0] R := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    have h1 := heq t ht
    rw [hexp] at h1
    exact mul_left_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos ht.1 _)) h1
  exact tendsto_nhds_unique htL (htR.congr' hev.symm)

lemma theoremC_exponent_at_extremum {n : ℕ} {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2)
    {Ω : Set (Fin n → ℝ)} (hΩ_open : IsOpen Ω) {u f : MvPolynomial (Fin n) ℝ}
    (hf_pos : ∀ x ∈ Ω, 0 < MvPolynomial.eval x f)
    (hpde : ∀ x ∈ Ω, 0 < MvPolynomial.eval x (gradSq u) →
      -MvPolynomial.eval x (pLapPoly p u) =
        MvPolynomial.eval x f * (MvPolynomial.eval x (gradSq u)) ^ ((4 - p) / 2))
    {b : Fin n → ℝ} (hb : b ∈ Ω)
    (hw0 : shiftPoly b u - C (MvPolynomial.eval b u) ≠ 0)
    (hextr : IsLocalMax (fun x => MvPolynomial.eval x u) b ∨
      IsLocalMin (fun x => MvPolynomial.eval x u) b) :
    ∃ k : ℕ, 2 ≤ k ∧
      polyOrder (shiftPoly b u - C (MvPolynomial.eval b u)) = 2 * k ∧
      p = (2 * (k : ℝ)) / (2 * (k : ℝ) - 1) := by
  set w := shiftPoly b u - C (MvPolynomial.eval b u)
  set j := polyOrder w
  set P := lowestHomog w
  obtain ⟨hj_even, hj2⟩ := localExtremum_order_even b hw0 hextr
  obtain ⟨v, hvF, hvG⟩ := exists_eval_pLapPoly_ne_zero_and_gradSq_pos hp hp2 hj2
    (lowestHomog_ne_zero hw0) (lowestHomog_isHomogeneous w)
  obtain ⟨δ, hδ, heq⟩ := ray_pde_identity_at_point hΩ_open hpde hb hj2 (hasOrderAtLeast_polyOrder w) hvG
  let L : ℝ → ℝ := fun t =>
    -MvPolynomial.eval v (pLapPoly p P) - t * radialRem (3 * j - 4) (pLapPoly p w) v t
  let R : ℝ → ℝ := fun t =>
    MvPolynomial.eval (b + t • v) f *
      (MvPolynomial.eval v (gradSq P) + t * radialRem (2 * j - 2) (gradSq w) v t) ^ ((4 - p) / 2)
  have hL_cont : ContinuousAt L 0 :=
    (continuous_const.sub (continuous_id.mul (continuous_radialRem _ _ _))).continuousAt
  have hR_cont : ContinuousAt R 0 := by
    have h1 : ContinuousAt (fun t : ℝ => MvPolynomial.eval (b + t • v) f) 0 :=
      ((continuous_eval_mvPoly f).comp (continuous_const.add (continuous_id.smul continuous_const))).continuousAt
    have h2 : ContinuousAt (fun t : ℝ =>
        MvPolynomial.eval v (gradSq P) + t * radialRem (2 * j - 2) (gradSq w) v t) 0 :=
      (continuous_const.add (continuous_id.mul (continuous_radialRem _ _ _))).continuousAt
    have h2_ne : MvPolynomial.eval v (gradSq P) + (0 : ℝ) * radialRem (2 * j - 2) (gradSq w) v 0 ≠ 0 := by
      simpa using ne_of_gt hvG
    exact h1.mul (h2.rpow continuousAt_const (Or.inl h2_ne))
  have hR0_ne : MvPolynomial.eval b f * (MvPolynomial.eval v (gradSq P)) ^ ((4 - p) / 2) ≠ 0 :=
    ne_of_gt (mul_pos (hf_pos b hb) (Real.rpow_pos_of_pos hvG _))
  have hmatch := rpow_coeff_eq_of_eq_on_Ioo hδ (neg_ne_zero.mpr hvF) hR0_ne
    hL_cont (by simp [L, P]) hR_cont (by simp [R]) heq
  have hexp : ((3 * j - 4 : ℕ) : ℝ) = ((j : ℝ) - 1) * (4 - p) := hmatch.1
  obtain ⟨k, hk_eq⟩ := hj_even
  have hj_eq : j = 2 * k := by dsimp [j, w]; omega
  have hk1 : 1 ≤ k := by omega
  have hcast : ((3 * j - 4 : ℕ) : ℝ) = 6 * (k : ℝ) - 4 := by
    rw [Nat.cast_sub (by omega), hj_eq, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
    ring
  have hjcast : (j : ℝ) = 2 * (k : ℝ) := by
    rw [hj_eq, Nat.cast_mul, Nat.cast_ofNat]
  rw [hcast, hjcast] at hexp
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk_one : k = 1 := by omega
    subst hk_one
    norm_num at hexp
    exact hp2 (by linarith)
  have hden : (2 * (k : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  have hp_eq : p = (2 * (k : ℝ)) / (2 * (k : ℝ) - 1) := by
    rw [eq_div_iff hden]
    linarith
  exact ⟨k, hk2, hj_eq, hp_eq⟩

lemma k_unique_of_p_eq {k₁ k₂ : ℕ} {p : ℝ} (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂)
    (h₁ : p = (2 * (k₁ : ℝ)) / (2 * (k₁ : ℝ) - 1))
    (h₂ : p = (2 * (k₂ : ℝ)) / (2 * (k₂ : ℝ) - 1)) : k₁ = k₂ := by
  have hd₁ : (2 * (k₁ : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk₁
    linarith
  have hd₂ : (2 * (k₂ : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk₂
    linarith
  have h12 : (2 * (k₁ : ℝ)) / (2 * (k₁ : ℝ) - 1) = (2 * (k₂ : ℝ)) / (2 * (k₂ : ℝ) - 1) :=
    h₁.symm.trans h₂
  rw [div_eq_div_iff hd₁ hd₂] at h12
  have hreal : (k₁ : ℝ) = (k₂ : ℝ) := by linarith
  exact_mod_cast hreal

private lemma multiset_prod_eq_finset_prod_pow {α : Type*} [CommMonoid α] [DecidableEq α]
    (s : Multiset α) :
    s.prod = ∏ a ∈ s.toFinset, a ^ (s.count a) := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
      rw [Multiset.prod_cons, ih]
      by_cases ha : a ∈ s
      · have hto : (a ::ₘ s).toFinset = s.toFinset := by
          ext x; simp [Multiset.mem_toFinset, ha]
        rw [hto]
        rw [← Finset.mul_prod_erase s.toFinset (fun x => x ^ s.count x) (Multiset.mem_toFinset.mpr ha)]
        rw [← Finset.mul_prod_erase s.toFinset (fun x => x ^ (a ::ₘ s).count x) (Multiset.mem_toFinset.mpr ha)]
        rw [Multiset.count_cons_self, pow_succ', ← mul_assoc]
        congr 1
        refine Finset.prod_congr rfl fun x hx => ?_
        rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hx).1]
      · have hto : (a ::ₘ s).toFinset = insert a s.toFinset := by
          ext x; simp [Multiset.mem_toFinset]
        rw [hto, Finset.prod_insert (by simpa [Multiset.mem_toFinset] using ha),
          Multiset.count_cons_self, Multiset.count_eq_zero.mpr ha, zero_add, pow_one]
        congr 1
        refine Finset.prod_congr rfl fun x hx => ?_
        have hne : x ≠ a := fun h => ha (h ▸ Multiset.mem_toFinset.mp hx)
        rw [Multiset.count_cons_of_ne hne]

private lemma exists_odd_root {ℓ : ℕ} (hℓ : Odd ℓ) (c : ℝ) :
    ∃ s : ℝ, s ^ ℓ = c := by
  have hℓ0 : (ℓ : ℝ) ≠ 0 := by
    obtain ⟨m, rfl⟩ := hℓ
    positivity
  rcases le_or_gt 0 c with hc | hc
  · refine ⟨c ^ ((ℓ : ℝ)⁻¹), ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc, inv_mul_cancel₀ hℓ0, Real.rpow_one]
  · refine ⟨-((-c) ^ ((ℓ : ℝ)⁻¹)), ?_⟩
    rw [hℓ.neg_pow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt (neg_pos.mpr hc)),
      inv_mul_cancel₀ hℓ0, Real.rpow_one, neg_neg]

private lemma nonneg_of_odd_pow_nonneg {ℓ : ℕ} (hℓ : Odd ℓ) {x : ℝ} (hx : 0 ≤ x ^ ℓ) : 0 ≤ x := by
  by_contra hneg
  push Not at hneg
  obtain ⟨m, rfl⟩ := hℓ
  have hpow : x ^ (2 * m + 1) = (x ^ 2) ^ m * x := by
    rw [pow_succ, pow_mul]
  have hlt : x ^ (2 * m + 1) < 0 := by
    rw [hpow]
    exact mul_neg_of_pos_of_neg (pow_pos (sq_pos_of_neg hneg) m) hneg
  linarith

/-- UFD factorization step (`avybc:power` → `avybc:powerroot`):
from `(-pLapPoly p u)^(2ℓ) = f^(2ℓ) * (gradSq u)^(3ℓ - 1)` with `ℓ = 2k - 1`, `k ≥ 2`, `p ≠ 2`,
extracts `L : MvPolynomial (Fin n) ℝ` with `gradSq u = L^ℓ`, `L ≥ 0` everywhere on `ℝⁿ`,
`gradSq u ∣ -pLapPoly p u`, and `gradSq u ∣ infLap u`. -/
theorem theoremC_ufd_factorization {n k : ℕ} {p : ℝ} (hk : 2 ≤ k) (hp2 : p ≠ 2)
    {u f : MvPolynomial (Fin n) ℝ} (hG0 : gradSq u ≠ 0) (hf0 : f ≠ 0)
    (hpow : (-pLapPoly p u) ^ (2 * (2 * k - 1)) =
      f ^ (2 * (2 * k - 1)) * (gradSq u) ^ (3 * (2 * k - 1) - 1)) :
    ∃ L : MvPolynomial (Fin n) ℝ,
      gradSq u = L ^ (2 * k - 1) ∧
      (∀ x : Fin n → ℝ, 0 ≤ MvPolynomial.eval x L) ∧
      gradSq u ∣ (-pLapPoly p u) ∧
      gradSq u ∣ infLap u := by
  classical
  set ℓ := 2 * k - 1
  have hℓ3 : 3 ≤ ℓ := by omega
  have hℓ_odd : Odd ℓ := ⟨k - 1, by omega⟩
  set B := -pLapPoly p u
  set G := gradSq u
  have hB0 : B ≠ 0 := by
    intro h0
    have hrhs : f ^ (2 * ℓ) * G ^ (3 * ℓ - 1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hf0) (pow_ne_zero _ hG0)
    apply hrhs
    rw [← hpow, h0, zero_pow (by omega)]
  let F_B := UniqueFactorizationMonoid.normalizedFactors B
  let F_f := UniqueFactorizationMonoid.normalizedFactors f
  let F_G := UniqueFactorizationMonoid.normalizedFactors G
  have hfac_eq : (2 * ℓ) • F_B = (2 * ℓ) • F_f + (3 * ℓ - 1) • F_G := by
    have h1 := congr_arg UniqueFactorizationMonoid.normalizedFactors hpow
    rw [UniqueFactorizationMonoid.normalizedFactors_pow,
      UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero _ hf0) (pow_ne_zero _ hG0),
      UniqueFactorizationMonoid.normalizedFactors_pow,
      UniqueFactorizationMonoid.normalizedFactors_pow] at h1
    exact h1
  have hcount : ∀ q : MvPolynomial (Fin n) ℝ,
      2 * ℓ * F_B.count q = 2 * ℓ * F_f.count q + (3 * ℓ - 1) * F_G.count q := by
    intro q
    have hq := congr_arg (fun s : Multiset (MvPolynomial (Fin n) ℝ) => s.count q) hfac_eq
    simpa [Multiset.count_add, Multiset.count_nsmul] using hq
  have hG_le_B : F_G ≤ F_B := by
    rw [Multiset.le_iff_count]
    intro q
    have hq := hcount q
    have hle1 : 2 * ℓ * F_G.count q ≤ (3 * ℓ - 1) * F_G.count q :=
      Nat.mul_le_mul_right _ (by omega)
    have hle2 : 2 * ℓ * F_G.count q ≤ 2 * ℓ * F_B.count q := by omega
    exact Nat.le_of_mul_le_mul_left hle2 (by omega)
  have hdvd_B : G ∣ B :=
    (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hG0 hB0).mpr hG_le_B
  have hdvd_q : G ∣ infLap u := by
    obtain ⟨Q, hQ⟩ := hdvd_B
    have hp2' : p - 2 ≠ 0 := sub_ne_zero.mpr hp2
    have hmul : C (p - 2) * infLap u = G * (-Q - laplacian u) := by
      have h1 : gradSq u * laplacian u + C (p - 2) * infLap u = -(G * Q) := by
        change pLapPoly p u = -(G * Q)
        rw [← hQ]
        simp [B]
      linear_combination h1
    refine ⟨C ((p - 2)⁻¹) * (-Q - laplacian u), ?_⟩
    have h2 := congr_arg (fun P => C (p - 2)⁻¹ * P) hmul
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hp2', map_one, one_mul] at h2
    rw [h2]
    ring
  have hℓ_dvd : ∀ q : MvPolynomial (Fin n) ℝ, ℓ ∣ F_G.count q := by
    intro q
    have hq := hcount q
    have hfb : F_f.count q ≤ F_B.count q := by
      have : 2 * ℓ * F_f.count q ≤ 2 * ℓ * F_B.count q := by omega
      exact Nat.le_of_mul_le_mul_left this (by omega)
    set d := F_B.count q - F_f.count q
    have hrel : (3 * ℓ - 1) * F_G.count q = 2 * ℓ * d := by
      have hsub : 2 * ℓ * F_B.count q - 2 * ℓ * F_f.count q = 2 * ℓ * d := by
        rw [← Nat.mul_sub]
      omega
    have h3g : 2 * d ≤ 3 * F_G.count q := by
      have : 2 * ℓ * d ≤ 3 * ℓ * F_G.count q := by
        rw [← hrel]
        exact Nat.mul_le_mul_right _ (by omega)
      have : ℓ * (2 * d) ≤ ℓ * (3 * F_G.count q) := by
        calc ℓ * (2 * d) = 2 * ℓ * d := by ring
          _ ≤ 3 * ℓ * F_G.count q := this
          _ = ℓ * (3 * F_G.count q) := by ring
      exact Nat.le_of_mul_le_mul_left this (by omega)
    refine ⟨3 * F_G.count q - 2 * d, ?_⟩
    have h3sub : ℓ * (3 * F_G.count q - 2 * d) = 3 * ℓ * F_G.count q - 2 * ℓ * d := by
      rw [Nat.mul_sub]
      have h1 : ℓ * (3 * F_G.count q) = 3 * ℓ * F_G.count q := by ring
      have h2 : ℓ * (2 * d) = 2 * ℓ * d := by ring
      rw [h1, h2]
    rw [h3sub, ← hrel]
    have h3m : (3 * ℓ - 1) * F_G.count q + F_G.count q = 3 * ℓ * F_G.count q := by
      have : (3 * ℓ - 1 + 1) * F_G.count q = 3 * ℓ * F_G.count q := by
        rw [Nat.sub_add_cancel (by omega)]
      linarith [add_mul (3 * ℓ - 1) 1 (F_G.count q)]
    omega
  let L₀ : MvPolynomial (Fin n) ℝ := ∏ q ∈ F_G.toFinset, q ^ (F_G.count q / ℓ)
  have hL₀_pow : L₀ ^ ℓ = F_G.prod := by
    dsimp [L₀]
    rw [multiset_prod_eq_finset_prod_pow F_G, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [← pow_mul, Nat.div_mul_cancel (hℓ_dvd q)]
  obtain ⟨w, hw⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hG0
  have hw_deg : (w : MvPolynomial (Fin n) ℝ).totalDegree = 0 :=
    totalDegree_eq_zero_of_isUnit_real w.isUnit
  have hw_C : (w : MvPolynomial (Fin n) ℝ) = C ((w : MvPolynomial (Fin n) ℝ).coeff 0) :=
    totalDegree_eq_zero_iff_eq_C.mp hw_deg
  obtain ⟨s, hs⟩ := exists_odd_root hℓ_odd ((w : MvPolynomial (Fin n) ℝ).coeff 0)
  let L : MvPolynomial (Fin n) ℝ := C s * L₀
  have hG_eq : G = L ^ ℓ := by
    rw [← hw, ← hL₀_pow, hw_C, ← hs]
    dsimp [L]
    rw [mul_pow, ← map_pow, mul_comm]
  have hL_nonneg : ∀ x : Fin n → ℝ, 0 ≤ MvPolynomial.eval x L := by
    intro x
    refine nonneg_of_odd_pow_nonneg hℓ_odd ?_
    rw [← map_pow, ← hG_eq]
    simp only [G, gradSq, map_sum, map_pow]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact ⟨L, hG_eq, hL_nonneg, hdvd_B, hdvd_q⟩

/-- **Theorem C — Exponent, Factorization, and Local Normal Form** (`AVY_Dec20.tex`, lines 1826–1885):
Under the pointwise `p`-Poisson PDE identity on `{x ∈ Ω | 0 < eval x (gradSq u)}` with `f > 0`
in `Ω`, `u = 0` on `frontier Ω`, and `u ≠ 0` (nonempty open bounded `Ω ⊆ ℝⁿ`, `n ≥ 2`, `1 < p`,
`p ≠ 2`), proves:
1. `∃ k ≥ 2` with `p = 2k / (2k - 1)` and `2k ≤ u.totalDegree`;
2. `(-pLapPoly p u)^(2ℓ) = f^(2ℓ) * (gradSq u)^(3ℓ - 1)` (`ℓ = 2k - 1`);
3. `∃ L : MvPolynomial (Fin n) ℝ` with `gradSq u = L^ℓ`, `∀ x, 0 ≤ eval x L`,
   `gradSq u ∣ -pLapPoly p u`, `gradSq u ∣ infLap u`;
4. The top homogeneous part `u_d = homogeneousComponent u.totalDegree u` satisfies
   `gradSq u_d ∣ infLap u_d`;
5. `u` has no interior local minimum in `Ω` and `∀ x ∈ Ω, 0 < eval x u`;
6. At every interior local extremum `b ∈ Ω` of `u`, with `w = shiftPoly b u - C (eval b u)`:
   `polyOrder w = 2k`, `gradSq (lowestHomog w) ∣ infLap (lowestHomog w)`, and there exist an
   orthogonal matrix `Q` (`Q * Qᵀ = 1`), `1 ≤ r ≤ n`, `c < 0`, `h > 0` with `h^ℓ = c^2`,
   `c = -(eval b f / r)^ℓ`, `orthSubst Q (lowestHomog w) = radialModel r (c / (2k)) k`,
   `polyOrder (orthSubst Q (shiftPoly b L)) = 2`, and
   `lowestHomog (orthSubst Q (shiftPoly b L)) = C h * radialQuad n r`. -/
theorem theoremC_exponent_and_factorization {n : ℕ} {p : ℝ}
    (hn : 2 ≤ n) (hp : 1 < p) (hp2 : p ≠ 2)
    {Ω : Set (Fin n → ℝ)} (hΩ_ne : Ω.Nonempty) (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω)
    {u f : MvPolynomial (Fin n) ℝ} (hu_ne : u ≠ 0)
    (hf_pos : ∀ x ∈ Ω, 0 < MvPolynomial.eval x f)
    (hu_bdry : ∀ x ∈ frontier Ω, MvPolynomial.eval x u = 0)
    (hpde : ∀ x ∈ Ω, 0 < MvPolynomial.eval x (gradSq u) →
      -MvPolynomial.eval x (pLapPoly p u) =
        MvPolynomial.eval x f * (MvPolynomial.eval x (gradSq u)) ^ ((4 - p) / 2)) :
    ∃ (k : ℕ) (L : MvPolynomial (Fin n) ℝ),
      2 ≤ k ∧
      p = (2 * (k : ℝ)) / (2 * (k : ℝ) - 1) ∧
      2 * k ≤ u.totalDegree ∧
      (-pLapPoly p u) ^ (2 * (2 * k - 1)) =
        f ^ (2 * (2 * k - 1)) * (gradSq u) ^ (3 * (2 * k - 1) - 1) ∧
      gradSq u = L ^ (2 * k - 1) ∧
      (∀ x : Fin n → ℝ, 0 ≤ MvPolynomial.eval x L) ∧
      gradSq u ∣ (-pLapPoly p u) ∧
      gradSq u ∣ infLap u ∧
      gradSq (homogeneousComponent u.totalDegree u) ∣
        infLap (homogeneousComponent u.totalDegree u) ∧
      (∀ b ∈ Ω, ¬ IsLocalMin (fun x => MvPolynomial.eval x u) b) ∧
      (∀ x ∈ Ω, 0 < MvPolynomial.eval x u) ∧
      (∀ b ∈ Ω,
        (IsLocalMax (fun x => MvPolynomial.eval x u) b ∨
          IsLocalMin (fun x => MvPolynomial.eval x u) b) →
        polyOrder (shiftPoly b u - C (MvPolynomial.eval b u)) = 2 * k ∧
        gradSq (lowestHomog (shiftPoly b u - C (MvPolynomial.eval b u))) ∣
          infLap (lowestHomog (shiftPoly b u - C (MvPolynomial.eval b u))) ∧
        ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (c h : ℝ),
          Q * Qᵀ = 1 ∧ 1 ≤ r ∧ r ≤ n ∧ c < 0 ∧ 0 < h ∧
          h ^ (2 * k - 1) = c ^ 2 ∧
          c = -(MvPolynomial.eval b f / (r : ℝ)) ^ (2 * k - 1) ∧
          orthSubst Q (lowestHomog (shiftPoly b u - C (MvPolynomial.eval b u))) =
            radialModel r (c / (2 * (k : ℝ))) k ∧
          polyOrder (orthSubst Q (shiftPoly b L)) = 2 ∧
          lowestHomog (orthSubst Q (shiftPoly b L)) = C h * radialQuad n r) := by
  have : NeZero n := ⟨by omega⟩
  -- Step 1: Existence of an interior extremum gives `k ≥ 2` and `p = 2k / (2k - 1)`.
  obtain ⟨b₀, hb₀_mem, hb₀_extr⟩ :=
    exists_interior_extremum_of_bdry_zero (by omega) hΩ_ne hΩ_open hΩ_bdd hu_ne hu_bdry
  have hw₀_ne : shiftPoly b₀ u - C (MvPolynomial.eval b₀ u) ≠ 0 :=
    shiftPoly_sub_eval_ne_zero_of_bdry_zero (by omega) hΩ_ne hΩ_open hΩ_bdd hu_ne hu_bdry b₀
  obtain ⟨k, hk, hord₀, hp_eq⟩ :=
    theoremC_exponent_at_extremum hp hp2 hΩ_open hf_pos hpde hb₀_mem hw₀_ne hb₀_extr
  set ℓ := 2 * k - 1
  have hℓ3 : 3 ≤ ℓ := by omega
  have hℓ_odd : Odd ℓ := ⟨k - 1, by omega⟩
  have h2k_le_deg : 2 * k ≤ u.totalDegree := by
    have h1 : 2 * k ≤ (shiftPoly b₀ u - C (MvPolynomial.eval b₀ u)).totalDegree :=
      hord₀ ▸ polyOrder_le_totalDegree hw₀_ne
    have h2 : (shiftPoly b₀ u - C (MvPolynomial.eval b₀ u)).totalDegree ≤ u.totalDegree := by
      rw [sub_eq_add_neg]
      refine le_trans (totalDegree_add _ _) (max_le (le_of_eq (totalDegree_shiftPoly b₀ u)) ?_)
      rw [totalDegree_neg, totalDegree_C]
      exact Nat.zero_le _
    exact le_trans h1 h2
  -- Step 2: Nonemptiness of the open set `U = {x ∈ Ω | 0 < eval x (gradSq u)}` and power identity.
  have hG_ne : gradSq u ≠ 0 := by
    intro hG0
    have hP₀_ne : lowestHomog (shiftPoly b₀ u - C (MvPolynomial.eval b₀ u)) ≠ 0 :=
      lowestHomog_ne_zero hw₀_ne
    have hGP₀_ne : gradSq (lowestHomog (shiftPoly b₀ u - C (MvPolynomial.eval b₀ u))) ≠ 0 :=
      gradSq_ne_zero_of_isHomogeneous hP₀_ne (by omega) (lowestHomog_isHomogeneous _)
    have hGw0 : gradSq (shiftPoly b₀ u - C (MvPolynomial.eval b₀ u)) = 0 := by
      rw [gradSq_sub_C, gradSq_shiftPoly, hG0, map_zero]
    have hlow := homogeneousComponent_gradSq_low (by omega : 1 ≤ 2 * k)
      (hord₀ ▸ hasOrderAtLeast_polyOrder (shiftPoly b₀ u - C (MvPolynomial.eval b₀ u)))
    rw [hGw0, map_zero] at hlow
    have hP_eq : homogeneousComponent (2 * k) (shiftPoly b₀ u - C (MvPolynomial.eval b₀ u)) =
        lowestHomog (shiftPoly b₀ u - C (MvPolynomial.eval b₀ u)) := by
      rw [lowestHomog, hord₀]
    rw [hP_eq] at hlow
    exact hGP₀_ne hlow.symm
  let U : Set (Fin n → ℝ) := Ω ∩ {x | 0 < MvPolynomial.eval x (gradSq u)}
  have hU_open : IsOpen U :=
    hΩ_open.inter (isOpen_lt continuous_const (continuous_eval_mvPoly (gradSq u)))
  have hU_ne : U.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hG_zero_on : ∀ x ∈ Ω, MvPolynomial.eval x (gradSq u) = 0 := by
      intro x hx
      have hnonneg : 0 ≤ MvPolynomial.eval x (gradSq u) := by
        simp only [gradSq, map_sum, map_pow]
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      refine le_antisymm ?_ hnonneg
      by_contra hgt
      push Not at hgt
      have : x ∈ U := ⟨hx, hgt⟩
      rw [hemp] at this
      exact this
    exact hG_ne (eq_zero_of_eval_eq_zero_on_open hΩ_open hΩ_ne hG_zero_on)
  have hexp_frac : (4 - p) / 2 = ((3 * ℓ - 1 : ℕ) : ℝ) / ((2 * ℓ : ℕ) : ℝ) := by
    have hℓ_cast : (ℓ : ℝ) = 2 * (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
    have h3_cast : ((3 * ℓ - 1 : ℕ) : ℝ) = 3 * (ℓ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have h2_cast : ((2 * ℓ : ℕ) : ℝ) = 2 * (ℓ : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
    rw [hp_eq, ← hℓ_cast, h3_cast, h2_cast]
    field_simp [ne_of_gt hℓ_pos]
    linarith
  have hpow : (-pLapPoly p u) ^ (2 * ℓ) = f ^ (2 * ℓ) * (gradSq u) ^ (3 * ℓ - 1) := by
    refine eq_of_eval_eq_on_open hU_open hU_ne fun x hx => ?_
    have hpde_x := hpde x hx.1 hx.2
    have hG_nn : 0 ≤ MvPolynomial.eval x (gradSq u) := le_of_lt hx.2
    have h2ℓ_ne : ((2 * ℓ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [map_pow, map_neg, map_mul]
    rw [hpde_x, mul_pow, hexp_frac]
    congr 1
    rw [← Real.rpow_natCast _ (2 * ℓ), ← Real.rpow_mul hG_nn, div_mul_cancel₀ _ h2ℓ_ne,
      Real.rpow_natCast]
  -- Step 3: UFD factorization `gradSq u = L^ℓ`, `L ≥ 0`, `gradSq u ∣ -pLapPoly p u`, `gradSq u ∣ infLap u`.
  have hf_ne : f ≠ 0 := by
    obtain ⟨x, hx⟩ := hΩ_ne
    intro hf0
    have := hf_pos x hx
    rw [hf0, map_zero] at this
    linarith
  obtain ⟨L, hG_eq, hL_nonneg, hdvd_B, hdvd_q⟩ :=
    theoremC_ufd_factorization hk hp2 hG_ne hf_ne hpow
  -- Step 4: Top homogeneous part divisibility.
  have htop_dvd : gradSq (homogeneousComponent u.totalDegree u) ∣
      infLap (homogeneousComponent u.totalDegree u) :=
    gradSq_dvd_infLap_topHomog (by omega) hdvd_q
  -- Step 5: Local normal form at every interior local extremum `b ∈ Ω`.
  have hlocal : ∀ b ∈ Ω,
      (IsLocalMax (fun x => MvPolynomial.eval x u) b ∨
        IsLocalMin (fun x => MvPolynomial.eval x u) b) →
      polyOrder (shiftPoly b u - C (MvPolynomial.eval b u)) = 2 * k ∧
      gradSq (lowestHomog (shiftPoly b u - C (MvPolynomial.eval b u))) ∣
        infLap (lowestHomog (shiftPoly b u - C (MvPolynomial.eval b u))) ∧
      ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (c h : ℝ),
        Q * Qᵀ = 1 ∧ 1 ≤ r ∧ r ≤ n ∧ c < 0 ∧ 0 < h ∧
        h ^ ℓ = c ^ 2 ∧
        c = -(MvPolynomial.eval b f / (r : ℝ)) ^ ℓ ∧
        orthSubst Q (lowestHomog (shiftPoly b u - C (MvPolynomial.eval b u))) =
          radialModel r (c / (2 * (k : ℝ))) k ∧
        polyOrder (orthSubst Q (shiftPoly b L)) = 2 ∧
        lowestHomog (orthSubst Q (shiftPoly b L)) = C h * radialQuad n r := by
    intro b hb hextr
    have hw_ne : shiftPoly b u - C (MvPolynomial.eval b u) ≠ 0 :=
      shiftPoly_sub_eval_ne_zero_of_bdry_zero (by omega) hΩ_ne hΩ_open hΩ_bdd hu_ne hu_bdry b
    obtain ⟨kb, hkb, hord_b, hp_b⟩ :=
      theoremC_exponent_at_extremum hp hp2 hΩ_open hf_pos hpde hb hw_ne hextr
    have hkb_eq : kb = k := k_unique_of_p_eq hkb hk hp_b hp_eq
    subst kb
    set w := shiftPoly b u - C (MvPolynomial.eval b u)
    set P := lowestHomog w
    have hP0 : P ≠ 0 := lowestHomog_ne_zero hw_ne
    have hP_hom : P.IsHomogeneous (2 * k) := hord_b ▸ lowestHomog_isHomogeneous w
    have hP_dvd : gradSq P ∣ infLap P :=
      gradSq_dvd_infLap_lowestHomog b hdvd_q hw_ne (by change 2 ≤ polyOrder w; omega)
    refine ⟨hord_b, hP_dvd, ?_⟩
    -- Apply Theorem A (`main_classification`) to `P`.
    have hQ_ex : ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (A : ℝ),
        Q * Qᵀ = 1 ∧ 1 ≤ r ∧ r ≤ n ∧ A ≠ 0 ∧ orthSubst Q P = radialModel r A k := by
      rcases LewisContact.main_classification hP0 (by omega) hP_hom hP_dvd with
        ⟨Q, A, hQ, hA, hplane⟩ | ⟨Q, r, k', A, hQ, hr2, hrn, h2k, hA, hrad⟩
      · exact ⟨Q, 1, A, hQ, le_rfl, by omega, hA, by rw [hplane, radialModel_one]⟩
      · have hk' : k' = k := by omega
        subst hk'
        exact ⟨Q, r, A, hQ, by omega, hrn, hA, hrad⟩
    obtain ⟨Q, r, A, hQ, hr1, hrn, hA, hQP⟩ := hQ_ex
    let c : ℝ := 2 * (k : ℝ) * A
    have h2k_ne : (2 * (k : ℝ)) ≠ 0 := by positivity
    have hA_eq : A = c / (2 * (k : ℝ)) := by
      dsimp [c]
      field_simp [h2k_ne]
    have hc_ne : c ≠ 0 := mul_ne_zero h2k_ne hA
    -- Evaluate `gradSq P` and `pLapPoly p P` along `v = Q.mulVec e₀`.
    let e₀ : Fin n → ℝ := Pi.single (0 : Fin n) (1 : ℝ)
    let v : Fin n → ℝ := Q.mulVec e₀
    have he₀_Q : MvPolynomial.eval e₀ (radialQuad n r : MvPolynomial (Fin n) ℝ) = 1 :=
      eval_pi_single_radialQuad hr1
    have hvG : MvPolynomial.eval v (gradSq P) = c ^ 2 := by
      have h1 : MvPolynomial.eval v (gradSq P) = MvPolynomial.eval e₀ (orthSubst Q (gradSq P)) :=
        (eval_orthSubst Q e₀ (gradSq P)).symm
      rw [h1, ← gradSq_orthSubst hQ, hQP, gradSq_radialModel A (by omega : 1 ≤ k),
        map_mul, eval_C, map_pow, he₀_Q, one_pow, mul_one]
      dsimp [c]
      ring
    have hvG_pos : 0 < MvPolynomial.eval v (gradSq P) := by
      rw [hvG]
      exact sq_pos_of_ne_zero hc_ne
    have hvF : MvPolynomial.eval v (pLapPoly p P) = (r : ℝ) * c ^ 3 := by
      have h1 : MvPolynomial.eval v (pLapPoly p P) =
          MvPolynomial.eval e₀ (orthSubst Q (pLapPoly p P)) :=
        (eval_orthSubst Q e₀ (pLapPoly p P)).symm
      rw [h1, ← pLapPoly_orthSubst hQ, hQP, pLapPoly_radialModel hrn p A (by omega : 1 ≤ k),
        map_mul, eval_C, map_pow, he₀_Q, one_pow, mul_one]
      have hden : 2 * (k : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hbr : (r : ℝ) - 1 + (p - 1) * (2 * (k : ℝ) - 1) = (r : ℝ) := by
        rw [hp_eq]
        field_simp [hden]
        ring
      rw [hbr]
      dsimp [c]
      ring
    -- Match leading coefficients at `b` along `v` to compute `c`.
    have hexp_b : ((3 * (2 * k) - 4 : ℕ) : ℝ) = ((2 * k : ℕ) - 1 : ℝ) * (4 - p) := by
      have hden : 2 * (k : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      rw [Nat.cast_sub (by omega : 4 ≤ 3 * (2 * k))]
      push_cast
      rw [hp_eq]
      field_simp [hden]
      ring
    have hP_comp : homogeneousComponent (2 * k) w = P := by
      rw [← hord_b]
      dsimp only [P, lowestHomog]
    have hlim := theoremC_ray_limit_of_exponent hΩ_open hpde hb (by omega : 2 ≤ 2 * k)
      (hord_b ▸ hasOrderAtLeast_polyOrder w) hexp_b (by rwa [hP_comp])
    rw [hP_comp, hvF, hvG] at hlim
    have hfb_pos : 0 < MvPolynomial.eval b f := hf_pos b hb
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hc_neg : c < 0 := by
      have hrhs_pos : 0 < MvPolynomial.eval b f * (c ^ 2) ^ ((4 - p) / 2) :=
        mul_pos hfb_pos (Real.rpow_pos_of_pos (sq_pos_of_ne_zero hc_ne) _)
      have hneg_pos : 0 < -((r : ℝ) * c ^ 3) := by linarith
      have hc3_neg : c ^ 3 < 0 := by nlinarith
      by_contra hge
      push Not at hge
      have : 0 ≤ c ^ 3 := pow_nonneg hge 3
      linarith
    have ha_pos : 0 < -c := neg_pos.mpr hc_neg
    have hpow_c : ((r : ℝ) * (-c) ^ 3) ^ ℓ = (MvPolynomial.eval b f) ^ ℓ * (-c) ^ (3 * ℓ - 1) := by
      have h1 : (r : ℝ) * (-c) ^ 3 = MvPolynomial.eval b f * ((-c) ^ 2) ^ ((4 - p) / 2) := by
        have hc2 : c ^ 2 = (-c) ^ 2 := by ring
        have hc3 : -((r : ℝ) * c ^ 3) = (r : ℝ) * (-c) ^ 3 := by ring
        rw [← hc3, ← hc2]
        exact hlim
      have h2 := congr_arg (fun z : ℝ => z ^ ℓ) h1
      rw [h2, mul_pow, hexp_frac]
      congr 1
      have h2_cast : ((2 * ℓ : ℕ) : ℝ) = 2 * (ℓ : ℝ) := by rw [Nat.cast_mul, Nat.cast_ofNat]
      have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [← Real.rpow_natCast (((-c) ^ 2) ^ (((3 * ℓ - 1 : ℕ) : ℝ) / ((2 * ℓ : ℕ) : ℝ))) ℓ,
        ← Real.rpow_mul (sq_nonneg (-c)),
        ← Real.rpow_natCast (-c) 2,
        ← Real.rpow_mul (le_of_lt ha_pos),
        ← Real.rpow_natCast (-c) (3 * ℓ - 1)]
      congr 1
      rw [h2_cast]
      field_simp [hℓ_ne]
      ring
    have hc_val : c = -(MvPolynomial.eval b f / (r : ℝ)) ^ ℓ := by
      have h3ℓ : 3 * ℓ = (3 * ℓ - 1) + 1 := by omega
      have hmul_pow : ((r : ℝ) * (-c) ^ 3) ^ ℓ = (r : ℝ) ^ ℓ * (-c) ^ (3 * ℓ - 1) * (-c) := by
        calc ((r : ℝ) * (-c) ^ 3) ^ ℓ
            = (r : ℝ) ^ ℓ * (-c) ^ (3 * ℓ) := by rw [mul_pow, ← pow_mul]
          _ = (r : ℝ) ^ ℓ * (-c) ^ ((3 * ℓ - 1) + 1) :=
              congrArg (fun m : ℕ => (r : ℝ) ^ ℓ * (-c) ^ m) h3ℓ
          _ = (r : ℝ) ^ ℓ * (-c) ^ (3 * ℓ - 1) * (-c) := by rw [pow_succ]; ring
      rw [hmul_pow] at hpow_c
      have hcancel : (r : ℝ) ^ ℓ * (-c) = (MvPolynomial.eval b f) ^ ℓ :=
        mul_right_cancel₀ (ne_of_gt (pow_pos ha_pos (3 * ℓ - 1))) <| by
          calc (r : ℝ) ^ ℓ * (-c) * (-c) ^ (3 * ℓ - 1)
              = (r : ℝ) ^ ℓ * (-c) ^ (3 * ℓ - 1) * (-c) := by ring
            _ = (MvPolynomial.eval b f) ^ ℓ * (-c) ^ (3 * ℓ - 1) := hpow_c
      have hrℓ_ne : (r : ℝ) ^ ℓ ≠ 0 := ne_of_gt (pow_pos hr_pos ℓ)
      have hneg_c : -c = (MvPolynomial.eval b f / (r : ℝ)) ^ ℓ := by
        rw [div_pow, eq_div_iff hrℓ_ne, mul_comm]
        exact hcancel
      linarith
    -- Determine the lowest homogeneous part of `orthSubst Q (shiftPoly b L)`.
    let h : ℝ := (c ^ 2) ^ ((ℓ : ℝ)⁻¹)
    have h_pos : 0 < h := Real.rpow_pos_of_pos (sq_pos_of_ne_zero hc_ne) _
    have h_pow : h ^ ℓ = c ^ 2 := by
      have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp [h]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (sq_nonneg c), inv_mul_cancel₀ hℓ_ne, Real.rpow_one]
    let LQ : MvPolynomial (Fin n) ℝ := orthSubst Q (shiftPoly b L)
    have hLQ_pow : LQ ^ ℓ = gradSq (orthSubst Q w) := by
      have hQw : orthSubst Q w = orthSubst Q (shiftPoly b u) - C (MvPolynomial.eval b u) := by
        simp [w]
      rw [hQw, gradSq_sub_C]
      dsimp [LQ]
      rw [← map_pow, ← map_pow, ← hG_eq, ← gradSq_shiftPoly, ← gradSq_orthSubst hQ]
    have hQw_ord : polyOrder (orthSubst Q w) = 2 * k := by
      rw [polyOrder_orthSubst hQ, hord_b]
    have hQw_has : HasOrderAtLeast (2 * k) (orthSubst Q w) :=
      hQw_ord ▸ hasOrderAtLeast_polyOrder (orthSubst Q w)
    have hQw_low_eq : homogeneousComponent (2 * k) (orthSubst Q w) = radialModel r A k := by
      rw [homogeneousComponent_orthSubst, hP_comp, hQP]
    have hGQw_ord : HasOrderAtLeast (2 * ℓ) (gradSq (orthSubst Q w)) := by
      have h4 : 2 * (2 * k) - 2 = 2 * ℓ := by omega
      exact h4 ▸ hasOrderAtLeast_gradSq (by omega : 1 ≤ 2 * k) hQw_has
    have hGQw_low : homogeneousComponent (2 * ℓ) (gradSq (orthSubst Q w)) =
        C (c ^ 2) * (radialQuad n r) ^ ℓ := by
      have h4 : 2 * (2 * k) - 2 = 2 * ℓ := by omega
      rw [← h4, homogeneousComponent_gradSq_low (by omega : 1 ≤ 2 * k) hQw_has,
        hQw_low_eq, gradSq_radialModel A (by omega : 1 ≤ k)]
      have h4A : 4 * A ^ 2 * (k : ℝ) ^ 2 = c ^ 2 := by dsimp [c]; ring
      rw [h4A]
    have hGQw_low_ne : C (c ^ 2) * (radialQuad n r : MvPolynomial (Fin n) ℝ) ^ ℓ ≠ 0 := by
      intro h0
      have hev := congr_arg (MvPolynomial.eval e₀) h0
      rw [map_mul, eval_C, map_pow, he₀_Q, one_pow, mul_one, map_zero] at hev
      exact pow_ne_zero 2 hc_ne hev
    have hLQ_pow_ord : polyOrder (LQ ^ ℓ) = 2 * ℓ := by
      rw [hLQ_pow]
      exact polyOrder_eq_of_hasOrderAtLeast hGQw_ord (hGQw_low ▸ hGQw_low_ne)
    have hLQ_ne : LQ ≠ 0 := by
      intro h0
      have h1 : LQ ^ ℓ = 0 := by rw [h0, zero_pow (by omega)]
      rw [h1] at hLQ_pow
      rw [← hLQ_pow, map_zero] at hGQw_low
      exact hGQw_low_ne hGQw_low.symm
    have hLQ_ord : polyOrder LQ = 2 := by
      have h1 : ℓ * polyOrder LQ = 2 * ℓ := by
        rw [← polyOrder_pow hLQ_ne ℓ, hLQ_pow_ord]
      have h2 : ℓ * polyOrder LQ = ℓ * 2 := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by omega) h2
    have hLQ_low_pow : (lowestHomog LQ) ^ ℓ = (C h * radialQuad n r) ^ ℓ := by
      calc (lowestHomog LQ) ^ ℓ
          = lowestHomog (LQ ^ ℓ) := (lowestHomog_pow hLQ_ne ℓ).symm
        _ = homogeneousComponent (2 * ℓ) (gradSq (orthSubst Q w)) := by
            rw [lowestHomog, hLQ_pow_ord, hLQ_pow]
        _ = C (c ^ 2) * (radialQuad n r) ^ ℓ := hGQw_low
        _ = C (h ^ ℓ) * (radialQuad n r) ^ ℓ := by rw [h_pow]
        _ = (C h * radialQuad n r) ^ ℓ := by rw [mul_pow, map_pow]
    have hLQ_low : lowestHomog LQ = C h * radialQuad n r := by
      refine eq_of_eval_eq_real fun x => hℓ_odd.pow_injective ?_
      have hev := congr_arg (MvPolynomial.eval x) hLQ_low_pow
      simpa only [map_pow] using hev
    exact ⟨Q, r, c, h, hQ, hr1, hrn, hc_neg, h_pos, h_pow, hc_val,
      hA_eq ▸ hQP, hLQ_ord, hLQ_low⟩
  -- Step 6: No interior local minimum in `Ω`, and hence `u > 0` everywhere in `Ω`.
  have hno_min : ∀ b ∈ Ω, ¬ IsLocalMin (fun x => MvPolynomial.eval x u) b := by
    intro b hb hmin
    have hw_ne : shiftPoly b u - C (MvPolynomial.eval b u) ≠ 0 :=
      shiftPoly_sub_eval_ne_zero_of_bdry_zero (by omega) hΩ_ne hΩ_open hΩ_bdd hu_ne hu_bdry b
    have hP_nonneg := (localMin_order_even b hw_ne hmin).2.2
    obtain ⟨_, _, Q, r, c, _, _, hr1, _, hc_neg, _, _, _, hQP, _, _⟩ :=
      hlocal b hb (Or.inr hmin)
    let e₀ : Fin n → ℝ := Pi.single (0 : Fin n) (1 : ℝ)
    have hev_neg : MvPolynomial.eval (Q.mulVec e₀)
        (lowestHomog (shiftPoly b u - C (MvPolynomial.eval b u))) < 0 := by
      rw [← eval_orthSubst, hQP, radialModel, map_mul, eval_C, map_pow,
        eval_pi_single_radialQuad hr1, one_pow, mul_one]
      exact div_neg_of_neg_of_pos hc_neg (by positivity)
    linarith [hP_nonneg (Q.mulVec e₀)]
  have hnonneg_Ω : ∀ x ∈ Ω, 0 ≤ MvPolynomial.eval x u := by
    intro x₁ hx₁
    by_contra hneg
    push Not at hneg
    have hcomp : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
    have hcl_ne : (closure Ω).Nonempty := hΩ_ne.mono subset_closure
    obtain ⟨x₀, hx₀_cl, hx₀_min⟩ :=
      hcomp.exists_isMinOn hcl_ne (continuous_eval_mvPoly u).continuousOn
    have hx₀_neg : MvPolynomial.eval x₀ u < 0 :=
      lt_of_le_of_lt (hx₀_min (subset_closure hx₁)) hneg
    have hx₀_Ω : x₀ ∈ Ω := by
      by_contra hnx
      have hfr : x₀ ∈ frontier Ω := ⟨hx₀_cl, by rwa [hΩ_open.interior_eq]⟩
      linarith [hu_bdry x₀ hfr]
    have hmin_x₀ : IsLocalMin (fun x => MvPolynomial.eval x u) x₀ :=
      Filter.mem_of_superset (hΩ_open.mem_nhds hx₀_Ω) fun x hx => hx₀_min (subset_closure hx)
    exact hno_min x₀ hx₀_Ω hmin_x₀
  have hpos_Ω : ∀ x ∈ Ω, 0 < MvPolynomial.eval x u := by
    intro x₁ hx₁
    refine lt_of_le_of_ne (hnonneg_Ω x₁ hx₁) ?_
    intro h0
    have hmin_x₁ : IsLocalMin (fun x => MvPolynomial.eval x u) x₁ :=
      Filter.eventually_of_mem (hΩ_open.mem_nhds hx₁) fun x hx => by
        dsimp only
        rw [← h0]
        exact hnonneg_Ω x hx
    exact hno_min x₁ hx₁ hmin_x₁
  exact ⟨k, L, hk, hp_eq, h2k_le_deg, hpow, hG_eq, hL_nonneg, hdvd_B, hdvd_q, htop_dvd,
    hno_min, hpos_Ω, hlocal⟩

end ExponentAndFactorization

/-! ### Section 5: Theorem C Converse Construction & Strict Monotonicity of the `p`-Flux -/

section ConverseAndStrictMonotonicity

/-- The `p`-Laplace flux vector field `ξ ↦ |ξ|^{p-2} ξ` on `ℝⁿ`, extended by `0` at `ξ = 0`. -/
def pFlux {n : ℕ} (p : ℝ) (ξ : Fin n → ℝ) : Fin n → ℝ :=
  if ξ = 0 then 0 else (∑ i : Fin n, ξ i ^ 2) ^ ((p - 2) / 2) • ξ

lemma pFlux_zero {n : ℕ} (p : ℝ) : pFlux (n := n) p 0 = 0 := by
  simp [pFlux]

lemma pFlux_eq_norm_rpow {n : ℕ} (p : ℝ) {ξ : Fin n → ℝ} (hξ : ξ ≠ 0) :
    pFlux p ξ = (Real.sqrt (∑ i : Fin n, ξ i ^ 2)) ^ (p - 2) • ξ := by
  simp only [pFlux, hξ, ↓reduceIte]
  congr 1
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, ξ i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hsum_nonneg]
  congr 1
  ring

/-- **Strict monotonicity of `ξ ↦ |ξ|^{p-2} ξ`** for `1 < p`:
`∑ i, (pFlux p ξ i - pFlux p η i) * (ξ i - η i) ≥ 0`, with equality iff `ξ = η`. -/
theorem pFlux_strict_mono {n : ℕ} {p : ℝ} (hp : 1 < p) (ξ η : Fin n → ℝ) :
    (0 ≤ ∑ i : Fin n, (pFlux p ξ i - pFlux p η i) * (ξ i - η i)) ∧
      ((∑ i : Fin n, (pFlux p ξ i - pFlux p η i) * (ξ i - η i) = 0) ↔ ξ = η) := by
  have sum_sq_pos : ∀ {v : Fin n → ℝ}, v ≠ 0 → 0 < ∑ i : Fin n, v i ^ 2 := by
    intro v hv
    have hnn : 0 ≤ ∑ i : Fin n, v i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine lt_of_le_of_ne hnn fun h0 => hv (funext fun i => ?_)
    have hi : v i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h0.symm i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  by_cases hξ : ξ = 0
  · subst hξ
    by_cases hη : η = 0
    · subst hη; simp [pFlux]
    · set b := Real.sqrt (∑ i : Fin n, η i ^ 2)
      have hb_pos : 0 < b := Real.sqrt_pos.mpr (sum_sq_pos hη)
      have hsq : b ^ 2 = ∑ i : Fin n, η i ^ 2 :=
        Real.sq_sqrt (le_of_lt (sum_sq_pos hη))
      have hval : ∑ i : Fin n, (pFlux p 0 i - pFlux p η i) * (0 - η i) = b ^ p := by
        rw [pFlux_zero, pFlux_eq_norm_rpow p hη]
        simp only [Pi.zero_apply, zero_sub, Pi.smul_apply, smul_eq_mul, neg_mul, mul_neg, neg_neg]
        calc ∑ i : Fin n, b ^ (p - 2) * η i * η i
            = b ^ (p - 2) * ∑ i : Fin n, η i ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
          _ = b ^ (p - 2) * b ^ (2 : ℝ) := by
              rw [← hsq, Real.rpow_two]
          _ = b ^ p := by
              rw [← Real.rpow_add hb_pos]
              congr 1; ring
      have hpos : 0 < ∑ i : Fin n, (pFlux p 0 i - pFlux p η i) * (0 - η i) := by
        rw [hval]; exact Real.rpow_pos_of_pos hb_pos p
      exact ⟨le_of_lt hpos, ⟨fun h0 => absurd h0 (ne_of_gt hpos), fun h0 => absurd h0.symm hη⟩⟩
  · by_cases hη : η = 0
    · subst hη
      set a := Real.sqrt (∑ i : Fin n, ξ i ^ 2)
      have ha_pos : 0 < a := Real.sqrt_pos.mpr (sum_sq_pos hξ)
      have hsq : a ^ 2 = ∑ i : Fin n, ξ i ^ 2 :=
        Real.sq_sqrt (le_of_lt (sum_sq_pos hξ))
      have hval : ∑ i : Fin n, (pFlux p ξ i - pFlux p 0 i) * (ξ i - 0) = a ^ p := by
        rw [pFlux_zero, pFlux_eq_norm_rpow p hξ]
        simp only [Pi.zero_apply, sub_zero, Pi.smul_apply, smul_eq_mul]
        calc ∑ i : Fin n, a ^ (p - 2) * ξ i * ξ i
            = a ^ (p - 2) * ∑ i : Fin n, ξ i ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
          _ = a ^ (p - 2) * a ^ (2 : ℝ) := by
              rw [← hsq, Real.rpow_two]
          _ = a ^ p := by
              rw [← Real.rpow_add ha_pos]
              congr 1; ring
      have hpos : 0 < ∑ i : Fin n, (pFlux p ξ i - pFlux p 0 i) * (ξ i - 0) := by
        rw [hval]; exact Real.rpow_pos_of_pos ha_pos p
      exact ⟨le_of_lt hpos, ⟨fun h0 => absurd h0 (ne_of_gt hpos), fun h0 => absurd h0 hξ⟩⟩
    · set a := Real.sqrt (∑ i : Fin n, ξ i ^ 2)
      set b := Real.sqrt (∑ i : Fin n, η i ^ 2)
      set d := ∑ i : Fin n, ξ i * η i
      have ha_pos : 0 < a := Real.sqrt_pos.mpr (sum_sq_pos hξ)
      have hb_pos : 0 < b := Real.sqrt_pos.mpr (sum_sq_pos hη)
      have ha2 : a ^ 2 = ∑ i : Fin n, ξ i ^ 2 := Real.sq_sqrt (le_of_lt (sum_sq_pos hξ))
      have hb2 : b ^ 2 = ∑ i : Fin n, η i ^ 2 := Real.sq_sqrt (le_of_lt (sum_sq_pos hη))
      have hcs_id : ∑ i : Fin n, (b * ξ i - a * η i) ^ 2 = 2 * a * b * (a * b - d) := by
        have hexp : ∑ i : Fin n, (b * ξ i - a * η i) ^ 2 =
            b ^ 2 * (∑ i : Fin n, ξ i ^ 2) - 2 * a * b * (∑ i : Fin n, ξ i * η i) +
              a ^ 2 * (∑ i : Fin n, η i ^ 2) := by
          simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1
          · congr 1
            · refine Finset.sum_congr rfl fun i _ => by ring
            · refine Finset.sum_congr rfl fun i _ => by ring
          · refine Finset.sum_congr rfl fun i _ => by ring
        rw [hexp, ← ha2, ← hb2]
        dsimp [d]
        ring
      have hcs : 0 ≤ a * b - d := by
        have hnn : 0 ≤ 2 * a * b * (a * b - d) := by
          rw [← hcs_id]
          exact Finset.sum_nonneg fun _ _ => sq_nonneg _
        have h2ab : 0 < 2 * a * b := by positivity
        nlinarith
      have hI_eq : ∑ i : Fin n, (pFlux p ξ i - pFlux p η i) * (ξ i - η i) =
          (a ^ (p - 1) - b ^ (p - 1)) * (a - b) + (a ^ (p - 2) + b ^ (p - 2)) * (a * b - d) := by
        rw [pFlux_eq_norm_rpow p hξ, pFlux_eq_norm_rpow p hη]
        simp only [Pi.smul_apply, smul_eq_mul]
        have hexp : ∑ i : Fin n, (a ^ (p - 2) * ξ i - b ^ (p - 2) * η i) * (ξ i - η i) =
            a ^ (p - 2) * (∑ i : Fin n, ξ i ^ 2) + b ^ (p - 2) * (∑ i : Fin n, η i ^ 2) -
              (a ^ (p - 2) + b ^ (p - 2)) * (∑ i : Fin n, ξ i * η i) := by
          have h1 : ∀ i : Fin n, (a ^ (p - 2) * ξ i - b ^ (p - 2) * η i) * (ξ i - η i) =
              a ^ (p - 2) * ξ i ^ 2 + b ^ (p - 2) * η i ^ 2 -
                (a ^ (p - 2) + b ^ (p - 2)) * (ξ i * η i) := fun i => by ring
          simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hexp, ← ha2, ← hb2]
        have ha_p1 : a ^ (p - 2) * a = a ^ (p - 1) := by
          calc a ^ (p - 2) * a = a ^ (p - 2) * a ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = a ^ (p - 2 + 1) := (Real.rpow_add ha_pos _ _).symm
            _ = a ^ (p - 1) := by congr 1; ring
        have hb_p1 : b ^ (p - 2) * b = b ^ (p - 1) := by
          calc b ^ (p - 2) * b = b ^ (p - 2) * b ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = b ^ (p - 2 + 1) := (Real.rpow_add hb_pos _ _).symm
            _ = b ^ (p - 1) := by congr 1; ring
        have ha_p : a ^ (p - 2) * a ^ 2 = a ^ (p - 1) * a := by
          rw [pow_two, ← mul_assoc, ha_p1]
        have hb_p : b ^ (p - 2) * b ^ 2 = b ^ (p - 1) * b := by
          rw [pow_two, ← mul_assoc, hb_p1]
        dsimp [d]
        linear_combination ha_p + hb_p - b * ha_p1 - a * hb_p1
      have hp1 : 0 < p - 1 := sub_pos.mpr hp
      have hterm1 : 0 ≤ (a ^ (p - 1) - b ^ (p - 1)) * (a - b) := by
        rcases lt_trichotomy a b with hab | hab | hab
        · have hlt : a ^ (p - 1) < b ^ (p - 1) := Real.rpow_lt_rpow (le_of_lt ha_pos) hab hp1
          exact le_of_lt (mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr hab))
        · simp [hab]
        · have hlt : b ^ (p - 1) < a ^ (p - 1) := Real.rpow_lt_rpow (le_of_lt hb_pos) hab hp1
          exact le_of_lt (mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hab))
      have hcoeff2_pos : 0 < a ^ (p - 2) + b ^ (p - 2) :=
        add_pos (Real.rpow_pos_of_pos ha_pos _) (Real.rpow_pos_of_pos hb_pos _)
      have hterm2 : 0 ≤ (a ^ (p - 2) + b ^ (p - 2)) * (a * b - d) :=
        mul_nonneg (le_of_lt hcoeff2_pos) hcs
      refine ⟨by rw [hI_eq]; exact add_nonneg hterm1 hterm2, ?_⟩
      constructor
      · intro h0
        rw [hI_eq] at h0
        have ht1 : (a ^ (p - 1) - b ^ (p - 1)) * (a - b) = 0 := by linarith
        have ht2 : (a ^ (p - 2) + b ^ (p - 2)) * (a * b - d) = 0 := by linarith
        have hab : a = b := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 : a ^ (p - 1) < b ^ (p - 1) := Real.rpow_lt_rpow (le_of_lt ha_pos) hlt hp1
            linarith [mul_pos_of_neg_of_neg (sub_neg.mpr h1) (sub_neg.mpr hlt)]
          · have h1 : b ^ (p - 1) < a ^ (p - 1) := Real.rpow_lt_rpow (le_of_lt hb_pos) hgt hp1
            linarith [mul_pos (sub_pos.mpr h1) (sub_pos.mpr hgt)]
        have hd_eq : a * b - d = 0 := (mul_eq_zero.mp ht2).resolve_left (ne_of_gt hcoeff2_pos)
        have hsum0 : ∑ i : Fin n, (b * ξ i - a * η i) ^ 2 = 0 := by
          rw [hcs_id, hd_eq, mul_zero]
        ext i
        have hi : (b * ξ i - a * η i) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
        have hlin : b * ξ i = a * η i := sub_eq_zero.mp (sq_eq_zero_iff.mp hi)
        rw [hab] at hlin
        exact mul_left_cancel₀ (ne_of_gt hb_pos) hlin
      · intro hEq
        subst hEq
        simp

lemma pFlux_strict_mono_pos {n : ℕ} {p : ℝ} (hp : 1 < p) {ξ η : Fin n → ℝ} (hne : ξ ≠ η) :
    0 < ∑ i : Fin n, (pFlux p ξ i - pFlux p η i) * (ξ i - η i) := by
  have ⟨hnn, hiff⟩ := pFlux_strict_mono hp ξ η
  exact lt_of_le_of_ne hnn (Ne.symm (mt hiff.mp hne))

/-- `Q(s) = ∑_j (P.coeff j / (n + 2j)) s^j`, solving `n Q(s) + 2 s Q'(s) = P(s)`. -/
def converseQ (n : ℕ) (P : Polynomial ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (P.natDegree + 1),
    Polynomial.C (P.coeff j / ((n : ℝ) + 2 * (j : ℝ))) * Polynomial.X ^ j

lemma converseQ_coeff (n : ℕ) (P : Polynomial ℝ) (j : ℕ) :
    (converseQ n P).coeff j = P.coeff j / ((n : ℝ) + 2 * (j : ℝ)) := by
  have hsum : (converseQ n P).coeff j =
      ∑ i ∈ Finset.range (P.natDegree + 1),
        (Polynomial.C (P.coeff i / ((n : ℝ) + 2 * (i : ℝ))) * Polynomial.X ^ i).coeff j := by
    simpa only [converseQ, Polynomial.lcoeff_apply] using map_sum (Polynomial.lcoeff ℝ j) _ _
  rw [hsum]
  by_cases hj : j ∈ Finset.range (P.natDegree + 1)
  · rw [Finset.sum_eq_single j]
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro i _ hij
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hij]
    · intro hnot; exact False.elim (hnot hj)
  · rw [Finset.sum_eq_zero]
    · have hgt : P.natDegree < j := by rw [Finset.mem_range] at hj; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_div]
    · intro i hi
      have hij : j ≠ i := fun h => hj (h ▸ hi)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hij]

lemma converseQ_ode_poly {n : ℕ} (hn : 1 ≤ n) (P : Polynomial ℝ) :
    Polynomial.C (n : ℝ) * converseQ n P +
      Polynomial.C 2 * Polynomial.X * Polynomial.derivative (converseQ n P) = P := by
  ext j
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_C_mul]
  cases j with
  | zero =>
      simp only [Polynomial.coeff_X_mul_zero, mul_zero, add_zero, converseQ_coeff,
        Nat.cast_zero, mul_zero, add_zero]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact mul_div_cancel₀ _ hn0
  | succ m =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, converseQ_coeff]
      have hden : ((n : ℝ) + 2 * ((m + 1 : ℕ) : ℝ)) ≠ 0 := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        positivity
      push_cast
      field_simp [hden]

lemma converseQ_ode {n : ℕ} (hn : 1 ≤ n) (P : Polynomial ℝ) (s : ℝ) :
    (n : ℝ) * (converseQ n P).eval s + 2 * s * (Polynomial.derivative (converseQ n P)).eval s =
      P.eval s := by
  have h := congr_arg (Polynomial.eval s) (converseQ_ode_poly hn P)
  simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    mul_assoc] using h

/-- Formal polynomial antiderivative `∫_0^s H(t) dt`. -/
def polyIntegral (H : Polynomial ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (H.natDegree + 1),
    Polynomial.C (H.coeff j / ((j + 1 : ℕ) : ℝ)) * Polynomial.X ^ (j + 1)

lemma derivative_polyIntegral (H : Polynomial ℝ) :
    Polynomial.derivative (polyIntegral H) = H := by
  rw [polyIntegral, map_sum]
  have hterm : ∀ j ∈ Finset.range (H.natDegree + 1),
      Polynomial.derivative
          (Polynomial.C (H.coeff j / ((j + 1 : ℕ) : ℝ)) * Polynomial.X ^ (j + 1)) =
        Polynomial.C (H.coeff j) * Polynomial.X ^ j := by
    intro j _
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_X_pow, ← mul_assoc, ← map_mul]
    have hj0 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    rw [div_mul_cancel₀ _ hj0, Nat.add_sub_cancel]
  rw [Finset.sum_congr rfl hterm]
  exact (Polynomial.as_sum_range_C_mul_X_pow H).symm

/-- Radial profile polynomial `U(s) = (1/2) ∫_s^{R²} t^{k-1} Q(t)^{2k-1} dt`. -/
def converseU (n k : ℕ) (R : ℝ) (P : Polynomial ℝ) : Polynomial ℝ :=
  let H : Polynomial ℝ :=
    Polynomial.C (-(1 / 2 : ℝ)) * Polynomial.X ^ (k - 1) * (converseQ n P) ^ (2 * k - 1)
  polyIntegral H - Polynomial.C ((polyIntegral H).eval (R ^ 2))

lemma converseU_eval_sq (n k : ℕ) (R : ℝ) (P : Polynomial ℝ) :
    (converseU n k R P).eval (R ^ 2) = 0 := by
  simp [converseU]

lemma converseU_derivative (n k : ℕ) (R : ℝ) (P : Polynomial ℝ) :
    Polynomial.derivative (converseU n k R P) =
      Polynomial.C (-(1 / 2 : ℝ)) * Polynomial.X ^ (k - 1) * (converseQ n P) ^ (2 * k - 1) := by
  simp [converseU, derivative_polyIntegral]

/-- Chain rule for `pderiv i (Polynomial.aeval g U)` on `MvPolynomial (Fin n) ℝ`. -/
lemma pderiv_poly_aeval {n : ℕ} (g : MvPolynomial (Fin n) ℝ) (U : Polynomial ℝ) (i : Fin n) :
    pderiv i (Polynomial.aeval g U) =
      Polynomial.aeval g (Polynomial.derivative U) * pderiv i g := by
  induction U using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [map_add, hp, hq, add_mul]
  | monomial m c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_mul, Polynomial.derivative_C,
        zero_mul, zero_add, Polynomial.derivative_X_pow]
      simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        MvPolynomial.algebraMap_eq, map_natCast]
      rw [LewisContact.pderiv_C_mul, LewisContact.pderiv_pow, map_natCast]
      ring

lemma eval_poly_aeval {n : ℕ} (x : Fin n → ℝ) (g : MvPolynomial (Fin n) ℝ) (U : Polynomial ℝ) :
    MvPolynomial.eval x (Polynomial.aeval g U) = U.eval (MvPolynomial.eval x g) := by
  induction U using Polynomial.induction_on' with
  | add p q hp hq =>
      simp [map_add, hp, hq]
  | monomial m c =>
      simp [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]

/-- Explicit converse polynomial solution `u(x) = U(|x - a|²)` for Theorem C. -/
def conversePoly {n : ℕ} (k : ℕ) (a : Fin n → ℝ) (R : ℝ) (P : Polynomial ℝ) :
    MvPolynomial (Fin n) ℝ :=
  Polynomial.aeval (∑ i : Fin n, (X i - C (a i)) ^ 2) (converseU n k R P)

lemma conversePoly_eval_sphere {n : ℕ} (k : ℕ) (a : Fin n → ℝ) (R : ℝ) (P : Polynomial ℝ)
    {x : Fin n → ℝ} (hx : ∑ i : Fin n, (x i - a i) ^ 2 = R ^ 2) :
    MvPolynomial.eval x (conversePoly k a R P) = 0 := by
  rw [conversePoly, eval_poly_aeval]
  have hs : MvPolynomial.eval x (∑ i : Fin n, (X i - C (a i)) ^ 2) = R ^ 2 := by
    simpa [map_sum, map_pow, map_sub, eval_X, eval_C] using hx
  rw [hs, converseU_eval_sq]

lemma conversePoly_pderiv_eval {n : ℕ} (k : ℕ) (a : Fin n → ℝ) (R : ℝ) (P : Polynomial ℝ)
    (x : Fin n → ℝ) (i : Fin n) :
    MvPolynomial.eval x (pderiv i (conversePoly k a R P)) =
      -(∑ j : Fin n, (x j - a j) ^ 2) ^ (k - 1) *
        ((converseQ n P).eval (∑ j : Fin n, (x j - a j) ^ 2)) ^ (2 * k - 1) * (x i - a i) := by
  let sPoly : MvPolynomial (Fin n) ℝ := ∑ j : Fin n, (X j - C (a j)) ^ 2
  have hpderiv_s : pderiv i sPoly = C 2 * (X i - C (a i)) := by
    dsimp [sPoly]
    rw [map_sum]
    rw [Finset.sum_eq_single i]
    · rw [LewisContact.pderiv_pow, map_sub, pderiv_X, Pi.single_eq_same, pderiv_C, sub_zero, mul_one]
      simp [pow_one]
    · intro j _ hji
      rw [LewisContact.pderiv_pow, map_sub, pderiv_X, Pi.single_eq_of_ne hji, pderiv_C,
        sub_zero, mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
  have hs_eval : MvPolynomial.eval x sPoly = ∑ j : Fin n, (x j - a j) ^ 2 := by
    simp [sPoly, map_sum, map_pow, map_sub, eval_X, eval_C]
  rw [conversePoly, pderiv_poly_aeval, converseU_derivative, hpderiv_s, map_mul, eval_poly_aeval,
    hs_eval]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    map_mul, eval_C, map_sub, eval_X]
  ring

/-- Everywhere flux identity for `conversePoly` (including at zeros of `∇u`, regardless of the sign
of `Q(|x - a|²)`). -/
theorem conversePoly_pFlux_eq {n k : ℕ} {p : ℝ} (hk : 2 ≤ k)
    (hp : p = (2 * (k : ℝ)) / (2 * (k : ℝ) - 1)) (a : Fin n → ℝ) (R : ℝ) (P : Polynomial ℝ)
    (x : Fin n → ℝ) :
    (if (fun i => MvPolynomial.eval x (pderiv i (conversePoly k a R P))) = 0 then 0
      else (MvPolynomial.eval x (gradSq (conversePoly k a R P))) ^ ((p - 2) / 2) •
        (fun i => MvPolynomial.eval x (pderiv i (conversePoly k a R P)))) =
      fun i => -((converseQ n P).eval (∑ j : Fin n, (x j - a j) ^ 2)) * (x i - a i) := by
  set u := conversePoly k a R P
  set s := ∑ j : Fin n, (x j - a j) ^ 2
  set q := (converseQ n P).eval s
  set g : Fin n → ℝ := fun i => MvPolynomial.eval x (pderiv i u)
  have hg : ∀ i : Fin n, g i = -(s ^ (k - 1) * q ^ (2 * k - 1)) * (x i - a i) := fun i => by
    have := conversePoly_pderiv_eval k a R P x i
    dsimp [g, u, s, q]
    linarith
  have hG_eval : MvPolynomial.eval x (gradSq u) = (s * q ^ 2) ^ (2 * k - 1) := by
    have hsum : MvPolynomial.eval x (gradSq u) = ∑ i : Fin n, g i ^ 2 := by
      simp [gradSq, g, map_sum, map_pow]
    rw [hsum]
    have hterm : ∀ i : Fin n, g i ^ 2 = (s ^ (k - 1) * q ^ (2 * k - 1)) ^ 2 * (x i - a i) ^ 2 := by
      intro i; rw [hg i]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    change (s ^ (k - 1) * q ^ (2 * k - 1)) ^ 2 * s = (s * q ^ 2) ^ (2 * k - 1)
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_pow, ← pow_mul]
    have h1 : (k - 1) * 2 + 1 = 2 * k - 1 := by omega
    have h2 : (2 * k - 1) * 2 = 2 * (2 * k - 1) := by ring
    calc s ^ ((k - 1) * 2) * q ^ ((2 * k - 1) * 2) * s
        = s ^ ((k - 1) * 2 + 1) * q ^ (2 * (2 * k - 1)) := by rw [pow_succ, h2]; ring
      _ = s ^ (2 * k - 1) * q ^ (2 * (2 * k - 1)) := by rw [h1]
  by_cases hg0 : g = 0
  · simp only [hg0, ↓reduceIte]
    have hG0 : MvPolynomial.eval x (gradSq u) = 0 := by
      simp only [gradSq, map_sum, map_pow]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : g i = 0 := congr_fun hg0 i
      change g i ^ 2 = 0
      rw [hi, zero_pow (by decide)]
    rw [hG_eval] at hG0
    have hsq0 : s * q ^ 2 = 0 := eq_zero_of_pow_eq_zero hG0
    ext i
    simp only [Pi.zero_apply]
    rcases mul_eq_zero.mp hsq0 with hs0 | hq20
    · have hxi : (x i - a i) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hs0 i (Finset.mem_univ i)
      rw [sq_eq_zero_iff.mp hxi, mul_zero]
    · rw [sq_eq_zero_iff.mp hq20, neg_zero, zero_mul]
  · simp only [hg0, ↓reduceIte]
    have hG_pos : 0 < MvPolynomial.eval x (gradSq u) := by
      have hnn : 0 ≤ MvPolynomial.eval x (gradSq u) := by
        simp only [gradSq, map_sum, map_pow]
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      refine lt_of_le_of_ne hnn fun h0 => hg0 (funext fun i => ?_)
      have hsum0 : ∑ j : Fin n, g j ^ 2 = 0 := by
        simpa [gradSq, g, map_sum, map_pow] using h0.symm
      have hi : g i ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hi
    have hsq_pos : 0 < s * q ^ 2 := by
      rw [hG_eval] at hG_pos
      have hs_nn : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsq_nn : 0 ≤ s * q ^ 2 := mul_nonneg hs_nn (sq_nonneg q)
      refine lt_of_le_of_ne hsq_nn fun h0 => ?_
      rw [← h0, zero_pow (by omega)] at hG_pos
      exact lt_irrefl 0 hG_pos
    have hs_pos : 0 < s := by
      have hs_nn : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
      refine lt_of_le_of_ne hs_nn fun h0 => ?_
      rw [← h0, zero_mul] at hsq_pos
      exact lt_irrefl 0 hsq_pos
    have hq_ne : q ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide), mul_zero] at hsq_pos
      exact lt_irrefl 0 hsq_pos
    have hexp_p2 : (p - 2) / 2 = -(((k - 1 : ℕ) : ℝ) / ((2 * k - 1 : ℕ) : ℝ)) := by
      have hden : 2 * (k : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      rw [hp, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 1 ≤ 2 * k)]
      push_cast
      field_simp [hden]
      ring
    have hpow_fac : (MvPolynomial.eval x (gradSq u)) ^ ((p - 2) / 2) =
        ((s * q ^ 2) ^ (k - 1))⁻¹ := by
      rw [hG_eval, hexp_p2, ← Real.rpow_natCast (s * q ^ 2) (2 * k - 1),
        ← Real.rpow_mul (le_of_lt hsq_pos)]
      have h2k1_ne : ((2 * k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hmul_exp : ((2 * k - 1 : ℕ) : ℝ) * -(((k - 1 : ℕ) : ℝ) / ((2 * k - 1 : ℕ) : ℝ)) =
          -((k - 1 : ℕ) : ℝ) := by
        field_simp [h2k1_ne]
      rw [hmul_exp, Real.rpow_neg (le_of_lt hsq_pos), Real.rpow_natCast]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hpow_fac, hg i, mul_pow, ← pow_mul]
    have h2k2 : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
    have hs_ne : s ^ (k - 1) ≠ 0 := ne_of_gt (pow_pos hs_pos _)
    have hq_pow_ne : q ^ (2 * (k - 1)) ≠ 0 := pow_ne_zero _ hq_ne
    have hq_split : q ^ (2 * k - 1) = q ^ (2 * (k - 1)) * q := by
      rw [← h2k2, pow_succ]
    rw [hq_split]
    field_simp [hs_ne, hq_pow_ne]

lemma conversePoly_pFlux_eq' {n k : ℕ} {p : ℝ} (hk : 2 ≤ k)
    (hp : p = (2 * (k : ℝ)) / (2 * (k : ℝ) - 1)) (a : Fin n → ℝ) (R : ℝ) (P : Polynomial ℝ)
    (x : Fin n → ℝ) :
    pFlux p (fun i => MvPolynomial.eval x (pderiv i (conversePoly k a R P))) =
      fun i => -((converseQ n P).eval (∑ j : Fin n, (x j - a j) ^ 2)) * (x i - a i) := by
  have h := conversePoly_pFlux_eq hk hp a R P x
  simpa [pFlux, gradSq, map_sum, map_pow] using h

/-- Classical divergence identity for the smooth flux `F(y) = -Q(|y - a|²)(y - a)`:
`-div F(x) = P(|x - a|²)` everywhere on `ℝⁿ`. -/
theorem conversePoly_neg_div_eq {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ) (P : Polynomial ℝ)
    (x : Fin n → ℝ) :
    -(∑ i : Fin n,
        fderiv ℝ (fun y : Fin n → ℝ =>
          -((converseQ n P).eval (∑ j : Fin n, (y j - a j) ^ 2)) * (y i - a i))
          x (Pi.single i 1)) =
      P.eval (∑ j : Fin n, (x j - a j) ^ 2) := by
  set Q := converseQ n P
  let sFun : (Fin n → ℝ) → ℝ := fun y => ∑ j : Fin n, (y j - a j) ^ 2
  let Ls : (Fin n → ℝ) →L[ℝ] ℝ :=
    ∑ j : Fin n, (2 * (x j - a j)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j
  have hs_fderiv : HasFDerivAt sFun Ls x := by
    have hterm : ∀ j : Fin n,
        HasFDerivAt (fun y : Fin n → ℝ => (y j - a j) ^ 2)
          ((2 * (x j - a j)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) x := by
      intro j
      have hlin : HasFDerivAt (fun y : Fin n → ℝ => y j - a j)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).hasFDerivAt.sub_const (a j)
      have hmul := hlin.mul hlin
      have hfun : ((fun y : Fin n → ℝ => y j - a j) * (fun y : Fin n → ℝ => y j - a j)) =
          (fun y : Fin n → ℝ => (y j - a j) ^ 2) := by
        ext y; simp [Pi.mul_apply, sq]
      have hder : (x j - a j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j +
          (x j - a j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j =
          (2 * (x j - a j)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j := by
        ext v; simp; ring
      rw [hfun, hder] at hmul
      exact hmul
    simpa [sFun, Ls] using HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => hterm j
  have hLs_single : ∀ i : Fin n, Ls (Pi.single i (1 : ℝ)) = 2 * (x i - a i) := by
    intro i
    simp only [Ls, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp [Pi.single_eq_same]
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
  have hterm_deriv : ∀ i : Fin n,
      fderiv ℝ (fun y : Fin n → ℝ => -(Q.eval (sFun y)) * (y i - a i)) x (Pi.single i 1) =
        -(Q.eval (sFun x) + 2 * (x i - a i) ^ 2 * (Polynomial.derivative Q).eval (sFun x)) := by
    intro i
    have hQs : HasFDerivAt (fun y => Q.eval (sFun y))
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((Polynomial.derivative Q).eval (sFun x))).comp Ls) x :=
      (Polynomial.hasDerivAt Q (sFun x)).hasFDerivAt.comp x hs_fderiv
    have hnegQs : HasFDerivAt (fun y => -(Q.eval (sFun y)))
        (-((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((Polynomial.derivative Q).eval (sFun x))).comp Ls)) x :=
      hQs.neg
    have hxi : HasFDerivAt (fun y : Fin n → ℝ => y i - a i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt.sub_const (a i)
    have hprod := hnegQs.mul hxi
    have hfun_prod :
        ((fun y : Fin n → ℝ => -(Q.eval (sFun y))) * (fun y : Fin n → ℝ => y i - a i)) =
          (fun y : Fin n → ℝ => -(Q.eval (sFun y)) * (y i - a i)) := rfl
    rw [hfun_prod] at hprod
    rw [hprod.fderiv]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
      neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
      ContinuousLinearMap.proj_apply, Pi.single_eq_same, smul_eq_mul, hLs_single i]
    ring
  have hsum_eq :
      ∑ i : Fin n,
          fderiv ℝ (fun y : Fin n → ℝ => -(Q.eval (∑ j : Fin n, (y j - a j) ^ 2)) * (y i - a i))
            x (Pi.single i 1) =
        ∑ i : Fin n, -(Q.eval (sFun x) + 2 * (x i - a i) ^ 2 * (Polynomial.derivative Q).eval (sFun x)) :=
    Finset.sum_congr rfl fun i _ => hterm_deriv i
  rw [hsum_eq]
  rw [Finset.sum_neg_distrib, neg_neg, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum2 : ∑ i : Fin n, 2 * (x i - a i) ^ 2 * (Polynomial.derivative Q).eval (sFun x) =
      2 * (sFun x) * (Polynomial.derivative Q).eval (sFun x) := by
    dsimp [sFun]
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [hsum2]
  exact converseQ_ode hn P (sFun x)

/-- **Theorem C — Converse Construction (`AVY_Dec20.tex`, lines 2101–2115)**:
Given `n ≥ 2`, `k ≥ 2`, `p = 2k / (2k - 1)`, `a ∈ ℝⁿ`, `R > 0`, and `P : Polynomial ℝ`,
constructs `Q : Polynomial ℝ` and the radial polynomial `u = Polynomial.aeval (∑ i, (X i - C (a i))²) U`
vanishing on `∂B_R(a)` whose gradient, `p`-flux (everywhere including critical points), and
negative divergence satisfy the exact identities of Theorem C. -/
theorem theoremC_converse_poly {n k : ℕ} {p : ℝ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hp : p = (2 * (k : ℝ)) / (2 * (k : ℝ) - 1)) (a : Fin n → ℝ) {R : ℝ} (_hR : 0 < R)
    (P : Polynomial ℝ) :
    ∃ (u : MvPolynomial (Fin n) ℝ) (Q U : Polynomial ℝ),
      u = Polynomial.aeval (∑ i : Fin n, (X i - C (a i)) ^ 2) U ∧
      (∀ j : ℕ, Q.coeff j = P.coeff j / ((n : ℝ) + 2 * (j : ℝ))) ∧
      (∀ s : ℝ, (n : ℝ) * Q.eval s + 2 * s * (Polynomial.derivative Q).eval s = P.eval s) ∧
      U.eval (R ^ 2) = 0 ∧
      Polynomial.derivative U =
        Polynomial.C (-(1 / 2 : ℝ)) * Polynomial.X ^ (k - 1) * Q ^ (2 * k - 1) ∧
      (∀ x : Fin n → ℝ, ∑ i : Fin n, (x i - a i) ^ 2 = R ^ 2 → MvPolynomial.eval x u = 0) ∧
      (∀ (x : Fin n → ℝ) (i : Fin n),
        MvPolynomial.eval x (pderiv i u) =
          -(∑ j : Fin n, (x j - a j) ^ 2) ^ (k - 1) *
            (Q.eval (∑ j : Fin n, (x j - a j) ^ 2)) ^ (2 * k - 1) * (x i - a i)) ∧
      (∀ x : Fin n → ℝ,
        (if (fun i => MvPolynomial.eval x (pderiv i u)) = 0 then 0
          else (MvPolynomial.eval x (gradSq u)) ^ ((p - 2) / 2) •
            (fun i => MvPolynomial.eval x (pderiv i u))) =
          fun i => -(Q.eval (∑ j : Fin n, (x j - a j) ^ 2)) * (x i - a i)) ∧
      (∀ x : Fin n → ℝ,
        -(∑ i : Fin n,
            fderiv ℝ (fun y : Fin n → ℝ =>
              -(Q.eval (∑ j : Fin n, (y j - a j) ^ 2)) * (y i - a i))
              x (Pi.single i 1)) =
          P.eval (∑ j : Fin n, (x j - a j) ^ 2)) :=
  ⟨conversePoly k a R P, converseQ n P, converseU n k R P, rfl,
    converseQ_coeff n P, converseQ_ode (by omega) P, converseU_eval_sq n k R P,
    converseU_derivative n k R P, fun _ hx => conversePoly_eval_sphere k a R P hx,
    conversePoly_pderiv_eval k a R P, conversePoly_pFlux_eq hk hp a R P,
    conversePoly_neg_div_eq (by omega) a P⟩

end ConverseAndStrictMonotonicity

end PHarmonicPoly.TheoremCSetup
