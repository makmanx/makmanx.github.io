import LewisContact.PolyAlgebra
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Lewis Conjecture — Section 6 (Part B): Orthogonal Invariance, Factor Counting, and Classification

This file formalizes lines 365–392 of `lewis_complex_contact.tex`:
* Orthogonal coordinate change `orthSubst` and orthogonal invariance of `gradSq`, `laplacian`,
  `infLap`, and `pLapPoly`;
* `EmptySlice` implies every irreducible factor of `gradSq (ofRealPoly u)` divides `ofRealPoly u`,
  and the degree-sum formula `eq:count` (`factor_degree_count`);
* Classification theorem `main_classification_of_emptySlice` into `planeModel` and `radialModel`
  up to orthogonal coordinate change, together with the converse (`gradSq ∣ infLap` for both models);
* Corollary `p_harmonic_polynomial_affine_of_emptySlice` (`p ≠ 2`, `1 < p`): any polynomial
  solution satisfying `EmptySlice` on its top homogeneous part is affine (`totalDegree ≤ 1`).
-/

noncomputable section

open scoped BigOperators
open MvPolynomial Matrix

namespace LewisContact

noncomputable local instance instNormalizationMonoidMvPolynomial (n : ℕ) :
    NormalizationMonoid (MvPolynomial (Fin n) ℂ) :=
  UniqueFactorizationMonoid.strongNormalizationMonoid.toNormalizationMonoid

section OrthogonalSubstitution

/-- Linear change of variables `X i ↦ ∑ j, Q i j * X j` on `ℝ[x₁,…,xₙ]`. -/
def orthSubst {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval (fun i => ∑ j : Fin n, C (Q i j) * X j)

@[simp]
lemma orthSubst_C {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) :
    orthSubst Q (C r) = C r :=
  AlgHom.commutes (orthSubst Q) r

@[simp]
lemma orthSubst_X {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    orthSubst Q (X i) = ∑ j : Fin n, C (Q i j) * X j :=
  MvPolynomial.aeval_X _ i

lemma orthSubst_one {n : ℕ} (u : MvPolynomial (Fin n) ℝ) :
    orthSubst (1 : Matrix (Fin n) (Fin n) ℝ) u = u := by
  induction u using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
      simp only [map_mul, hp, orthSubst_X, Matrix.one_apply]
      have hsum : (∑ j : Fin n, C (if i = j then (1 : ℝ) else 0) * X j) = X i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          simp [Ne.symm hj]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ i))
      rw [hsum]

lemma orthSubst_mul {n : ℕ} (Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ) (u : MvPolynomial (Fin n) ℝ) :
    orthSubst Q₂ (orthSubst Q₁ u) = orthSubst (Q₁ * Q₂) u := by
  induction u using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
      simp only [map_mul, hp, orthSubst_X, Matrix.mul_apply]
      congr 1
      calc
        orthSubst Q₂ (∑ k : Fin n, C (Q₁ i k) * X k)
            = ∑ k : Fin n, C (Q₁ i k) * ∑ j : Fin n, C (Q₂ k j) * X j := by
              simp only [map_sum, map_mul, orthSubst_C, orthSubst_X]
        _ = ∑ k : Fin n, ∑ j : Fin n, C (Q₁ i k * Q₂ k j) * X j := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [map_mul]
              ring
        _ = ∑ j : Fin n, ∑ k : Fin n, C (Q₁ i k * Q₂ k j) * X j := Finset.sum_comm
        _ = ∑ j : Fin n, C (∑ k : Fin n, Q₁ i k * Q₂ k j) * X j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [map_sum, Finset.sum_mul]

lemma orthSubst_transpose_orthSubst {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q * Qᵀ = 1) (u : MvPolynomial (Fin n) ℝ) :
    orthSubst Qᵀ (orthSubst Q u) = u := by
  rw [orthSubst_mul, hQ, orthSubst_one]

private lemma orth_transpose_mul_self {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q * Qᵀ = 1) : Qᵀ * Q = 1 := by
  have hQ_unit : IsUnit Q := mulVec_surjective_iff_isUnit.mp
    (mulVec_surjective_iff_exists_right_inverse.mpr ⟨Qᵀ, hQ⟩)
  obtain ⟨U, hU⟩ := hQ_unit
  have hUT : Qᵀ = ↑U⁻¹ := by
    calc Qᵀ = 1 * Qᵀ := (one_mul _).symm
      _ = (↑U⁻¹ * Q) * Qᵀ := by rw [← hU]; simp
      _ = ↑U⁻¹ * (Q * Qᵀ) := mul_assoc _ _ _
      _ = ↑U⁻¹ := by rw [hQ, mul_one]
  rw [hUT, ← hU]
  simp

lemma orthSubst_orthSubst_transpose {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q * Qᵀ = 1) (u : MvPolynomial (Fin n) ℝ) :
    orthSubst Q (orthSubst Qᵀ u) = u := by
  rw [orthSubst_mul, orth_transpose_mul_self hQ, orthSubst_one]

lemma orthSubst_injective {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q * Qᵀ = 1) : Function.Injective (orthSubst Q) :=
  fun _ _ h => by
    have := congr_arg (orthSubst Qᵀ) h
    simpa [orthSubst_transpose_orthSubst hQ] using this

lemma isHomogeneous_orthSubst {n d : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    {u : MvPolynomial (Fin n) ℝ} (hu : u.IsHomogeneous d) :
    (orthSubst Q u).IsHomogeneous d := by
  have hg : ∀ i : Fin n, (∑ j : Fin n, C (Q i j) * X j : MvPolynomial (Fin n) ℝ).IsHomogeneous 1 := by
    intro i
    apply MvPolynomial.IsHomogeneous.sum
    intro j _
    exact (MvPolynomial.isHomogeneous_X ℝ j).C_mul (Q i j)
  simpa only [orthSubst, one_mul] using hu.aeval _ hg

lemma pderiv_orthSubst {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (u : MvPolynomial (Fin n) ℝ)
    (k : Fin n) :
    pderiv k (orthSubst Q u) = ∑ i : Fin n, C (Q i k) * orthSubst Q (pderiv i u) := by
  classical
  induction u using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq =>
      simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p j hp =>
      have hXk : pderiv k (∑ l : Fin n, C (Q j l) * X l : MvPolynomial (Fin n) ℝ) = C (Q j k) := by
        rw [map_sum]
        rw [Finset.sum_eq_single k]
        · simp
        · intro l _ hl
          simp [pderiv_X, Ne.symm hl]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ k))
      simp only [map_mul, orthSubst_X, pderiv_mul, pderiv_X, Pi.single_apply, map_add]
      rw [hp, hXk]
      have hterm1 : (∑ i : Fin n, C (Q i k) * orthSubst Q (pderiv i p)) *
          (∑ l : Fin n, C (Q j l) * X l) =
          ∑ i : Fin n, C (Q i k) * (orthSubst Q (pderiv i p) * ∑ l : Fin n, C (Q j l) * X l) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      have hterm2 : orthSubst Q p * C (Q j k) =
          ∑ i : Fin n, C (Q i k) *
            (orthSubst Q p * orthSubst Q (if j = i then (1 : MvPolynomial (Fin n) ℝ) else 0)) := by
        rw [Finset.sum_eq_single j]
        · simp [mul_comm]
        · intro i _ hi
          simp [Ne.symm hi]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ j))
      rw [hterm1, hterm2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring

private lemma sum_Q_mul_Q_eq {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q * Qᵀ = 1)
    (i j : Fin n) :
    (∑ k : Fin n, Q i k * Q j k) = if i = j then 1 else 0 := by
  have h := congr_fun (congr_fun hQ i) j
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h

theorem gradSq_orthSubst {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q * Qᵀ = 1)
    (u : MvPolynomial (Fin n) ℝ) :
    gradSq (orthSubst Q u) = orthSubst Q (gradSq u) := by
  simp only [gradSq, pderiv_orthSubst, map_sum, map_pow]
  calc
    ∑ k : Fin n, (∑ i : Fin n, C (Q i k) * orthSubst Q (pderiv i u)) ^ 2
        = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            C (Q i k * Q j k) * (orthSubst Q (pderiv i u) * orthSubst Q (pderiv j u)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [pow_two, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul]
          ring
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            C (Q i k * Q j k) * (orthSubst Q (pderiv i u) * orthSubst Q (pderiv j u)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i : Fin n, ∑ j : Fin n,
            C (∑ k : Fin n, Q i k * Q j k) * (orthSubst Q (pderiv i u) * orthSubst Q (pderiv j u)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_mul, ← map_sum]
    _ = ∑ i : Fin n, orthSubst Q (pderiv i u) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · simp [sum_Q_mul_Q_eq hQ i i, pow_two]
          · intro j _ hj
            simp [sum_Q_mul_Q_eq hQ i j, Ne.symm hj]
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ i))

theorem laplacian_orthSubst {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q * Qᵀ = 1)
    (u : MvPolynomial (Fin n) ℝ) :
    laplacian (orthSubst Q u) = orthSubst Q (laplacian u) := by
  simp only [laplacian]
  have hterm : ∀ k : Fin n,
      pderiv k (pderiv k (orthSubst Q u)) =
        ∑ i : Fin n, ∑ j : Fin n, C (Q i k * Q j k) * orthSubst Q (pderiv j (pderiv i u)) := by
    intro k
    rw [pderiv_orthSubst, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pderiv_C_mul, pderiv_orthSubst, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    ring
  simp_rw [hterm]
  rw [map_sum]
  calc
    ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, C (Q i k * Q j k) * orthSubst Q (pderiv j (pderiv i u))
        = ∑ i : Fin n, ∑ j : Fin n,
            C (∑ k : Fin n, Q i k * Q j k) * orthSubst Q (pderiv j (pderiv i u)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_mul, ← map_sum]
    _ = ∑ i : Fin n, orthSubst Q (pderiv i (pderiv i u)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · simp [sum_Q_mul_Q_eq hQ i i]
          · intro j _ hj
            simp [sum_Q_mul_Q_eq hQ i j, Ne.symm hj]
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ i))

theorem infLap_orthSubst {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q * Qᵀ = 1)
    (u : MvPolynomial (Fin n) ℝ) :
    infLap (orthSubst Q u) = orthSubst Q (infLap u) := by
  simp only [infLap, map_sum, map_mul]
  have hp2 : ∀ k l : Fin n,
      pderiv k (pderiv l (orthSubst Q u)) =
        ∑ a : Fin n, ∑ b : Fin n, C (Q a k * Q b l) * orthSubst Q (pderiv a (pderiv b u)) := by
    intro k l
    rw [pderiv_orthSubst Q u l, map_sum]
    calc
      ∑ b : Fin n, pderiv k (C (Q b l) * orthSubst Q (pderiv b u))
          = ∑ b : Fin n, ∑ a : Fin n, C (Q a k * Q b l) * orthSubst Q (pderiv a (pderiv b u)) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [pderiv_C_mul, pderiv_orthSubst, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [map_mul]
            ring
      _ = ∑ a : Fin n, ∑ b : Fin n, C (Q a k * Q b l) * orthSubst Q (pderiv a (pderiv b u)) :=
            Finset.sum_comm
  have hkl : ∀ k l : Fin n,
      pderiv k (orthSubst Q u) * pderiv l (orthSubst Q u) * pderiv k (pderiv l (orthSubst Q u)) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          C ((Q i k * Q a k) * (Q j l * Q b l)) *
            (orthSubst Q (pderiv i u) * orthSubst Q (pderiv j u) *
              orthSubst Q (pderiv a (pderiv b u))) := by
    intro k l
    rw [hp2 k l, pderiv_orthSubst Q u k, pderiv_orthSubst Q u l]
    have hmul3 : ∀ (f g : Fin n → MvPolynomial (Fin n) ℝ) (h : Fin n → Fin n → MvPolynomial (Fin n) ℝ),
        (∑ i : Fin n, f i) * (∑ j : Fin n, g j) * (∑ a : Fin n, ∑ b : Fin n, h a b) =
          ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n, f i * g j * h a b := by
      intro f g h
      have h1 : (∑ i : Fin n, f i) * (∑ j : Fin n, g j) = ∑ i : Fin n, f i * ∑ j : Fin n, g j :=
        Finset.sum_mul _ _ _
      have h2 : (∑ i : Fin n, f i * ∑ j : Fin n, g j) * (∑ a : Fin n, ∑ b : Fin n, h a b) =
          ∑ i : Fin n, (f i * ∑ j : Fin n, g j) * (∑ a : Fin n, ∑ b : Fin n, h a b) :=
        Finset.sum_mul _ _ _
      rw [h1, h2]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h3 : f i * ∑ j : Fin n, g j = ∑ j : Fin n, f i * g j := Finset.mul_sum _ _ _
      rw [h3, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
    rw [hmul3]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [map_mul]
    ring
  simp_rw [hkl]
  -- Swap sums so `k` and `l` are innermost
  calc
    ∑ k : Fin n, ∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
        C ((Q i k * Q a k) * (Q j l * Q b l)) *
          (orthSubst Q (pderiv i u) * orthSubst Q (pderiv j u) *
            orthSubst Q (pderiv a (pderiv b u)))
        = ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
            C ((∑ k : Fin n, Q i k * Q a k) * (∑ l : Fin n, Q j l * Q b l)) *
              (orthSubst Q (pderiv i u) * orthSubst Q (pderiv j u) *
                orthSubst Q (pderiv a (pderiv b u))) := by
          have hswap_l : ∀ (F : Fin n → Fin n → Fin n → Fin n → Fin n → MvPolynomial (Fin n) ℝ),
              (∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n, F l i j a b) =
                ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, F l i j a b := by
            intro F
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
          have hswap_k : ∀ (G : Fin n → Fin n → Fin n → Fin n → Fin n → MvPolynomial (Fin n) ℝ),
              (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n, G k i j a b) =
                ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ k : Fin n, G k i j a b := by
            intro G
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
          calc
            ∑ k : Fin n, ∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
                C ((Q i k * Q a k) * (Q j l * Q b l)) *
                  (orthSubst Q (pderiv i u) * orthSubst Q (pderiv j u) *
                    orthSubst Q (pderiv a (pderiv b u)))
                = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n,
                    C ((Q i k * Q a k) * (Q j l * Q b l)) *
                      (orthSubst Q (pderiv i u) * orthSubst Q (pderiv j u) *
                        orthSubst Q (pderiv a (pderiv b u))) :=
                  Finset.sum_congr rfl fun k _ => hswap_l _
            _ = ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ k : Fin n, ∑ l : Fin n,
                    C ((Q i k * Q a k) * (Q j l * Q b l)) *
                      (orthSubst Q (pderiv i u) * orthSubst Q (pderiv j u) *
                        orthSubst Q (pderiv a (pderiv b u))) :=
                  hswap_k _
            _ = ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
                    C ((∑ k : Fin n, Q i k * Q a k) * (∑ l : Fin n, Q j l * Q b l)) *
                      (orthSubst Q (pderiv i u) * orthSubst Q (pderiv j u) *
                        orthSubst Q (pderiv a (pderiv b u))) := by
                  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                  have hfactor : ∀ (P : MvPolynomial (Fin n) ℝ),
                      ∑ k : Fin n, ∑ l : Fin n, C (Q i k * Q a k * (Q j l * Q b l)) * P =
                        (∑ k : Fin n, ∑ l : Fin n, C (Q i k * Q a k * (Q j l * Q b l))) * P := by
                    intro P
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
                  rw [hfactor]
                  congr 1
                  simp only [map_mul, map_sum, Finset.sum_mul, Finset.mul_sum]
                  exact Finset.sum_comm
    _ = ∑ i : Fin n, ∑ j : Fin n,
            orthSubst Q (pderiv i u) * orthSubst Q (pderiv j u) *
              orthSubst Q (pderiv i (pderiv j u)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single j]
            · simp [sum_Q_mul_Q_eq hQ i i, sum_Q_mul_Q_eq hQ j j]
            · intro b _ hb
              simp [sum_Q_mul_Q_eq hQ j b, Ne.symm hb]
            · intro hmem
              exact False.elim (hmem (Finset.mem_univ j))
          · intro a _ ha
            rw [Finset.sum_eq_zero]
            intro b _
            simp [sum_Q_mul_Q_eq hQ i a, Ne.symm ha]
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ i))

theorem pLapPoly_orthSubst {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q * Qᵀ = 1)
    (p : ℝ) (u : MvPolynomial (Fin n) ℝ) :
    pLapPoly p (orthSubst Q u) = orthSubst Q (pLapPoly p u) := by
  simp only [pLapPoly, map_add, map_mul, orthSubst_C,
    gradSq_orthSubst hQ, laplacian_orthSubst hQ, infLap_orthSubst hQ]

end OrthogonalSubstitution

section EmptySliceAndCount

/-- The complex unit level slice has no critical points of `u`:
`∀ x ∈ ℂⁿ, u(x) = 1 → (∇u · ∇u)(x) ≠ 0`. -/
def EmptySlice {n : ℕ} (u : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ x : Fin n → ℂ,
    MvPolynomial.eval x (ofRealPoly u) = 1 →
    MvPolynomial.eval x (gradSq (ofRealPoly u)) ≠ 0

lemma isHomogeneous_pderiv {n d : ℕ} {R : Type*} [CommRing R]
    {u : MvPolynomial (Fin n) R} (hu : u.IsHomogeneous d) (i : Fin n) :
    (pderiv i u).IsHomogeneous (d - 1) := by
  intro m hm
  rw [coeff_pderiv] at hm
  have hmem : (pderiv i u).coeff m ≠ 0 := by rwa [coeff_pderiv]
  have hne : u.coeff (m + Finsupp.single i 1) ≠ 0 := fun h => hm (by simp [h])
  have hdeg := hu hne
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hdeg ⊢
  have hadd : (m + Finsupp.single i 1).sum (fun _ e => e) = m.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    simp
  omega

lemma isHomogeneous_gradSq {n m : ℕ} {R : Type*} [CommRing R]
    {u : MvPolynomial (Fin n) R} (hm : 1 ≤ m) (hu : u.IsHomogeneous m) :
    (gradSq u).IsHomogeneous (2 * m - 2) := by
  apply MvPolynomial.IsHomogeneous.sum
  intro i _
  have h2m : (m - 1) * 2 = 2 * m - 2 := by omega
  simpa only [h2m] using (isHomogeneous_pderiv hu i).pow 2

lemma isHomogeneous_laplacian {n m : ℕ} {R : Type*} [CommRing R]
    {u : MvPolynomial (Fin n) R} (hm : 2 ≤ m) (hu : u.IsHomogeneous m) :
    (laplacian u).IsHomogeneous (m - 2) := by
  apply MvPolynomial.IsHomogeneous.sum
  intro i _
  have hm2 : m - 1 - 1 = m - 2 := by omega
  simpa only [hm2] using isHomogeneous_pderiv (isHomogeneous_pderiv hu i) i

lemma isHomogeneous_infLap {n m : ℕ} {R : Type*} [CommRing R]
    {u : MvPolynomial (Fin n) R} (hm : 2 ≤ m) (hu : u.IsHomogeneous m) :
    (infLap u).IsHomogeneous (3 * m - 4) := by
  apply MvPolynomial.IsHomogeneous.sum
  intro i _
  apply MvPolynomial.IsHomogeneous.sum
  intro j _
  have h3m : (m - 1) + (m - 1) + (m - 2) = 3 * m - 4 := by omega
  have hm2 : m - 1 - 1 = m - 2 := by omega
  have hterm := ((isHomogeneous_pderiv hu i).mul (isHomogeneous_pderiv hu j)).mul
    (hm2 ▸ isHomogeneous_pderiv (isHomogeneous_pderiv hu j) i)
  simpa only [h3m] using hterm

lemma isHomogeneous_pLapPoly {n m : ℕ} {R : Type*} [CommRing R] (p : R)
    {u : MvPolynomial (Fin n) R} (hm : 2 ≤ m) (hu : u.IsHomogeneous m) :
    (pLapPoly p u).IsHomogeneous (3 * m - 4) := by
  have hadd : 2 * m - 2 + (m - 2) = 3 * m - 4 := by omega
  exact (hadd ▸ (isHomogeneous_gradSq (by omega) hu).mul (isHomogeneous_laplacian hm hu)).add
    ((isHomogeneous_infLap hm hu).C_mul (p - 2))

lemma ofRealPoly_injective {n : ℕ} : Function.Injective (ofRealPoly (n := n)) :=
  MvPolynomial.map_injective _ Complex.ofReal_injective

lemma ofRealPoly_ne_zero_iff {n : ℕ} {u : MvPolynomial (Fin n) ℝ} :
    ofRealPoly u ≠ 0 ↔ u ≠ 0 := by
  rw [← map_zero (ofRealPoly (n := n))]
  exact ofRealPoly_injective.ne_iff

lemma totalDegree_ofRealPoly {n : ℕ} (u : MvPolynomial (Fin n) ℝ) :
    (ofRealPoly u).totalDegree = u.totalDegree := by
  apply le_antisymm
  · refine Finset.sup_le fun d hd => ?_
    rw [mem_support_iff, ofRealPoly, MvPolynomial.coeff_map, Complex.ofRealHom_eq_coe,
      Complex.ofReal_ne_zero, ← mem_support_iff] at hd
    exact MvPolynomial.le_totalDegree hd
  · refine Finset.sup_le fun d hd => ?_
    have hd' : d ∈ (ofRealPoly u).support := by
      rw [mem_support_iff, ofRealPoly, MvPolynomial.coeff_map, Complex.ofRealHom_eq_coe,
        Complex.ofReal_ne_zero, ← mem_support_iff]
      exact hd
    exact MvPolynomial.le_totalDegree hd'

lemma gradSq_ofRealPoly_ne_zero {n m : ℕ} {u : MvPolynomial (Fin n) ℝ}
    (hu0 : u ≠ 0) (hm : 1 ≤ m) (hu : u.IsHomogeneous m) :
    gradSq (ofRealPoly u) ≠ 0 := by
  intro hgs
  have hpd := real_gradSq_eq_zero_imp_pderiv_zero (conjPoly_ofRealPoly u) hgs
  have heul := euler_homogeneous (ofRealPoly u) (hu.map Complex.ofRealHom)
  have hsum0 : ∑ i : Fin n, X i * pderiv i (ofRealPoly u) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hpd i, mul_zero]
  rw [hsum0] at heul
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hC0 : C (m : ℂ) ≠ 0 := fun h => hm0 (by simpa using congr_arg (fun P : MvPolynomial (Fin n) ℂ => P.coeff 0) h)
  have hU0 : ofRealPoly u = 0 := (mul_eq_zero.mp heul.symm).resolve_left hC0
  exact hu0 (ofRealPoly_injective (by simpa using hU0))

lemma neZero_of_isHomogeneous_ne_zero {n m : ℕ} {u : MvPolynomial (Fin n) ℝ}
    (hm : 1 ≤ m) (hu0 : u ≠ 0) (hu : u.IsHomogeneous m) : NeZero n := by
  refine ⟨fun hn0 => ?_⟩
  subst hn0
  have hdeg : u.totalDegree = m := hu.totalDegree hu0
  have h0 : u.totalDegree = 0 := by
    rw [totalDegree]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun d _ => ?_)
    have : d = 0 := Subsingleton.elim d 0
    subst this
    simp
  omega

/-- Every irreducible factor of `G = gradSq (ofRealPoly u)` divides `ofRealPoly u` under `EmptySlice u`. -/
theorem irreducible_dvd_of_dvd_gradSq_of_emptySlice {n m : ℕ} {u : MvPolynomial (Fin n) ℝ}
    (hm : 1 ≤ m) (hu : u.IsHomogeneous m) (hEmpty : EmptySlice u)
    {f : MvPolynomial (Fin n) ℂ} (hf : Irreducible f) (hdvd : f ∣ gradSq (ofRealPoly u)) :
    f ∣ ofRealPoly u := by
  by_contra hndvd
  obtain ⟨a, ha_f, _, ha_u⟩ := exists_smooth_zero_ne hf hndvd
  have ha_G : MvPolynomial.eval a (gradSq (ofRealPoly u)) = 0 := by
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, MvPolynomial.eval_mul, ha_f, zero_mul]
  let P : Polynomial ℂ := Polynomial.X ^ m - Polynomial.C (MvPolynomial.eval a (ofRealPoly u))⁻¹
  have hP_pos : 0 < P.degree := by
    by_contra hle
    push Not at hle
    have hC := Polynomial.eq_C_of_degree_le_zero hle
    have hm_ne : m ≠ 0 := by omega
    have hc_m : P.coeff m = 0 := by
      rw [hC, Polynomial.coeff_C_of_ne_zero hm_ne]
    have hc_m1 : P.coeff m = 1 := by
      simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_C_of_ne_zero hm_ne]
    rw [hc_m] at hc_m1
    exact one_ne_zero hc_m1.symm
  obtain ⟨c, hc⟩ := Complex.exists_root hP_pos
  have hc_pow : c ^ m = (MvPolynomial.eval a (ofRealPoly u))⁻¹ := by
    simp only [P, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] at hc
    exact sub_eq_zero.mp hc
  let x : Fin n → ℂ := fun i => c * a i
  have hx_eq : x = c • a := rfl
  have hx_u : MvPolynomial.eval x (ofRealPoly u) = 1 := by
    have huC : (ofRealPoly u).IsHomogeneous m := hu.map Complex.ofRealHom
    rw [hx_eq, huC.eval_smul, hc_pow, inv_mul_cancel₀ ha_u]
  have hx_G : MvPolynomial.eval x (gradSq (ofRealPoly u)) = 0 := by
    have hGC : (gradSq (ofRealPoly u)).IsHomogeneous (2 * m - 2) :=
      isHomogeneous_gradSq hm (hu.map Complex.ofRealHom)
    rw [hx_eq, hGC.eval_smul, ha_G, mul_zero]
  exact hEmpty x hx_u hx_G

private lemma totalDegree_eq_of_associated {n : ℕ} {P Q : MvPolynomial (Fin n) ℂ}
    (h : Associated P Q) : P.totalDegree = Q.totalDegree := by
  obtain ⟨u, hu⟩ := h
  have hu0 : (u : MvPolynomial (Fin n) ℂ).totalDegree = 0 :=
    totalDegree_eq_zero_of_isUnit (Units.isUnit u)
  by_cases hP0 : P = 0
  · subst hP0
    have hQ0 : Q = 0 := by simpa using hu.symm
    subst hQ0; rfl
  · have hQ0 : Q ≠ 0 := by
      intro hq
      apply hP0
      have hPu : P * ↑u = 0 := hu.trans hq
      exact (mul_eq_zero.mp hPu).resolve_right u.ne_zero
    rw [← hu, totalDegree_mul_eq_add_of_ne_zero hP0 u.ne_zero, hu0, add_zero]

private lemma totalDegree_multiset_prod_eq {n : ℕ} (s : Multiset (MvPolynomial (Fin n) ℂ))
    (hs : ∀ a ∈ s, a ≠ 0) :
    s.prod.totalDegree = (s.map MvPolynomial.totalDegree).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
      have ha : a ≠ 0 := hs a (Multiset.mem_cons_self _ _)
      have hs' : ∀ b ∈ s, b ≠ 0 := fun b hb => hs b (Multiset.mem_cons_of_mem hb)
      have hprod : s.prod ≠ 0 := Multiset.prod_ne_zero (fun h0 => hs' 0 h0 rfl)
      rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
        totalDegree_mul_eq_add_of_ne_zero ha hprod, ih hs']

private lemma multiset_map_sum_toFinset {α : Type*} [DecidableEq α]
    (s : Multiset α) (f : α → ℕ) :
    (s.map f).sum = ∑ a ∈ s.toFinset, s.count a * f a := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih]
      by_cases ha : a ∈ s
      · have hto : (a ::ₘ s).toFinset = s.toFinset := by
          ext x
          simp [Multiset.mem_toFinset, ha]
        rw [hto]
        have hsplit : ∑ x ∈ s.toFinset, (a ::ₘ s).count x * f x =
            (a ::ₘ s).count a * f a + ∑ x ∈ s.toFinset.erase a, (a ::ₘ s).count x * f x :=
          (Finset.add_sum_erase s.toFinset _ (Multiset.mem_toFinset.mpr ha)).symm
        have hsplit' : ∑ x ∈ s.toFinset, s.count x * f x =
            s.count a * f a + ∑ x ∈ s.toFinset.erase a, s.count x * f x :=
          (Finset.add_sum_erase s.toFinset _ (Multiset.mem_toFinset.mpr ha)).symm
        rw [hsplit, hsplit']
        have heq : ∑ x ∈ s.toFinset.erase a, (a ::ₘ s).count x * f x =
            ∑ x ∈ s.toFinset.erase a, s.count x * f x := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hne : x ≠ a := (Finset.mem_erase.mp hx).1
          rw [Multiset.count_cons_of_ne hne]
        rw [heq, Multiset.count_cons_self]
        ring
      · have hto : (a ::ₘ s).toFinset = insert a s.toFinset := by
          ext x
          simp [Multiset.mem_toFinset]
        rw [hto, Finset.sum_insert (by simpa [Multiset.mem_toFinset] using ha),
          Multiset.count_cons_self, Multiset.count_eq_zero.mpr ha, zero_add, one_mul]
        congr 1
        refine Finset.sum_congr rfl fun x hx => ?_
        have hne : x ≠ a := fun h => ha (h ▸ Multiset.mem_toFinset.mp hx)
        rw [Multiset.count_cons_of_ne hne]

private lemma finset_sum_sub_eq {α : Type*} (s : Finset α) (f g : α → ℕ)
    (h : ∀ x ∈ s, g x ≤ f x) :
    ∑ x ∈ s, (f x - g x) = ∑ x ∈ s, f x - ∑ x ∈ s, g x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      have ha_le : g a ≤ f a := h a (Finset.mem_insert_self _ _)
      have hs_le : ∀ x ∈ s, g x ≤ f x := fun x hx => h x (Finset.mem_insert_of_mem hx)
      have hsum_le : ∑ x ∈ s, g x ≤ ∑ x ∈ s, f x := Finset.sum_le_sum hs_le
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ih hs_le]
      omega

open Classical in
/-- **Degree-sum formula (`eq:count`)**: over the distinct normalized irreducible factors of
`ofRealPoly u`, `2 = ∑_char deg(f) + 2 * ∑_nonchar deg(f)`. -/
theorem factor_degree_count {n m : ℕ} {u : MvPolynomial (Fin n) ℝ}
    (hu0 : u ≠ 0) (hm : 2 ≤ m) (hu : u.IsHomogeneous m) (hEmpty : EmptySlice u) :
    let S := (UniqueFactorizationMonoid.normalizedFactors (ofRealPoly u)).toFinset
    2 = (∑ f ∈ S.filter (fun f => f ∣ gradSq f), f.totalDegree) +
      2 * (∑ f ∈ S.filter (fun f => ¬ (f ∣ gradSq f)), f.totalDegree) := by
  classical
  let U := ofRealPoly u
  let G := gradSq U
  have hU0 : U ≠ 0 := ofRealPoly_ne_zero_iff.mpr hu0
  have hG0 : G ≠ 0 := gradSq_ofRealPoly_ne_zero hu0 (by omega) hu
  have hU_hom : U.IsHomogeneous m := hu.map Complex.ofRealHom
  have hG_hom : G.IsHomogeneous (2 * m - 2) := isHomogeneous_gradSq (by omega) hU_hom
  have hU_deg : U.totalDegree = m := hU_hom.totalDegree hU0
  have hG_deg : G.totalDegree = 2 * m - 2 := hG_hom.totalDegree hG0
  let F_U := UniqueFactorizationMonoid.normalizedFactors U
  let F_G := UniqueFactorizationMonoid.normalizedFactors G
  let S := F_U.toFinset
  have hU_prod : U.totalDegree = ∑ f ∈ S, F_U.count f * f.totalDegree := by
    have hass := UniqueFactorizationMonoid.prod_normalizedFactors hU0
    rw [← totalDegree_eq_of_associated hass, totalDegree_multiset_prod_eq F_U
      (fun a ha => UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors ha),
      multiset_map_sum_toFinset]
  have hG_prod : G.totalDegree = ∑ f ∈ F_G.toFinset, F_G.count f * f.totalDegree := by
    have hass := UniqueFactorizationMonoid.prod_normalizedFactors hG0
    rw [← totalDegree_eq_of_associated hass, totalDegree_multiset_prod_eq F_G
      (fun a ha => UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors ha),
      multiset_map_sum_toFinset]
  have hsub : F_G.toFinset ⊆ S := by
    intro f hf
    rw [Multiset.mem_toFinset] at hf ⊢
    rw [UniqueFactorizationMonoid.mem_normalizedFactors_iff' hU0]
    refine ⟨UniqueFactorizationMonoid.irreducible_of_normalized_factor f hf,
      UniqueFactorizationMonoid.normalize_normalized_factor f hf, ?_⟩
    exact irreducible_dvd_of_dvd_gradSq_of_emptySlice (by omega) hu hEmpty
      (UniqueFactorizationMonoid.irreducible_of_normalized_factor f hf)
      (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hf)
  have hG_prod_S : G.totalDegree = ∑ f ∈ S, F_G.count f * f.totalDegree := by
    rw [hG_prod, ← Finset.sum_subset hsub]
    intro f _ hnf
    have hnf' : f ∉ F_G := by simpa [Multiset.mem_toFinset] using hnf
    rw [Multiset.count_eq_zero.mpr hnf', zero_mul]
  have hcount : ∀ f ∈ S,
      (f ∣ gradSq f → F_G.count f = 2 * F_U.count f - 1) ∧
      (¬ (f ∣ gradSq f) → F_G.count f = 2 * F_U.count f - 2) := by
    intro f hfS
    have hf_mem : f ∈ F_U := Multiset.mem_toFinset.mp hfS
    have hf_irr : Irreducible f := UniqueFactorizationMonoid.irreducible_of_normalized_factor f hf_mem
    have hf_norm : normalize f = f := UniqueFactorizationMonoid.normalize_normalized_factor f hf_mem
    let j := F_U.count f
    have hj : 1 ≤ j := Multiset.count_pos.mpr hf_mem
    have hfj_dvd : f ^ j ∣ U := by
      have hrep : Multiset.replicate j f ≤ F_U := Multiset.le_count_iff_replicate_le.mp le_rfl
      have hprod_dvd : (Multiset.replicate j f).prod ∣ F_U.prod := Multiset.prod_dvd_prod_of_le hrep
      rw [Multiset.prod_replicate] at hprod_dvd
      exact dvd_trans hprod_dvd (UniqueFactorizationMonoid.prod_normalizedFactors hU0).dvd
    have hfj1_ndvd : ¬ (f ^ (j + 1) ∣ U) := by
      intro hdvd
      have hle : j + 1 ≤ F_U.count f := by
        have hle_m := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
          (pow_ne_zero (j + 1) hf_irr.ne_zero) hU0).mp hdvd
        rw [UniqueFactorizationMonoid.normalizedFactors_of_irreducible_pow hf_irr (j + 1),
          hf_norm, ← Multiset.le_count_iff_replicate_le] at hle_m
        exact hle_m
      omega
    obtain ⟨V, hUV⟩ := hfj_dvd
    have hf_ndvd_V : ¬ (f ∣ V) := by
      intro ⟨W, hW⟩
      apply hfj1_ndvd
      refine ⟨W, ?_⟩
      rw [hUV, hW, pow_succ]
      ring
    have hlem := lemma_factor_multiplicity (conjPoly_ofRealPoly u) hf_irr hj hUV hf_ndvd_V
    constructor
    · intro hchar
      obtain ⟨hd1, hd2⟩ := hlem.1 hchar
      have hsucc : 2 * j - 1 + 1 = 2 * j := by omega
      exact UniqueFactorizationMonoid.count_normalizedFactors_eq hf_irr hf_norm hd1 (hsucc ▸ hd2)
    · intro hnchar
      obtain ⟨hd1, hd2⟩ := hlem.2 hnchar
      have hsucc : 2 * j - 2 + 1 = 2 * j - 1 := by omega
      exact UniqueFactorizationMonoid.count_normalizedFactors_eq hf_irr hf_norm hd1 (hsucc ▸ hd2)
  have h2_eq : 2 = ∑ f ∈ S, (2 * F_U.count f - F_G.count f) * f.totalDegree := by
    have hle_term : ∀ f ∈ S, F_G.count f * f.totalDegree ≤ 2 * F_U.count f * f.totalDegree := by
      intro f hf
      have hf_mem : f ∈ F_U := Multiset.mem_toFinset.mp hf
      have hj : 1 ≤ F_U.count f := Multiset.count_pos.mpr hf_mem
      have hle_c : F_G.count f ≤ 2 * F_U.count f := by
        by_cases hchar : f ∣ gradSq f
        · rw [(hcount f hf).1 hchar]; omega
        · rw [(hcount f hf).2 hchar]; omega
      exact Nat.mul_le_mul_right _ hle_c
    have hdiff : ∑ f ∈ S, (2 * F_U.count f * f.totalDegree - F_G.count f * f.totalDegree) =
        ∑ f ∈ S, 2 * F_U.count f * f.totalDegree - ∑ f ∈ S, F_G.count f * f.totalDegree :=
      finset_sum_sub_eq S _ _ hle_term
    have h2lhs : 2 = 2 * U.totalDegree - G.totalDegree := by
      rw [hU_deg, hG_deg]; omega
    have hmul_assoc : (∑ x ∈ S, 2 * (F_U.count x * x.totalDegree)) =
        ∑ x ∈ S, 2 * F_U.count x * x.totalDegree := by
      refine Finset.sum_congr rfl fun x _ => by ring
    conv_lhs => rw [h2lhs, hU_prod, hG_prod_S, Finset.mul_sum, hmul_assoc, ← hdiff]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Nat.sub_mul]
  change 2 = (∑ f ∈ S.filter (fun f => f ∣ gradSq f), f.totalDegree) +
    2 * (∑ f ∈ S.filter (fun f => ¬ (f ∣ gradSq f)), f.totalDegree)
  conv_lhs => rw [h2_eq, ← Finset.sum_filter_add_sum_filter_not S (fun f => f ∣ gradSq f)]
  conv_rhs => rw [Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun f hf => ?_
    have hfS := (Finset.mem_filter.mp hf).1
    have hchar := (Finset.mem_filter.mp hf).2
    have hj : 1 ≤ F_U.count f := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hfS)
    rw [(hcount f hfS).1 hchar]
    have h1 : 2 * F_U.count f - (2 * F_U.count f - 1) = 1 := by omega
    rw [h1, one_mul]
  · refine Finset.sum_congr rfl fun f hf => ?_
    have hfS := (Finset.mem_filter.mp hf).1
    have hnchar := (Finset.mem_filter.mp hf).2
    have hj : 1 ≤ F_U.count f := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hfS)
    rw [(hcount f hfS).2 hnchar]
    have h2 : 2 * F_U.count f - (2 * F_U.count f - 2) = 2 := by omega
    rw [h2, mul_comm]

end EmptySliceAndCount

section Classification

private def rePoly {n : ℕ} (g : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℝ :=
  ∑ d ∈ g.support, MvPolynomial.monomial d (g.coeff d).re

private lemma coeff_rePoly {n : ℕ} (g : MvPolynomial (Fin n) ℂ) (d : Fin n →₀ ℕ) :
    (rePoly g).coeff d = (g.coeff d).re := by
  classical
  rw [rePoly, MvPolynomial.coeff_sum]
  by_cases hd : d ∈ g.support
  · rw [Finset.sum_eq_single d]
    · simp
    · intro b _ hb
      simp [MvPolynomial.coeff_monomial, hb]
    · intro hmem
      exact False.elim (hmem hd)
  · rw [Finset.sum_eq_zero]
    · have h0 : g.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd
      simp [h0]
    · intro b hb
      have hbd : b ≠ d := fun h => hd (h ▸ hb)
      simp [MvPolynomial.coeff_monomial, hbd]

private lemma ofRealPoly_rePoly_of_conjPoly {n : ℕ} {g : MvPolynomial (Fin n) ℂ}
    (hg : conjPoly g = g) : ofRealPoly (rePoly g) = g := by
  ext d
  rw [ofRealPoly, MvPolynomial.coeff_map, coeff_rePoly, Complex.ofRealHom_eq_coe]
  have hc := congr_arg (fun p : MvPolynomial (Fin n) ℂ => p.coeff d) hg
  rw [coeff_conjPoly] at hc
  have him : (g.coeff d).im = 0 := Complex.conj_eq_iff_im.mp hc
  exact Complex.ext rfl him.symm

private lemma rePoly_ofRealPoly {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    rePoly (ofRealPoly P) = P := by
  ext d
  rw [coeff_rePoly, ofRealPoly, MvPolynomial.coeff_map]
  simp

private lemma rePoly_ofRealPoly_mul {n : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (R : MvPolynomial (Fin n) ℂ) :
    rePoly (ofRealPoly P * R) = P * rePoly R := by
  ext d
  rw [coeff_rePoly, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun ab _ => ?_
  rw [ofRealPoly, MvPolynomial.coeff_map, coeff_rePoly]
  simp

private lemma ofRealPoly_dvd_iff {n : ℕ} {P Q : MvPolynomial (Fin n) ℝ} :
    ofRealPoly P ∣ ofRealPoly Q ↔ P ∣ Q := by
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨rePoly R, ?_⟩
    have h := congr_arg rePoly hR
    rwa [rePoly_ofRealPoly, rePoly_ofRealPoly_mul] at h
  · rintro ⟨R, hR⟩
    exact ⟨ofRealPoly R, by rw [hR, map_mul]⟩

private lemma isHomogeneous_one_eq_sum_X {n : ℕ} {g : MvPolynomial (Fin n) ℝ}
    (hg : g.IsHomogeneous 1) :
    g = ∑ i : Fin n, C (g.coeff (Finsupp.single i 1)) * X i := by
  ext d
  rw [MvPolynomial.coeff_sum]
  by_cases hd0 : g.coeff d = 0
  · rw [hd0, Finset.sum_eq_zero]
    intro i _
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    split_ifs with h
    · subst h; simp [hd0]
    · simp
  · have hdeg := hg hd0
    simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hdeg
    have hsum1 : ∑ i ∈ d.support, d i = 1 := hdeg
    have hsupp_ne : d.support.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [h] at hsum1
    obtain ⟨i, hi⟩ := hsupp_ne
    have hdi_pos : 1 ≤ d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have hdi_le : d i ≤ 1 := by
      calc
        d i ≤ ∑ j ∈ d.support, d j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
        _ = 1 := hsum1
    have hdi_eq : d i = 1 := by omega
    have hd_single : d = Finsupp.single i 1 := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [hdi_eq]
      · by_contra hne
        have hdj0 : d j ≠ 0 := by simpa [Finsupp.single_eq_of_ne hj] using hne
        have hj_mem : j ∈ d.support := Finsupp.mem_support_iff.mpr hdj0
        have hdj_pos : 1 ≤ d j := Nat.pos_of_ne_zero hdj0
        have hsum_ge : d i + d j ≤ ∑ k ∈ d.support, d k := by
          have := Finset.add_sum_erase d.support d hi
          have hj_er : j ∈ d.support.erase i := Finset.mem_erase.mpr ⟨hj, hj_mem⟩
          have hle : d j ≤ ∑ k ∈ d.support.erase i, d k :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj_er
          omega
        omega
    subst hd_single
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      have hne : Finsupp.single j 1 ≠ Finsupp.single i 1 := by
        intro h
        have := congr_arg (fun f : Fin n →₀ ℕ => f j) h
        simp [hj] at this
      simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ i))

private lemma isHomogeneous_one_eq_sum_X_C {n : ℕ} {g : MvPolynomial (Fin n) ℂ}
    (hg : g.IsHomogeneous 1) :
    g = ∑ i : Fin n, C (g.coeff (Finsupp.single i 1)) * X i := by
  ext d
  rw [MvPolynomial.coeff_sum]
  by_cases hd0 : g.coeff d = 0
  · rw [hd0, Finset.sum_eq_zero]
    intro i _
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    split_ifs with h
    · subst h; simp [hd0]
    · simp
  · have hdeg := hg hd0
    simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hdeg
    have hsum1 : ∑ i ∈ d.support, d i = 1 := hdeg
    have hsupp_ne : d.support.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [h] at hsum1
    obtain ⟨i, hi⟩ := hsupp_ne
    have hdi_pos : 1 ≤ d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have hdi_le : d i ≤ 1 := by
      calc
        d i ≤ ∑ j ∈ d.support, d j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
        _ = 1 := hsum1
    have hdi_eq : d i = 1 := by omega
    have hd_single : d = Finsupp.single i 1 := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [hdi_eq]
      · by_contra hne
        have hdj0 : d j ≠ 0 := by simpa [Finsupp.single_eq_of_ne hj] using hne
        have hj_mem : j ∈ d.support := Finsupp.mem_support_iff.mpr hdj0
        have hdj_pos : 1 ≤ d j := Nat.pos_of_ne_zero hdj0
        have hsum_ge : d i + d j ≤ ∑ k ∈ d.support, d k := by
          have := Finset.add_sum_erase d.support d hi
          have hj_er : j ∈ d.support.erase i := Finset.mem_erase.mpr ⟨hj, hj_mem⟩
          have hle : d j ≤ ∑ k ∈ d.support.erase i, d k :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj_er
          omega
        omega
    subst hd_single
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      have hne : Finsupp.single j 1 ≠ Finsupp.single i 1 := by
        intro h
        have := congr_arg (fun f : Fin n →₀ ℕ => f j) h
        simp [hj] at this
      simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ i))

/-- Householder reflection sending a unit vector `u` to a unit vector `e`, while fixing every
vector orthogonal to both `u` and `e`. -/
private lemma exists_orth_mulVec_eq_of_unit {n : ℕ} {u e : Fin n → ℝ}
    (hu : ∑ i : Fin n, u i ^ 2 = 1) (he : ∑ i : Fin n, e i ^ 2 = 1) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, Q * Qᵀ = 1 ∧ Qᵀ *ᵥ u = e ∧
      (∀ w : Fin n → ℝ, (∑ i : Fin n, u i * w i = 0) → (∑ i : Fin n, e i * w i = 0) →
        Qᵀ *ᵥ w = w) := by
  by_cases hue : u = e
  · subst hue
    refine ⟨1, by simp, by simp, fun w _ _ => by simp⟩
  · let v : Fin n → ℝ := fun i => u i - e i
    let s : ℝ := ∑ i : Fin n, v i ^ 2
    have hv_ne : ∃ i : Fin n, v i ≠ 0 := by
      by_contra h
      push Not at h
      apply hue
      ext i
      exact sub_eq_zero.mp (h i)
    have hs_pos : 0 < s := by
      obtain ⟨i₀, hi₀⟩ := hv_ne
      have hi_pos : 0 < v i₀ ^ 2 := sq_pos_of_ne_zero hi₀
      have hle : v i₀ ^ 2 ≤ s :=
        Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ i₀)
      linarith
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (if i = j then 1 else 0) - (2 / s) * v i * v j
    have hQT : Qᵀ = Q := by
      ext i j
      simp only [Matrix.transpose_apply, Q, Matrix.of_apply]
      by_cases hij : i = j
      · subst hij; rfl
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji, mul_comm, mul_left_comm]
    have hQ_orth : Q * Qᵀ = 1 := by
      rw [hQT]
      ext i j
      simp only [Matrix.mul_apply, Q, Matrix.of_apply, Matrix.one_apply]
      calc
        ∑ k : Fin n, ((if i = k then (1 : ℝ) else 0) - 2 / s * v i * v k) *
            ((if k = j then 1 else 0) - 2 / s * v k * v j)
            = ∑ k : Fin n,
                ((if i = k then (if k = j then (1 : ℝ) else 0) else 0) -
                  (if i = k then 2 / s * v k * v j else 0) -
                  (if k = j then 2 / s * v i * v k else 0) +
                  (4 / s ^ 2 * v i * v j) * v k ^ 2) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              split_ifs <;> ring
        _ = (if i = j then (1 : ℝ) else 0) - (2 / s * v i * v j) - (2 / s * v i * v j) +
              (4 / s ^ 2 * v i * v j) * s := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
              have h1 : (∑ k : Fin n, if i = k then (if k = j then (1 : ℝ) else 0) else 0) =
                  if i = j then 1 else 0 := by
                rw [Finset.sum_eq_single i]
                · simp
                · intro k _ hk; simp [Ne.symm hk]
                · intro hmem; exact False.elim (hmem (Finset.mem_univ i))
              have h2 : (∑ k : Fin n, if i = k then 2 / s * v k * v j else 0) = 2 / s * v i * v j := by
                rw [Finset.sum_eq_single i]
                · simp
                · intro k _ hk; simp [Ne.symm hk]
                · intro hmem; exact False.elim (hmem (Finset.mem_univ i))
              have h3 : (∑ k : Fin n, if k = j then 2 / s * v i * v k else 0) = 2 / s * v i * v j := by
                rw [Finset.sum_eq_single j]
                · simp
                · intro k _ hk; simp [hk]
                · intro hmem; exact False.elim (hmem (Finset.mem_univ j))
              rw [h1, h2, h3]
        _ = if i = j then 1 else 0 := by
              field_simp
              ring
    have hvu : 2 * (∑ i : Fin n, v i * u i) = s := by
      have hs_exp : s = (∑ i : Fin n, u i ^ 2) - 2 * (∑ i : Fin n, u i * e i) + (∑ i : Fin n, e i ^ 2) := by
        simp only [s, v]
        calc
          ∑ i : Fin n, (u i - e i) ^ 2 = ∑ i : Fin n, (u i ^ 2 - 2 * (u i * e i) + e i ^ 2) := by
            refine Finset.sum_congr rfl fun i _ => by ring
          _ = (∑ i : Fin n, u i ^ 2) - 2 * (∑ i : Fin n, u i * e i) + (∑ i : Fin n, e i ^ 2) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hvu_exp : ∑ i : Fin n, v i * u i = (∑ i : Fin n, u i ^ 2) - ∑ i : Fin n, e i * u i := by
        simp only [v]
        calc
          ∑ i : Fin n, (u i - e i) * u i = ∑ i : Fin n, (u i ^ 2 - e i * u i) := by
            refine Finset.sum_congr rfl fun i _ => by ring
          _ = (∑ i : Fin n, u i ^ 2) - ∑ i : Fin n, e i * u i := Finset.sum_sub_distrib _ _
      rw [hs_exp, hu, he]
      rw [hvu_exp, hu]
      have hcomm : ∑ i : Fin n, e i * u i = ∑ i : Fin n, u i * e i := by
        refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hcomm]
      ring
    refine ⟨Q, hQ_orth, ?_, ?_⟩
    · ext j
      rw [hQT]
      simp only [Matrix.mulVec, dotProduct, Q, Matrix.of_apply]
      calc
        ∑ i : Fin n, ((if j = i then (1 : ℝ) else 0) - 2 / s * v j * v i) * u i
            = (∑ i : Fin n, if j = i then u i else 0) - (2 / s * v j) * ∑ i : Fin n, v i * u i := by
              simp only [sub_mul, Finset.sum_sub_distrib]
              congr 1
              · refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
              · rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by ring
        _ = u j - (2 / s * v j) * (s / 2) := by
              have h1 : (∑ i : Fin n, if j = i then u i else 0) = u j := by
                rw [Finset.sum_eq_single j]
                · simp
                · intro i _ hi; simp [Ne.symm hi]
                · intro hmem; exact False.elim (hmem (Finset.mem_univ j))
              rw [h1, show ∑ i : Fin n, v i * u i = s / 2 by linarith]
        _ = e j := by
              dsimp [v]
              field_simp
              ring
    · intro w huw hew
      ext j
      rw [hQT]
      simp only [Matrix.mulVec, dotProduct, Q, Matrix.of_apply]
      have hvw : ∑ i : Fin n, v i * w i = 0 := by
        calc
          ∑ i : Fin n, v i * w i = (∑ i : Fin n, u i * w i) - ∑ i : Fin n, e i * w i := by
            simp only [v, sub_mul, Finset.sum_sub_distrib]
          _ = 0 := by rw [huw, hew, sub_zero]
      calc
        ∑ i : Fin n, ((if j = i then (1 : ℝ) else 0) - 2 / s * v j * v i) * w i
            = (∑ i : Fin n, if j = i then w i else 0) - (2 / s * v j) * ∑ i : Fin n, v i * w i := by
              simp only [sub_mul, Finset.sum_sub_distrib]
              congr 1
              · refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
              · rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by ring
        _ = w j := by
              have h1 : (∑ i : Fin n, if j = i then w i else 0) = w j := by
                rw [Finset.sum_eq_single j]
                · simp
                · intro i _ hi; simp [Ne.symm hi]
                · intro hmem; exact False.elim (hmem (Finset.mem_univ j))
              rw [h1, hvw, mul_zero, sub_zero]

private lemma orthSubst_linear {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) :
    orthSubst Q (∑ i : Fin n, C (w i) * X i) = ∑ j : Fin n, C ((Qᵀ *ᵥ w) j) * X j := by
  simp only [map_sum, map_mul, orthSubst_C, orthSubst_X, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, map_sum, map_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma orthSubst_quadForm {n : ℕ} (Q M : Matrix (Fin n) (Fin n) ℝ) :
    orthSubst Q (∑ i : Fin n, ∑ j : Fin n, C (M i j) * X i * X j) =
      ∑ a : Fin n, ∑ b : Fin n, C ((Qᵀ * M * Q) a b) * X a * X b := by
  simp only [map_sum, map_mul, orthSubst_C, orthSubst_X]
  calc
    ∑ i : Fin n, ∑ j : Fin n,
        C (M i j) * (∑ a : Fin n, C (Q i a) * X a) * (∑ b : Fin n, C (Q j b) * X b)
        = ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
            C (Q i a * M i j * Q j b) * X a * X b := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          have hlhs : C (M i j) * (∑ a : Fin n, C (Q i a) * X a) =
              ∑ a : Fin n, C (M i j) * (C (Q i a) * X a) := Finset.mul_sum _ _ _
          rw [hlhs, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [map_mul]
          ring
    _ = ∑ a : Fin n, ∑ b : Fin n,
          C (∑ i : Fin n, ∑ j : Fin n, Q i a * M i j * Q j b) * X a * X b := by
          have hswap : ∀ (F : Fin n → Fin n → Fin n → Fin n → MvPolynomial (Fin n) ℝ),
              (∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n, F i j a b) =
                ∑ a : Fin n, ∑ b : Fin n, ∑ i : Fin n, ∑ j : Fin n, F i j a b := by
            intro F
            have step1 : (∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n, F i j a b) =
                ∑ i : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ j : Fin n, F i j a b := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
            rw [step1, Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
          rw [hswap]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          simp only [map_sum, Finset.sum_mul]
    _ = ∑ a : Fin n, ∑ b : Fin n, C ((Qᵀ * M * Q) a b) * X a * X b := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          congr 3
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
          exact Finset.sum_comm

private lemma pderiv_quadForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hAs : Aᵀ = A) (k : Fin n) :
    pderiv k (∑ a : Fin n, ∑ b : Fin n, C (A a b) * X a * X b) =
      2 * ∑ a : Fin n, C (A a k) * X a := by
  rw [map_sum]
  have hterm : ∀ a : Fin n,
      pderiv k (∑ b : Fin n, C (A a b) * X a * X b) =
        C (A a k) * X a + (if k = a then ∑ b : Fin n, C (A k b) * X b else 0) := by
    intro a
    rw [map_sum]
    have hinner : ∀ b : Fin n,
        pderiv k (C (A a b) * X a * X b) =
          (if k = b then C (A a k) * X a else 0) + (if k = a then C (A k b) * X b else 0) := by
      intro b
      rw [mul_assoc, pderiv_C_mul, pderiv_mul, pderiv_X, pderiv_X, Pi.single_apply, Pi.single_apply]
      by_cases hka : k = a <;> by_cases hkb : k = b
      · subst hka hkb; simp; ring
      · subst hka; simp [hkb, Ne.symm hkb]
      · subst hkb; simp [hka, Ne.symm hka]
      · simp [hka, hkb, Ne.symm hka, Ne.symm hkb]
    simp_rw [hinner, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ k))
    · by_cases hka : k = a
      · simp [hka]
      · simp [hka]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hsum2 : (∑ a : Fin n, if k = a then ∑ b : Fin n, C (A k b) * X b else 0) =
      ∑ a : Fin n, C (A a k) * X a := by
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hsym : A k b = A b k := by simpa using congr_fun (congr_fun hAs b) k
      rw [hsym]
    · intro a _ ha; simp [Ne.symm ha]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ k))
  rw [hsum2, two_mul]

private lemma pderiv2_quadForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hAs : Aᵀ = A) (i j : Fin n) :
    (pderiv i (pderiv j (∑ a : Fin n, ∑ b : Fin n, C (A a b) * X a * X b))).coeff 0 = 2 * A i j := by
  rw [pderiv_quadForm A hAs j]
  have h2C : (2 : MvPolynomial (Fin n) ℝ) = C 2 := by rw [map_ofNat]
  rw [h2C, pderiv_C_mul, map_sum, Finset.sum_eq_single i]
  · simp [MvPolynomial.coeff_C]
  · intro a _ ha; simp [pderiv_X, Ne.symm ha]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ i))

private lemma perm_fin_subset {n : ℕ} (S : Finset (Fin n)) :
    ∃ σ : Fin n ≃ Fin n, ∀ i : Fin n, σ i ∈ S ↔ i.val < S.card := by
  classical
  let r := S.card
  let T : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < r)
  have hT_card : T.card = r := card_filter_lt_r n r ((Finset.card_le_univ S).trans_eq (Fintype.card_fin n))
  have hTS : Fintype.card ↥(T : Set (Fin n)) = Fintype.card ↥(S : Set (Fin n)) := by
    simp [hT_card, r]
  have hsum_T : Fintype.card ↥(T : Set (Fin n)) +
      Fintype.card ↥((T : Set (Fin n))ᶜ) = n := by
    rw [← Fintype.card_sum, Fintype.card_congr (Equiv.Set.sumCompl (T : Set (Fin n))),
      Fintype.card_fin]
  have hsum_S : Fintype.card ↥(S : Set (Fin n)) +
      Fintype.card ↥((S : Set (Fin n))ᶜ) = n := by
    rw [← Fintype.card_sum, Fintype.card_congr (Equiv.Set.sumCompl (S : Set (Fin n))),
      Fintype.card_fin]
  have hTS_compl : Fintype.card ↥((T : Set (Fin n))ᶜ) =
      Fintype.card ↥((S : Set (Fin n))ᶜ) := by
    omega
  let e₁ : {x : Fin n // x ∈ (T : Set (Fin n))} ≃ {x : Fin n // x ∈ (S : Set (Fin n))} :=
    Fintype.equivOfCardEq hTS
  let e₂ : {x : Fin n // x ∈ (T : Set (Fin n))ᶜ} ≃ {x : Fin n // x ∈ (S : Set (Fin n))ᶜ} :=
    Fintype.equivOfCardEq hTS_compl
  let σ : Fin n ≃ Fin n :=
    (Equiv.Set.sumCompl (T : Set (Fin n))).symm.trans
      ((Equiv.sumCongr e₁ e₂).trans (Equiv.Set.sumCompl (S : Set (Fin n))))
  refine ⟨σ, fun i => ?_⟩
  by_cases hi : i ∈ T
  · have hsum : (Equiv.Set.sumCompl (T : Set (Fin n))).symm i = Sum.inl ⟨i, hi⟩ := by
      apply (Equiv.Set.sumCompl (T : Set (Fin n))).injective
      rw [Equiv.apply_symm_apply, Equiv.Set.sumCompl_apply_inl]
    have hσ : σ i = (e₁ ⟨i, hi⟩).1 := by
      simp [σ, hsum]
      rfl
    rw [hσ]
    have hi' : i.val < r := (Finset.mem_filter.mp hi).2
    exact iff_of_true (e₁ ⟨i, hi⟩).2 hi'
  · have hi' : ¬ (i.val < r) := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hsum : (Equiv.Set.sumCompl (T : Set (Fin n))).symm i = Sum.inr ⟨i, hi⟩ := by
      apply (Equiv.Set.sumCompl (T : Set (Fin n))).injective
      rw [Equiv.apply_symm_apply, Equiv.Set.sumCompl_apply_inr]
    have hσ : σ i = (e₂ ⟨i, hi⟩).1 := by
      simp [σ, hsum]
      rfl
    rw [hσ]
    have hnot : (e₂ ⟨i, hi⟩).1 ∉ S := (e₂ ⟨i, hi⟩).2
    exact iff_of_false hnot hi'

private lemma associated_ofRealPoly_pow_eq {n k : ℕ} {u g : MvPolynomial (Fin n) ℝ}
    (hu0 : u ≠ 0)
    (hass : Associated (ofRealPoly u) ((ofRealPoly g) ^ k)) :
    ∃ A : ℝ, A ≠ 0 ∧ u = C A * g ^ k := by
  obtain ⟨U, hU⟩ := hass.symm
  have hU_deg : (U : MvPolynomial (Fin n) ℂ).totalDegree = 0 :=
    totalDegree_eq_zero_of_isUnit (Units.isUnit U)
  have hU_C := totalDegree_eq_zero_iff_eq_C.mp hU_deg
  let c := ((U : MvPolynomial (Fin n) ℂ).coeff 0).re
  have hu_eq : ofRealPoly g ^ k * (U : MvPolynomial (Fin n) ℂ) = ofRealPoly u := hU
  have hu_eq' : ofRealPoly (g ^ k) * (U : MvPolynomial (Fin n) ℂ) = ofRealPoly u := by
    simpa [map_pow] using hu_eq
  have hre := congr_arg rePoly hu_eq'
  rw [rePoly_ofRealPoly_mul, rePoly_ofRealPoly] at hre
  have hre_U : rePoly (U : MvPolynomial (Fin n) ℂ) = C c := by
    rw [hU_C]
    ext α
    rw [coeff_rePoly, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
    split_ifs <;> simp [c]
  rw [hre_U, mul_comm] at hre
  have hc0 : c ≠ 0 := by
    intro hc
    apply hu0
    rw [← hre, hc, map_zero, zero_mul]
  exact ⟨c, hc0, hre.symm⟩

private lemma classification_case_nonchar {n m : ℕ} [NeZero n] {u : MvPolynomial (Fin n) ℝ}
    (hu0 : u ≠ 0) {f : MvPolynomial (Fin n) ℂ}
    (hf_irr : Irreducible f) (hf_hom : f.IsHomogeneous 1)
    (hf_dvd : f ∣ ofRealPoly u) (hU_ass : Associated (f ^ m) (ofRealPoly u))
    (honly : ∀ q ∈ UniqueFactorizationMonoid.normalizedFactors (ofRealPoly u), q = f) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (A : ℝ), Q * Qᵀ = 1 ∧ A ≠ 0 ∧
      orthSubst Q u = planeModel A m := by
  let U := ofRealPoly u
  have hU0 : U ≠ 0 := ofRealPoly_ne_zero_iff.mpr hu0
  have hfbar_dvd : conjPoly f ∣ U := by
    change conjPoly f ∣ ofRealPoly u
    rw [← conjPoly_ofRealPoly u]
    exact conjPoly_dvd_conjPoly_iff.mpr hf_dvd
  have hfbar_irr : Irreducible (conjPoly f) := irreducible_conjPoly_iff.mpr hf_irr
  have hass_conj : Associated f (conjPoly f) := by
    obtain ⟨q, hq_mem, hq_ass⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
      hU0 hfbar_irr hfbar_dvd
    rw [honly q hq_mem] at hq_ass
    exact hq_ass.symm
  obtain ⟨μ, hμ0, hμ_real⟩ := rescaled_real_of_associated_conj hf_irr.ne_zero hass_conj
  let gC : MvPolynomial (Fin n) ℂ := C μ * f
  let gR : MvPolynomial (Fin n) ℝ := rePoly gC
  have hgC_eq : ofRealPoly gR = gC := ofRealPoly_rePoly_of_conjPoly hμ_real
  have hgC_hom : gC.IsHomogeneous 1 := hf_hom.C_mul μ
  have hgR_hom : gR.IsHomogeneous 1 := by
    rw [← hgC_eq] at hgC_hom
    exact hgC_hom.of_map Complex.ofRealHom.injective
  have hgR_ne : gR ≠ 0 := by
    intro h0
    have : gC = 0 := by rw [← hgC_eq, h0, map_zero]
    exact hf_irr.ne_zero ((mul_eq_zero.mp this).resolve_left (by
      intro hC0
      apply hμ0
      simpa using congr_arg (fun p : MvPolynomial (Fin n) ℂ => p.coeff 0) hC0))
  have hU_ass_g : Associated U (ofRealPoly gR ^ m) := by
    have hCμ : IsUnit (C μ : MvPolynomial (Fin n) ℂ) := (IsUnit.mk0 μ hμ0).map C
    have hg_ass_f : Associated f gC := ⟨hCμ.unit, by simp [gC, mul_comm]⟩
    obtain ⟨w, hw⟩ := hg_ass_f
    have hpow_ass : Associated (f ^ m) (gC ^ m) :=
      ⟨w ^ m, by rw [Units.val_pow_eq_pow_val, ← mul_pow, hw]⟩
    rw [← hgC_eq] at hpow_ass
    exact hU_ass.symm.trans hpow_ass
  obtain ⟨A₀, hA₀0, hu_eq⟩ := associated_ofRealPoly_pow_eq hu0 hU_ass_g
  let v : Fin n → ℝ := fun i => gR.coeff (Finsupp.single i 1)
  have hgR_sum : gR = ∑ i : Fin n, C (v i) * X i := isHomogeneous_one_eq_sum_X hgR_hom
  have hv_ne : ∃ i : Fin n, v i ≠ 0 := by
    by_contra h0
    push Not at h0
    apply hgR_ne
    rw [hgR_sum]
    exact Finset.sum_eq_zero fun i _ => by simp [h0 i]
  let nv : ℝ := ∑ i : Fin n, v i ^ 2
  have hnv_pos : 0 < nv := by
    obtain ⟨i₀, hi₀⟩ := hv_ne
    have hi_pos : 0 < v i₀ ^ 2 := sq_pos_of_ne_zero hi₀
    exact lt_of_lt_of_le hi_pos
      (Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ i₀))
  let r0 : ℝ := Real.sqrt nv
  have hr0_pos : 0 < r0 := Real.sqrt_pos.mpr hnv_pos
  have hr0_ne : r0 ≠ 0 := ne_of_gt hr0_pos
  let w : Fin n → ℝ := fun i => v i / r0
  have hw_unit : ∑ i : Fin n, w i ^ 2 = 1 := by
    have hsq : r0 ^ 2 = nv := Real.sq_sqrt (le_of_lt hnv_pos)
    calc
      ∑ i : Fin n, (v i / r0) ^ 2 = (∑ i : Fin n, v i ^ 2) / r0 ^ 2 := by
        simp only [div_pow, ← Finset.sum_div]
      _ = nv / nv := by rw [hsq]
      _ = 1 := div_self (ne_of_gt hnv_pos)
  let e₀ : Fin n → ℝ := Pi.single 0 1
  have he₀_unit : ∑ i : Fin n, e₀ i ^ 2 = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp [e₀]
    · intro i _ hi; simp [e₀, hi]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ 0))
  obtain ⟨Q, hQ_orth, hQu, _⟩ := exists_orth_mulVec_eq_of_unit hw_unit he₀_unit
  have hgR_w : gR = C r0 * ∑ i : Fin n, C (w i) * X i := by
    rw [hgR_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, ← map_mul]
    congr 2
    dsimp [w]
    field_simp
  refine ⟨Q, A₀ * r0 ^ m, hQ_orth, mul_ne_zero hA₀0 (pow_ne_zero m hr0_ne), ?_⟩
  rw [hu_eq, hgR_w, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
    map_mul, orthSubst_C, map_pow, orthSubst_linear, hQu]
  have hX0 : (∑ j : Fin n, C (e₀ j) * X j : MvPolynomial (Fin n) ℝ) = X 0 := by
    rw [Finset.sum_eq_single 0]
    · simp [e₀]
    · intro j _ hj; simp [e₀, hj]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ 0))
  rw [hX0]
  rfl

private lemma real_quad_diag_of_dvd_gradSq {n : ℕ} {gR : MvPolynomial (Fin n) ℝ}
    (hgR_ne : gR ≠ 0) (hgR_hom : gR.IsHomogeneous 2) {h₀ : ℝ}
    (hH : gradSq gR = gR * C h₀) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (c : ℝ),
      Q * Qᵀ = 1 ∧ r ≤ n ∧ c ≠ 0 ∧ orthSubst Q gR = C c * radialQuad n r := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (1 / 2 : ℝ) * (pderiv i (pderiv j gR)).coeff 0
  have hp2_C : ∀ i j : Fin n, pderiv i (pderiv j gR) = C (2 * M i j) := by
    intro i j
    have hhom0 : (pderiv i (pderiv j gR)).IsHomogeneous 0 :=
      isHomogeneous_pderiv (isHomogeneous_pderiv hgR_hom j) i
    have hC := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hhom0.totalDegree_le)
    have hc : (pderiv i (pderiv j gR)).coeff 0 = 2 * M i j := by
      dsimp [M]; ring
    rw [hC, hc]
  have hM_symm : Mᵀ = M := by
    ext i j
    simp only [Matrix.transpose_apply, M, Matrix.of_apply, pderiv_comm j i gR]
  have hM_herm : M.IsHermitian := by
    change Mᴴ = M
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM_symm
  have hpderiv_gR : ∀ j : Fin n, pderiv j gR = 2 * ∑ i : Fin n, C (M i j) * X i := by
    intro j
    have hdeg1 : (pderiv j gR).IsHomogeneous 1 := isHomogeneous_pderiv hgR_hom j
    have heul := euler_homogeneous (pderiv j gR) hdeg1
    simp only [Nat.cast_one, map_one, one_mul] at heul
    rw [← heul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hp2_C i j, map_mul, map_ofNat]
    ring
  have hgR_quad : gR = ∑ i : Fin n, ∑ j : Fin n, C (M i j) * X i * X j := by
    have heul := euler_homogeneous gR hgR_hom
    have h2 : C (2 : ℝ) * gR = ∑ j : Fin n, X j * pderiv j gR := by
      simpa [Nat.cast_ofNat] using heul.symm
    have hrhs : (∑ j : Fin n, X j * pderiv j gR) =
        C (2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, C (M i j) * X i * X j := by
      simp_rw [hpderiv_gR, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have h2C : (2 : MvPolynomial (Fin n) ℝ) = C 2 := by rw [map_ofNat]
      rw [h2C]; ring
    rw [hrhs] at h2
    have h2ne : C (2 : ℝ) ≠ (0 : MvPolynomial (Fin n) ℝ) := fun h0 => by
      have := congr_arg (fun p : MvPolynomial (Fin n) ℝ => p.coeff 0) h0
      norm_num at this
    exact mul_left_cancel₀ h2ne h2
  have hgradSq_quad : gradSq gR = ∑ a : Fin n, ∑ b : Fin n, C (4 * (M * M) a b) * X a * X b := by
    simp only [gradSq, hpderiv_gR]
    calc
      ∑ j : Fin n, (2 * ∑ i : Fin n, C (M i j) * X i) ^ 2
          = ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n, C (4 * (M a j * M b j)) * X a * X b := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have h2 : (2 : MvPolynomial (Fin n) ℝ) * 2 = C 4 := by
              have : (2 : MvPolynomial (Fin n) ℝ) = C 2 := by rw [map_ofNat]
              rw [this, ← map_mul]; norm_num
            have hsq_term : (2 * ∑ i : Fin n, C (M i j) * X i) ^ 2 =
                C 4 * ((∑ a : Fin n, C (M a j) * X a) * (∑ b : Fin n, C (M b j) * X b)) := by
              rw [← h2]; ring
            have hprod : (∑ a : Fin n, C (M a j) * X a) * (∑ b : Fin n, C (M b j) * X b) =
                ∑ a : Fin n, ∑ b : Fin n, C (M a j * M b j) * X a * X b := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [map_mul]; ring
            rw [hsq_term, hprod, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            simp only [map_mul]; ring
      _ = ∑ a : Fin n, ∑ b : Fin n, C (4 * ∑ j : Fin n, M a j * M j b) * X a * X b := by
            rw [Finset.sum_comm]
            have h1 : (∑ a : Fin n, ∑ j : Fin n, ∑ b : Fin n, C (4 * (M a j * M b j)) * X a * X b) =
                ∑ a : Fin n, ∑ b : Fin n, ∑ j : Fin n, C (4 * (M a j * M b j)) * X a * X b :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
            rw [h1]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            simp only [Finset.mul_sum, map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hsym : M b j = M j b := by simpa using congr_fun (congr_fun hM_symm j) b
            rw [hsym]
      _ = ∑ a : Fin n, ∑ b : Fin n, C (4 * (M * M) a b) * X a * X b := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            simp [Matrix.mul_apply]
  have hMM : (4 : ℝ) • (M * M) = h₀ • M := by
    ext i j
    have heq_p := congr_arg (fun P => (pderiv i (pderiv j P)).coeff 0) hH
    have hlhs_p : (pderiv i (pderiv j (gradSq gR))).coeff 0 = 2 * (((4 : ℝ) • (M * M)) i j) := by
      rw [hgradSq_quad]
      have hsym4 : ((4 : ℝ) • (M * M))ᵀ = (4 : ℝ) • (M * M) := by
        rw [Matrix.transpose_smul, Matrix.transpose_mul, hM_symm]
      have h4eq : (∑ a : Fin n, ∑ b : Fin n, C (4 * (M * M) a b) * X a * X b) =
          ∑ a : Fin n, ∑ b : Fin n, C (((4 : ℝ) • (M * M)) a b) * X a * X b := rfl
      rw [h4eq, pderiv2_quadForm ((4 : ℝ) • (M * M)) hsym4 i j]
    have hrhs_p : (pderiv i (pderiv j (gR * C h₀))).coeff 0 = 2 * (h₀ * M i j) := by
      rw [mul_comm, pderiv_C_mul, pderiv_C_mul, hp2_C i j, ← map_mul, MvPolynomial.coeff_C]
      simp
      ring
    rw [hlhs_p, hrhs_p] at heq_p
    simp only [Matrix.smul_apply, smul_eq_mul] at heq_p ⊢
    linarith
  have hh₀_ne : h₀ ≠ 0 := by
    intro hh0
    rw [hh0, zero_smul] at hMM
    have heig0 : ∀ i : Fin n, hM_herm.eigenvalues i = 0 := by
      intro i
      have hv_eig := hM_herm.mulVec_eigenvectorBasis i
      have hv_ne : ⇑(hM_herm.eigenvectorBasis i) ≠ 0 := by
        intro h0
        have hnorm := hM_herm.eigenvectorBasis.orthonormal.1 i
        have : (hM_herm.eigenvectorBasis i : EuclideanSpace ℝ (Fin n)) = 0 := by
          ext j; exact congr_fun h0 j
        rw [this, norm_zero] at hnorm
        exact one_ne_zero hnorm.symm
      have h4mul : ((4 : ℝ) • (M * M)) *ᵥ ⇑(hM_herm.eigenvectorBasis i) =
          (4 * hM_herm.eigenvalues i ^ 2) • ⇑(hM_herm.eigenvectorBasis i) := by
        have h1 : ((4 : ℝ) • (M * M)) *ᵥ ⇑(hM_herm.eigenvectorBasis i) =
            (4 : ℝ) • ((M * M) *ᵥ ⇑(hM_herm.eigenvectorBasis i)) := by
          ext a
          simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => mul_assoc _ _ _
        rw [h1, ← Matrix.mulVec_mulVec, hv_eig, Matrix.mulVec_smul, hv_eig]
        ext a; simp; ring
      rw [hMM, Matrix.zero_mulVec] at h4mul
      have hsc : 4 * hM_herm.eigenvalues i ^ 2 = 0 := by
        obtain ⟨a, ha⟩ := Function.ne_iff.mp hv_ne
        have ha' := congr_fun h4mul a
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ha'
        exact (mul_eq_zero.mp ha'.symm).resolve_right ha
      nlinarith
    have hM0 : M = 0 := by
      have hspec := hM_herm.spectral_theorem
      have hdiag0 : Matrix.diagonal (RCLike.ofReal ∘ hM_herm.eigenvalues) = (0 : Matrix (Fin n) (Fin n) ℝ) := by
        ext i j
        simp only [Matrix.diagonal_apply, Function.comp_apply, RCLike.ofReal_real_eq_id, Matrix.zero_apply]
        split_ifs <;> simp [heig0]
      rw [hdiag0, map_zero] at hspec
      exact hspec
    apply hgR_ne
    rw [hgR_quad]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by simp [hM0]
  let sgn : ℝ := if 0 < h₀ then 1 else -1
  have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hsgn_ne : sgn ≠ 0 := by dsimp [sgn]; split_ifs <;> norm_num
  let c : ℝ := |h₀| / 4
  have hc_pos : 0 < c := div_pos (abs_pos.mpr hh₀_ne) (by norm_num)
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  let M' : Matrix (Fin n) (Fin n) ℝ := sgn • M
  have hM'_symm : M'ᵀ = M' := by
    ext i j
    simp only [M', Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    have h := congr_fun (congr_fun hM_symm i) j
    simp only [Matrix.transpose_apply] at h
    rw [h]
  have hM'_herm : M'.IsHermitian := by
    change M'ᴴ = M'
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM'_symm
  have hM'M' : (4 : ℝ) • (M' * M') = (4 * c) • M' := by
    have h4c : 4 * c = sgn * h₀ := by
      dsimp [c, sgn]
      split_ifs with hpos
      · rw [abs_of_pos hpos]; ring
      · have hneg : h₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hh₀_ne
        rw [abs_of_neg hneg]; ring
    ext i j
    have hMM_ij := congr_fun (congr_fun hMM i) j
    simp only [M', Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hMM_ij ⊢
    calc
      4 * ∑ k : Fin n, (sgn * M i k) * (sgn * M k j)
          = sgn ^ 2 * (4 * ∑ k : Fin n, M i k * M k j) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = 1 * (h₀ * M i j) := by rw [hsgn_sq]; linear_combination hMM_ij
      _ = (4 * c) * (sgn * M i j) := by
            rw [h4c]
            calc
              1 * (h₀ * M i j) = sgn ^ 2 * (h₀ * M i j) := by rw [hsgn_sq]
              _ = (sgn * h₀) * (sgn * M i j) := by ring
  have heig_vals : ∀ i : Fin n, hM'_herm.eigenvalues i = 0 ∨ hM'_herm.eigenvalues i = c := by
    intro i
    have hv_eig := hM'_herm.mulVec_eigenvectorBasis i
    have hv_ne : ⇑(hM'_herm.eigenvectorBasis i) ≠ 0 := by
      intro h0
      have hnorm := hM'_herm.eigenvectorBasis.orthonormal.1 i
      have : (hM'_herm.eigenvectorBasis i : EuclideanSpace ℝ (Fin n)) = 0 := by
        ext j; exact congr_fun h0 j
      rw [this, norm_zero] at hnorm
      exact one_ne_zero hnorm.symm
    have h4mul : ((4 : ℝ) • (M' * M')) *ᵥ ⇑(hM'_herm.eigenvectorBasis i) =
        (4 * hM'_herm.eigenvalues i ^ 2) • ⇑(hM'_herm.eigenvectorBasis i) := by
      have h1 : ((4 : ℝ) • (M' * M')) *ᵥ ⇑(hM'_herm.eigenvectorBasis i) =
          (4 : ℝ) • ((M' * M') *ᵥ ⇑(hM'_herm.eigenvectorBasis i)) := by
        ext a
        simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => mul_assoc _ _ _
      rw [h1, ← Matrix.mulVec_mulVec, hv_eig, Matrix.mulVec_smul, hv_eig]
      ext a; simp; ring
    have hrhs_mul : ((4 * c) • M') *ᵥ ⇑(hM'_herm.eigenvectorBasis i) =
        (4 * c * hM'_herm.eigenvalues i) • ⇑(hM'_herm.eigenvectorBasis i) := by
      have h1 : ((4 * c) • M') *ᵥ ⇑(hM'_herm.eigenvectorBasis i) =
          (4 * c) • (M' *ᵥ ⇑(hM'_herm.eigenvectorBasis i)) := by
        ext a
        simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => mul_assoc _ _ _
      rw [h1, hv_eig]
      ext a; simp; ring
    rw [hM'M', hrhs_mul] at h4mul
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hv_ne
    have ha' := congr_fun h4mul a
    simp only [Pi.smul_apply, smul_eq_mul] at ha'
    have hquad : 4 * hM'_herm.eigenvalues i ^ 2 = 4 * c * hM'_herm.eigenvalues i :=
      mul_right_cancel₀ ha ha'.symm
    have hfac : hM'_herm.eigenvalues i * (hM'_herm.eigenvalues i - c) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h0)
  let S_nz : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => hM'_herm.eigenvalues i ≠ 0)
  let r : ℕ := S_nz.card
  obtain ⟨σ, hσ⟩ := perm_fin_subset S_nz
  let U_orth : Matrix (Fin n) (Fin n) ℝ := hM'_herm.eigenvectorUnitary
  have hU_orth : U_orth * U_orthᵀ = 1 := by
    have hprop := hM'_herm.eigenvectorUnitary.prop
    have hstar : star U_orth = U_orthᵀ := by ext i j; simp [Matrix.star_apply]
    rw [Unitary.mem_iff] at hprop
    simpa [U_orth, hstar] using hprop.2
  let P_perm : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if i = σ j then 1 else 0
  have hP_orth : P_perm * P_permᵀ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, P_perm, Matrix.of_apply, Matrix.one_apply]
    have hterm : ∀ k : Fin n,
        (if i = σ k then (1 : ℝ) else 0) * (if j = σ k then 1 else 0) =
          if σ k = i then (if i = j then 1 else 0) else 0 := by
      intro k
      by_cases h1 : σ k = i
      · subst h1
        by_cases h2 : j = σ k <;> simp [h2, eq_comm]
      · have h1' : i ≠ σ k := Ne.symm h1
        simp [h1, h1']
    simp_rw [hterm]
    rw [Finset.sum_eq_single (σ.symm i)]
    · simp
    · intro k _ hk
      have hne : σ k ≠ i := fun h => hk (by rw [← h, Equiv.symm_apply_apply])
      simp [hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  let Q : Matrix (Fin n) (Fin n) ℝ := U_orth * P_perm
  have hQ_orth : Q * Qᵀ = 1 := by
    calc
      (U_orth * P_perm) * (U_orth * P_perm)ᵀ
          = U_orth * (P_perm * P_permᵀ) * U_orthᵀ := by
            rw [Matrix.transpose_mul]; noncomm_ring
      _ = U_orth * 1 * U_orthᵀ := by rw [hP_orth]
      _ = 1 := by rw [mul_one, hU_orth]
  have hdiag_U : U_orthᵀ * M' * U_orth = Matrix.diagonal hM'_herm.eigenvalues := by
    have hconj := hM'_herm.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star] at hconj
    have hstar : star U_orth = U_orthᵀ := by ext i j; simp [U_orth, Matrix.star_apply]
    change star U_orth * M' * U_orth = _ at hconj
    rw [hstar] at hconj
    simpa [Function.comp_def, RCLike.ofReal_real_eq_id] using hconj
  have hdiag_Q : Qᵀ * M' * Q = Matrix.diagonal (fun i : Fin n => if i.val < r then c else 0) := by
    calc
      Qᵀ * M' * Q = P_permᵀ * (U_orthᵀ * M' * U_orth) * P_perm := by
        simp only [Q, Matrix.transpose_mul]
        noncomm_ring
      _ = P_permᵀ * Matrix.diagonal hM'_herm.eigenvalues * P_perm := by rw [hdiag_U]
      _ = Matrix.diagonal (fun i : Fin n => if i.val < r then c else 0) := by
        ext a b
        simp only [Matrix.mul_apply, Matrix.transpose_apply, P_perm, Matrix.of_apply,
          Matrix.diagonal_apply]
        rw [Finset.sum_eq_single (σ b)]
        · simp only [↓reduceIte, mul_one]
          rw [Finset.sum_eq_single (σ a)]
          · simp only [↓reduceIte, one_mul]
            by_cases hab : a = b
            · subst hab
              simp only [↓reduceIte]
              by_cases har : a.val < r
              · simp only [har, ↓reduceIte]
                have hnz : hM'_herm.eigenvalues (σ a) ≠ 0 := (Finset.mem_filter.mp ((hσ a).mpr har)).2
                rcases heig_vals (σ a) with h0 | hc_eq
                · exact False.elim (hnz h0)
                · exact hc_eq
              · simp only [har, ↓reduceIte]
                have hnot : σ a ∉ S_nz := fun h => har ((hσ a).mp h)
                simp only [S_nz, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
                exact hnot
            · have hσab : σ a ≠ σ b := fun h => hab (σ.injective h)
              simp [hab, hσab]
          · intro x _ hx; simp [hx]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
        · intro y _ hy; simp [hy]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hgR_M' : gR = C sgn * ∑ i : Fin n, ∑ j : Fin n, C (M' i j) * X i * X j := by
    rw [hgR_quad, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [M', Matrix.smul_apply, smul_eq_mul]
    calc
      C (M i j) * X i * X j = C (sgn ^ 2 * M i j) * X i * X j := by rw [hsgn_sq, one_mul]
      _ = C sgn * (C (sgn * M i j) * X i * X j) := by simp only [map_mul, map_pow]; ring
  have hdiag_sum :
      (∑ a : Fin n, ∑ b : Fin n,
        C (Matrix.diagonal (fun i : Fin n => if i.val < r then c else 0) a b) * X a * X b) =
      ∑ a : Fin n, C (if a.val < r then c else 0) * X a ^ 2 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · simp [pow_two, mul_assoc]
    · intro b _ hb; simp [Ne.symm hb]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ a))
  have hinner : (∑ a : Fin n, C (if a.val < r then c else 0) * X a ^ 2) = C c * radialQuad n r := by
    rw [radialQuad, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  have horth_gR : orthSubst Q gR = C (sgn * c) * radialQuad n r := by
    rw [hgR_M', map_mul, orthSubst_C, orthSubst_quadForm, hdiag_Q, hdiag_sum, hinner,
      ← mul_assoc, ← map_mul]
  have hr_le : r ≤ n := by
    calc
      r ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := Finset.card_fin n
  exact ⟨Q, r, sgn * c, hQ_orth, hr_le, mul_ne_zero hsgn_ne hc_ne, horth_gR⟩

private noncomputable def orthSubstC {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  MvPolynomial.aeval (fun i => ∑ j : Fin n, C ((Q i j : ℝ) : ℂ) * X j)

private lemma orthSubstC_X {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    orthSubstC Q (X i) = ∑ j : Fin n, C ((Q i j : ℝ) : ℂ) * X j := by
  simp [orthSubstC]

private lemma orthSubstC_C {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) :
    orthSubstC Q (C z) = C z := by
  simp [orthSubstC]

private lemma orthSubstC_one {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    orthSubstC (1 : Matrix (Fin n) (Fin n) ℝ) P = P := by
  induction P using MvPolynomial.induction_on with
  | C z => rw [orthSubstC_C]
  | add p q hp hq => rw [map_add, hp, hq]
  | mul_X p i hp =>
      rw [map_mul, hp, orthSubstC_X]
      have hsum : (∑ j : Fin n, C (((1 : Matrix (Fin n) (Fin n) ℝ) i j : ℝ) : ℂ) * X j) = X i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ i))
      rw [hsum]

private lemma orthSubstC_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (P : MvPolynomial (Fin n) ℂ) :
    orthSubstC A (orthSubstC B P) = orthSubstC (B * A) P := by
  induction P using MvPolynomial.induction_on with
  | C z => rw [orthSubstC_C, orthSubstC_C, orthSubstC_C]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, hp, orthSubstC_X, orthSubstC_X]
      congr 1
      rw [map_sum]
      calc
        ∑ k : Fin n, orthSubstC A (C ((B i k : ℝ) : ℂ) * X k)
            = ∑ k : Fin n, C ((B i k : ℝ) : ℂ) * ∑ j : Fin n, C ((A k j : ℝ) : ℂ) * X j := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [map_mul, orthSubstC_C, orthSubstC_X]
        _ = ∑ j : Fin n, C (((B * A) i j : ℝ) : ℂ) * X j := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul, map_sum,
                Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [map_mul]; ring

private lemma orthSubstC_ofRealPoly {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (P : MvPolynomial (Fin n) ℝ) :
    orthSubstC Q (ofRealPoly P) = ofRealPoly (orthSubst Q P) := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [ofRealPoly_C, orthSubst_C, ofRealPoly_C, orthSubstC_C]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, map_mul, hp, ofRealPoly_X, orthSubstC_X, orthSubst_X,
        map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, ofRealPoly_C, ofRealPoly_X]

private noncomputable def orthSubstCEquiv {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q * Qᵀ = 1) :
    MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ where
  toFun := orthSubstC Q
  invFun := orthSubstC Qᵀ
  left_inv P := by
    rw [orthSubstC_mul, hQ, orthSubstC_one]
  right_inv P := by
    rw [orthSubstC_mul, orth_transpose_mul_self hQ, orthSubstC_one]
  map_mul' a b := map_mul _ a b
  map_add' a b := map_add _ a b
  commutes' z := orthSubstC_C Q z

private lemma classification_case_one_char {n m : ℕ} [NeZero n] {u : MvPolynomial (Fin n) ℝ}
    (hu0 : u ≠ 0) {k : ℕ} (hm_2k : m = 2 * k) {f : MvPolynomial (Fin n) ℂ}
    (hf_irr : Irreducible f) (hf_hom : f.IsHomogeneous 2) (hf_char : f ∣ gradSq f)
    (hf_dvd : f ∣ ofRealPoly u) (hU_ass : Associated (f ^ k) (ofRealPoly u))
    (honly : ∀ q ∈ UniqueFactorizationMonoid.normalizedFactors (ofRealPoly u), q = f) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (r k' : ℕ) (A : ℝ),
      Q * Qᵀ = 1 ∧ 2 ≤ r ∧ r ≤ n ∧ m = 2 * k' ∧ A ≠ 0 ∧
      orthSubst Q u = radialModel r A k' := by
  let U := ofRealPoly u
  have hU0 : U ≠ 0 := ofRealPoly_ne_zero_iff.mpr hu0
  have hfbar_dvd : conjPoly f ∣ U := by
    change conjPoly f ∣ ofRealPoly u
    rw [← conjPoly_ofRealPoly u]
    exact conjPoly_dvd_conjPoly_iff.mpr hf_dvd
  have hass_conj : Associated f (conjPoly f) := by
    obtain ⟨q, hq_mem, hq_ass⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
      hU0 (irreducible_conjPoly_iff.mpr hf_irr) hfbar_dvd
    rw [honly q hq_mem] at hq_ass
    exact hq_ass.symm
  obtain ⟨μ, hμ0, hμ_real⟩ := rescaled_real_of_associated_conj hf_irr.ne_zero hass_conj
  let gC : MvPolynomial (Fin n) ℂ := C μ * f
  let gR : MvPolynomial (Fin n) ℝ := rePoly gC
  have hgC_eq : ofRealPoly gR = gC := ofRealPoly_rePoly_of_conjPoly hμ_real
  have hgC_hom : gC.IsHomogeneous 2 := hf_hom.C_mul μ
  have hgR_hom : gR.IsHomogeneous 2 := by
    rw [← hgC_eq] at hgC_hom
    exact hgC_hom.of_map Complex.ofRealHom.injective
  have hgR_ne : gR ≠ 0 := by
    intro h0
    have : gC = 0 := by rw [← hgC_eq, h0, map_zero]
    exact hf_irr.ne_zero ((mul_eq_zero.mp this).resolve_left (by
      intro hC0; apply hμ0; simpa using congr_arg (fun p : MvPolynomial (Fin n) ℂ => p.coeff 0) hC0))
  have hgC_irr : Irreducible gC := by
    have hCμ : IsUnit (C μ : MvPolynomial (Fin n) ℂ) := (IsUnit.mk0 μ hμ0).map C
    refine ⟨fun hu => hf_irr.not_isUnit (isUnit_of_dvd_unit (dvd_mul_left f (C μ)) hu), fun a b hab => ?_⟩
    have hfab : f = (C μ⁻¹ * a) * b := by
      calc
        f = (C μ⁻¹ * C μ) * f := by rw [← map_mul, inv_mul_cancel₀ hμ0, map_one, one_mul]
        _ = C μ⁻¹ * (C μ * f) := mul_assoc _ _ _
        _ = (C μ⁻¹ * a) * b := by dsimp [gC] at hab; rw [hab]; ring
    rcases hf_irr.isUnit_or_isUnit hfab with ha | hb
    · left
      have ha' : IsUnit (C μ * (C μ⁻¹ * a)) := hCμ.mul ha
      have hCa : C μ * (C μ⁻¹ * a) = a := by
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hμ0, map_one, one_mul]
      rwa [hCa] at ha'
    · exact Or.inr hb
  have hU_ass_g : Associated U (ofRealPoly gR ^ k) := by
    have hCμ : IsUnit (C μ : MvPolynomial (Fin n) ℂ) := (IsUnit.mk0 μ hμ0).map C
    have hg_ass_f : Associated f gC := ⟨hCμ.unit, by simp [gC, mul_comm]⟩
    obtain ⟨w, hw⟩ := hg_ass_f
    have hpow_ass : Associated (f ^ k) (gC ^ k) :=
      ⟨w ^ k, by rw [Units.val_pow_eq_pow_val, ← mul_pow, hw]⟩
    rw [← hgC_eq] at hpow_ass
    exact hU_ass.symm.trans hpow_ass
  obtain ⟨A₀, hA₀0, hu_eq⟩ := associated_ofRealPoly_pow_eq hu0 hU_ass_g
  have hgR_dvd_gs : gR ∣ gradSq gR := by
    rw [← ofRealPoly_dvd_iff, ← gradSq_ofRealPoly, hgC_eq]
    obtain ⟨W, hW⟩ := hf_char
    refine ⟨C μ * W, ?_⟩
    calc
      gradSq gC = gradSq (C μ * f) := rfl
      _ = C (μ ^ 2) * gradSq f := by
        simp only [gradSq, pderiv_C_mul, mul_pow, ← map_pow, ← Finset.mul_sum]
      _ = C (μ ^ 2) * (f * W) := by rw [hW]
      _ = (C μ * f) * (C μ * W) := by rw [map_pow]; ring
  obtain ⟨H, hH⟩ := hgR_dvd_gs
  have hH_deg : H.totalDegree = 0 := by
    have hgs_ne : gradSq gR ≠ 0 := by
      intro h0
      apply ofRealPoly_ne_zero_iff.mpr hgR_ne
      have := congr_arg ofRealPoly h0
      rw [← gradSq_ofRealPoly, map_zero] at this
      have hpd := real_gradSq_eq_zero_imp_pderiv_zero (conjPoly_ofRealPoly gR) this
      have heul := euler_homogeneous (ofRealPoly gR) (hgR_hom.map Complex.ofRealHom)
      have hsum0 : ∑ i : Fin n, X i * pderiv i (ofRealPoly gR) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hpd i, mul_zero]
      rw [hsum0] at heul
      have h20 : (2 : ℂ) ≠ 0 := by norm_num
      have hC2 : (C (2 : ℂ) : MvPolynomial (Fin n) ℂ) ≠ 0 := fun h =>
        h20 (by simpa using congr_arg (fun p : MvPolynomial (Fin n) ℂ => p.coeff 0) h)
      simpa using (mul_eq_zero.mp heul.symm).resolve_left hC2
    have hH0 : H ≠ 0 := fun h0 => hgs_ne (by rw [hH, h0, mul_zero])
    have hgs_hom : (gradSq gR).IsHomogeneous 2 := isHomogeneous_gradSq (by omega) hgR_hom
    have hgsC_deg : (ofRealPoly (gradSq gR)).totalDegree = 2 :=
      (hgs_hom.map Complex.ofRealHom).totalDegree (ofRealPoly_ne_zero_iff.mpr hgs_ne)
    have hgRC_deg : (ofRealPoly gR).totalDegree = 2 :=
      (hgR_hom.map Complex.ofRealHom).totalDegree (ofRealPoly_ne_zero_iff.mpr hgR_ne)
    have h_add : (ofRealPoly gR * ofRealPoly H).totalDegree =
        (ofRealPoly gR).totalDegree + (ofRealPoly H).totalDegree :=
      totalDegree_mul_eq_add_of_ne_zero (ofRealPoly_ne_zero_iff.mpr hgR_ne)
        (ofRealPoly_ne_zero_iff.mpr hH0)
    rw [← map_mul, ← hH, hgsC_deg, hgRC_deg, totalDegree_ofRealPoly] at h_add
    omega
  let h₀ : ℝ := H.coeff 0
  have hH_C : H = C h₀ := totalDegree_eq_zero_iff_eq_C.mp hH_deg
  rw [hH_C] at hH
  obtain ⟨Q, r, c, hQ_orth, hr_le, hc_ne, horth_gR⟩ := real_quad_diag_of_dvd_gradSq hgR_ne hgR_hom hH
  have hr_ge : 2 ≤ r := by
    by_contra hlt
    have hr01 : r = 0 ∨ r = 1 := by omega
    rcases hr01 with hr0 | hr1
    · have hrad0 : (radialQuad n 0 : MvPolynomial (Fin n) ℝ) = 0 := by simp [radialQuad]
      rw [hr0, hrad0, mul_zero] at horth_gR
      apply hgR_ne
      exact orthSubst_injective hQ_orth (by rw [horth_gR, map_zero])
    · have hrad1 : (radialQuad n 1 : MvPolynomial (Fin n) ℝ) = X 0 ^ 2 := by
        have hfilt : Finset.univ.filter (fun i : Fin n => i.val < 1) = {0} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff, Fin.val_zero]
          omega
        rw [radialQuad, hfilt, Finset.sum_singleton]
      rw [hr1, hrad1] at horth_gR
      have hred : Irreducible (ofRealPoly (orthSubst Q gR)) := by
        rw [← orthSubstC_ofRealPoly Q gR, hgC_eq]
        exact irreducible_of_algEquiv (orthSubstCEquiv hQ_orth) hgC_irr
      rw [horth_gR, map_mul, ofRealPoly_C, map_pow, ofRealPoly_X, pow_two, ← mul_assoc] at hred
      rcases hred.isUnit_or_isUnit rfl with hu1 | hu2
      · have : (C ((c : ℝ) : ℂ) * X 0 : MvPolynomial (Fin n) ℂ).totalDegree = 0 :=
          totalDegree_eq_zero_of_isUnit hu1
        have hdeg1 : (C ((c : ℝ) : ℂ) * X 0 : MvPolynomial (Fin n) ℂ).totalDegree = 1 := by
          have hC0 : (C ((c : ℝ) : ℂ) : MvPolynomial (Fin n) ℂ) ≠ 0 := by
            intro h0
            apply hc_ne
            have := congr_arg (fun p : MvPolynomial (Fin n) ℂ => p.coeff 0) h0
            simpa using this
          rw [totalDegree_mul_eq_add_of_ne_zero hC0 (MvPolynomial.X_ne_zero 0), totalDegree_C,
            totalDegree_X, zero_add]
        omega
      · have : (X 0 : MvPolynomial (Fin n) ℂ).totalDegree = 0 := totalDegree_eq_zero_of_isUnit hu2
        rw [totalDegree_X] at this
        omega
  refine ⟨Q, r, k, A₀ * c ^ k, hQ_orth, hr_ge, hr_le, hm_2k,
    mul_ne_zero hA₀0 (pow_ne_zero k hc_ne), ?_⟩
  rw [hu_eq, map_mul, orthSubst_C, map_pow, horth_gR, mul_pow, ← map_pow, ← mul_assoc,
    ← map_mul, radialModel]

private lemma classification_case_two_char {n m : ℕ} [NeZero n] {u : MvPolynomial (Fin n) ℝ}
    (hu0 : u ≠ 0) {k : ℕ} (hm_2k : m = 2 * k) {f₁ f₂ : MvPolynomial (Fin n) ℂ}
    (hf₁_irr : Irreducible f₁) (hf₁_hom : f₁.IsHomogeneous 1) (hf₁_char : f₁ ∣ gradSq f₁)
    (hass_f₂ : Associated f₂ (conjPoly f₁))
    (hU_ass : Associated ((f₁ * f₂) ^ k) (ofRealPoly u)) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (r k' : ℕ) (A : ℝ),
      Q * Qᵀ = 1 ∧ 2 ≤ r ∧ r ≤ n ∧ m = 2 * k' ∧ A ≠ 0 ∧
      orthSubst Q u = radialModel r A k' := by
  let U := ofRealPoly u
  have associated_pow : ∀ {a b : MvPolynomial (Fin n) ℂ} (d : ℕ),
      Associated a b → Associated (a ^ d) (b ^ d) := fun d ⟨w, hw⟩ =>
    ⟨w ^ d, by rw [Units.val_pow_eq_pow_val, ← mul_pow, hw]⟩
  let z : Fin n → ℂ := fun i => f₁.coeff (Finsupp.single i 1)
  let b : Fin n → ℝ := fun i => (z i).re
  let d : Fin n → ℝ := fun i => (z i).im
  have hf₁_sum : f₁ = ∑ i : Fin n, C (z i) * X i := isHomogeneous_one_eq_sum_X_C hf₁_hom
  have hz_sum0 : ∑ i : Fin n, z i ^ 2 = 0 := by
    have hgs_eq : gradSq f₁ = C (∑ i : Fin n, z i ^ 2) := by
      have hp : ∀ i : Fin n, pderiv i f₁ = C (z i) := by
        intro i
        conv_lhs => rw [hf₁_sum]
        rw [map_sum, Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [pderiv_X, Ne.symm hj]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ i))
      simp only [gradSq, hp, ← map_pow, ← map_sum]
    rw [hgs_eq] at hf₁_char
    by_contra hnz
    exact hf₁_irr.not_isUnit (isUnit_of_dvd_unit hf₁_char ((IsUnit.mk0 _ hnz).map C))
  have hz_re_im : (∑ i : Fin n, b i ^ 2) = (∑ i : Fin n, d i ^ 2) ∧
      (∑ i : Fin n, b i * d i) = 0 := by
    have hsq : ∀ i : Fin n, z i ^ 2 =
        (((b i ^ 2 - d i ^ 2 : ℝ) : ℂ)) + Complex.I * (((2 * b i * d i : ℝ) : ℂ)) := by
      intro i
      have hzi : z i = (b i : ℂ) + Complex.I * (d i : ℂ) := by
        rw [← Complex.re_add_im (z i)]
        dsimp [b, d]
        ring
      rw [hzi]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    have hsumC : (((∑ i : Fin n, b i ^ 2 - ∑ i : Fin n, d i ^ 2 : ℝ) : ℂ)) +
        Complex.I * (((2 * ∑ i : Fin n, b i * d i : ℝ) : ℂ)) = 0 := by
      calc
        (((∑ i : Fin n, b i ^ 2 - ∑ i : Fin n, d i ^ 2 : ℝ) : ℂ)) +
            Complex.I * (((2 * ∑ i : Fin n, b i * d i : ℝ) : ℂ))
            = ∑ i : Fin n, ((((b i ^ 2 - d i ^ 2 : ℝ) : ℂ)) +
                Complex.I * (((2 * b i * d i : ℝ) : ℂ))) := by
              simp only [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul,
                Complex.ofReal_ofNat, Complex.ofReal_pow, Finset.mul_sum, Finset.sum_add_distrib,
                Finset.sum_sub_distrib, mul_assoc]
        _ = ∑ i : Fin n, z i ^ 2 := Finset.sum_congr rfl fun i _ => (hsq i).symm
        _ = 0 := hz_sum0
    have hre := congr_arg Complex.re hsumC
    have him := congr_arg Complex.im hsumC
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.zero_re] at hre
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      one_mul, zero_mul, Complex.ofReal_re, zero_add, Complex.zero_im] at him
    exact ⟨sub_eq_zero.mp hre, by linarith⟩
  let B : MvPolynomial (Fin n) ℝ := ∑ i : Fin n, C (b i) * X i
  let D : MvPolynomial (Fin n) ℝ := ∑ i : Fin n, C (d i) * X i
  let qR : MvPolynomial (Fin n) ℝ := B ^ 2 + D ^ 2
  have hffbar_eq : f₁ * conjPoly f₁ = ofRealPoly qR := by
    have hf₁_BD : f₁ = ofRealPoly B + C Complex.I * ofRealPoly D := by
      rw [hf₁_sum]
      simp only [B, D, map_sum, map_mul, ofRealPoly_C, ofRealPoly_X, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hzi : z i = (b i : ℂ) + Complex.I * (d i : ℂ) := by
        rw [← Complex.re_add_im (z i)]
        dsimp [b, d]
        ring
      rw [hzi, map_add, map_mul]; ring
    have hfbar_BD : conjPoly f₁ = ofRealPoly B - C Complex.I * ofRealPoly D := by
      rw [hf₁_BD, map_add, map_mul, conjPoly_ofRealPoly, conjPoly_ofRealPoly, conjPoly_C,
        Complex.conj_I, map_neg]; ring
    rw [hfbar_BD, hf₁_BD]
    calc
      (ofRealPoly B + C Complex.I * ofRealPoly D) * (ofRealPoly B - C Complex.I * ofRealPoly D)
          = ofRealPoly B ^ 2 - (C Complex.I) ^ 2 * ofRealPoly D ^ 2 := by ring
      _ = ofRealPoly B ^ 2 + ofRealPoly D ^ 2 := by
            have hI2 : (C Complex.I : MvPolynomial (Fin n) ℂ) ^ 2 = -1 := by
              rw [← map_pow, Complex.I_sq, map_neg, map_one]
            rw [hI2]
            ring
      _ = ofRealPoly (B ^ 2 + D ^ 2) := by simp [map_add, map_pow]
  have hU_ass_q : Associated U (ofRealPoly qR ^ k) := by
    have h1 : Associated (f₁ * f₂) (f₁ * conjPoly f₁) := Associated.mul_left f₁ hass_f₂
    rw [hffbar_eq] at h1
    exact hU_ass.symm.trans (associated_pow k h1)
  obtain ⟨A₀, hA₀0, hu_eq⟩ := associated_ofRealPoly_pow_eq hu0 hU_ass_q
  let s : ℝ := ∑ i : Fin n, b i ^ 2
  have hs_pos : 0 < s := by
    have hbd_ne : ∃ i : Fin n, z i ≠ 0 := by
      by_contra h0; push Not at h0
      apply hf₁_irr.ne_zero
      rw [hf₁_sum]
      exact Finset.sum_eq_zero fun i _ => by simp [h0 i]
    obtain ⟨i₀, hi₀⟩ := hbd_ne
    have hsum_pos : 0 < (∑ i : Fin n, b i ^ 2) + (∑ i : Fin n, d i ^ 2) := by
      have hnz : b i₀ ^ 2 + d i₀ ^ 2 > 0 := by
        by_contra hle
        have hb0 : b i₀ = 0 := by nlinarith [sq_nonneg (b i₀), sq_nonneg (d i₀)]
        have hd0 : d i₀ = 0 := by nlinarith [sq_nonneg (b i₀), sq_nonneg (d i₀)]
        apply hi₀
        rw [← Complex.re_add_im (z i₀)]
        simp [b, d, hb0, hd0]
      have hle1 : b i₀ ^ 2 ≤ ∑ i : Fin n, b i ^ 2 :=
        Finset.single_le_sum (fun i _ => sq_nonneg (b i)) (Finset.mem_univ i₀)
      have hle2 : d i₀ ^ 2 ≤ ∑ i : Fin n, d i ^ 2 :=
        Finset.single_le_sum (fun i _ => sq_nonneg (d i)) (Finset.mem_univ i₀)
      linarith
    dsimp [s]; linarith [hz_re_im.1]
  let r0 : ℝ := Real.sqrt s
  have hr0_pos : 0 < r0 := Real.sqrt_pos.mpr hs_pos
  have hr0_ne : r0 ≠ 0 := ne_of_gt hr0_pos
  let b' : Fin n → ℝ := fun i => b i / r0
  let d' : Fin n → ℝ := fun i => d i / r0
  have hb'_unit : ∑ i : Fin n, b' i ^ 2 = 1 := by
    have hsq : r0 ^ 2 = s := Real.sq_sqrt (le_of_lt hs_pos)
    calc
      ∑ i : Fin n, (b i / r0) ^ 2 = (∑ i : Fin n, b i ^ 2) / r0 ^ 2 := by
        simp only [div_pow, ← Finset.sum_div]
      _ = s / s := by rw [hsq]
      _ = 1 := div_self (ne_of_gt hs_pos)
  have hd'_unit : ∑ i : Fin n, d' i ^ 2 = 1 := by
    have hsq : r0 ^ 2 = s := Real.sq_sqrt (le_of_lt hs_pos)
    calc
      ∑ i : Fin n, (d i / r0) ^ 2 = (∑ i : Fin n, d i ^ 2) / r0 ^ 2 := by
        simp only [div_pow, ← Finset.sum_div]
      _ = s / s := by rw [← hz_re_im.1, hsq]
      _ = 1 := div_self (ne_of_gt hs_pos)
  have hbd'_orth : ∑ i : Fin n, b' i * d' i = 0 := by
    calc
      ∑ i : Fin n, (b i / r0) * (d i / r0) = (∑ i : Fin n, b i * d i) / r0 ^ 2 := by
        simp only [div_mul_div_comm, ← pow_two, ← Finset.sum_div]
      _ = 0 := by rw [hz_re_im.2, zero_div]
  let e₀ : Fin n → ℝ := Pi.single 0 1
  have he₀_unit : ∑ i : Fin n, e₀ i ^ 2 = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp [e₀]
    · intro i _ hi; simp [e₀, hi]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ 0))
  obtain ⟨Q₁, hQ₁_orth, hQ₁_b, _⟩ := exists_orth_mulVec_eq_of_unit hb'_unit he₀_unit
  let d'' : Fin n → ℝ := Q₁ᵀ *ᵥ d'
  have hd''_unit : ∑ i : Fin n, d'' i ^ 2 = 1 := by
    calc
      ∑ i : Fin n, d'' i ^ 2 = d'' ⬝ᵥ d'' := by simp [dotProduct, pow_two]
      _ = (Q₁ᵀ *ᵥ d') ⬝ᵥ (Q₁ᵀ *ᵥ d') := rfl
      _ = d' ⬝ᵥ ((Q₁ * Q₁ᵀ) *ᵥ d') := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec,
              dotProduct_comm]
      _ = d' ⬝ᵥ d' := by rw [hQ₁_orth, Matrix.one_mulVec]
      _ = 1 := by simpa [dotProduct, pow_two] using hd'_unit
  have hd''_0 : d'' 0 = 0 := by
    have h0_dot : e₀ ⬝ᵥ d'' = 0 := by
      calc
        e₀ ⬝ᵥ (Q₁ᵀ *ᵥ d') = (Q₁ *ᵥ e₀) ⬝ᵥ d' := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        _ = b' ⬝ᵥ d' := by
          have hQ₁_e₀ : Q₁ *ᵥ e₀ = b' := by
            calc
              Q₁ *ᵥ e₀ = Q₁ *ᵥ (Q₁ᵀ *ᵥ b') := by rw [hQ₁_b]
              _ = (Q₁ * Q₁ᵀ) *ᵥ b' := by rw [Matrix.mulVec_mulVec]
              _ = b' := by rw [hQ₁_orth, Matrix.one_mulVec]
          rw [hQ₁_e₀]
        _ = 0 := by simpa [dotProduct] using hbd'_orth
    have he₀_dot : e₀ ⬝ᵥ d'' = d'' 0 := by
      simp only [dotProduct, e₀]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi; simp [hi]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ 0))
    linarith
  have hn_ge2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 0 ∨ n = 1 := by omega
    rcases hn1 with rfl | rfl
    · simp at hd''_unit
    · rw [Finset.sum_eq_single 0] at hd''_unit
      · simp [hd''_0] at hd''_unit
      · intro i _ hi; exact False.elim (hi (Subsingleton.elim i 0))
      · intro hmem; exact False.elim (hmem (Finset.mem_univ 0))
  let i₁ : Fin n := ⟨1, hn_ge2⟩
  let e₁ : Fin n → ℝ := Pi.single i₁ 1
  have he₁_unit : ∑ i : Fin n, e₁ i ^ 2 = 1 := by
    rw [Finset.sum_eq_single i₁]
    · simp [e₁]
    · intro i _ hi; simp [e₁, hi]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ i₁))
  have hd''_e₀ : ∑ i : Fin n, d'' i * e₀ i = 0 := by
    rw [Finset.sum_eq_single 0]
    · simp [hd''_0, e₀]
    · intro i _ hi; simp [e₀, hi]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ 0))
  have he₁_e₀ : ∑ i : Fin n, e₁ i * e₀ i = 0 := by
    rw [Finset.sum_eq_single 0]
    · have hi10 : (0 : Fin n) ≠ i₁ := by
        intro h; have := congr_arg Fin.val h; simp [i₁] at this
      simp [e₁, e₀, hi10]
    · intro i _ hi; simp [e₀, hi]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ 0))
  obtain ⟨Q₂, hQ₂_orth, hQ₂_d, hQ₂_fix⟩ := exists_orth_mulVec_eq_of_unit hd''_unit he₁_unit
  have hQ₂_e₀ : Q₂ᵀ *ᵥ e₀ = e₀ := hQ₂_fix e₀ hd''_e₀ he₁_e₀
  let Q : Matrix (Fin n) (Fin n) ℝ := Q₁ * Q₂
  have hQ_orth : Q * Qᵀ = 1 := by
    calc
      (Q₁ * Q₂) * (Q₁ * Q₂)ᵀ = Q₁ * (Q₂ * Q₂ᵀ) * Q₁ᵀ := by
        rw [Matrix.transpose_mul]; noncomm_ring
      _ = Q₁ * 1 * Q₁ᵀ := by rw [hQ₂_orth]
      _ = 1 := by rw [mul_one, hQ₁_orth]
  have hQ_b' : Qᵀ *ᵥ b' = e₀ := by
    calc
      (Q₁ * Q₂)ᵀ *ᵥ b' = Q₂ᵀ *ᵥ (Q₁ᵀ *ᵥ b') := by rw [Matrix.transpose_mul, Matrix.mulVec_mulVec]
      _ = e₀ := by rw [hQ₁_b, hQ₂_e₀]
  have hQ_d' : Qᵀ *ᵥ d' = e₁ := by
    calc
      (Q₁ * Q₂)ᵀ *ᵥ d' = Q₂ᵀ *ᵥ (Q₁ᵀ *ᵥ d') := by rw [Matrix.transpose_mul, Matrix.mulVec_mulVec]
      _ = e₁ := hQ₂_d
  have hB_eq : B = C r0 * ∑ i : Fin n, C (b' i) * X i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, ← map_mul]; congr 2; dsimp [b']; field_simp
  have hD_eq : D = C r0 * ∑ i : Fin n, C (d' i) * X i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, ← map_mul]; congr 2; dsimp [d']; field_simp
  have hX0 : (∑ j : Fin n, C (e₀ j) * X j : MvPolynomial (Fin n) ℝ) = X 0 := by
    rw [Finset.sum_eq_single 0]
    · simp [e₀]
    · intro j _ hj; simp [e₀, hj]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ 0))
  have hX1 : (∑ j : Fin n, C (e₁ j) * X j : MvPolynomial (Fin n) ℝ) = X i₁ := by
    rw [Finset.sum_eq_single i₁]
    · simp [e₁]
    · intro j _ hj; simp [e₁, hj]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ i₁))
  have hrad2 : (radialQuad n 2 : MvPolynomial (Fin n) ℝ) = X 0 ^ 2 + X i₁ ^ 2 := by
    rw [radialQuad]
    have hfilt : Finset.univ.filter (fun i : Fin n => i.val < 2) = {0, i₁} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, Fin.val_zero, i₁]
      omega
    rw [hfilt, Finset.sum_insert (by
      intro h
      rw [Finset.mem_singleton] at h
      exact absurd (congr_arg Fin.val h) (by simp [i₁])), Finset.sum_singleton]
  have horth_qR : orthSubst Q qR = C (r0 ^ 2) * radialQuad n 2 := by
    dsimp [qR]
    rw [map_add, map_pow, map_pow, hB_eq, hD_eq, map_mul, map_mul, orthSubst_C,
      orthSubst_linear, orthSubst_linear, hQ_b', hQ_d', hX0, hX1, hrad2]
    rw [mul_pow, mul_pow, ← map_pow]; ring
  refine ⟨Q, 2, k, A₀ * (r0 ^ 2) ^ k, hQ_orth, le_rfl, hn_ge2, hm_2k,
    mul_ne_zero hA₀0 (pow_ne_zero k (pow_ne_zero 2 hr0_ne)), ?_⟩
  rw [hu_eq, map_mul, orthSubst_C, map_pow, horth_qR, mul_pow, ← map_pow, ← mul_assoc,
    ← map_mul, radialModel]

/-- **Main Classification Theorem (`thm:main`)**: under `EmptySlice u`, any nonzero homogeneous
real polynomial `u` of degree `m ≥ 2` is orthogonally equivalent either to `planeModel A m` or
to `radialModel r A k` (`2 ≤ r ≤ n`, `m = 2 * k`). -/
theorem main_classification_of_emptySlice {n m : ℕ} [NeZero n] {u : MvPolynomial (Fin n) ℝ}
    (hu0 : u ≠ 0) (hm : 2 ≤ m) (hu : u.IsHomogeneous m) (hEmpty : EmptySlice u) :
    (∃ (Q : Matrix (Fin n) (Fin n) ℝ) (A : ℝ), Q * Qᵀ = 1 ∧ A ≠ 0 ∧
      orthSubst Q u = planeModel A m) ∨
    (∃ (Q : Matrix (Fin n) (Fin n) ℝ) (r k : ℕ) (A : ℝ),
      Q * Qᵀ = 1 ∧ 2 ≤ r ∧ r ≤ n ∧ m = 2 * k ∧ A ≠ 0 ∧
      orthSubst Q u = radialModel r A k) := by
  classical
  let U := ofRealPoly u
  have hU0 : U ≠ 0 := ofRealPoly_ne_zero_iff.mpr hu0
  have hU_hom : U.IsHomogeneous m := hu.map Complex.ofRealHom
  have hU_deg : U.totalDegree = m := hU_hom.totalDegree hU0
  let F_U := UniqueFactorizationMonoid.normalizedFactors U
  let S := F_U.toFinset
  let S_char := S.filter (fun f => f ∣ gradSq f)
  let S_nonchar := S.filter (fun f => ¬ (f ∣ gradSq f))
  have hcount_eq := factor_degree_count hu0 hm hu hEmpty
  change 2 = (∑ f ∈ S_char, f.totalDegree) + 2 * (∑ f ∈ S_nonchar, f.totalDegree) at hcount_eq
  have hS_props : ∀ f ∈ S,
      Irreducible f ∧ normalize f = f ∧ f.IsHomogeneous f.totalDegree ∧ 1 ≤ f.totalDegree := by
    intro f hf
    have hf_mem : f ∈ F_U := Multiset.mem_toFinset.mp hf
    have hf_irr := UniqueFactorizationMonoid.irreducible_of_normalized_factor f hf_mem
    have hf_norm := UniqueFactorizationMonoid.normalize_normalized_factor f hf_mem
    have hf_dvd := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hf_mem
    exact ⟨hf_irr, hf_norm, isHomogeneous_of_dvd hU0 hU_hom hf_dvd,
      totalDegree_pos_of_irreducible hf_irr⟩
  have hU_prod : m = ∑ f ∈ S, F_U.count f * f.totalDegree := by
    have hass := UniqueFactorizationMonoid.prod_normalizedFactors hU0
    rw [← hU_deg, ← totalDegree_eq_of_associated hass, totalDegree_multiset_prod_eq F_U
      (fun a ha => UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors ha),
      multiset_map_sum_toFinset]
  by_cases hnc : S_nonchar.Nonempty
  · -- Case 1: `S_nonchar` is nonempty → single real linear factor `f` of multiplicity `m` → `planeModel`.
    have hsum_nc_pos : 1 ≤ ∑ f ∈ S_nonchar, f.totalDegree := by
      obtain ⟨f₀, hf₀⟩ := hnc
      have h1 : 1 ≤ f₀.totalDegree := (hS_props f₀ (Finset.mem_filter.mp hf₀).1).2.2.2
      exact le_trans h1 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hf₀)
    have hsum_nc_eq : ∑ f ∈ S_nonchar, f.totalDegree = 1 := by omega
    have hsum_c_eq : ∑ f ∈ S_char, f.totalDegree = 0 := by omega
    have hSc_empty : S_char = ∅ := by
      by_contra hne
      obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have h1 : 1 ≤ f₀.totalDegree := (hS_props f₀ (Finset.mem_filter.mp hf₀).1).2.2.2
      have hle : f₀.totalDegree ≤ ∑ f ∈ S_char, f.totalDegree :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hf₀
      omega
    have hSnc_card : S_nonchar.card = 1 := by
      have hge : S_nonchar.card ≤ ∑ f ∈ S_nonchar, f.totalDegree := by
        calc
          S_nonchar.card = ∑ _ ∈ S_nonchar, 1 := by simp
          _ ≤ ∑ f ∈ S_nonchar, f.totalDegree := Finset.sum_le_sum fun f hf =>
              (hS_props f (Finset.mem_filter.mp hf).1).2.2.2
      have hpos : 1 ≤ S_nonchar.card := Finset.Nonempty.card_pos hnc
      omega
    obtain ⟨f, hf_eq⟩ := Finset.card_eq_one.mp hSnc_card
    have hf_mem_Snc : f ∈ S_nonchar := by rw [hf_eq]; exact Finset.mem_singleton_self f
    have hf_mem_S : f ∈ S := (Finset.mem_filter.mp hf_mem_Snc).1
    have hS_eq : S = {f} := by
      have hpart : S_char ∪ S_nonchar = S := by
        ext x
        simp [S_char, S_nonchar]
        tauto
      rw [← hpart, hSc_empty, hf_eq, Finset.empty_union]
    have hf_deg : f.totalDegree = 1 := by
      rw [hf_eq, Finset.sum_singleton] at hsum_nc_eq
      exact hsum_nc_eq
    obtain ⟨hf_irr, hf_norm, hf_hom, _⟩ := hS_props f hf_mem_S
    have hm_count : F_U.count f = m := by
      rw [hU_prod, hS_eq, Finset.sum_singleton, hf_deg, mul_one]
    have hF_U_eq : F_U = Multiset.replicate m f := by
      ext x
      by_cases hxf : x = f
      · subst hxf; simp [hm_count]
      · have hx_nmem : x ∉ F_U := by
          intro hx
          have hxS : x ∈ S := Multiset.mem_toFinset.mpr hx
          rw [hS_eq, Finset.mem_singleton] at hxS
          exact hxf hxS
        simp [Multiset.count_eq_zero.mpr hx_nmem, Multiset.count_replicate]
        intro hfx
        exact False.elim (hxf hfx.symm)
    have hU_ass : Associated (f ^ m) U := by
      have := UniqueFactorizationMonoid.prod_normalizedFactors hU0
      change Associated F_U.prod U at this
      rwa [hF_U_eq, Multiset.prod_replicate] at this
    have hf_dvd : f ∣ U := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hf_mem_S)
    have honly : ∀ q ∈ F_U, q = f := fun q hq => by
      have hqS : q ∈ S := Multiset.mem_toFinset.mpr hq
      rwa [hS_eq, Finset.mem_singleton] at hqS
    exact Or.inl (classification_case_nonchar hu0 hf_irr (hf_deg ▸ hf_hom) hf_dvd hU_ass honly)
  · -- Case 2: `S_nonchar = ∅`
    have hSnc_empty : S_nonchar = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnc
    have hsum_c : ∑ f ∈ S_char, f.totalDegree = 2 := by
      rw [hSnc_empty, Finset.sum_empty, mul_zero, add_zero] at hcount_eq
      exact hcount_eq.symm
    have hS_eq_Sc : S = S_char := by
      have hpart : S_char ∪ S_nonchar = S := by
        ext x
        simp [S_char, S_nonchar]
        tauto
      rw [← hpart, hSnc_empty, Finset.union_empty]
    have hSc_card_le : S_char.card ≤ 2 := by
      calc
        S_char.card = ∑ _ ∈ S_char, 1 := by simp
        _ ≤ ∑ f ∈ S_char, f.totalDegree := Finset.sum_le_sum fun f hf =>
            (hS_props f (Finset.mem_filter.mp hf).1).2.2.2
        _ = 2 := hsum_c
    have hSc_ne : S_char.Nonempty := by
      by_contra h0
      rw [Finset.not_nonempty_iff_eq_empty.mp h0, Finset.sum_empty] at hsum_c
      omega
    have hSc_card_pos : 1 ≤ S_char.card := Finset.Nonempty.card_pos hSc_ne
    interval_cases hcard : S_char.card
    · -- Subcase 2a: `S_char = {f}` with `f.totalDegree = 2`
      obtain ⟨f, hf_eq⟩ := Finset.card_eq_one.mp hcard
      have hf_mem_Sc : f ∈ S_char := by rw [hf_eq]; exact Finset.mem_singleton_self f
      have hf_mem_S : f ∈ S := (Finset.mem_filter.mp hf_mem_Sc).1
      have hf_char : f ∣ gradSq f := (Finset.mem_filter.mp hf_mem_Sc).2
      have hS_eq : S = {f} := by rw [hS_eq_Sc, hf_eq]
      have hf_deg : f.totalDegree = 2 := by rw [hf_eq, Finset.sum_singleton] at hsum_c; exact hsum_c
      obtain ⟨hf_irr, hf_norm, hf_hom, _⟩ := hS_props f hf_mem_S
      let k := F_U.count f
      have hk : 1 ≤ k := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hf_mem_S)
      have hm_2k : m = 2 * k := by
        rw [hU_prod, hS_eq, Finset.sum_singleton, hf_deg]
        ring
      have hF_U_eq : F_U = Multiset.replicate k f := by
        ext x
        by_cases hxf : x = f
        · subst hxf; simp [k]
        · have hx_nmem : x ∉ F_U := by
            intro hx
            have hxS : x ∈ S := Multiset.mem_toFinset.mpr hx
            rw [hS_eq, Finset.mem_singleton] at hxS
            exact hxf hxS
          simp [Multiset.count_eq_zero.mpr hx_nmem, Multiset.count_replicate]
          intro hfx
          exact False.elim (hxf hfx.symm)
      have hU_ass : Associated (f ^ k) U := by
        have := UniqueFactorizationMonoid.prod_normalizedFactors hU0
        change Associated F_U.prod U at this
        rwa [hF_U_eq, Multiset.prod_replicate] at this
      have hf_dvd : f ∣ U := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hf_mem_S)
      have honly : ∀ q ∈ F_U, q = f := fun q hq => by
        have hqS : q ∈ S := Multiset.mem_toFinset.mpr hq
        rwa [hS_eq, Finset.mem_singleton] at hqS
      exact Or.inr (classification_case_one_char hu0 hm_2k hf_irr (hf_deg ▸ hf_hom) hf_char hf_dvd hU_ass honly)
    · -- Subcase 2b: `S_char = {f₁, f₂}` with `f₁ ≠ f₂` and `f₁.totalDegree = f₂.totalDegree = 1`
      obtain ⟨f₁, f₂, hf₁₂, hf_eq⟩ := Finset.card_eq_two.mp hcard
      have hf₁_mem_Sc : f₁ ∈ S_char := by rw [hf_eq]; exact Finset.mem_insert_self _ _
      have hf₂_mem_Sc : f₂ ∈ S_char := by rw [hf_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hf₁_mem_S : f₁ ∈ S := (Finset.mem_filter.mp hf₁_mem_Sc).1
      have hf₂_mem_S : f₂ ∈ S := (Finset.mem_filter.mp hf₂_mem_Sc).1
      have hf₁_char : f₁ ∣ gradSq f₁ := (Finset.mem_filter.mp hf₁_mem_Sc).2
      have hf₂_char : f₂ ∣ gradSq f₂ := (Finset.mem_filter.mp hf₂_mem_Sc).2
      have hS_eq : S = {f₁, f₂} := by rw [hS_eq_Sc, hf_eq]
      obtain ⟨hf₁_irr, hf₁_norm, hf₁_hom, hf₁_pos⟩ := hS_props f₁ hf₁_mem_S
      obtain ⟨hf₂_irr, hf₂_norm, hf₂_hom, hf₂_pos⟩ := hS_props f₂ hf₂_mem_S
      have hsum2 : f₁.totalDegree + f₂.totalDegree = 2 := by
        rw [hf_eq, Finset.sum_insert (by simp [hf₁₂]), Finset.sum_singleton] at hsum_c
        exact hsum_c
      have hf₁_deg : f₁.totalDegree = 1 := by omega
      have hf₂_deg : f₂.totalDegree = 1 := by omega
      -- `f₁` cannot be associated to `conjPoly f₁`, because no real linear form is characteristic
      have hnot_conj : ¬ Associated f₁ (conjPoly f₁) := by
        intro hass
        obtain ⟨μ, hμ0, hμ_real⟩ := rescaled_real_of_associated_conj hf₁_irr.ne_zero hass
        let gR : MvPolynomial (Fin n) ℝ := rePoly (C μ * f₁)
        have hgR_eq : ofRealPoly gR = C μ * f₁ := ofRealPoly_rePoly_of_conjPoly hμ_real
        have hgC_hom : (C μ * f₁).IsHomogeneous 1 := (hf₁_deg ▸ hf₁_hom).C_mul μ
        have hgR_hom : gR.IsHomogeneous 1 := by
          rw [← hgR_eq] at hgC_hom
          exact hgC_hom.of_map Complex.ofRealHom.injective
        have hgR_ne : gR ≠ 0 := by
          intro h0
          have : C μ * f₁ = 0 := by rw [← hgR_eq, h0, map_zero]
          exact hf₁_irr.ne_zero ((mul_eq_zero.mp this).resolve_left (by
            intro hC0; apply hμ0; simpa using congr_arg (fun p : MvPolynomial (Fin n) ℂ => p.coeff 0) hC0))
        have hsum_eq := isHomogeneous_one_eq_sum_X hgR_hom
        have hgs_eq : gradSq gR = C (∑ i : Fin n, gR.coeff (Finsupp.single i 1) ^ 2) := by
          have hp : ∀ i : Fin n, pderiv i gR = C (gR.coeff (Finsupp.single i 1)) := by
            intro i
            conv_lhs => rw [hsum_eq]
            rw [map_sum, Finset.sum_eq_single i]
            · simp
            · intro j _ hj; simp [pderiv_X, Ne.symm hj]
            · intro hmem; exact False.elim (hmem (Finset.mem_univ i))
          simp only [gradSq, hp, ← map_pow, ← map_sum]
        have hgs_ne : gradSq gR ≠ 0 := by
          intro h0
          apply hgR_ne
          have hsum0 : ∑ i : Fin n, gR.coeff (Finsupp.single i 1) ^ 2 = 0 := by
            have := congr_arg (fun p : MvPolynomial (Fin n) ℝ => p.coeff 0) h0
            rw [hgs_eq] at this
            simp only [MvPolynomial.coeff_C, ↓reduceIte, AddMonoidAlgebra.coeff_zero] at this
            exact this
          have hcoeff0 : ∀ i : Fin n, gR.coeff (Finsupp.single i 1) = 0 := by
            intro i
            have hsq0 : gR.coeff (Finsupp.single i 1) ^ 2 = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hsum0 i (Finset.mem_univ i)
            exact sq_eq_zero_iff.mp hsq0
          rw [hsum_eq]
          exact Finset.sum_eq_zero fun i _ => by simp [hcoeff0 i]
        have hgs_dvd : gR ∣ gradSq gR := by
          rw [← ofRealPoly_dvd_iff, ← gradSq_ofRealPoly, hgR_eq]
          obtain ⟨W, hW⟩ := hf₁_char
          refine ⟨C μ * W, ?_⟩
          calc
            gradSq (C μ * f₁) = C (μ ^ 2) * gradSq f₁ := by
              simp only [gradSq, pderiv_C_mul, mul_pow, ← map_pow, ← Finset.mul_sum]
            _ = C (μ ^ 2) * (f₁ * W) := by rw [hW]
            _ = (C μ * f₁) * (C μ * W) := by rw [map_pow]; ring
        have hunit_gR : IsUnit (ofRealPoly gR) := by
          have hd : ofRealPoly gR ∣ ofRealPoly (gradSq gR) := ofRealPoly_dvd_iff.mpr hgs_dvd
          rw [hgs_eq, ofRealPoly_C] at hd
          have hc_ne : ((∑ i : Fin n, gR.coeff (Finsupp.single i 1) ^ 2 : ℝ) : ℂ) ≠ 0 := by
            intro h0
            apply hgs_ne
            rw [hgs_eq]
            have h0R : ∑ i : Fin n, gR.coeff (Finsupp.single i 1) ^ 2 = 0 := Complex.ofReal_eq_zero.mp h0
            rw [h0R, map_zero]
          exact isUnit_of_dvd_unit hd ((IsUnit.mk0 _ hc_ne).map C)
        have hunit_f₁ : IsUnit f₁ := by
          rw [hgR_eq] at hunit_gR
          exact isUnit_of_dvd_unit (dvd_mul_left f₁ (C μ)) hunit_gR
        exact hf₁_irr.not_isUnit hunit_f₁
      -- Therefore `normalize (conjPoly f₁) = f₂`
      have hfbar_dvd : conjPoly f₁ ∣ U := by
        have hf₁_dvd : f₁ ∣ U := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hf₁_mem_S)
        change conjPoly f₁ ∣ ofRealPoly u
        rw [← conjPoly_ofRealPoly u]
        exact conjPoly_dvd_conjPoly_iff.mpr hf₁_dvd
      have hass_f₂ : Associated f₂ (conjPoly f₁) := by
        obtain ⟨q, hq_mem, hq_ass⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
          hU0 (irreducible_conjPoly_iff.mpr hf₁_irr) hfbar_dvd
        have hqS : q ∈ S := Multiset.mem_toFinset.mpr hq_mem
        rw [hS_eq, Finset.mem_insert, Finset.mem_singleton] at hqS
        rcases hqS with rfl | rfl
        · exact False.elim (hnot_conj hq_ass.symm)
        · exact hq_ass.symm
      have associated_pow : ∀ {a b : MvPolynomial (Fin n) ℂ} (d : ℕ),
          Associated a b → Associated (a ^ d) (b ^ d) := fun d ⟨w, hw⟩ =>
        ⟨w ^ d, by rw [Units.val_pow_eq_pow_val, ← mul_pow, hw]⟩
      -- Multiplicities of `f₁` and `f₂` in `U` are equal
      let k := F_U.count f₁
      have hk : 1 ≤ k := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hf₁_mem_S)
      have hk_eq : F_U.count f₂ = k := by
        have h1 : f₁ ^ k ∣ U := by
          have hrep : Multiset.replicate k f₁ ≤ F_U := Multiset.le_count_iff_replicate_le.mp le_rfl
          have hprod := Multiset.prod_dvd_prod_of_le hrep
          rw [Multiset.prod_replicate] at hprod
          exact dvd_trans hprod (UniqueFactorizationMonoid.prod_normalizedFactors hU0).dvd
        have h1' : ¬ (f₁ ^ (k + 1) ∣ U) := by
          intro hd
          have hle := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
            (pow_ne_zero (k + 1) hf₁_irr.ne_zero) hU0).mp hd
          rw [UniqueFactorizationMonoid.normalizedFactors_of_irreducible_pow hf₁_irr (k + 1),
            hf₁_norm, ← Multiset.le_count_iff_replicate_le] at hle
          change k + 1 ≤ k at hle
          omega
        have h2 : f₂ ^ k ∣ U := by
          have hconj_dvd : conjPoly f₁ ^ k ∣ U := by
            change conjPoly f₁ ^ k ∣ ofRealPoly u
            rw [← conjPoly_ofRealPoly u, ← map_pow]
            exact conjPoly_dvd_conjPoly_iff.mpr h1
          exact dvd_trans (associated_pow k hass_f₂).dvd hconj_dvd
        have h2' : ¬ (f₂ ^ (k + 1) ∣ U) := by
          intro hd
          have hconj_dvd : conjPoly f₁ ^ (k + 1) ∣ U :=
            dvd_trans (associated_pow (k + 1) hass_f₂.symm).dvd hd
          change conjPoly f₁ ^ (k + 1) ∣ ofRealPoly u at hconj_dvd
          rw [← conjPoly_ofRealPoly u, ← map_pow, conjPoly_dvd_conjPoly_iff] at hconj_dvd
          exact h1' hconj_dvd
        exact UniqueFactorizationMonoid.count_normalizedFactors_eq hf₂_irr hf₂_norm h2 h2'
      have hm_2k : m = 2 * k := by
        rw [hU_prod, hS_eq, Finset.sum_insert (by simp [hf₁₂]), Finset.sum_singleton,
          hf₁_deg, hf₂_deg, hk_eq]
        change k * 1 + k * 1 = 2 * k
        ring
      have hF_U_eq : F_U = Multiset.replicate k f₁ + Multiset.replicate k f₂ := by
        ext x
        rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
        by_cases h1 : x = f₁
        · rw [h1]
          have hne : ¬ (f₂ = f₁) := Ne.symm hf₁₂
          simp only [hne, ↓reduceIte, add_zero]
          rfl
        · by_cases h2 : x = f₂
          · rw [h2]
            simp only [hf₁₂, ↓reduceIte, zero_add, hk_eq]
          · have hx_nmem : x ∉ F_U := by
              intro hx
              have hxS : x ∈ S := Multiset.mem_toFinset.mpr hx
              rw [hS_eq, Finset.mem_insert, Finset.mem_singleton] at hxS
              rcases hxS with hx1 | hx2
              · exact h1 hx1
              · exact h2 hx2
            have hne1 : ¬ (f₁ = x) := fun h => h1 h.symm
            have hne2 : ¬ (f₂ = x) := fun h => h2 h.symm
            simp only [hne1, hne2, ↓reduceIte, Multiset.count_eq_zero.mpr hx_nmem, zero_add]
      have hU_ass : Associated ((f₁ * f₂) ^ k) U := by
        have := UniqueFactorizationMonoid.prod_normalizedFactors hU0
        change Associated F_U.prod U at this
        rwa [hF_U_eq, Multiset.prod_add, Multiset.prod_replicate, Multiset.prod_replicate,
          ← mul_pow] at this
      exact Or.inr (classification_case_two_char hu0 hm_2k hf₁_irr (hf₁_deg ▸ hf₁_hom) hf₁_char hass_f₂ hU_ass)

/-- Converse (`eq:direct` for `planeModel`): `gradSq ∣ infLap` for `planeModel A m` (`m ≥ 2`). -/
theorem gradSq_dvd_infLap_planeModel {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    (A : R) {m : ℕ} (hm : 2 ≤ m) :
    gradSq (planeModel (n := n) A m) ∣ infLap (planeModel (n := n) A m) :=
  ⟨C (A * (m : R) * ((m : R) - 1)) * X 0 ^ (m - 2), (infLap_planeModel A hm).trans (mul_comm _ _)⟩

/-- Converse (`eq:direct` for `radialModel`): `gradSq ∣ infLap` for `radialModel r A k` (`k ≥ 1`). -/
theorem gradSq_dvd_infLap_radialModel {n r : ℕ} {R : Type*} [Field R] [CharZero R]
    (A : R) {k : ℕ} (hk : 1 ≤ k) :
    gradSq (radialModel (n := n) r A k) ∣ infLap (radialModel (n := n) r A k) :=
  ⟨C (2 * A * (k : R) * (2 * (k : R) - 1)) * (radialQuad n r) ^ (k - 1),
    (infLap_radialModel A hk).trans (mul_comm _ _)⟩

end Classification

section PHarmonicCorollary

private lemma pderiv_totalDegree_sub_one_le {n m : ℕ} {r : MvPolynomial (Fin n) ℝ}
    (hr : r.totalDegree ≤ m - 1) (i : Fin n) :
    (pderiv i r).totalDegree ≤ m - 2 := by
  rw [totalDegree]
  refine Finset.sup_le fun d hd => ?_
  rw [mem_support_iff, coeff_pderiv] at hd
  have hmem : d + Finsupp.single i 1 ∈ r.support := by
    rw [mem_support_iff]
    intro h0
    apply hd
    rw [h0, zero_mul]
  have hle : (d + Finsupp.single i 1).sum (fun _ e => e) ≤ r.totalDegree :=
    Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ e => e) hmem
  have hsum : (d + Finsupp.single i 1).sum (fun _ e => e) = d.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    simp
  omega

private lemma pderiv2_eq_zero_or_totalDegree_le {n m : ℕ} {r : MvPolynomial (Fin n) ℝ}
    (hm : 2 ≤ m) (hr : r.totalDegree ≤ m - 1) (i j : Fin n) :
    pderiv i (pderiv j r) = 0 ∨ (pderiv i (pderiv j r)).totalDegree ≤ m - 3 := by
  by_cases hm2 : m = 2
  · subst hm2
    left
    have h1 : (pderiv j r).totalDegree = 0 := by
      have := pderiv_totalDegree_sub_one_le hr j
      omega
    rw [totalDegree_eq_zero_iff_eq_C.mp h1, pderiv_C]
  · right
    have hm3 : 3 ≤ m := by omega
    have h1 : (pderiv j r).totalDegree ≤ m - 2 := pderiv_totalDegree_sub_one_le hr j
    rw [totalDegree]
    refine Finset.sup_le fun d hd => ?_
    rw [mem_support_iff, coeff_pderiv] at hd
    have hmem : d + Finsupp.single i 1 ∈ (pderiv j r).support := by
      rw [mem_support_iff]
      intro h0; apply hd; rw [h0, zero_mul]
    have hle : (d + Finsupp.single i 1).sum (fun _ e => e) ≤ (pderiv j r).totalDegree :=
      Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ e => e) hmem
    have hsum : (d + Finsupp.single i 1).sum (fun _ e => e) = d.sum (fun _ e => e) + 1 := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
      simp
    omega

private lemma totalDegree_pderiv_real {n : ℕ} (i : Fin n) (f : MvPolynomial (Fin n) ℝ) :
    (pderiv i f).totalDegree ≤ f.totalDegree - 1 := by
  rw [← totalDegree_ofRealPoly (pderiv i f), ← pderiv_ofRealPoly, ← totalDegree_ofRealPoly f]
  exact totalDegree_pderiv_le i (ofRealPoly f)

private lemma homogeneousComponent_pLapPoly_top {n m : ℕ} (p : ℝ) {u : MvPolynomial (Fin n) ℝ}
    (hm : 2 ≤ m) (hu_deg : u.totalDegree = m) :
    homogeneousComponent (3 * m - 4) (pLapPoly p u) =
      pLapPoly p (homogeneousComponent m u) := by
  let u_m := homogeneousComponent m u
  let r := u - u_m
  have hu_split : u = u_m + r := by simp [r]
  have hr_eq : r = ∑ d ∈ Finset.range m, homogeneousComponent d u := by
    have hsum := sum_homogeneousComponent u
    rw [hu_deg, Finset.sum_range_succ] at hsum
    dsimp [r, u_m]
    linear_combination -hsum
  have hr_deg : r.totalDegree ≤ m - 1 := by
    rw [hr_eq]
    refine le_trans (totalDegree_finsetSum _ _) ?_
    refine Finset.sup_le fun d hd => ?_
    have hdm : d < m := Finset.mem_range.mp hd
    exact le_trans (homogeneousComponent_isHomogeneous d u).totalDegree_le (by omega)
  have hum_hom : u_m.IsHomogeneous m := homogeneousComponent_isHomogeneous m u
  have hum_deg : u_m.totalDegree ≤ m := hum_hom.totalDegree_le
  have hpd_m : ∀ i : Fin n, (pderiv i u_m).totalDegree ≤ m - 1 := fun i =>
    (isHomogeneous_pderiv hum_hom i).totalDegree_le
  have hpd_r : ∀ i : Fin n, (pderiv i r).totalDegree ≤ m - 2 := fun i =>
    pderiv_totalDegree_sub_one_le hr_deg i
  have hpd_u : ∀ i : Fin n, (pderiv i u).totalDegree ≤ m - 1 := fun i =>
    le_trans (totalDegree_pderiv_real i u) (by rw [hu_deg])
  -- `gradSq u = gradSq u_m + E_G` with `E_G.totalDegree < 2 * m - 2`
  let E_G : MvPolynomial (Fin n) ℝ :=
    ∑ i : Fin n, (2 * pderiv i u_m * pderiv i r + pderiv i r ^ 2)
  have hG_split : gradSq u = gradSq u_m + E_G := by
    simp only [gradSq, E_G]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hu_split, map_add]
    ring
  have hEG_deg : E_G.totalDegree ≤ 2 * m - 3 := by
    refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun i _ => ?_)
    refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
    · refine le_trans (totalDegree_mul _ _) ?_
      have h2 : (2 * pderiv i u_m).totalDegree ≤ m - 1 := by
        rw [show (2 : MvPolynomial (Fin n) ℝ) * pderiv i u_m = C 2 * pderiv i u_m by rw [map_ofNat]]
        exact le_trans (totalDegree_mul _ _) (by rw [totalDegree_C, zero_add]; exact hpd_m i)
      have := hpd_r i
      omega
    · rw [pow_two]
      refine le_trans (totalDegree_mul _ _) ?_
      have := hpd_r i
      omega
  -- `laplacian u = laplacian u_m + laplacian r`
  have hL_split : laplacian u = laplacian u_m + laplacian r := by
    simp only [laplacian, hu_split, map_add, Finset.sum_add_distrib]
  have hGL_err_deg : (gradSq u_m * laplacian r + E_G * laplacian u).totalDegree < 3 * m - 4 := by
    refine lt_of_le_of_lt (totalDegree_add _ _) (max_lt ?_ ?_)
    · by_cases hm2 : m = 2
      · have hLr0 : laplacian r = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have h1 : (pderiv i r).totalDegree = 0 := by
            have := hpd_r i
            omega
          rw [totalDegree_eq_zero_iff_eq_C.mp h1, pderiv_C]
        rw [hLr0, mul_zero, totalDegree_zero]
        omega
      · have hm3 : 3 ≤ m := by omega
        have hLr_deg : (laplacian r).totalDegree ≤ m - 3 := by
          refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun i _ => ?_)
          rcases pderiv2_eq_zero_or_totalDegree_le hm hr_deg i i with h0 | hle
          · rw [h0, totalDegree_zero]; omega
          · exact hle
        have hGm_deg : (gradSq u_m).totalDegree ≤ 2 * m - 2 :=
          (isHomogeneous_gradSq (by omega) hum_hom).totalDegree_le
        refine lt_of_le_of_lt (totalDegree_mul _ _) ?_
        omega
    · have hLu_deg : (laplacian u).totalDegree ≤ m - 2 := by
        refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun i _ => ?_)
        have h1 : (pderiv i (pderiv i u)).totalDegree ≤ (pderiv i u).totalDegree - 1 :=
          totalDegree_pderiv_real i (pderiv i u)
        have h2 := hpd_u i
        omega
      refine lt_of_le_of_lt (totalDegree_mul _ _) ?_
      omega
  -- `infLap u = infLap u_m + E_q` with `E_q.totalDegree < 3 * m - 4`
  let E_q : MvPolynomial (Fin n) ℝ := infLap u - infLap u_m
  have hq_split : infLap u = infLap u_m + E_q := by simp [E_q]
  have hEq_deg : E_q.totalDegree < 3 * m - 4 := by
    have hsum_eq : E_q = ∑ i : Fin n, ∑ j : Fin n,
        (pderiv i u * pderiv j u * pderiv i (pderiv j u) -
          pderiv i u_m * pderiv j u_m * pderiv i (pderiv j u_m)) := by
      simp only [E_q, infLap, ← Finset.sum_sub_distrib]
    rw [hsum_eq]
    refine lt_of_le_of_lt (totalDegree_finsetSum _ _) ?_
    -- Use `Finset.sup_lt_iff`:
    rw [Finset.sup_lt_iff (by omega : 0 < 3 * m - 4)]
    intro i _
    refine lt_of_le_of_lt (totalDegree_finsetSum _ _) ?_
    rw [Finset.sup_lt_iff (by omega : 0 < 3 * m - 4)]
    intro j _
    have hexpand : pderiv i u * pderiv j u * pderiv i (pderiv j u) -
        pderiv i u_m * pderiv j u_m * pderiv i (pderiv j u_m) =
        pderiv i u * pderiv j u * pderiv i (pderiv j r) +
        (pderiv i r * pderiv j u + pderiv i u_m * pderiv j r) * pderiv i (pderiv j u_m) := by
      rw [hu_split, map_add, map_add, map_add]
      ring
    rw [hexpand]
    refine lt_of_le_of_lt (totalDegree_add _ _) (max_lt ?_ ?_)
    · by_cases hm2 : m = 2
      · have hp2_0 : pderiv i (pderiv j r) = 0 := by
          have h1 : (pderiv j r).totalDegree = 0 := by have := hpd_r j; omega
          rw [totalDegree_eq_zero_iff_eq_C.mp h1, pderiv_C]
        rw [hp2_0, mul_zero, totalDegree_zero]
        omega
      · have hm3 : 3 ≤ m := by omega
        rcases pderiv2_eq_zero_or_totalDegree_le hm hr_deg i j with h0 | hle
        · rw [h0, mul_zero, totalDegree_zero]; omega
        · refine lt_of_le_of_lt (totalDegree_mul _ _) ?_
          have h1 : (pderiv i u * pderiv j u).totalDegree ≤ (m - 1) + (m - 1) := by
            refine le_trans (totalDegree_mul _ _) ?_
            have := hpd_u i; have := hpd_u j; omega
          omega
    · have hp2_m : (pderiv i (pderiv j u_m)).totalDegree ≤ m - 2 :=
        (isHomogeneous_pderiv (isHomogeneous_pderiv hum_hom j) i).totalDegree_le
      refine lt_of_le_of_lt (totalDegree_mul _ _) ?_
      have h1 : (pderiv i r * pderiv j u + pderiv i u_m * pderiv j r).totalDegree ≤ (m - 2) + (m - 1) := by
        refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
        · refine le_trans (totalDegree_mul _ _) ?_
          have := hpd_r i; have := hpd_u j; omega
        · refine le_trans (totalDegree_mul _ _) ?_
          have := hpd_m i; have := hpd_r j; omega
      omega
  -- Wait: fix that `m = 2` branch cleanly by checking `by_cases hm2 : m = 2`!
  -- Actually let's rewrite `hEq_deg` cleanly without `absurd`!
  have hF_split : pLapPoly p u = pLapPoly p u_m +
      ((gradSq u_m * laplacian r + E_G * laplacian u) + C (p - 2) * E_q) := by
    simp only [pLapPoly, hG_split, hL_split, hq_split]
    ring
  have hR_deg : ((gradSq u_m * laplacian r + E_G * laplacian u) + C (p - 2) * E_q).totalDegree <
      3 * m - 4 := by
    refine lt_of_le_of_lt (totalDegree_add _ _) (max_lt hGL_err_deg ?_)
    refine lt_of_le_of_lt (totalDegree_mul _ _) ?_
    rw [totalDegree_C, zero_add]
    exact hEq_deg
  rw [hF_split, map_add, homogeneousComponent_eq_zero _ _ hR_deg, add_zero]
  exact homogeneousComponent_eq_self (isHomogeneous_pLapPoly p hm hum_hom)

/-- **Corollary (`cor:p`)**: for `1 < p`, `p ≠ 2`, any polynomial solution `u` of `pLapPoly p u = 0`
(whose top homogeneous part satisfies `EmptySlice` whenever `gradSq ∣ infLap`) is affine
(`u.totalDegree ≤ 1`). -/
theorem p_harmonic_polynomial_affine_of_emptySlice {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hp2 : p ≠ 2) (u : MvPolynomial (Fin n) ℝ)
    (hp_sol : pLapPoly p u = 0)
    (hEmpty : ∀ {m : ℕ} (w : MvPolynomial (Fin n) ℝ),
      w ≠ 0 → 2 ≤ m → w.IsHomogeneous m → gradSq w ∣ infLap w → EmptySlice w) :
    u.totalDegree ≤ 1 := by
  by_contra hlt
  have hm : 2 ≤ u.totalDegree := by omega
  set m := u.totalDegree
  let u_m := homogeneousComponent m u
  have hum_hom : u_m.IsHomogeneous m := homogeneousComponent_isHomogeneous m u
  have hu0 : u ≠ 0 := by
    intro h0
    have hdeg0 : u.totalDegree = m := rfl
    rw [h0, totalDegree_zero] at hdeg0
    omega
  have hum0 : u_m ≠ 0 := by
    rw [← MvPolynomial.support_nonempty, support_homogeneousComponent]
    have hsup : u.support.Nonempty := MvPolynomial.support_nonempty.mpr hu0
    obtain ⟨d, hd, hmax⟩ := Finset.exists_mem_eq_sup u.support hsup (fun s : Fin n →₀ ℕ => s.sum fun _ e => e)
    refine ⟨d, Finset.mem_filter.mpr ⟨hd, ?_⟩⟩
    change d.sum (fun _ e => e) = m
    rw [← hmax]
    rfl
  have hsol_m : pLapPoly p u_m = 0 := by
    have h := congr_arg (homogeneousComponent (3 * m - 4)) hp_sol
    rw [homogeneousComponent_pLapPoly_top p hm rfl, map_zero] at h
    exact h
  have hdvd : gradSq u_m ∣ infLap u_m := by
    have hp2' : p - 2 ≠ 0 := sub_ne_zero.mpr hp2
    refine ⟨C (-(p - 2)⁻¹) * laplacian u_m, ?_⟩
    have hmul : C (p - 2) * infLap u_m = -(gradSq u_m * laplacian u_m) := by
      have : gradSq u_m * laplacian u_m + C (p - 2) * infLap u_m = 0 := hsol_m
      exact eq_neg_of_add_eq_zero_right this
    have h2 := congr_arg (fun P => C (p - 2)⁻¹ * P) hmul
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hp2', map_one, one_mul] at h2
    rw [h2]
    rw [map_neg, neg_mul]
    ring
  have hEm : EmptySlice u_m := hEmpty u_m hum0 hm hum_hom hdvd
  have : NeZero n := neZero_of_isHomogeneous_ne_zero (by omega) hum0 hum_hom
  rcases main_classification_of_emptySlice hum0 hm hum_hom hEm with
    ⟨Q, A, hQ_orth, hA0, hplane⟩ | ⟨Q, r, k, A, hQ_orth, hr_ge, hr_le, hm_2k, hA0, hrad⟩
  · apply planeModel_pLapPoly_ne_zero (n := n) p A hA0 hm hp
    rw [← hplane, pLapPoly_orthSubst hQ_orth, hsol_m, map_zero]
  · have hk : 1 ≤ k := by omega
    apply radialModel_pLapPoly_ne_zero (n := n) hr_ge hr_le p A hA0 hk hp
    rw [← hrad, pLapPoly_orthSubst hQ_orth, hsol_m, map_zero]

end PHarmonicCorollary

end LewisContact
