import LewisContact
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Theorem A (`thm:main`), Null Frame (`lem:frame`), and Remarks 1.9 & 3.4

This module builds on the verified `LewisContact` core to provide:
* `theoremA_iff`: the full two-sided (`↔`) statement of **Theorem A** (`thm:main`).
* `lemma_null_frame`: **Lemma 2.4** (`lem:frame`) constructing a dual pair of null vectors
  `f₁, f₂ ∈ ℂⁿ` and proving `4 ≤ n` together with the orthogonal splitting `ℂⁿ = V ⊕ V⊥`.
* `remark_sharpness_a`, `remark_sharpness_b`, `remark_sharpness_c`, `remark_sharpness_d`:
  full verifications of **Remark 1.9 (a)–(d)** (`rem:sharpness`), including the complex
  counterexample `u = (x₁ + i x₂)^{m-1} x₃` showing failure of Lemma 3.3 without real
  coefficients.
* `remark_distance_plane`, `remark_distance_radial`: **Remark 3.4** (`rem:distance`),
  the algebraic distance identity `m² u² = G · (x₁² + ⋯ + xᵣ²)`.
-/

noncomputable section

open scoped BigOperators Matrix
open MvPolynomial LewisContact

namespace PHarmonicPoly.TheoremA

section TheoremABidirectional

/-- **Theorem A (`thm:main`, converse for `planeModel`)**: after any orthogonal coordinate change,
`A x₁^m` satisfies `G(u) ∣ q(u)`. -/
lemma gradSq_dvd_infLap_of_planeModel {n m : ℕ} [NeZero n] {u : MvPolynomial (Fin n) ℝ}
    (hm : 2 ≤ m) {Q : Matrix (Fin n) (Fin n) ℝ} {A : ℝ}
    (hQ : Q * Qᵀ = 1) (heq : orthSubst Q u = planeModel A m) :
    gradSq u ∣ infLap u := by
  have hdvdQ : gradSq (orthSubst Q u) ∣ infLap (orthSubst Q u) := by
    rw [heq]
    exact ⟨C (A * (m : ℝ) * ((m : ℝ) - 1)) * X 0 ^ (m - 2), by
      rw [infLap_planeModel A hm, mul_comm]⟩
  obtain ⟨K, hK⟩ := hdvdQ
  rw [gradSq_orthSubst hQ, infLap_orthSubst hQ] at hK
  have hback := congr_arg (orthSubst Qᵀ) hK
  rw [map_mul, orthSubst_transpose_orthSubst hQ, orthSubst_transpose_orthSubst hQ] at hback
  exact ⟨orthSubst Qᵀ K, hback⟩

/-- **Theorem A (`thm:main`, converse for `radialModel`)**: after any orthogonal coordinate change,
`A (x₁² + ⋯ + xᵣ²)^k` satisfies `G(u) ∣ q(u)`. -/
lemma gradSq_dvd_infLap_of_radialModel {n r k : ℕ} {u : MvPolynomial (Fin n) ℝ}
    (hk : 1 ≤ k) {Q : Matrix (Fin n) (Fin n) ℝ} {A : ℝ}
    (hQ : Q * Qᵀ = 1) (heq : orthSubst Q u = radialModel r A k) :
    gradSq u ∣ infLap u := by
  have hdvdQ : gradSq (orthSubst Q u) ∣ infLap (orthSubst Q u) := by
    rw [heq]
    exact ⟨C (2 * A * (k : ℝ) * (2 * (k : ℝ) - 1)) * (radialQuad n r) ^ (k - 1), by
      rw [infLap_radialModel A hk, mul_comm]⟩
  obtain ⟨K, hK⟩ := hdvdQ
  rw [gradSq_orthSubst hQ, infLap_orthSubst hQ] at hK
  have hback := congr_arg (orthSubst Qᵀ) hK
  rw [map_mul, orthSubst_transpose_orthSubst hQ, orthSubst_transpose_orthSubst hQ] at hback
  exact ⟨orthSubst Qᵀ K, hback⟩

/-- **Theorem A (`thm:main`)**: Let `u` be a nonzero real homogeneous polynomial of degree `m ≥ 2`
in `n ≥ 1` variables. Then `G(u)` divides `q(u)` in `ℝ[x₁,…,xₙ]` if and only if, after an
orthogonal change of coordinates, `u` equals `A x₁^m` or `A (x₁² + ⋯ + xᵣ²)^(m/2)` with
`2 ≤ r ≤ n`, `m` even, and `A ≠ 0`. -/
theorem theoremA_iff {n m : ℕ} [NeZero n] {u : MvPolynomial (Fin n) ℝ}
    (hu0 : u ≠ 0) (hm : 2 ≤ m) (hu : u.IsHomogeneous m) :
    gradSq u ∣ infLap u ↔
      (∃ (Q : Matrix (Fin n) (Fin n) ℝ) (A : ℝ), Q * Qᵀ = 1 ∧ A ≠ 0 ∧
        orthSubst Q u = planeModel A m) ∨
      (∃ (Q : Matrix (Fin n) (Fin n) ℝ) (r k : ℕ) (A : ℝ),
        Q * Qᵀ = 1 ∧ 2 ≤ r ∧ r ≤ n ∧ m = 2 * k ∧ A ≠ 0 ∧
        orthSubst Q u = radialModel r A k) := by
  constructor
  · exact main_classification hu0 hm hu
  · rintro (⟨Q, A, hQ, _, heq⟩ | ⟨Q, r, k, A, hQ, _, _, hm2k, _, heq⟩)
    · exact gradSq_dvd_infLap_of_planeModel hm hQ heq
    · exact gradSq_dvd_infLap_of_radialModel (by omega) hQ heq

end TheoremABidirectional

section NullFrame

private lemma exists_dual_pair_of_linIndep {n : ℕ} {e₁ e₂ : Fin n → ℂ}
    (hli : LinearIndependent ℂ ![e₁, e₂]) :
    ∃ a₁ a₂ : Fin n → ℂ,
      cdotC e₁ a₁ = 1 ∧ cdotC e₁ a₂ = 0 ∧ cdotC e₂ a₁ = 0 ∧ cdotC e₂ a₂ = 1 := by
  let T : (Fin n → ℂ) →ₗ[ℂ] ℂ × ℂ :=
    { toFun := fun v => (cdotC e₁ v, cdotC e₂ v)
      map_add' := fun x y => by ext <;> simp [cdotC_add_right]
      map_smul' := fun c x => by ext <;> simp [cdotC_smul_right] }
  have hsurj : Function.Surjective T := by
    by_contra hnsurj
    have hne : LinearMap.range T ≠ ⊤ := by
      intro htop
      apply hnsurj
      intro y
      have hy : y ∈ LinearMap.range T := by rw [htop]; trivial
      exact hy
    have hlt : Module.finrank ℂ (LinearMap.range T) < Module.finrank ℂ (ℂ × ℂ) := by
      simpa [finrank_top] using Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
    have hdim2 : Module.finrank ℂ (ℂ × ℂ) = 2 := by simp
    rw [hdim2] at hlt
    -- There exists a nonzero linear functional `(c₁, c₂)` vanishing on `range T`.
    have hex_orth : ∃ c₁ c₂ : ℂ, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧
        ∀ v : Fin n → ℂ, c₁ * cdotC e₁ v + c₂ * cdotC e₂ v = 0 := by
      by_cases h0 : LinearMap.range T = ⊥
      · refine ⟨1, 0, Or.inl one_ne_zero, fun v => ?_⟩
        have hv : T v = 0 := by
          have : T v ∈ (⊥ : Submodule ℂ (ℂ × ℂ)) := h0 ▸ LinearMap.mem_range_self T v
          exact this
        have h1 : cdotC e₁ v = 0 := congr_arg Prod.fst hv
        simp [h1]
      · obtain ⟨⟨z₁, z₂⟩, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
        have hrank1 : Module.finrank ℂ (LinearMap.range T) = 1 := by
          have hpos : 0 < Module.finrank ℂ (LinearMap.range T) :=
            Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨⟨z₁, z₂⟩, hz_mem⟩, by
              intro h; exact hz_ne (congr_arg Subtype.val h)⟩
          omega
        refine ⟨z₂, -z₁, ?_, fun v => ?_⟩
        · by_contra hboth
          push Not at hboth
          apply hz_ne
          ext
          · exact neg_eq_zero.mp hboth.2
          · exact hboth.1
        · have hspan : Submodule.span ℂ {(z₁, z₂)} = LinearMap.range T := by
            refine Submodule.eq_of_le_of_finrank_eq
              (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz_mem)) ?_
            rw [finrank_span_singleton hz_ne, hrank1]
          have hv_mem : T v ∈ Submodule.span ℂ {(z₁, z₂)} := by
            rw [hspan]; exact LinearMap.mem_range_self T v
          obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hv_mem
          have h1 : α * z₁ = cdotC e₁ v := congr_arg Prod.fst hα
          have h2 : α * z₂ = cdotC e₂ v := congr_arg Prod.snd hα
          rw [← h1, ← h2]
          ring
    obtain ⟨c₁, c₂, hc, hvan⟩ := hex_orth
    have hcomb : c₁ • e₁ + c₂ • e₂ = 0 := by
      ext j
      have hv := hvan (Pi.single j 1)
      have h1 : cdotC e₁ (Pi.single j 1) = e₁ j := by
        simp [cdotC, Pi.single_apply]
      have h2 : cdotC e₂ (Pi.single j 1) = e₂ j := by
        simp [cdotC, Pi.single_apply]
      rw [h1, h2] at hv
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hv
    have hzero := (Fintype.linearIndependent_iff.mp hli) ![c₁, c₂] (by
      simpa [Fin.sum_univ_two] using hcomb)
    rcases hc with hc1 | hc2
    · exact hc1 (by simpa using hzero 0)
    · exact hc2 (by simpa using hzero 1)
  obtain ⟨a₁, ha₁⟩ := hsurj (1, 0)
  obtain ⟨a₂, ha₂⟩ := hsurj (0, 1)
  exact ⟨a₁, a₂, congr_arg Prod.fst ha₁, congr_arg Prod.fst ha₂,
    congr_arg Prod.snd ha₁, congr_arg Prod.snd ha₂⟩

/-- **Lemma 2.4 (`lem:frame`)**: Any two linearly independent orthogonal null vectors
`e₁, e₂ ∈ ℂⁿ` force `n ≥ 4` and extend to a null frame `e₁, e₂, f₁, f₂` satisfying
`eᵢ · eⱼ = fᵢ · fⱼ = 0`, `eᵢ · fⱼ = δᵢⱼ`, and the direct-sum decomposition
`ℂⁿ = V ⊕ V⊥`, `W⊥ = W ⊕ V⊥`. -/
theorem lemma_null_frame {n : ℕ} {e₁ e₂ : Fin n → ℂ}
    (hli : LinearIndependent ℂ ![e₁, e₂])
    (he₁ : cdotC e₁ e₁ = 0) (he₂ : cdotC e₂ e₂ = 0) (he₁₂ : cdotC e₁ e₂ = 0) :
    4 ≤ n ∧ ∃ f₁ f₂ : Fin n → ℂ,
      cdotC f₁ f₁ = 0 ∧ cdotC f₂ f₂ = 0 ∧ cdotC f₁ f₂ = 0 ∧
      cdotC e₁ f₁ = 1 ∧ cdotC e₁ f₂ = 0 ∧ cdotC e₂ f₁ = 0 ∧ cdotC e₂ f₂ = 1 ∧
      LinearIndependent ℂ ![e₁, e₂, f₁, f₂] ∧
      (∀ w : Fin n → ℂ, ∃! (c : Fin 4 → ℂ),
        let wE := w - (c 0 • e₁ + c 1 • e₂ + c 2 • f₁ + c 3 • f₂)
        cdotC e₁ wE = 0 ∧ cdotC e₂ wE = 0 ∧ cdotC f₁ wE = 0 ∧ cdotC f₂ wE = 0) := by
  obtain ⟨a₁, a₂, ha₁₁, ha₁₂, ha₂₁, ha₂₂⟩ := exists_dual_pair_of_linIndep hli
  let f₁ : Fin n → ℂ := a₁ - ((2 : ℂ)⁻¹ * cdotC a₁ a₁) • e₁ - ((2 : ℂ)⁻¹ * cdotC a₂ a₁) • e₂
  let f₂ : Fin n → ℂ := a₂ - ((2 : ℂ)⁻¹ * cdotC a₁ a₂) • e₁ - ((2 : ℂ)⁻¹ * cdotC a₂ a₂) • e₂
  have he₂₁ : cdotC e₂ e₁ = 0 := by rw [cdotC_comm, he₁₂]
  have hsub : ∀ x y z : Fin n → ℂ, cdotC x (y - z) = cdotC x y - cdotC x z := fun x y z => by
    simp [cdotC, mul_sub, Finset.sum_sub_distrib]
  have hsubL : ∀ x y z : Fin n → ℂ, cdotC (x - y) z = cdotC x z - cdotC y z := fun x y z => by
    rw [cdotC_comm, hsub, cdotC_comm, cdotC_comm z y]
  have hef₁₁ : cdotC e₁ f₁ = 1 := by
    simp only [f₁, hsub, cdotC_smul_right, ha₁₁, he₁, he₁₂, mul_zero, sub_zero]
  have hef₁₂ : cdotC e₁ f₂ = 0 := by
    simp only [f₂, hsub, cdotC_smul_right, ha₁₂, he₁, he₁₂, mul_zero, sub_zero]
  have hef₂₁ : cdotC e₂ f₁ = 0 := by
    simp only [f₁, hsub, cdotC_smul_right, ha₂₁, he₂₁, he₂, mul_zero, sub_zero]
  have hef₂₂ : cdotC e₂ f₂ = 1 := by
    simp only [f₂, hsub, cdotC_smul_right, ha₂₂, he₂₁, he₂, mul_zero, sub_zero]
  have ha₁e₁ : cdotC a₁ e₁ = 1 := by rw [cdotC_comm, ha₁₁]
  have ha₁e₂ : cdotC a₁ e₂ = 0 := by rw [cdotC_comm, ha₂₁]
  have ha₂e₁ : cdotC a₂ e₁ = 0 := by rw [cdotC_comm, ha₁₂]
  have ha₂e₂ : cdotC a₂ e₂ = 1 := by rw [cdotC_comm, ha₂₂]
  have hff₁₁ : cdotC f₁ f₁ = 0 := by
    simp only [f₁, hsub, hsubL, cdotC_smul_left, cdotC_smul_right,
      ha₁₁, ha₂₁, ha₁e₁, ha₁e₂, he₁, he₂, he₁₂, he₂₁]
    ring
  have hff₂₂ : cdotC f₂ f₂ = 0 := by
    simp only [f₂, hsub, hsubL, cdotC_smul_left, cdotC_smul_right,
      ha₁₂, ha₂₂, ha₂e₁, ha₂e₂, he₁, he₂, he₁₂, he₂₁]
    ring
  have hff₁₂ : cdotC f₁ f₂ = 0 := by
    have ha21_comm : cdotC a₂ a₁ = cdotC a₁ a₂ := cdotC_comm a₂ a₁
    simp only [f₁, f₂, hsub, hsubL, cdotC_smul_left, cdotC_smul_right,
      ha₁₂, ha₂₂, ha₁e₁, ha₁e₂, he₁, he₂, he₁₂, he₂₁, ha21_comm]
    ring
  have hff₂₁ : cdotC f₂ f₁ = 0 := by rw [cdotC_comm, hff₁₂]
  have hcdot_zero : ∀ v : Fin n → ℂ, cdotC v 0 = 0 := fun _ => by simp [cdotC]
  have hli4 : LinearIndependent ℂ ![e₁, e₂, f₁, f₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c 0 • e₁ + c 1 • e₂ + c 2 • f₁ + c 3 • f₂ = 0 := by
      simpa [Fin.sum_univ_four, add_assoc] using hc
    have hc0 : c 0 = 0 := by
      have h := congr_arg (cdotC f₁) hsum
      rw [hcdot_zero] at h
      simp only [cdotC_add_right, cdotC_smul_right, cdotC_comm f₁ e₁, cdotC_comm f₁ e₂,
        hef₁₁, hef₂₁, hff₁₁, hff₁₂] at h
      simpa using h
    have hc1 : c 1 = 0 := by
      have h := congr_arg (cdotC f₂) hsum
      rw [hcdot_zero] at h
      simp only [cdotC_add_right, cdotC_smul_right, cdotC_comm f₂ e₁, cdotC_comm f₂ e₂,
        hef₁₂, hef₂₂, hff₂₁, hff₂₂] at h
      simpa using h
    have hc2 : c 2 = 0 := by
      have h := congr_arg (cdotC e₁) hsum
      rw [hcdot_zero] at h
      simp only [cdotC_add_right, cdotC_smul_right, he₁, he₁₂, hef₁₁, hef₁₂] at h
      simpa using h
    have hc3 : c 3 = 0 := by
      have h := congr_arg (cdotC e₂) hsum
      rw [hcdot_zero] at h
      simp only [cdotC_add_right, cdotC_smul_right, he₂₁, he₂, hef₂₁, hef₂₂] at h
      simpa using h
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
  have h4le : 4 ≤ n := by
    have hcard := hli4.fintype_card_le_finrank
    simpa [Module.finrank_pi] using hcard
  refine ⟨h4le, f₁, f₂, hff₁₁, hff₂₂, hff₁₂, hef₁₁, hef₁₂, hef₂₁, hef₂₂, hli4, fun w => ?_⟩
  refine ⟨![cdotC f₁ w, cdotC f₂ w, cdotC e₁ w, cdotC e₂ w], ?_, ?_⟩
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [hsub, cdotC_add_right, cdotC_smul_right, he₁, he₁₂, hef₁₁, hef₁₂]
      simp
    · simp only [hsub, cdotC_add_right, cdotC_smul_right, he₂₁, he₂, hef₂₁, hef₂₂]
      simp
    · simp only [hsub, cdotC_add_right, cdotC_smul_right, cdotC_comm f₁ e₁, cdotC_comm f₁ e₂,
        hef₁₁, hef₂₁, hff₁₁, hff₁₂]
      simp
    · simp only [hsub, cdotC_add_right, cdotC_smul_right, cdotC_comm f₂ e₁, cdotC_comm f₂ e₂,
        hef₁₂, hef₂₂, hff₂₁, hff₂₂]
      simp
  · intro c ⟨h1, h2, h3, h4⟩
    ext i
    fin_cases i
    · simp only [hsub, cdotC_add_right, cdotC_smul_right, cdotC_comm f₁ e₁, cdotC_comm f₁ e₂,
        hef₁₁, hef₂₁, hff₁₁, hff₁₂, mul_zero, mul_one, add_zero] at h3
      simpa using (sub_eq_zero.mp h3).symm
    · simp only [hsub, cdotC_add_right, cdotC_smul_right, cdotC_comm f₂ e₁, cdotC_comm f₂ e₂,
        hef₁₂, hef₂₂, hff₂₁, hff₂₂, mul_zero, mul_one, add_zero, zero_add] at h4
      simpa using (sub_eq_zero.mp h4).symm
    · simp only [hsub, cdotC_add_right, cdotC_smul_right,
        he₁, he₁₂, hef₁₁, hef₁₂, mul_zero, mul_one, add_zero, zero_add] at h1
      simpa using (sub_eq_zero.mp h1).symm
    · simp only [hsub, cdotC_add_right, cdotC_smul_right,
        he₂₁, he₂, hef₂₁, hef₂₂, mul_zero, mul_one, add_zero, zero_add] at h2
      simpa using (sub_eq_zero.mp h2).symm

end NullFrame

section Remarks

/-- **Remark 1.9 (a)** (`rem:sharpness`): For `n ≥ 2` and `u = x₁ x₂`, `u` is harmonic (`Δu = 0`),
`G(u) = x₁² + x₂²`, `q(u) = 2 x₁ x₂`, and `G(u) ∤ q(u)`. -/
theorem remark_sharpness_a {n : ℕ} (hn : 2 ≤ n) :
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let u : MvPolynomial (Fin n) ℝ := X i0 * X i1
    laplacian u = 0 ∧
    gradSq u = X i0 ^ 2 + X i1 ^ 2 ∧
    infLap u = C 2 * X i0 * X i1 ∧
    ¬ (gradSq u ∣ infLap u) := by
  intro i0 i1 u
  have hi01 : i0 ≠ i1 := by
    intro h
    have := congr_arg Fin.val h
    simp [i0, i1] at this
  have hpd : ∀ i : Fin n, pderiv i u =
      (if i = i0 then X i1 else 0) + (if i = i1 then X i0 else 0) := by
    intro i
    simp only [u, pderiv_mul, pderiv_X, Pi.single_apply]
    by_cases h0 : i = i0
    · subst h0; simp [hi01, hi01.symm]
    · by_cases h1 : i = i1
      · subst h1; simp [hi01, hi01.symm]
      · simp [h0, h1, Ne.symm h0, Ne.symm h1]
  have hpd0 : pderiv i0 u = X i1 := by simp [hpd, hi01]
  have hpd1 : pderiv i1 u = X i0 := by simp [hpd, hi01.symm]
  have hpd_other : ∀ i : Fin n, i ≠ i0 → i ≠ i1 → pderiv i u = 0 := fun i h0 h1 => by
    simp [hpd, h0, h1]
  have hlap : laplacian u = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h0 : i = i0
    · subst h0; rw [hpd0, pderiv_X]; simp [hi01.symm]
    · by_cases h1 : i = i1
      · subst h1; rw [hpd1, pderiv_X]; simp [hi01]
      · rw [hpd_other i h0 h1, map_zero]
  have hG : gradSq u = X i0 ^ 2 + X i1 ^ 2 := by
    rw [gradSq]
    have hsum : ∀ i : Fin n, pderiv i u ^ 2 =
        (if i = i0 then X i1 ^ 2 else 0) + (if i = i1 then X i0 ^ 2 else 0) := by
      intro i
      by_cases h0 : i = i0
      · subst h0; simp [hpd0, hi01]
      · by_cases h1 : i = i1
        · subst h1; simp [hpd1, hi01.symm]
        · simp [hpd_other i h0 h1, h0, h1]
    simp_rw [hsum, Finset.sum_add_distrib]
    simp [add_comm]
  have hq : infLap u = C 2 * X i0 * X i1 := by
    have h2q := gradDir_gradSq u
    rw [hG, gradDir] at h2q
    have hsum : ∑ i : Fin n, pderiv i u * pderiv i (X i0 ^ 2 + X i1 ^ 2) =
        C 4 * X i0 * X i1 := by
      have hterm : ∀ i : Fin n, pderiv i u * pderiv i (X i0 ^ 2 + X i1 ^ 2) =
          (if i = i0 then C 2 * X i0 * X i1 else 0) +
          (if i = i1 then C 2 * X i0 * X i1 else 0) := by
        intro i
        rw [map_add, pderiv_X_pow, pderiv_X_pow]
        by_cases h0 : i = i0
        · subst h0; simp [hpd0, hi01]; ring
        · by_cases h1 : i = i1
          · subst h1; simp [hpd1, hi01.symm]; ring
          · simp [hpd_other i h0 h1, h0, h1]
      simp_rw [hterm, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have h4 : (C 4 : MvPolynomial (Fin n) ℝ) = C 2 + C 2 := by rw [← map_add]; norm_num
      rw [h4]; ring
    rw [hsum] at h2q
    have h4eq : (C 4 : MvPolynomial (Fin n) ℝ) * X i0 * X i1 = 2 * (C 2 * X i0 * X i1) := by
      have : (2 : MvPolynomial (Fin n) ℝ) = C 2 := by rw [map_ofNat]
      rw [this]; simp only [← mul_assoc, ← map_mul]; norm_num
    rw [h4eq] at h2q
    exact mul_left_cancel₀ (two_ne_zero : (2 : MvPolynomial (Fin n) ℝ) ≠ 0) h2q.symm
  refine ⟨hlap, hG, hq, ?_⟩
  rintro ⟨K, hK⟩
  rw [hq, hG] at hK
  -- Evaluate on `ℂ`: set `x₀ = 1, x₁ = i` so `x₀² + x₁² = 0` while `2 x₀ x₁ = 2i ≠ 0`.
  let evalPt : Fin n → ℂ := fun i => if i = i0 then 1 else if i = i1 then Complex.I else 0
  have hC := congr_arg (fun P => MvPolynomial.eval evalPt (ofRealPoly P)) hK
  simp only [map_mul, map_add, map_pow, ofRealPoly_C, ofRealPoly_X, eval_C, eval_X, evalPt,
    ↓reduceIte, hi01.symm, one_pow, Complex.I_sq, add_neg_cancel, zero_mul] at hC
  have h2I : (2 : ℂ) * 1 * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
  exact h2I hC

/-- **Remark 1.9 (b)** (`rem:sharpness`): For `p = 1`, `planeModel A m` satisfies `F₁(u) = 0`
for every `m ≥ 2`. -/
theorem remark_sharpness_b {n m : ℕ} [NeZero n] (A : ℝ) (hm : 2 ≤ m) :
    pLapPoly (1 : ℝ) (planeModel (n := n) A m) = 0 := by
  rw [pLapPoly_planeModel 1 A hm]
  simp

/-- **Remark 1.9 (c)** (`rem:sharpness`): For `2 ≤ r ≤ n`, `k ≥ 1`, and `A ≠ 0`,
`radialModel r A k` satisfies `F_p(u) = 0` if and only if `p = 1 - (r - 1) / (2k - 1)`. -/
theorem remark_sharpness_c {n r k : ℕ} (hr_ge : 2 ≤ r) (hr_le : r ≤ n) {A : ℝ} (hA : A ≠ 0)
    (hk : 1 ≤ k) (p : ℝ) :
    pLapPoly p (radialModel (n := n) r A k) = 0 ↔
      p = 1 - ((r : ℝ) - 1) / (2 * (k : ℝ) - 1) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h2k1 : (2 * (k : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  rw [pLapPoly_radialModel hr_le p A hk]
  constructor
  · intro h0
    have hev := congr_arg (MvPolynomial.eval (fun _ : Fin n => (1 : ℝ))) h0
    rw [map_mul, eval_C, map_pow, radialQuad, map_sum, map_zero] at hev
    have hQ1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < r),
        MvPolynomial.eval (fun _ : Fin n => (1 : ℝ)) (X i ^ 2) = (r : ℝ) := by
      simp [map_pow, eval_X, card_filter_lt_r n r hr_le]
    rw [hQ1] at hev
    have hrne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    have hfac : (r : ℝ) - 1 + (p - 1) * (2 * (k : ℝ) - 1) = 0 := by
      have h1 : A ^ 3 * (2 * (k : ℝ)) ^ 3 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 3 hA) (pow_ne_zero 3 (by positivity))
      have h2 : (r : ℝ) ^ (3 * k - 2) ≠ 0 := pow_ne_zero _ hrne
      rcases mul_eq_zero.mp hev with hL | hR
      · rcases mul_eq_zero.mp hL with h1' | hbr
        · exact absurd h1' h1
        · exact hbr
      · exact absurd hR h2
    field_simp [h2k1]
    linarith
  · intro hp
    have hbr : (r : ℝ) - 1 + (p - 1) * (2 * (k : ℝ) - 1) = 0 := by
      rw [hp]
      field_simp [h2k1]
      ring
    rw [hbr]
    simp

/-- **Remark 1.9 (d)** (`rem:sharpness`): For `n ≥ 3` and `m ≥ 2`, the complex polynomial
`u = (x₁ + i x₂)^{m-1} x₃` satisfies `G(u) = (x₁ + i x₂)^{2m-2}`, `q(u) = 0`, `Δu = 0`,
and `F_p(u) = 0` for every `p ∈ ℂ`. Moreover `ℓ = x₁ + i x₂` is characteristic (`G(ℓ) = 0`)
and divides `G(u)` with multiplicity `2(m - 1)` rather than `2(m - 1) - 1`, showing that
Lemma 3.3 can fail without the real-coefficient assumption. -/
theorem remark_sharpness_d {n m : ℕ} (hn : 3 ≤ n) (hm : 2 ≤ m) :
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let i2 : Fin n := ⟨2, by omega⟩
    let ℓ : MvPolynomial (Fin n) ℂ := X i0 + C Complex.I * X i1
    let u : MvPolynomial (Fin n) ℂ := ℓ ^ (m - 1) * X i2
    gradSq ℓ = 0 ∧
    gradSq u = ℓ ^ (2 * m - 2) ∧
    infLap u = 0 ∧
    laplacian u = 0 ∧
    ∀ p : ℂ, pLapPoly p u = 0 := by
  intro i0 i1 i2 ℓ u
  have h01 : i0 ≠ i1 := fun h => by have := congr_arg Fin.val h; simp [i0, i1] at this
  have h02 : i0 ≠ i2 := fun h => by have := congr_arg Fin.val h; simp [i0, i2] at this
  have h12 : i1 ≠ i2 := fun h => by have := congr_arg Fin.val h; simp [i1, i2] at this
  have hpd_ell : ∀ i : Fin n, pderiv i ℓ =
      (if i = i0 then 1 else 0) + (if i = i1 then C Complex.I else 0) := by
    intro i
    simp only [ℓ, map_add, LewisContact.pderiv_C_mul, pderiv_X, Pi.single_apply]
    by_cases h0 : i = i0
    · subst h0; simp [h01, h01.symm]
    · by_cases h1 : i = i1
      · subst h1; simp [h01, h01.symm]
      · simp [h0, h1, Ne.symm h0, Ne.symm h1]
  have hG_ell : gradSq ℓ = 0 := by
    rw [gradSq]
    have hterm : ∀ i : Fin n, pderiv i ℓ ^ 2 =
        (if i = i0 then (1 : MvPolynomial (Fin n) ℂ) else 0) +
        (if i = i1 then (-1 : MvPolynomial (Fin n) ℂ) else 0) := by
      intro i
      rw [hpd_ell]
      by_cases h0 : i = i0
      · subst h0; simp [h01]
      · by_cases h1 : i = i1
        · subst h1
          simp only [h01.symm, ↓reduceIte, zero_add, ← map_pow, Complex.I_sq, map_neg, map_one]
        · simp [h0, h1]
    simp_rw [hterm, Finset.sum_add_distrib]
    simp
  have hpd_u : ∀ i : Fin n, pderiv i u =
      (if i = i0 then C ((m - 1 : ℕ) : ℂ) * ℓ ^ (m - 2) * X i2 else 0) +
      (if i = i1 then C (Complex.I * ((m - 1 : ℕ) : ℂ)) * ℓ ^ (m - 2) * X i2 else 0) +
      (if i = i2 then ℓ ^ (m - 1) else 0) := by
    intro i
    simp only [u, pderiv_mul, LewisContact.pderiv_pow, hpd_ell, pderiv_X, Pi.single_apply]
    have hm2 : m - 1 - 1 = m - 2 := by omega
    rw [hm2]
    by_cases h0 : i = i0
    · subst h0; simp [h01, h02, eq_comm]
    · by_cases h1 : i = i1
      · subst h1
        simp only [h01.symm, h12, h12.symm, ↓reduceIte, zero_add, add_zero, mul_zero, map_mul]
        ring
      · by_cases h2 : i = i2
        · subst h2; simp [h02.symm, h12.symm]
        · simp [h0, h1, h2, eq_comm]
  have hG_u : gradSq u = ℓ ^ (2 * m - 2) := by
    rw [gradSq]
    have h2m : (m - 1) * 2 = 2 * m - 2 := by omega
    have hterm : ∀ i : Fin n, pderiv i u ^ 2 =
        (if i = i0 then (C ((m - 1 : ℕ) : ℂ) * ℓ ^ (m - 2) * X i2) ^ 2 else 0) +
        (if i = i1 then -(C ((m - 1 : ℕ) : ℂ) * ℓ ^ (m - 2) * X i2) ^ 2 else 0) +
        (if i = i2 then ℓ ^ (2 * m - 2) else 0) := by
      intro i
      rw [hpd_u]
      by_cases h0 : i = i0
      · subst h0; simp [h01, h02]
      · by_cases h1 : i = i1
        · subst h1
          simp only [h01.symm, h12, ↓reduceIte, zero_add, add_zero, map_mul, mul_pow, ← map_pow,
            Complex.I_sq, map_neg, map_one]
          ring
        · by_cases h2 : i = i2
          · subst h2
            simp only [h02.symm, h12.symm, ↓reduceIte, zero_add, ← pow_mul, h2m]
          · simp [h0, h1, h2]
    simp_rw [hterm, Finset.sum_add_distrib]
    simp
  have hq_u : infLap u = 0 := by
    have h2q := gradDir_gradSq u
    rw [hG_u, gradDir] at h2q
    have hsum : ∑ i : Fin n, pderiv i u * pderiv i (ℓ ^ (2 * m - 2)) = 0 := by
      have hterm : ∀ i : Fin n, pderiv i u * pderiv i (ℓ ^ (2 * m - 2)) =
          (if i = i0 then
            (C ((m - 1 : ℕ) : ℂ) * ℓ ^ (m - 2) * X i2) *
              (C ((2 * m - 2 : ℕ) : ℂ) * ℓ ^ (2 * m - 2 - 1)) else 0) +
          (if i = i1 then
            -(C ((m - 1 : ℕ) : ℂ) * ℓ ^ (m - 2) * X i2) *
              (C ((2 * m - 2 : ℕ) : ℂ) * ℓ ^ (2 * m - 2 - 1)) else 0) := by
        intro i
        rw [hpd_u, LewisContact.pderiv_pow, hpd_ell]
        by_cases h0 : i = i0
        · subst h0; simp [h01, h02]
        · by_cases h1 : i = i1
          · subst h1
            simp only [h01.symm, h12, ↓reduceIte, zero_add, add_zero, map_mul]
            have hI2 : (C Complex.I : MvPolynomial (Fin n) ℂ) * C Complex.I = -1 := by
              rw [← map_mul, ← sq, Complex.I_sq, map_neg, map_one]
            calc
              (C Complex.I * C ((m - 1 : ℕ) : ℂ) * ℓ ^ (m - 2) * X i2) *
                  (C ((2 * m - 2 : ℕ) : ℂ) * ℓ ^ (2 * m - 2 - 1) * C Complex.I)
                  = (C Complex.I * C Complex.I) *
                      ((C ((m - 1 : ℕ) : ℂ) * ℓ ^ (m - 2) * X i2) *
                        (C ((2 * m - 2 : ℕ) : ℂ) * ℓ ^ (2 * m - 2 - 1))) := by ring
              _ = -(C ((m - 1 : ℕ) : ℂ) * ℓ ^ (m - 2) * X i2) *
                    (C ((2 * m - 2 : ℕ) : ℂ) * ℓ ^ (2 * m - 2 - 1)) := by rw [hI2]; ring
          · by_cases h2 : i = i2
            · subst h2; simp [h02.symm, h12.symm]
            · simp [h0, h1, h2]
      simp_rw [hterm, Finset.sum_add_distrib]
      simp
    rw [hsum] at h2q
    exact mul_left_cancel₀ (two_ne_zero : (2 : MvPolynomial (Fin n) ℂ) ≠ 0) (by simpa using h2q.symm)
  have hlap_u : laplacian u = 0 := by
    rw [laplacian]
    have hterm : ∀ i : Fin n, pderiv i (pderiv i u) =
        (if i = i0 then
          C ((m - 1 : ℕ) : ℂ) * C ((m - 2 : ℕ) : ℂ) * ℓ ^ (m - 3) * X i2 else 0) +
        (if i = i1 then
          -(C ((m - 1 : ℕ) : ℂ) * C ((m - 2 : ℕ) : ℂ) * ℓ ^ (m - 3) * X i2) else 0) := by
      intro i
      rw [hpd_u]
      have hm3 : m - 2 - 1 = m - 3 := by omega
      by_cases h0 : i = i0
      · subst h0
        simp only [↓reduceIte, h01, h02, add_zero, mul_assoc,
          pderiv_mul, LewisContact.pderiv_pow, hpd_ell, pderiv_X, Pi.single_apply, hm3]
        simp [h02, eq_comm]
      · by_cases h1 : i = i1
        · subst h1
          simp only [h01.symm, h12, h12.symm, ↓reduceIte, zero_add, add_zero, mul_assoc,
            pderiv_mul, pderiv_C, LewisContact.pderiv_pow, hpd_ell,
            pderiv_X, Pi.single_apply, hm3, map_mul, mul_zero, zero_mul]
          have hI2 : (C Complex.I : MvPolynomial (Fin n) ℂ) * C Complex.I = -1 := by
            rw [← map_mul, ← sq, Complex.I_sq, map_neg, map_one]
          have hrew : C Complex.I * (C ((m - 1 : ℕ) : ℂ) *
              (C ((m - 2 : ℕ) : ℂ) * (ℓ ^ (m - 3) * (C Complex.I * X i2)))) =
              (C Complex.I * C Complex.I) *
                (C ((m - 1 : ℕ) : ℂ) * C ((m - 2 : ℕ) : ℂ) * ℓ ^ (m - 3) * X i2) := by ring
          rw [hrew, hI2]
          ring
        · by_cases h2 : i = i2
          · subst h2
            simp only [h02.symm, h12.symm, ↓reduceIte, zero_add, LewisContact.pderiv_pow, hpd_ell]
            simp
          · simp [h0, h1, h2]
    simp_rw [hterm, Finset.sum_add_distrib]
    simp
  refine ⟨hG_ell, hG_u, hq_u, hlap_u, fun p => ?_⟩
  simp [pLapPoly, hlap_u, hq_u]

/-- **Remark 3.4 (`rem:distance`, plane case)**: `m² u² = G(u) · x₁²` for `u = A x₁^m`. -/
theorem remark_distance_plane {n m : ℕ} [NeZero n] (A : ℝ) (hm : 1 ≤ m) :
    C ((m : ℝ) ^ 2) * (planeModel (n := n) A m) ^ 2 =
      gradSq (planeModel (n := n) A m) * X 0 ^ 2 := by
  rw [gradSq_planeModel A hm, planeModel]
  have h2m : 2 * m - 2 + 2 = m * 2 := by omega
  have hpow : (X 0 : MvPolynomial (Fin n) ℝ) ^ (2 * m - 2) * X 0 ^ 2 = (X 0 ^ m) ^ 2 := by
    rw [← pow_add, h2m, pow_mul]
  have hC : (C ((m : ℝ) ^ 2) : MvPolynomial (Fin n) ℝ) * (C A) ^ 2 = C (A ^ 2 * (m : ℝ) ^ 2) := by
    rw [← map_pow, ← map_mul, mul_comm]
  rw [mul_pow (C A), ← mul_assoc, hC, mul_assoc (C (A ^ 2 * (m : ℝ) ^ 2)), hpow]

/-- **Remark 3.4 (`rem:distance`, radial case)**: `(2k)² u² = G(u) · (x₁² + ⋯ + xᵣ²)` for
`u = A (x₁² + ⋯ + xᵣ²)^k`. -/
theorem remark_distance_radial {n r k : ℕ} (A : ℝ) (hk : 1 ≤ k) :
    C ((2 * (k : ℝ)) ^ 2) * (radialModel (n := n) r A k) ^ 2 =
      gradSq (radialModel (n := n) r A k) * radialQuad n r := by
  rw [gradSq_radialModel A hk, radialModel]
  have h2k : 2 * k - 1 + 1 = k * 2 := by omega
  have hpow : (radialQuad n r : MvPolynomial (Fin n) ℝ) ^ (2 * k - 1) * radialQuad n r =
      (radialQuad n r ^ k) ^ 2 := by
    rw [← pow_succ, h2k, pow_mul]
  have hC : (C ((2 * (k : ℝ)) ^ 2) : MvPolynomial (Fin n) ℝ) * (C A) ^ 2 =
      C (4 * A ^ 2 * (k : ℝ) ^ 2) := by
    rw [← map_pow, ← map_mul]
    congr 1
    ring
  rw [mul_pow (C A), ← mul_assoc, hC, mul_assoc (C (4 * A ^ 2 * (k : ℝ) ^ 2)), hpow]

end Remarks

end PHarmonicPoly.TheoremA
