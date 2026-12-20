import LewisContact.Basic
import LewisContact.Exhaustion
import LewisContact.CurvedGraph
import LewisContact.PolyAlgebra
import LewisContact.FactorCounting
import LewisContact.BranchAveraging
import LewisContact.EmptySlice

/-!
# Lewis Conjecture (`lewis_complex_contact.tex`) — Complete Formalization

Root entry point importing all seven modules of the formalization and assembling the
unconditional proofs of:
* `main_classification` (**Theorem 1.1**): Every nonzero homogeneous polynomial `u ∈ ℝ[x₁, ..., xₙ]`
  of degree `m ≥ 2` satisfying `|∇u|² ∣ Δ_∞ u` is orthogonally equivalent either to
  `A x₁ᵐ` (`planeModel`) or to `A (x₁² + ⋯ + xᵣ²)ᵏ` (`radialModel`, `2 ≤ r ≤ n`, `m = 2k`).
* `p_harmonic_polynomial_affine` (**Corollary 1.2**): For `1 < p` with `p ≠ 2`, every
  polynomial `p`-harmonic function on `ℝⁿ` (`pLapPoly p u = 0`) is affine (`u.totalDegree ≤ 1`).
-/

open scoped Matrix

namespace LewisContact

/-- **Theorem 1.1 (`main_classification`)**: Every nonzero homogeneous real polynomial `u` of degree
`m ≥ 2` satisfying `|∇u|² ∣ Δ_∞ u` is orthogonally equivalent to `A x₁ᵐ` or
`A (x₁² + ⋯ + xᵣ²)ᵏ` with `2 ≤ r ≤ n` and `m = 2k`. -/
theorem main_classification {n m : ℕ} [NeZero n] {u : MvPolynomial (Fin n) ℝ}
    (hu0 : u ≠ 0) (hm : 2 ≤ m) (hu : u.IsHomogeneous m) (hdvd : gradSq u ∣ infLap u) :
    (∃ (Q : Matrix (Fin n) (Fin n) ℝ) (A : ℝ), Q * Qᵀ = 1 ∧ A ≠ 0 ∧
      orthSubst Q u = planeModel A m) ∨
    (∃ (Q : Matrix (Fin n) (Fin n) ℝ) (r k : ℕ) (A : ℝ),
      Q * Qᵀ = 1 ∧ 2 ≤ r ∧ r ≤ n ∧ m = 2 * k ∧ A ≠ 0 ∧
      orthSubst Q u = radialModel r A k) :=
  main_classification_of_emptySlice hu0 hm hu (emptySlice_of_gradSq_dvd_infLap hm hu hdvd)

/-- **Corollary 1.2 (`p_harmonic_polynomial_affine`)**: For `1 < p` with `p ≠ 2`, every
polynomial `p`-harmonic function `u ∈ ℝ[x₁, ..., xₙ]` (`Δ_p u = 0`) is affine (`deg u ≤ 1`). -/
theorem p_harmonic_polynomial_affine {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hp2 : p ≠ 2) (u : MvPolynomial (Fin n) ℝ)
    (hp_sol : pLapPoly p u = 0) :
    u.totalDegree ≤ 1 :=
  p_harmonic_polynomial_affine_of_emptySlice hp hp2 u hp_sol
    (fun _ _ hm hu hdvd => emptySlice_of_gradSq_dvd_infLap hm hu hdvd)

end LewisContact
