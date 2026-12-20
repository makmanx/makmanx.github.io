import LewisContact
import PHarmonicPoly.TheoremA
import PHarmonicPoly.WeakPHarmonic
import PHarmonicPoly.TaylorEikonal
import PHarmonicPoly.TheoremB
import PHarmonicPoly.TheoremCSetup
import PHarmonicPoly.TheoremCSmooth
import PHarmonicPoly.TheoremCLines
import PHarmonicPoly.TheoremCFull
import PHarmonicPoly.TheoremC

/-!
# Lewis's Conjecture on $p$-Harmonic Polynomials — Complete Formalization

Root entry point importing all modules of the Lean 4 formalization of:
> Murat Akman, Andrew Vogel, and Özcan Yazıcı,
> *Lewis's conjecture on $p$-harmonic polynomials* (`AVY_Dec20.tex`).

All main theorems, corollaries, lemmas, remarks, and examples are re-exported
directly in `namespace PHarmonicPoly` with zero `sorry`s and standard Lean
axioms only (`propext`, `Classical.choice`, `Quot.sound`):

* **Theorem A** (`thm:main`): `PHarmonicPoly.theoremA_iff`
* **Corollary 1.7** (`cor:p`): `PHarmonicPoly.p_harmonic_polynomial_affine`,
  `PHarmonicPoly.corollary_p_weak`, `PHarmonicPoly.corollary_p_homogeneous`
* **Conjecture 1.1 & Corollary 1.8** (`conj:lewis`, `cor:analytic`):
  `PHarmonicPoly.corollary_smooth_infinite_order`,
  `PHarmonicPoly.corollary_analytic_no_critical_points`
* **Remarks 1.9 & 3.4** (`rem:sharpness`, `rem:distance`) & **Lemma 2.4** (`lem:frame`):
  `PHarmonicPoly.remark_sharpness_a`..`d`, `PHarmonicPoly.remark_distance_plane`,
  `PHarmonicPoly.remark_distance_radial`, `PHarmonicPoly.lemma_null_frame`
* **Corollary 4.1 & Example 4.2** (`cor:taylor`, `ex:eikonal`):
  `PHarmonicPoly.corollary_taylor`, `PHarmonicPoly.example_eikonal_classification`,
  `PHarmonicPoly.example_eikonal_converse`, `PHarmonicPoly.example_eikonal_sharpness`
* **Theorem B** (`avybc:thmb`): `PHarmonicPoly.theoremB_iff`, `PHarmonicPoly.theoremB_eval_iff`
* **Theorem C** (`avybc:thmc`): `PHarmonicPoly.theoremC_iff`,
  `PHarmonicPoly.theoremC_solution_radial`, `PHarmonicPoly.theoremC_unique_on_ball`
-/

namespace PHarmonicPoly

export LewisContact (
  main_classification
  p_harmonic_polynomial_affine
)

export PHarmonicPoly.TheoremA (
  theoremA_iff
  lemma_null_frame
  remark_sharpness_a
  remark_sharpness_b
  remark_sharpness_c
  remark_sharpness_d
  remark_distance_plane
  remark_distance_radial
)

export PHarmonicPoly.WeakPHarmonic (
  IsTestFun
  IsWeakPPoisson
  IsWeakPHarmonic
  corollary_p_weak
  corollary_p_homogeneous
  corollary_smooth_infinite_order
  corollary_analytic_no_critical_points
)

export PHarmonicPoly.TaylorEikonal (
  corollary_taylor
  example_eikonal_classification
  example_eikonal_converse
  example_eikonal_sharpness
)

export PHarmonicPoly.TheoremB (
  theoremB_iff
  theoremB_eval_iff
)

export PHarmonicPoly.TheoremC (
  theoremC_solution_radial
  theoremC_iff
  theoremC_unique_on_ball
)

end PHarmonicPoly
