import PHarmonicPoly

/-!
# Kernel Axiom Audit

Prints the exact axiom dependencies of every main theorem, corollary, lemma,
remark, and example exported from `PHarmonicPoly`. Checked automatically by
`scripts/audit_axioms.py` to enforce zero `sorryAx` and standard Lean axioms
only (`propext`, `Classical.choice`, `Quot.sound`).
-/

-- Theorem A & Section 2/3 results
#print axioms PHarmonicPoly.theoremA_iff
#print axioms PHarmonicPoly.lemma_null_frame
#print axioms PHarmonicPoly.remark_sharpness_a
#print axioms PHarmonicPoly.remark_sharpness_b
#print axioms PHarmonicPoly.remark_sharpness_c
#print axioms PHarmonicPoly.remark_sharpness_d
#print axioms PHarmonicPoly.remark_distance_plane
#print axioms PHarmonicPoly.remark_distance_radial

-- Corollaries 1.7 & 1.8 (Conjecture 1.1 / Lewis's Conjecture)
#print axioms PHarmonicPoly.p_harmonic_polynomial_affine
#print axioms PHarmonicPoly.corollary_p_weak
#print axioms PHarmonicPoly.corollary_p_homogeneous
#print axioms PHarmonicPoly.corollary_smooth_infinite_order
#print axioms PHarmonicPoly.corollary_analytic_no_critical_points

-- Section 4: First nonzero Taylor term & Eikonal example
#print axioms PHarmonicPoly.corollary_taylor
#print axioms PHarmonicPoly.example_eikonal_classification
#print axioms PHarmonicPoly.example_eikonal_converse
#print axioms PHarmonicPoly.example_eikonal_sharpness

-- Section 5: Theorem B & Theorem C
#print axioms PHarmonicPoly.theoremB_iff
#print axioms PHarmonicPoly.theoremB_eval_iff
#print axioms PHarmonicPoly.theoremC_solution_radial
#print axioms PHarmonicPoly.theoremC_iff
#print axioms PHarmonicPoly.theoremC_unique_on_ball
