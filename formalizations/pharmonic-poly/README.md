# Lewis's Conjecture on $p$-Harmonic Polynomials — Complete Lean 4 Formalization

A complete, zero-`sorry`, zero-custom-axiom Lean 4 (`v4.36.0` + Mathlib `v4.36.0`) formalization of:

> **Murat Akman, Andrew Vogel, and Özcan Yazıcı**,  
> *Lewis's conjecture on $p$-harmonic polynomials* (2026).

Every theorem, corollary, lemma, remark, and example in the manuscript — **Theorem A**, **Corollary 1.7**, **Corollary 1.8 (Conjecture 1.1 / Lewis's Conjecture)**, **Remarks 1.9 & 3.4**, **Corollary 4.1**, **Example 4.2**, **Theorem B**, and **Theorem C** — is formally proved from first principles using **only the three standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with `warn.sorry = true`, `warningAsError = true`, and `autoImplicit = false`.

---

## Main Results Formalized

| Paper Reference | Lean Declaration | Module |
|---|---|---|
| **Theorem A** (`thm:main`) — Classification of homogeneous polynomials with $G(u) \mid q(u)$ | `PHarmonicPoly.theoremA_iff` | [`PHarmonicPoly/TheoremA.lean`](PHarmonicPoly/TheoremA.lean) |
| **Corollary 1.7** (`cor:p`) — Polynomial solutions of $F_p(u)=0$ and weak $p$-harmonic polynomials are affine | `PHarmonicPoly.p_harmonic_polynomial_affine`, `PHarmonicPoly.corollary_p_weak`, `PHarmonicPoly.corollary_p_homogeneous` | [`LewisContact.lean`](LewisContact.lean), [`PHarmonicPoly/WeakPHarmonic.lean`](PHarmonicPoly/WeakPHarmonic.lean) |
| **Conjecture 1.1 & Corollary 1.8** (`conj:lewis`, `cor:analytic`) — Nonconstant real analytic $p$-harmonic functions have no critical points; $C^\infty$ critical points vanish to infinite order | `PHarmonicPoly.corollary_analytic_no_critical_points`, `PHarmonicPoly.corollary_smooth_infinite_order` | [`PHarmonicPoly/WeakPHarmonic.lean`](PHarmonicPoly/WeakPHarmonic.lean) |
| **Remark 1.9 (a)–(d)** (`rem:sharpness`) — Sharpness examples ($p=2$, $p=1$, $p<1$, complex counterexample to Lemma 3.3) | `PHarmonicPoly.remark_sharpness_a` … `d` | [`PHarmonicPoly/TheoremA.lean`](PHarmonicPoly/TheoremA.lean) |
| **Lemma 2.4** (`lem:frame`) — Dual null frame & splitting in $\mathbb{C}^n$ ($n \ge 4$) | `PHarmonicPoly.lemma_null_frame` | [`PHarmonicPoly/TheoremA.lean`](PHarmonicPoly/TheoremA.lean) |
| **Remark 3.4** (`rem:distance`) — Distance identity $m^2 u^2 = G(u)\operatorname{dist}(x,L)^2$ | `PHarmonicPoly.remark_distance_plane`, `PHarmonicPoly.remark_distance_radial` | [`PHarmonicPoly/TheoremA.lean`](PHarmonicPoly/TheoremA.lean) |
| **Corollary 4.1** (`cor:taylor`) — First nonzero Taylor term when $\Delta_\infty^N u(x_0+x) = T(x) + o(\|x\|^{m-2})$ | `PHarmonicPoly.corollary_taylor` | [`PHarmonicPoly/TaylorEikonal.lean`](PHarmonicPoly/TaylorEikonal.lean) |
| **Example 4.2** (`ex:eikonal`) — Eikonal polynomials $\pm\|x\|^m$ & $C^{m-3,1}(\mathbb{R}^2)$ sharpness of $\operatorname{Re}((x+iy)^m)$ | `PHarmonicPoly.example_eikonal_classification`, `PHarmonicPoly.example_eikonal_converse`, `PHarmonicPoly.example_eikonal_sharpness` | [`PHarmonicPoly/TaylorEikonal.lean`](PHarmonicPoly/TaylorEikonal.lean) |
| **Theorem B** (`avybc:thmb`) — Nonhomogeneous polynomials with radial leading term satisfying $G(u) \mid q(u)$ are radial $P(\|x-a\|^2)$ | `PHarmonicPoly.theoremB_iff`, `PHarmonicPoly.theoremB_eval_iff` | [`PHarmonicPoly/TheoremB.lean`](PHarmonicPoly/TheoremB.lean) |
| **Theorem C** (`avybc:thmc`) — Polynomial solutions of $-\operatorname{div}(\|\nabla u\|^{p-2}\nabla u)=f>0$ in $\Omega$, $u=0$ on $\partial\Omega$, characterize balls $B_R(a)$, radial $f=P(\|x-a\|^2)$, and $p=\frac{2k}{2k-1}$ ($k\ge 2$), with radiality and uniqueness | `PHarmonicPoly.theoremC_iff`, `PHarmonicPoly.theoremC_solution_radial`, `PHarmonicPoly.theoremC_unique_on_ball` | [`PHarmonicPoly/TheoremC.lean`](PHarmonicPoly/TheoremC.lean) |

---

## Repository Structure

```text
.
├── lean-toolchain               # leanprover/lean4:v4.36.0
├── lakefile.toml                # strict build options (warn.sorry = true, warningAsError = true)
├── lake-manifest.json           # pinned mathlib4 @ v4.36.0
├── formalization.yaml           # machine-readable LaTeX-to-Lean declaration manifest
├── scripts/audit_axioms.py      # automated #print axioms and source-level sorry/axiom audit
├── LewisContact.lean            # core Theorem A + algebraic Corollary 1.7 entry point
├── LewisContact/                # 7 verified core modules (complex contact, exhaustion, factor counting)
├── PHarmonicPoly.lean           # root entry point re-exporting all 22 public results
└── PHarmonicPoly/
    ├── TheoremA.lean            # Theorem A (↔), Lemma 2.4, Remarks 1.9 & 3.4
    ├── WeakPHarmonic.lean       # Weak p-Laplace/p-Poisson PDE, IBP, Corollaries 1.7 & 1.8 (Conjecture 1.1)
    ├── TaylorEikonal.lean       # Section 4: Corollary 4.1 & Example 4.2 (including C^{m-3,1} sharpness)
    ├── TheoremB.lean            # Section 5: reduction mod S, Lemma 5.1 at infinity, Theorem B (↔)
    ├── TheoremCSetup.lean       # Section 5: exponent p = 2k/(2k-1), G = L^ℓ, local normal form, converse & monotonicity
    ├── TheoremCSmooth.lean      # Section 5: Lemma 5.3 (smooth local graph of M, blowup, elementary algebraic codim ≥ 2)
    ├── TheoremCLines.lean       # Section 5: C^∞ normal coordinates, Lemma 5.1 (t ↓ 0, β > 2), Lemma 5.4 (null lines)
    ├── TheoremCFull.lean        # Section 5: Lemma 5.5 (second fundamental form Π = I), Ω = B_R(a), radial f
    ├── TheoremC.lean            # End-to-end assembly of Theorem C (↔, radiality, and uniqueness on B_R(a))
    └── Audit.lean               # #print axioms harness checked by CI
```

### Notable Formalization Highlights
- **Zero-topology proof of codimension $\ge 2$ in Lemma 5.3 (`PHarmonicPoly/TheoremCSmooth.lean`):** Instead of appealing to the Jordan–Brouwer separation theorem for smooth hypersurfaces, the formalization uses a self-contained elementary algebraic argument: factoring $L$ in the UFD $\mathbb{R}[x_1,\dots,x_n]$ yields an irreducible factor $g_0$ vanishing on a codimension-1 graph patch, Bézout's identity over $\mathbb{R}(y)[z]$ produces both a regular point with $\partial_z g_0 \ne 0$ and the divisibility $g_0 \mid (u - M)$, connectedness of $\partial\Omega$ forces constant sign of $g_0$ on $\partial\Omega$, and minimizing $u$ on the bounded open set $\{x \in \Omega : g_0(x) > 0\}$ gives a forbidden interior local minimum.
- **Pure real-exponent Laurent algebra for Theorem B (`PHarmonicPoly/TheoremB.lean`):** Lemma 5.1 at infinity is formalized for all real exponents $0 < \beta < 2$ using real-exponent Laurent polynomials over $\mathbb{C}[s]$.
- **Explicit $C^\infty$ Gram–Schmidt normal coordinates (`PHarmonicPoly/TheoremCLines.lean`):** Normal coordinates, metric rationality, and complex continuation are constructed directly in finite-dimensional Euclidean calculus without abstract manifold overhead.

---

## Building and Verifying Locally

Install [`elan`](https://github.com/leanprover/elan), then run:

```bash
lake exe cache get
lake build
python3 scripts/audit_axioms.py
```

The audit script verifies:
1. Every exported theorem in [`PHarmonicPoly/Audit.lean`](PHarmonicPoly/Audit.lean) compiles and depends **only** on `{propext, Classical.choice, Quot.sound}` (zero `sorryAx`, zero custom axioms).
2. Zero occurrences of `sorry`, `admit`, or `axiom` exist anywhere in the `.lean` source tree.

## License

Licensed under the [Apache License 2.0](LICENSE).
