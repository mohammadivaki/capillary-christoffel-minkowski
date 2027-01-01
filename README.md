# Formalization of `HIS25`

> **Version formalized** · Page, theorem and equation numbers refer to the authors’ 26-page manuscript. <sub>[pdf](cCM.pdf)</sub>

Lean 4 (`v4.37.0`) formalization of *Capillary Christoffel–Minkowski problem* by Yingxiang Hu, Mohammad N. Ivaki and Julian Scheuer.

[Architecture](#architecture) · [Source Correspondence](#source-correspondence) · [Formalization Notes](#formalization-notes) · [Build and Verification](#build-and-verification)

## Source & Attribution

- **Title** · *Capillary Christoffel–Minkowski problem*
- **Authors** · Yingxiang Hu, Mohammad N. Ivaki and Julian Scheuer
- **Source** · Authors’ manuscript (2025) · <sub>[pdf](cCM.pdf)</sub> · [Source record](formalization.yaml)
- **License of the earlier preprint** · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
- **Adaptation** · The Lean proofs and documentation were prepared with AI assistance. The [proof guide](PROOFS.md) follows the manuscript section by section.
- **Formalization license** · The repository specifies no separate license for the original Lean code. The repository includes the [Apache License 2.0](LICENSES/Apache-2.0.txt) for the portions covered by it.

<details>
<summary>Lean sources and credits</summary>

- The project uses [Capillary L<sub>p</sub>-Christoffel–Minkowski problem](https://github.com/mohammadivaki/capillary-lp-christoffel-minkowski/tree/f17797926fac88e2a7700a87b50fe28fe850b48a). The [companion library’s credits](https://github.com/mohammadivaki/capillary-lp-christoffel-minkowski/blob/f17797926fac88e2a7700a87b50fe28fe850b48a/README.md#source--attribution) describe the contributions from Mathlib, PaperLib and TauCeti.
- The files in [Full](CapillaryCM/Full), [Rank](CapillaryCM/Rank), [Regularity](CapillaryCM/Regularity), [Surface](CapillaryCM/Surface) and [Alexandrov](CapillaryCM/Alexandrov) include adaptations of proofs from the companion library. The source comments record the corresponding modules.

</details>

## Architecture

For $0<\theta<\pi/2$ and $1\leq k<n$, we prescribe the $k$-th elementary symmetric function of the principal radii of curvature. Write $\tau[s]=\bar{\nabla}^2s+s\bar{g}$. In Theorems 1.2 and 1.3, the prescribed function $\phi$ is smooth and positive on $\mathcal C_\theta$ and satisfies $\tau[\phi^{-1/k}]\geq0$.

- [**Theorem 1.2**](CapillaryCM/FirstCases.lean#L30) · If [the datum is horizontally even](CapillaryCM/CapData.lean#L43) and $\bar{\nabla}_\mu\phi^{-1/k}\leq\cot\theta\thinspace \phi^{-1/k}$ on the boundary, there is a unique smooth, strictly convex capillary hypersurface with [horizontally even support function](CapillaryCM/Geometry.lean#L32).
- [**Theorem 1.3**](CapillaryCM/Main.lean#L27) · If [the horizontal moments of the datum vanish](CapillaryCM/CapData.lean#L49) and equality holds in the boundary condition, there is a smooth, strictly convex capillary hypersurface. It is [unique up to horizontal translation](CapillaryCM/FirstCases.lean#L39).
- [**Theorem 1.1, smooth data and acute angle**](CapillaryCM/Statements.lean#L26) · For $k=n$, the argument in §5 proves existence and uniqueness up to horizontal translation for every smooth positive datum with vanishing horizontal moments.

[CapillaryCM.lean](CapillaryCM.lean) imports the proofs in [CapillaryCM.Paper](CapillaryCM/Paper.lean) and the [supplement to Theorem 1.1](CapillaryCM/Minkowski.lean).

## Source Correspondence

The [proof guide](PROOFS.md) covers all 23 numbered items. The [source record](formalization.yaml) gives the page, the lines in `cCM.tex` and the corresponding Lean declarations in the namespace `CapillaryCM`. See [Statements.lean](CapillaryCM/Statements.lean) for [Theorem 1.2](CapillaryCM/Statements.lean#L39) and [Theorem 1.3](CapillaryCM/Statements.lean#L57) with the hypotheses and geometric conclusions written out.

<details>
<summary>§§1–2 · Capillary hypersurfaces in the half-space, pp. 1–6</summary>

- Theorems 1.1–1.3 · [Capillary area measure](CapillaryCM/Round/Area.lean#L50), [the regular case on p. 3](CapillaryCM/Round/RegularArea.lean#L62), [principal radii at the inverse capillary Gauss map](CapillaryCM/Geometry.lean#L25) and [the geometric equation](CapillaryCM/Geometry.lean#L29).
- [Lemma 2.1](CapillaryCM/Round/Inverse.lean#L28) · The Gauss map is a diffeomorphism onto the spherical cap.
- Lemma 2.2 · The [inverse parametrization](CapillaryCM/Round/Inverse.lean#L74), the [Robin condition](CapillaryCM/Round/Inverse.lean#L97) and the [principal radii](CapillaryCM/Round/Radii.lean#L79).
- [Definition 2.3](CapillaryCM/Round/Chart.lean#L35) · Capillary functions. The [integral identity on p. 6](CapillaryCM/Round/HorizontalMoment.lean#L57) implies the [necessary moment conditions](CapillaryCM/Round/HorizontalMoment.lean#L75).
- [Lemma 2.4](CapillaryCM/Round/Chart.lean#L108) · The mixed tangential and conormal components of the Hessian vanish on the boundary.
- [Theorem 2.5](CapillaryCM/Round/Operator.lean#L96) · The gradient of the homogeneous extension parametrizes the hypersurface. The [construction](CapillaryCM/Realization.lean#L51) includes the support function of the base and the embedded boundary.

</details>

<details>
<summary>§3 · The full rank theorem, pp. 6–8</summary>

- [Theorem 3.1](CapillaryCM/Rank/Regularity.lean#L140) · For $0<\theta<\pi/2$, let $s$ be a smooth capillary solution satisfying the hypotheses of the full rank theorem. The [smallest eigenvalue](CapillaryCM/Rank/Eigenvalue.lean#L31) of $\tau^\sharp[s]$ either vanishes identically or is positive everywhere. If $s>0$, only the second alternative is possible.
- [Viscosity inequality](CapillaryCM/Rank/Spherical.lean#L117) · [Strong minimum principle](CapillaryCM/Rank/Minimum.lean#L169) · [(3.1)](CapillaryCM/Rank/Rim.lean#L91) · [First equality in (3.2)](CapillaryCM/Rank/Boundary.lean#L85) · [Second equality in (3.2)](CapillaryCM/Rank/Boundary.lean#L101) · [Comparison on the annulus](CapillaryCM/Rank/Comparison.lean#L38) · [Boundary contradiction](CapillaryCM/Rank/Dichotomy.lean#L84).

</details>

<details>
<summary>§4 · A priori estimates, pp. 8–17</summary>

- [Lemma 4.1](CapillaryCM/Round/Section.lean#L83) and [Lemma 4.2](CapillaryCM/Round/Support.lean#L171) · The inner and outer radii of the base and a bound for the ordinary support function.
- [Lemma 4.3](CapillaryCM/Round/Center.lean#L140) · Existence and uniqueness of the minimizing translation for [the three choices of the integrand](CapillaryCM/Center/Entropy.lean#L16). See also the [first and second variations](CapillaryCM/Round/Entropy.lean#L42).
- [Theorem 4.4](CapillaryCM/Round/WeakBody.lean#L122) · For $0<\theta<\pi/2$ and a smooth positive capillary function $h$ with $\tau[h]\geq0$, we construct the convex body and prove uniqueness of the minimizing translation. See the [Hausdorff limits](CapillaryCM/Round/WeakBody.lean#L55) of the bodies and their bases.
- [Remark 4.5](CapillaryCM/Round/SymmetricBase.lean#L61) · The Steiner point of the reflected body when the base is origin-symmetric.
- [Lemma 4.6](CapillaryCM/Round/Estimates.lean#L89) and [Remark 4.7](CapillaryCM/Round/DerivativeBounds.lean#L30) · The upper bound for the support function, the [two-sided bound after translation](CapillaryCM/Round/Estimates.lean#L102) for $k=n$, and the possible directions of maximum support.
- [Lemma 4.8](CapillaryCM/Round/Gradient.lean#L140), [Lemma 4.9](CapillaryCM/Round/DerivativeBounds.lean#L51) and [Proposition 4.10](CapillaryCM/Round/DerivativeBounds.lean#L79) · Estimates for the gradient, the trace and the higher derivatives.

</details>

<details>
<summary>§5 · Existence and uniqueness, pp. 17–23</summary>

- [Lemma 5.1](CapillaryCM/Round/Height.lean#L50) and [Theorem 5.2](CapillaryCM/Round/Volume.lean#L98) · Lower bounds for the height and the volume. The volume estimate uses the [volume of an oblique cone](CapillaryCM/Cone.lean#L67).
- [Theorem 5.3](CapillaryCM/PathTheorem.lean#L53) · The [minimizing translations](CapillaryCM/PathTheorem.lean#L26) depend continuously on the parameter. The resulting path satisfies the horizontal moment conditions.
- [Lemma 5.4](CapillaryCM/Round/Kernel.lean#L51) · Equality in the [local Aleksandrov–Fenchel inequality](CapillaryCM/Round/LocalInequality.lean#L34) determines the kernel of the [linearized operator](CapillaryCM/Round/FirstVariation.lean#L70).
- The map $\Phi(s)=\sigma_k(\tau^\sharp[s])$ is [locally invertible in the spaces with zero horizontal moments](CapillaryCM/Holder/OnCap.lean#L64) and [in the even spaces](CapillaryCM/Holder/OnCap.lean#L77) at every $s$ with $\tau[s]>0$.
- The continuity method · [The determinant](CapillaryCM/DeterminantPath.lean#L43), [even data](CapillaryCM/Even.lean#L82) and [general data](CapillaryCM/Existence.lean#L48). See [the normalized solvability set](CapillaryCM/Holder/Classes.lean#L40), [the even solvability set](CapillaryCM/Holder/Classes.lean#L45) and the [uniform lower bound for the normalized supports](CapillaryCM/Existence.lean#L27).
- Uniqueness · The [ratios of mixed volumes](CapillaryCM/VolumeSequence.lean#L40), [(5.2)](CapillaryCM/VolumeSequence.lean#L45), the [integral inequality](CapillaryCM/Round/MixedIntegral.lean#L43) and [uniqueness up to translation](CapillaryCM/Round/Equality.lean#L57).

</details>

## Formalization Notes

### Theorem 1.1

In §5 we prove [Theorem 1.1 for smooth data and acute contact angles](CapillaryCM/Statements.lean#L26). For $C^2$ data and $0<\theta\leq\pi/2$, the paper cites [Mei, Wang and Weng](https://doi.org/10.1016/j.aim.2025.110230). The [supplement](CapillaryCM/Minkowski.lean) proves [Theorem 1.1](CapillaryCM/Minkowski/SmoothCase.lean#L81) in this generality. For smooth hypersurfaces the two definitions of the [principal curvatures agree](CapillaryCM/Minkowski/SmoothCase.lean#L46), including multiplicities.

## Build and Verification

With [elan](https://github.com/leanprover/elan) installed, run the following commands at the repository root.

1. `lake exe cache get`
2. `lake build CapillaryCM`
3. `lake env lean Verify.lean`
4. `lake env lean --run Replay.lean`

The [toolchain](lean-toolchain) selects Lean 4.37.0. The [Lake configuration](lakefile.toml) pins the companion project [Capillary L<sub>p</sub>-Christoffel–Minkowski problem](https://github.com/mohammadivaki/capillary-lp-christoffel-minkowski/tree/f17797926fac88e2a7700a87b50fe28fe850b48a). The [manifest](lake-manifest.json) also pins [PaperLib](https://github.com/google-deepmind/formal-papers), [TauCeti](https://github.com/TauCetiProject/TauCeti) and [mathlib](https://github.com/leanprover-community/mathlib4).

[Verify.lean](Verify.lean) checks all 4,238 declaration entries, including 3,505 theorems, in 380 modules. It traces [1,294 dependencies in 69 proofs](Verify.lean#L99-L1482). No proof contains `sorry` or `admit`. There are no custom axioms. The only axiom dependencies are `propext`, `Classical.choice` and `Quot.sound`.

[Replay.lean](Replay.lean) rechecks 4,235 distinct declarations in the Lean kernel. The other three entries are identical repetitions. See the [verification transcript](VERIFICATION.txt) and [checksums](SHA256SUMS).

<details>
<summary>Inspect the theorem statements and axioms in Lean</summary>

```lean
import CapillaryCM
open CapillaryCM

#check theorem_1_2_on_cap
#check theorem_1_3_on_cap
#check smooth_minkowski_on_cap
#check theorem_1_1_on_cap
#check smooth_minkowski_agreement
#check Round.regular_measure_iff
#check capillary_minkowski_measure
#check Round.theorem_3_1
#check Round.theorem_4_4
#check theorem_5_3
#check Round.lemma_5_4
#print axioms theorem_1_2
#print axioms theorem_1_3
```

</details>
