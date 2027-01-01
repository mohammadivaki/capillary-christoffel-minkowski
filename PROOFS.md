# Proofs in Lean for HIS25

The numbering and page references follow Yingxiang Hu, Mohammad N. Ivaki and Julian Scheuer, *Capillary Christoffel–Minkowski problem* <sub>[pdf](cCM.pdf)</sub>. [CapillaryCM.lean](CapillaryCM.lean) imports the proofs. [Statements.lean](CapillaryCM/Statements.lean) gives the hypotheses and conclusions of Theorems 1.2 and 1.3 on the spherical cap.

## §1 · The problem and the main results, pp. 1–5

We write $\tilde{\nu}=\nu-\cos\theta\thinspace E_{n+1}$ and $X=\tilde{\nu}^{-1}$. The capillary support function is $s(\zeta)=\langle X(\zeta),\zeta+\cos\theta\thinspace E_{n+1}\rangle$. For the unit cap it is

$\displaystyle \ell(\zeta)=\sin^2\theta-\cos\theta\langle\zeta,E_{n+1}\rangle.$

The [area formula](CapillaryCM/Round/Area.lean#L50) yields $dm_\theta=\ell/(\mathcal K\circ X)\thinspace d\sigma$, where $d\sigma$ is the $n$-dimensional Hausdorff measure on $\mathcal C_\theta$. If the area measure has density $\ell/f$ with $f>0$ continuous, the two continuous densities agree almost everywhere. In the [stereographic chart](CapillaryCM/Round/Density.lean#L37), the weight is strictly positive. Thus the densities [agree throughout the closed cap](CapillaryCM/Round/Density.lean#L53), and the [curvature equation](CapillaryCM/Round/RegularArea.lean#L62) is $\mathcal K\circ X=f$.

The [prescribed quantity](CapillaryCM/Geometry.lean#L25) is the unnormalized elementary symmetric function of the principal radii at $X(\zeta)$. We write $\tau[s]=\bar{\nabla}^2s+s\bar{g}$.

For $1\leq k<n$ and $0<\theta<\pi/2$, let $\phi$ be smooth and positive, and suppose $\tau[\phi^{-1/k}]\geq0$.

- [Theorem 1.2](CapillaryCM/Statements.lean#L39) assumes horizontal evenness of $\phi$ and $\bar{\nabla}_\mu\phi^{-1/k}\leq\cot\theta\thinspace \phi^{-1/k}$. There is a unique solution with horizontally even support function.
- [Theorem 1.3](CapillaryCM/Statements.lean#L57) assumes equality in the boundary condition and $\int_{\mathcal C_\theta}\phi\zeta_i\thinspace d\sigma=0$ for $1\leq i\leq n$. There is a solution, unique up to horizontal translation.

In each case the unknown hypersurface is a subset of $\mathbb R^{n+1}$. The enclosed convex body and outer unit normal occur in the conclusion. The [definition of a capillary hypersurface](https://github.com/mohammadivaki/capillary-lp-christoffel-minkowski/blob/f17797926fac88e2a7700a87b50fe28fe850b48a/CapillaryLp/LocalSurface.lean) uses local charts, the positive second fundamental form and the contact angle.

## §2 · The cap and its support function, pp. 5–6

[Lemma 2.1](CapillaryCM/Round/Inverse.lean#L28) concerns the ordinary Gauss map. After translation, Lemma 2.2 yields

$\displaystyle X(\zeta)=\bar{\nabla}s(\zeta)+s(\zeta)(\zeta+\cos\theta\thinspace E_{n+1}),\qquad \bar{\nabla}_\mu s=\cot\theta\thinspace s.$

See the [position formula](CapillaryCM/Round/Inverse.lean#L74), the [boundary formula](CapillaryCM/Round/Inverse.lean#L97) and the [eigenvalue formula](CapillaryCM/Round/Radii.lean#L79), including multiplicities. In particular, $\sigma_n(\tau^\sharp[s])=1/(\mathcal K\circ X)$.

**Coordinates.** The [stereographic metric](CapillaryCM/Round/Metric.lean#L58) and [connection](CapillaryCM/Round/Connection.lean#L39) apply for $0<\theta<\pi$. In this chart, $|x|\leq\tan(\theta/2)$. We use the [round tensor](CapillaryCM/Round/Chart.lean#L25) and [outward conormal derivative](CapillaryCM/Round/Chart.lean#L28) also at the boundary. For acute angles the affine coordinates are

$\displaystyle w(x)=\sqrt{1+|x|^2},\qquad \zeta(x)=\frac{(x,1)}{w(x)}-\cos\theta\thinspace E_{n+1},\qquad u(x)=w(x)s(\zeta(x)),\qquad |x|\leq\tan\theta.$

The Robin condition becomes $Du(x)x=u(x)$ on the boundary. The [curvature equation](CapillaryCM/Round/Affine.lean#L59) becomes

$\displaystyle D(D^2u[k],D^2w[n-k])=\binom nk^{-1}\det(D^2w)\thinspace \phi(\zeta(x)),$

where $D$ denotes the mixed discriminant normalized by $D(A[n])=\det A$. See the [change of coordinates for the tensor](CapillaryCM/Round/Operator.lean#L67) and [the conormal derivative](CapillaryCM/Round/Operator.lean#L61).

**Definition 2.3 and Lemma 2.4.** For a [capillary function](CapillaryCM/Round/Chart.lean#L35), differentiating the Robin condition tangentially yields the [vanishing mixed Hessian](CapillaryCM/Round/Chart.lean#L108). The [Codazzi identity](CapillaryCM/Green/Codazzi.lean#L68) implies that the [Newton tensor is divergence free](CapillaryCM/Green/Divergence.lean#L72) in the round metric. The [boundary flux](CapillaryCM/Green/Rim.lean#L52) vanishes for two Robin functions. We first prove the [integral identity](CapillaryCM/Green/Identity.lean#L52) with a smooth approximation and then pass to $C^2$ data. Take one argument to be a [horizontal coordinate function](CapillaryCM/Green/Balance.lean#L38) $\zeta_i$. By [homogeneity](CapillaryCM/Round/HorizontalMoment.lean#L32) and [integration by parts](CapillaryCM/Round/HorizontalMoment.lean#L38), the [two equalities on p. 6](CapillaryCM/Round/HorizontalMoment.lean#L57) are

$\displaystyle \int_{\mathcal C_\theta}\sigma_k(\tau^\sharp[s])\thinspace \zeta_i\thinspace d\sigma=\frac1k\int_{\mathcal C_\theta} L_{s,k}[\zeta_i]\thinspace s\thinspace d\sigma=0,$

where $L_{s,k}[v]=\sigma_k^{pq}\tau[v]_{pq}$. The last equality follows from [the vanishing of the tensor](CapillaryCM/Green/Balance.lean#L49) of $\zeta_i$. This proves the [necessary moment conditions](CapillaryCM/Green/Balance.lean#L78) for the support equation and, by Lemma 2.2, for the [prescribed principal radii](CapillaryCM/Round/HorizontalMoment.lean#L75).

**Theorem 2.5.** We take the [gradient image](CapillaryCM/GradientImage.lean#L45) of the one-homogeneous extension. The support function of the base in direction $a\in\mathbb S^{n-1}$ is $\hat s(\sin\theta\thinspace a+\cos\theta\thinspace E_{n+1})/\sin\theta$. The [boundary construction](CapillaryCM/Realization.lean#L51) proves strict convexity of the base and describes its boundary by the gradient of its support function. With the boundary embedded, the [convexity argument](CapillaryCM/Ghomi.lean#L109) proves the case of [Ghomi’s Theorem 3.5](https://ghomi.math.gatech.edu/Papers/GaussMapAndTopology.pdf) used here. The resulting [capillary hypersurface](CapillaryCM/Round/Operator.lean#L96) has support function $s$.

## §3 · Full rank, pp. 6–8

In [Theorem 3.1](CapillaryCM/Rank/Regularity.lean#L140), let $0<\theta<\pi/2$ and $1\leq k<n$. Suppose $s$ is a smooth capillary function with $\tau[s]\geq0$ and $\sigma_k(\tau^\sharp[s])=\phi>0$. The equation implies [smoothness of the datum](CapillaryCM/Rank/Regularity.lean#L152). We assume $\tau[\phi^{-1/k}]\geq0$ and $\bar{\nabla}_\mu\log\phi\geq-k\cot\theta$.

For the interior viscosity argument, [difference quotients](CapillaryCM/Rank/JetLimit.lean#L35) of the differentiated equation and the [variation of a minimizing direction](CapillaryCM/Rank/Schur.lean#L21) justify the second derivative test. The [viscosity inequality](CapillaryCM/Rank/Spherical.lean#L117) and [strong minimum principle](CapillaryCM/Rank/Minimum.lean#L169) imply that an interior zero of $\lambda_1$ forces $\lambda_1\equiv0$.

1. **Boundary derivatives.** Suppose $\lambda_1>0$ in the interior. By [Lemma 2.4](CapillaryCM/Round/Chart.lean#L108) the [conormal is a principal direction](CapillaryCM/Rank/Boundary.lean#L70) on the boundary. Complete it to an [orthonormal principal frame](CapillaryCM/Rank/Frame.lean#L149). Differentiating the vanishing mixed component and using Codazzi yields [(3.1)](CapillaryCM/Rank/Rim.lean#L91). Put $F=\sigma_k^{1/k}$ and $f=\phi^{1/k}$. Differentiate $F=f$ in the conormal direction. In the [principal frame](CapillaryCM/Rank/Frame.lean#L113), isolate the [conormal term](CapillaryCM/Rank/Boundary.lean#L85) and apply (3.1) to obtain the [second equality in (3.2)](CapillaryCM/Rank/Boundary.lean#L101). By [Euler’s identity](CapillaryCM/Rank/Frame.lean#L132), $\sum_\alpha F^{\alpha\alpha}(\tau_{\alpha\alpha}-\tau_{\mu\mu})=f-\tau_{\mu\mu}\operatorname{tr}(\dot F)$. Substitute this in [(3.2)](CapillaryCM/Rank/Boundary.lean#L117). The condition $\bar{\nabla}_\mu\log\phi\geq-k\cot\theta$ implies the [required sign](CapillaryCM/Rank/Boundary.lean#L188) in a null direction.
2. **Barrier.** Take an interior geodesic ball tangent to the boundary at $p$ and let $r$ be distance from its center. For $w=e^{-\alpha R^2}-e^{-\alpha r^2}$, use the [spherical Hessian of the distance](CapillaryCM/Rank/Distance.lean#L66) and [ellipticity](CapillaryCM/Rank/Ellipticity.lean#L24) on the annulus. The [choice of the parameter](CapillaryCM/Rank/Choice.lean#L45) accounts for the sign of the absolute gradient term. In Lean, `test` is $-w$.
3. **Comparison.** An appropriate $\varepsilon>0$ ensures that $\lambda_1+\varepsilon w$ is positive on the inner sphere. [Comparison](CapillaryCM/Rank/Comparison.lean#L38) yields $\tau+\varepsilon w\bar g\geq0$ on the annulus. We [parallel transport](CapillaryCM/Rank/Parallel.lean#L75) the null vector along the inward unit speed geodesic. The [one-sided derivative](CapillaryCM/Rank/Inward.lean#L71) at $p$ is nonnegative, whereas Step 1 bounds it above by $-2\alpha\varepsilon R e^{-\alpha R^2}<0$.

This proves the [dichotomy](CapillaryCM/Rank/Dichotomy.lean#L116). If $s>0$, then $\bar{\nabla}_\mu s=s\cot\theta>0$ on the boundary. Thus $s$ attains its minimum at an [interior point](CapillaryCM/Rank/SupportMinimum.lean#L37), where $\tau[s]\geq s\bar g>0$. Hence $\lambda_1>0$ throughout the cap.

The [internal extension](CapillaryCM/Rank/Regularity.lean#L128) allows $0<\theta\leq\pi/2$ and $C^2$ functions $s$ and $\phi$. It uses [boundary regularity](CapillaryCM/Rank/Regularity.lean#L106) and the [second derivative test at a minimum](CapillaryCM/Rank/SupportMinimum.lean#L66).

## §4 · A priori estimates, pp. 8–17

### Lemmas 4.1 and 4.2

Let $K=\widehat{\Sigma}$ and $\Omega=K\cap E_{n+1}^{\perp}$. On vectors tangent to $\partial\Omega$, the [second fundamental form of the hypersurface](CapillaryCM/Round/BoundaryCurvature.lean#L65) is $\sin\theta$ times that of the base. Apply the [radius estimate](CapillaryCM/ChouWang.lean#L144) used in [Chou and Wang, Lemma 2.2](https://maths-people.anu.edu.au/~wang/publications/1-Log-Gauss-Flow.pdf). In the proof of this auxiliary estimate we bound the derivative of the contact map along circular arcs. For $n=1$, the base is an interval and we use the [two endpoints](CapillaryCM/Round/Section.lean#L36). This proves [Lemma 4.1](CapillaryCM/Round/Section.lean#L83). For [Lemma 4.2](CapillaryCM/Round/Support.lean#L171), compare the support in an arbitrary direction with that in the boundary direction having the same horizontal component after normalization.

### Lemma 4.3, Theorem 4.4 and Remark 4.5

For $y\in\operatorname{int}\Omega$, the [reflection across the horizontal plane](CapillaryCM/Round/Mirror.lean#L140) implies $s_y>0$, where $s_y(\zeta)=s(\zeta)-\langle\zeta,y\rangle$. We minimize

$\displaystyle \mathcal F(y)=\int_{\mathcal C_\theta}\psi(s_y)\thinspace d\sigma,\qquad \psi(r)=r^2,\quad r^p\ (p<0),\quad\text{or}\quad-\log r.$

The [extension to the boundary](CapillaryCM/Center/Improper.lean#L40) allows the value $+\infty$. The proof subtracts a tangent line from the integrand to obtain a nonnegative remainder. The [decomposition](CapillaryCM/Center/Extension.lean#L52) separates the continuous part of the integral from the possibly singular part.

At $y\in\partial\Omega$, choose the [outer normal](CapillaryCM/Center/Geometry.lean#L172) $b$ with $y-tb$ in the interior for small $t>0$. The support vanishes in the boundary direction with horizontal component $\sin\theta\thinspace b$. If the support in the [opposite direction](CapillaryCM/Center/Geometry.lean#L187) were nonpositive, the two supporting half-spaces would force $K$ into a vertical hyperplane. This contradicts [the positivity of the volume](CapillaryCM/Round/Support.lean#L116). Reflection in $b^\perp$ yields the [strict sign](CapillaryCM/Center/Sign.lean#L55) on a set of positive measure. By the monotone convergence theorem, the [limit of the inward derivative](CapillaryCM/Center/MomentLimit.lean#L70) is negative, possibly $-\infty$. We treat the [singular](CapillaryCM/Center/HalfIntegral.lean#L69) and [regular](CapillaryCM/Center/HalfIntegral.lean#L60) halves of the cap separately when passing to the [boundary value](CapillaryCM/Center/HalfIntegral.lean#L119).

The [minimum is interior](CapillaryCM/Center/Boundary.lean#L37). The [first variation](CapillaryCM/Round/Entropy.lean#L42) yields the horizontal equations. For $a\ne0$, the [second variation](CapillaryCM/Center/Hessian.lean#L43) is

$\displaystyle D^2\mathcal F(y)[a,a]=\int_{\mathcal C_\theta}\psi''(s_y)\langle\zeta,a\rangle^2\thinspace d\sigma>0.$

Thus the [minimizing translation is unique](CapillaryCM/Round/Center.lean#L140).

In [Theorem 4.4](CapillaryCM/Round/WeakBody.lean#L122), let $0<\theta<\pi/2$ and let $h$ be a smooth positive capillary function with $\tau[h]\geq0$. For $s_t=(1-t)\ell+th$ and $0\leq t<1$, we have $\tau[s_t]=(1-t)\bar g+t\tau[h]>0$. We construct the [strictly convex hypersurfaces](CapillaryCM/Round/Approximation.lean#L86) for $t<1$ and prove [Hausdorff convergence](CapillaryCM/Round/WeakBody.lean#L55) of both $K_t$ and $\Omega_t$. The [second identity in (4.1)](CapillaryCM/Round/Limit.lean#L87) implies $0\in\operatorname{int}\Omega_1$. The [positivity in the opposite direction](CapillaryCM/Center/Geometry.lean#L84) now follows from the interior of the base. The reflection argument of Lemma 4.3 applies with any support point in the limiting body. The [internal proof](CapillaryCM/Round/WeakBody.lean#L106) also covers $h\in C^3$ and $0<\theta\leq\pi/2$.

For [Remark 4.5](CapillaryCM/Round/SymmetricBase.lean#L52), the horizontal moments of the reflected body reduce to integrals over the belt between the two caps. If the base is origin-symmetric, the contributions of horizontally opposite points cancel. The vertical moment vanishes by reflection. Thus the [Steiner point is the origin](CapillaryCM/Round/SymmetricBase.lean#L61) in this case.

### Lemmas 4.6–4.9 and Proposition 4.10

Apply [Lemma 4.3](CapillaryCM/Round/Center.lean#L140) with $\psi(r)=r^2$. By (4.2) the unique critical point of the quadratic functional is the origin. Hence the origin lies in the interior of the base and [the support function is positive](CapillaryCM/Round/Center.lean#L158). Integration by parts and the Newton–Maclaurin inequality bound the [integral of the support function](CapillaryCM/SupportUpper.lean#L104). The ordinary support function can be maximal only in a [horizontal direction or in the interior of the cap](CapillaryCM/SupportMaximum.lean#L129). Rotate the horizontal axes as in the manuscript. In the [horizontal case](CapillaryCM/SupportUpper.lean#L37) we integrate over $x_1\geq\sin\theta/2$. In the [interior case](CapillaryCM/SupportUpper.lean#L72) we integrate over $x_1\geq0$ and use $\cos\theta\thinspace \cos\theta_0\geq\cos^2\theta$. The [areas of the two regions](CapillaryCM/SphericalPatch.lean#L72) yield a uniform [upper bound](CapillaryCM/Round/Estimates.lean#L89).

For $k=n$, log-concavity of the mixed volumes yields a [lower bound for volume](CapillaryCM/VolumeLower.lean#L58). From [the width estimate](CapillaryCM/Widths.lean#L94) $V(K)\leq w_-w_+^n$ we obtain a lower bound for $w_-$. The [ball about the centroid](CapillaryCM/Centroid.lean#L115) of radius $w_-/(n+2)$ lies in $K$. Projecting its center onto the base yields an [inscribed cap](CapillaryCM/InscribedCap.lean#L57) and the [two-sided bound after translation](CapillaryCM/Round/Estimates.lean#L102).

For [Lemma 4.8](CapillaryCM/Round/Gradient.lean#L140) maximize $\rho^2=s^2+|\bar{\nabla}s|^2$. At an [interior maximum](CapillaryCM/Round/Gradient.lean#L49) the gradient vanishes. At a boundary maximum, [Lemma 2.4](CapillaryCM/Round/PrincipalFrame.lean#L51) implies that the tangent space to the boundary is invariant under $\tau^\sharp$. Choose an [orthonormal basis of tangential principal directions](CapillaryCM/Round/PrincipalFrame.lean#L63) $e_\alpha$. Since $\lambda_\alpha>0$, the [identity](CapillaryCM/Round/Gradient.lean#L66)

$\displaystyle 0=\bar{\nabla}_{e_\alpha}\rho^2=2\lambda_\alpha\bar{\nabla}_{e_\alpha}s$

implies that [every tangential derivative](CapillaryCM/Round/Gradient.lean#L72) of $s$ vanishes. By the Robin condition, [the gradient has norm](CapillaryCM/Round/Gradient.lean#L88) $|\cot\theta|s$. Thus [at the boundary maximum](CapillaryCM/Round/Gradient.lean#L105) $\rho^2=s^2/\sin^2\theta$.

For $k=1$, [Lemma 4.9](CapillaryCM/Round/DerivativeBounds.lean#L51) follows from [the equation](CapillaryCM/Trace.lean#L132) $\sigma_1=\phi$. For $k\geq2$, use $F=\sigma_k^{1/k}$, $f=\phi^{1/k}$. At an interior maximum of $\sigma_1$, concavity and homogeneity yield

$\displaystyle 0\geq-nf+\bar{\Delta}f+\operatorname{tr}(\dot F)\sigma_1.$

At a boundary maximum, (4.4) and the decomposition of $\sigma_k$ with the conormal eigenvalue separated yield a positive lower bound for $F^{\mu\mu}$. Substitute in (4.5). The [maximum argument](CapillaryCM/Trace.lean#L75) works uniformly along the paths.

For [Proposition 4.10](CapillaryCM/Round/DerivativeBounds.lean#L79), combine the [bounds](CapillaryCM/CapEstimates.lean#L36) for $s$, $|\bar{\nabla}s|$ and $\sigma_1$. By the [position formula in Lemma 2.2](CapillaryCM/CapEstimates.lean#L61) these imply a uniform $C^2$ [estimate in the affine chart](CapillaryCM/CapEstimates.lean#L78). The manuscript cites boundary regularity and the Schauder estimate. Lean proves the needed [Hölder estimate for the Hessian](CapillaryCM/Bounds.lean#L81) by reflection and the Evans–Krylov estimate, followed by [Schauder estimates](CapillaryCM/Higher.lean#L40). The [uniform version](CapillaryCM/Higher.lean#L56) applies to the compact families in §5.

## §5 · Existence and uniqueness, pp. 17–23

### Lemma 5.1 and Theorem 5.2

Suppose the heights tend to zero. A Hausdorff limit then lies in the horizontal plane. The uniform $C^2$ bound implies [differentiability of the support function](CapillaryCM/Round/FlatFace.lean#L59) at $E_{n+1}$. Each point in the [supporting face](CapillaryCM/Round/FlatFace.lean#L77) at $E_{n+1}$ equals the gradient of the support function there. The face is the whole limit. Thus the limit is a [single point](CapillaryCM/Round/FlatFace.lean#L88), necessarily the origin. The support functions tend uniformly to zero. This contradicts the [integral estimate](CapillaryCM/Round/Noncollapse.lean#L68) from the lower bound for $\sigma_k$ and the upper bound for $\sigma_{k-1}$. See [Lemma 5.1](CapillaryCM/Round/Height.lean#L50).

In [Theorem 5.2](CapillaryCM/Round/Volume.lean#L98), the hypothesis on the base implies $R_\Omega\geq c_1/2$. By Lemma 4.1 the inradius has a positive lower bound. Take the convex hull of a [maximal inscribed ball of the base](CapillaryCM/Inball.lean#L23) and a highest point. A [shear fixing the base plane](CapillaryCM/Shear.lean#L46) preserves volume and transforms the oblique cone into a right cone. The [volume formula](CapillaryCM/Cone.lean#L67) and Lemma 5.1 yield the desired lower bound.

### Theorem 5.3

Put $s_t=(1-t)\ell+t\phi^{-1/k}$. For $0\leq t<1$, $\tau[s_t]>0$ and we apply [Theorem 2.5 and Lemma 4.3](CapillaryCM/PathGeometry.lean#L53). At $t=1$, we apply [Theorem 4.4](CapillaryCM/PathGeometry.lean#L64) to $h=\phi^{-1/k}$ with $\tau[h]\geq0$. The [minimizer](CapillaryCM/PathMinimum.lean#L39) $z_t$ corresponds to $\psi(r)=-\log r$ for $k=1$ and $\psi(r)=r^{1-k}$ for $k>1$. The first variation yields the horizontal moment conditions for

$\displaystyle \phi_t(\zeta)=\bigl(s_t(\zeta)-\langle\zeta,z_t\rangle\bigr)^{-k}.$

By [uniqueness of the minimizer and the moment conditions at the endpoints](CapillaryCM/PathCenters.lean#L60), $z_0=z_1=0$. If $t_i\to a$ and $z_{t_i}\to z$, use the [fixed competitor](CapillaryCM/Center/Continuity.lean#L66) $z_a$ to bound the upper limit of the minima. By [Fatou’s lemma](CapillaryCM/Center/Continuity.lean#L40), the lower limit is at least the value at $z$. The [uniqueness argument](CapillaryCM/Center/Continuity.lean#L87) implies $z=z_a$. Thus [the minimizing translation is continuous](CapillaryCM/Center/Continuity.lean#L110).

By Lemma 4.2, the [translations are bounded](CapillaryCM/PathBound.lean#L42). The [translated support](CapillaryCM/PathBound.lean#L31) is positive and continuous on the compact product $[0,1]\times\mathcal C_\theta$. This proves the [two-sided bounds](CapillaryCM/PathBound.lean#L90) in [Theorem 5.3](CapillaryCM/PathTheorem.lean#L53).

### Lemma 5.4 and openness

With $Q$ as in the [permutation formula](CapillaryCM/Round/Discriminant.lean#L30), write $Q_k[v]=Q[v,s[k-1],\ell[n-k]]$. The [linearization](CapillaryCM/Round/FirstVariation.lean#L70) is

$\displaystyle L_{s,k}[v]=k\binom nk Q_k[v].$

If $L_{s,k}[v]=0$, then $\int v Q_k[s]\thinspace d\sigma=\int s Q_k[v]\thinspace d\sigma=0$. We have equality in [the local Aleksandrov–Fenchel inequality (5.1)](CapillaryCM/Round/LocalInequality.lean#L34). Thus $v=as+\langle b,\zeta\rangle$ for a horizontal $b$. Since $Q_k[v]=0$ and $Q_k[s]>0$, we have $a=0$. This proves [Lemma 5.4](CapillaryCM/Round/Kernel.lean#L51).

<details>
<summary>The cited local inequality for all contact angles</summary>

For $0<\theta<\pi$, we use the [stereographic expression](CapillaryCM/Alexandrov/Coordinates.lean#L41) for $J(u,v)=\int u Q_k[v]\thinspace d\sigma$. Green’s identity implies $J(u,v)=J(v,u)$. The inequality and equality criterion in (5.1) are the case of [Mei, Wang, Weng and Xia, Theorem 3.2, (3.1)](https://arxiv.org/pdf/2408.13655#page=14) with $k-1$ copies of $s$ and $n-k$ copies of $\ell$.

Here is the proof of this auxiliary result in Lean. Suppose $n\geq2$. For $k<n$, take $b=\ell$. For $k=n$, take a [positive horizontal translate](CapillaryCM/Alexandrov/Positive.lean#L61) of $s$. Differentiating [Green’s identity](CapillaryCM/Alexandrov/Green.lean#L27) in one of the repeated arguments yields the [integral identity](CapillaryCM/Alexandrov/Reference.lean#L44) with two free entries. The [matrix Aleksandrov–Fenchel inequality](CapillaryCM/Alexandrov/Mixed.lean#L67) then implies

$\displaystyle J(u,u)\leq\int_{\mathcal C_\theta}\frac{b\thinspace Q_k[u]^2}{Q_k[b]}\thinspace d\sigma.$

If $Q_k[u]=0$, the [matrix equality case](CapillaryCM/Alexandrov/Comparison.lean#L57) implies $\tau[u]=0$. Hence $u$ is [horizontal and linear](CapillaryCM/Alexandrov/Translations.lean#L28).

Put $F=Q_k[b]/b$. For $J(b,v)=0$, we [solve](CapillaryCM/Alexandrov/Path.lean#L92) $Q_k[u]=F(u+v)$. By the [identity for the quotient](CapillaryCM/Alexandrov/Energy.lean#L46) $(u+v)/b$ and the preceding inequality,

$\displaystyle 0\leq\int_{\mathcal C_\theta}F(u+v)^2\thinspace d\sigma-J(u+v,u+v)=J(u,u)-\int_{\mathcal C_\theta}F(u+v)^2\thinspace d\sigma-J(v,v)\leq-J(v,v).$

Equality implies $u+v=cb$ and $Q_k[v]=0$. We [replace the positive direction](CapillaryCM/Alexandrov/Index.lean#L41) $b$ by $s$ and apply the result to $v-J(v,s)s/J(s,s)$. This proves (5.1). For $n=1$, the [one-dimensional integration by parts](CapillaryCM/Alexandrov/IntervalFlux.lean#L65) applies to functions vanishing at the pole. For acute angles the [mixed volume proof](CapillaryCM/Round/LocalAF.lean#L90) also applies.

</details>

Fix $m\geq0$ and $0<\alpha<1$. The [domain](CapillaryCM/Holder/Classes.lean#L70) consists of $C^{m+2,\alpha}$ functions satisfying the Robin condition. The [target](CapillaryCM/Holder/Classes.lean#L73) has regularity $C^{m,\alpha}$. We impose either vanishing horizontal moments or horizontal evenness on both spaces. These are precisely the functions represented in the two Banach spaces in Lean. Every function on the cap has a [unique representative](CapillaryCM/Holder/Domain.lean#L37) in the corresponding space. This representative is independent of the extension off the cap.

In the affine chart $\zeta=\zeta(x)$, let $w(x)=\sqrt{1+|x|^2}$. The unknown is $u(x)=w(x)s(\zeta(x))$. The [right-hand side](CapillaryCM/Holder/Range.lean#L36) of the mixed Hessian equation is

$\displaystyle \binom nk^{-1}\det(D^2w(x))\thinspace \phi(\zeta(x)).$

With these factors, the [first moment condition on the support](CapillaryCM/Holder/MomentSpaces.lean#L28) and the [first moment condition on the datum](CapillaryCM/Holder/MomentSpaces.lean#L43) are the two integrals on the cap in §5. In both cases the [transformation](CapillaryCM/Holder/Phi.lean#L33) is $\Phi(s)=\sigma_k(\tau^\sharp[s])$. The [Fréchet derivative](CapillaryCM/Holder/Phi.lean#L81) acts pointwise by $L_{s,k}$.

- **Zero horizontal moments.** The [curvature map](CapillaryCM/SignedRange.lean#L34) takes values in $B_2$ on the whole Robin space. By [self-adjointness](CapillaryCM/Round/Adjoint.lean#L58), the range of $L_{s,k}$ is [orthogonal to the horizontal functions](CapillaryCM/Round/Adjoint.lean#L70). To prove [the converse](CapillaryCM/Full/Restricted.lean#L83), we solve an auxiliary linear equation. Its finite rank term is the horizontal linear form with the [first moments](CapillaryCM/MomentOperator.lean#L24) of the unknown as coefficients. We prove [invertibility](CapillaryCM/Full/Isomorphism.lean#L49) by starting with the [polynomial Robin problem](CapillaryCM/PolynomialRobin.lean#L165) and using linear continuation. For data in $B_2$, testing against the horizontal functions forces the added term to vanish. Thus the solution belongs to $B_1$. Lemma 5.4 yields [injectivity on that space](CapillaryCM/Full/Restricted.lean#L42).
- **Even functions.** A horizontal linear function that is even must vanish. This proves [injectivity on the even subspace](CapillaryCM/EvenInverse.lean#L23). The linear Robin estimates imply surjectivity.

[Linear Schauder regularity](CapillaryCM/Holder/Linear.lean#L48) proves that the inverse maps data of order $m$ to solutions of order $m+2$. We apply the inverse function theorem on the [subspaces with zero horizontal moments](CapillaryCM/Holder/Moment.lean#L36) and on the [even subspaces](CapillaryCM/Holder/Even.lean#L46). Thus $\Phi$ is locally invertible at every $s$ with $\tau[s]>0$, both for [zero moments](CapillaryCM/Holder/OnCap.lean#L64) and for [even functions](CapillaryCM/Holder/OnCap.lean#L77). The [linearized problem](CapillaryCM/Holder/OnCap.lean#L51) has a unique solution in $B_1$ for each datum in $B_2$. The right-hand sides are [continuous in the target norm](CapillaryCM/Holder/Family.lean#L59). For the path of Theorem 5.3 we work with the [graph of the translations](CapillaryCM/ContinuationPath.lean#L44) in the parameter space. Only continuity of $t\mapsto z_t$ is needed.

### Closedness and the three paths

The [set of normalized solutions](CapillaryCM/Holder/Classes.lean#L40) $\mathcal A_k$ and the [set of even solutions](CapillaryCM/Holder/Classes.lean#L45) $S$ are subsets of $[0,1]$. [Proposition 4.10 and compactness](CapillaryCM/Compactness.lean#L101) yield a limiting solution with $s\geq0$ and $\tau[s]\geq0$. For $k<n$, let $K_i=\widehat{\Sigma}_i$ and suppose $K_i\to K$ in Hausdorff distance. Since $s_{\Sigma_i}(\zeta)=\hat{s}_{K_i}(\zeta+\cos\theta\thinspace E_{n+1})$, [uniform convergence](CapillaryCM/LimitSupport.lean#L41) implies the [support identity for the limit](CapillaryCM/LimitSupport.lean#L63)

$\displaystyle s(\zeta)=\hat{s}_{K}(\zeta+\cos\theta\thinspace E_{n+1}),\qquad \zeta\in\mathcal C_\theta.$

1. For $k=n$, use [linear interpolation](CapillaryCM/DeterminantPath.lean#L32) $\phi_t=1-t+t\phi$. The [positive determinant](CapillaryCM/LimitEquation.lean#L80) implies strict convexity at the limit. This proves the [smooth acute case of Theorem 1.1](CapillaryCM/FirstCases.lean#L68).
2. In [Theorem 1.2](CapillaryCM/FirstCases.lean#L30), use the [even path](CapillaryCM/Even.lean#L57) $\phi_t=(1-t+t\phi^{-1/k})^{-k}$. The [initial cap](CapillaryCM/Even.lean#L24) has support $\binom nk^{-1/k}\ell$. By Lemma 5.1, the limiting body has a point of positive height. There is a [boundary direction of positive support](CapillaryCM/LimitBody.lean#L28). Theorem 5.2 then implies [positive limiting volume](CapillaryCM/LimitBody.lean#L46). By [evenness](CapillaryCM/Compactness.lean#L70), $s>0$. The [limiting support function is smooth](CapillaryCM/LimitEquation.lean#L47). By [Theorem 3.1](CapillaryCM/Rank/Regularity.lean#L140), $\tau[s]>0$. This proves [closedness](CapillaryCM/EvenClosed.lean#L45). Thus [the even solvability set is the whole interval](CapillaryCM/EvenClosed.lean#L64).
3. For [Theorem 1.3](CapillaryCM/Main.lean#L27), Theorem 1.2 yields the [initial solution for the datum](CapillaryCM/ModelDatum.lean#L44) $\ell^{-k}$. Use the path of Theorem 5.3. Positive limiting volume permits a [horizontal translation](CapillaryCM/Compactness.lean#L55) with positive support. Choose $z$ in the interior of the base with a point $(z,t)\in K$ of positive height. Since $(0,t)\in K-z$, the [translated support](CapillaryCM/LimitShift.lean#L43) is at least $t\cos\theta>0$. The [equation is unchanged](CapillaryCM/LimitEquation.lean#L86). Apply [Theorem 3.1](CapillaryCM/Rank/Regularity.lean#L140) to the smooth translated support and [undo the translation](CapillaryCM/LimitEquation.lean#L112). The original limit has vanishing horizontal moments. This proves [closedness](CapillaryCM/Closed.lean#L49). Consequently, [the normalized solvability set is the whole interval](CapillaryCM/Open.lean#L107). We obtain [the prescribed datum at the endpoint](CapillaryCM/Existence.lean#L48).

The [even supports](CapillaryCM/EvenClosed.lean#L26) and the [supports with zero horizontal moments](CapillaryCM/Closed.lean#L28) converge in $C^2$ along a subsequence. For $k<n$, the enclosed bodies converge in Hausdorff distance along the same subsequence.

The [solutions along the path of Theorem 5.3](CapillaryCM/Existence.lean#L27) with normalization (4.2) have a [common positive lower bound for their support functions](CapillaryCM/UniformSupport.lean#L64). Indeed, if the minima of a sequence of such supports tend to zero, pass to a subsequence along which the parameters converge. By closedness the supports converge uniformly along a further subsequence to a normalized solution. Its minimum is positive by Lemma 4.3, a contradiction.

### Uniqueness

Let $K_1$ and $K_2$ be the bodies with capillary support functions $s_1$ and $s_2$. With the [mixed volumes](CapillaryCM/VolumeSequence.lean#L25) in the order used on p. 22, set

$\displaystyle a_i=V(K_2[k+1-i],K_1[i],\widehat{\mathcal C}_\theta[n-k]),\qquad 0\leq i\leq k+1.$

By the Aleksandrov–Fenchel inequality the [successive ratios](CapillaryCM/VolumeSequence.lean#L40) satisfy

$\displaystyle \frac{a_1}{a_0}\geq\frac{a_2}{a_1}\geq\cdots\geq\frac{a_{k+1}}{a_k}.$

[Equality in any one of these inequalities](CapillaryCM/RatioEquality.lean#L65) holds if and only if $K_2=cK_1+p$ with $c>0$ and $p$ horizontal. The [product](CapillaryCM/LogConcavity.lean#L41) of the first $k$ ratios is at least $(a_{k+1}/a_k)^k$. Equivalently, as in [(5.2)](CapillaryCM/VolumeSequence.lean#L45),

$\displaystyle \left(\frac{a_k}{a_0}\right)^{1/k}\geq\left(\frac{a_{k+1}}{a_0}\right)^{1/(k+1)}.$

If equality holds in (5.2), the [last two ratios coincide](CapillaryCM/LogConcavity.lean#L51). Conversely, if the bodies differ by a dilation and a horizontal translation, [all the ratios agree](CapillaryCM/LogConcavity.lean#L66).

Write $I(s,v)=\int_{\mathcal C_\theta}v\thinspace \sigma_k(\tau^\sharp[s])\thinspace d\sigma$. By the [mixed volume formula](CapillaryCM/GlobalAF.lean#L19), the [integral form of (5.2)](CapillaryCM/GlobalAF.lean#L50) is

$\displaystyle I(s_1,s_2)\geq I(s_1,s_1)^{k/(k+1)}\thinspace I(s_2,s_2)^{1/(k+1)}.$

When the prescribed functions agree, interchange $s_1$ and $s_2$ to obtain [equality](CapillaryCM/Round/Equality.lean#L39). By the [equality case](CapillaryCM/Round/MixedIntegral.lean#L43), the bodies agree up to a dilation and a horizontal translation. The equation forces the [dilation factor](CapillaryCM/Uniqueness.lean#L17) to be one. The [difference of the supports](CapillaryCM/Round/Equality.lean#L57) is horizontal and linear. It [vanishes in the even class](CapillaryCM/Comparison.lean#L56).

## Supplement · Theorem 1.1, p. 3

For the full range of [Theorem 1.1](CapillaryCM/Minkowski/Theorem.lean#L32), the manuscript refers to [Mei, Wang and Weng](https://doi.org/10.1016/j.aim.2025.110230). The following argument is additional to §5.

We [approximate the datum](CapillaryCM/Minkowski/Angles.lean#L79) by smooth positive functions with the [horizontal moments corrected](CapillaryCM/Minkowski/Projection.lean#L90). We solve the [acute problems](CapillaryCM/Minkowski/Angles.lean#L37) by the proof in §5. To include the right angle, we use [a trace estimate uniform in the angle](CapillaryCM/Minkowski/Trace.lean#L74) and [Hölder estimates on a fixed disk](CapillaryCM/Minkowski/UniformHolder.lean#L62). The [limit](CapillaryCM/Minkowski/Compactness.lean#L79) solves the required determinant equation. The [reconstruction](CapillaryCM/Surface/Reconstruction.lean#L22) has [local charts of class](CapillaryCM/Surface/ImageChart.lean#L103) $C^{3,\alpha}$ up to the boundary.

For [uniqueness](CapillaryCM/Minkowski/Uniqueness.lean#L47), extend the [mixed integral inequality](CapillaryCM/Minkowski/AngleLimit.lean#L24) to the right angle by a limit from acute angles. Apply it in both orders. Integration by parts and the [matrix equality argument](CapillaryCM/Minkowski/Comparison.lean#L64) imply that the two curvature tensors coincide. Their [inverse Gauss parametrizations](CapillaryCM/Minkowski/Uniqueness.lean#L32) differ by a constant horizontal vector. The uniqueness proof applies to [hypersurfaces with local parametrizations and outer normal of class](CapillaryCM/Minkowski/Existence.lean#L26) $C^2$, which include the $C^{3,\alpha}$ solutions.

The [geometric formulation](CapillaryCM/Minkowski/SmoothCase.lean#L81) uses the principal curvatures in a chart of finite regularity. At a smooth point, the matrices of the shape operator in either class of charts are conjugate to its matrix in inverse Gauss coordinates. Their [principal curvatures](CapillaryCM/Minkowski/SmoothCase.lean#L46), counted with multiplicity, and their [Gauss–Kronecker curvatures](CapillaryCM/Minkowski/SmoothCase.lean#L59) agree. Hence for smooth data and acute angle, the solution constructed in §5 is [unique up to horizontal translation in the larger class](CapillaryCM/Minkowski/SmoothCase.lean#L73).

The [area formula](CapillaryCM/Minkowski/Area.lean#L61) also holds at this regularity. For $f>0$ of class $C^2$, put $\phi=1/f$. By the [density formula](CapillaryCM/Minkowski/Area.lean#L103) and the moment identity of §2, the measure $(\ell/f)\thinspace d\sigma$ is the capillary area measure of such a hypersurface [if and only if](CapillaryCM/Minkowski/Measure.lean#L64) $\int_{\mathcal C_\theta}\zeta_i/f\thinspace d\sigma=0$ for every horizontal coordinate. Theorem 1.1 proves sufficiency and uniqueness up to horizontal translation.
