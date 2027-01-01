import CapillaryCM.FirstCases
import CapillaryCM.Minkowski.Theorem

/-! # The two formulations of the capillary Minkowski problem

On a smooth capillary hypersurface, the shape operator computed in a
finite chart has the same characteristic polynomial as in a smooth chart.
Consequently the solutions of §5 also solve the problem in Theorem 1.1.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open CapillaryLp.Wide
open scoped Matrix.Norms.Elementwise

variable {θ : ℝ} {Γ Λ : Set (E (n+1))} {K : Solid (n+1)}
    {ν : E (n+1) → E (n+1)} {Φ σ : E (n+1) → ℝ} {φ : E n → ℝ}
    {q : E (n+1)} {z : E n}

open scoped NNReal

namespace Surface

/-- Lower the differentiability of a local parametrization, leaving its
coordinate map and its normal field unchanged. -/
def restrictChart (C : SurfaceChart Γ ν q) : FiniteChart Γ ν q :=
  ⟨C.center,C.X,C.Y,C.N,C.base,C.coord,C.normal,
    C.smoothX.of_le (by simp),C.smoothY.of_le (by simp),C.smoothN.of_le (by simp),
    C.left,C.right,C.cut,C.tangent,C.tangentN,C.second⟩

theorem finite_of_smooth (h : CapillarySurface θ Γ K ν) : FiniteSurface θ Γ K ν :=
  ⟨h.compact,h.connected,h.contact,h.interior,h.upper,h.boundary,h.unit,
    h.outward,h.angle,fun p hp => (h.charts p hp).map restrictChart⟩

/-- Both definitions count the principal curvatures with multiplicity.
The two choices of local coordinates need not agree. -/
theorem curvatures_eq (hθ : Angle θ) (h : CapillarySurface θ Γ K ν) (hq : q ∈ Γ) :
    curvatures Γ ν q = principalCurvatures Γ ν q := by
  obtain ⟨Y,hY⟩ := parametrization (finite_of_smooth h) hθ
  obtain ⟨x,hx,rfl⟩ := hY.surface.surjOn hq
  have hh : ∃ κ, ∃ C : SurfaceChart Γ ν (Y x), ∃ L, C.IsShape L ∧ L.charpoly.roots = κ := by
    obtain ⟨C⟩ := h.charts _ (hY.surface.mapsTo hx)
    obtain ⟨B,hB⟩ := hY.shape_chart hx (restrictChart C)
    exact ⟨_,C,_,hB,rfl⟩
  obtain ⟨C,L,hL,hκ⟩ := Classical.epsilon_spec hh
  have hL' : (restrictChart C).IsShape L := hL
  obtain ⟨B,hB⟩ := hY.shape_chart hx (restrictChart C)
  rw [hY.principal_roots hx,principalCurvatures,← hκ,hL'.unique hB,LinearEquiv.charpoly_conj]

theorem gauss_eq (hθ : Angle θ) (h : CapillarySurface θ Γ K ν) (hq : q ∈ Γ) :
    gauss Γ ν q = gaussCurvature Γ ν q := by
  rw [gauss,gaussCurvature,curvatures_eq hθ h hq]

end Surface

theorem MinkowskiSolution.to_finite (h : MinkowskiSolution θ Φ Γ) (hθ : Angle θ) :
    Minkowski.Realization θ Φ Γ := by
  obtain ⟨K,ν,hs,he⟩ := h
  refine ⟨K,ν,Surface.finite_of_smooth hs,fun q hq => ?_⟩
  rw [Surface.gauss_eq hθ hs (inverse_right hs hθ hq).1,he _ hq]

/-- For smooth data and acute angle the construction in §5 and the one
for Theorem 1.1 yield the same hypersurface up to horizontal translation. -/
theorem smooth_minkowski_agreement (hθ : Acute θ) (hn : 0 < n)
    (h : RegularData θ Φ) (hb : BalancedOnCap θ Φ) :
    ∃ Γ, MinkowskiSolution θ Φ Γ ∧ ∀ Λ, Minkowski.Realization θ Φ Λ →
      ∃ a ∈ ground n, Λ = (fun p => p+a) '' Γ := by
  obtain ⟨Γ,hΓ,_⟩ := smooth_minkowski hθ hn h hb
  exact ⟨Γ,hΓ,fun _ => Minkowski.uniqueness ⟨hθ.1,hθ.2.le⟩ hn (hΓ.to_finite (of_acute hθ))⟩

/-- Theorem 1.1 with the moment integrals and both curvature equations written out. -/
theorem theorem_1_1_on_cap (h₀ : 0 < θ) (h₁ : θ ≤ Real.pi / 2) (hn : 0 < n)
    (hs : ContDiffOn ℝ 2 Φ (unitCap n θ)) (hp : ∀ q ∈ unitCap n θ, 0 < Φ q)
    (hm : ∀ i : Fin n, (∫ q in unitCap n θ, ⟪q,horizontal (e i)⟫ * Φ q ∂μHE[n]) = 0) :
    ∃ α : ℝ≥0, 0 < α ∧ α < 1 ∧ ∃ Γ K ν, Surface.FiniteSurface θ Γ K ν ∧
      Surface.Cubic α Γ ν ∧
      (∀ q ∈ unitCap n θ, 1 / Surface.gauss Γ ν (inverseNormal θ Γ ν q) = Φ q) ∧
      ∀ Λ K ν, Surface.FiniteSurface θ Λ K ν →
        (∀ q ∈ unitCap n θ, 1 / Surface.gauss Λ ν (inverseNormal θ Λ ν q) = Φ q) →
        ∃ a ∈ ground n, Λ = (fun p => p+a) '' Γ := by
  obtain ⟨α,hα,hα',Γ,K,ν,hΓ,hc,he,hu⟩ := theorem_1_1 ⟨h₀,h₁⟩ hn hs hp hm
  exact ⟨α,hα,hα',Γ,K,ν,hΓ,hc,he,fun Λ K ν hΛ h' => hu Λ ⟨K,ν,hΛ,h'⟩⟩

end CapillaryCM
