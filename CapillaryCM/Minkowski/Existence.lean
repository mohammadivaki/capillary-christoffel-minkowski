import CapillaryCM.Surface.Reconstruction
import CapillaryCM.Minkowski.Translation

/-! # Existence and the support equation for any other solution
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal Matrix.Norms.Elementwise

namespace CapillaryCM.Minkowski

open CapillaryLp CapillaryLp.Wide

variable {n : ℕ} {R θ : ℝ} {Γ Λ : Set (E (n+1))} {K : Solid (n+1)}
    {ν : E (n+1) → E (n+1)} {Φ σ : E (n+1) → ℝ} {u v : E n → ℝ}
    {x y : E n} {Y Z : E n → E (n+1)} {F G : E n → E n}
    {q d e₀ a b z : E (n+1)} {r t : ℝ} {α : ℝ≥0}


open CapillaryCM.Round CapillaryCM.Surface

def Satisfies (θ : ℝ) (Φ : E (n+1) → ℝ) (Γ : Set (E (n+1))) (ν : E (n+1) → E (n+1)) : Prop :=
  ∀ q ∈ unitCap n θ, 1 / gauss Γ ν (inverseNormal θ Γ ν q) = Φ q

def Realization (θ : ℝ) (Φ : E (n+1) → ℝ) (Γ : Set (E (n+1))) : Prop :=
  ∃ K ν, FiniteSurface θ Γ K ν ∧ Satisfies θ Φ Γ ν

theorem existence (hθ : Nonobtuse θ) (hn : 0 < n)
    (hΦ : ContDiffOn ℝ 2 Φ (unitCap n θ)) (hp : ∀ q ∈ unitCap n θ, 0 < Φ q)
    (hb : BalancedOnCap θ Φ) :
    ∃ Γ K ν, FiniteSurface θ Γ K ν ∧ Cubic (Regularity.exponent n) Γ ν ∧ Satisfies θ Φ Γ ν := by
  obtain ⟨u,h,hp',hu,hc⟩ := positive_support hθ hn hΦ hp hb
  have hc' := h.toStrictSupport.cubic (radius_pos hθ.angle) hθ.radius_le
    (Regularity.exponent_pos n) (Regularity.exponent_lt hn).le hu hc
  have hs := h.toStrictSupport.reconstruct hθ hn hp' hu
  have hy := h.toStrictSupport.patch hθ hu hs
  refine ⟨_,_,_,hs,hc',fun q hq => ?_⟩
  obtain ⟨x,hx,rfl⟩ := (model_bijective n hθ.angle).surjOn hq
  rw [hy.at_point hs hθ.angle hx,hy.curvature h.reg (fun _ _ => rfl) hx,h.equation _ hx]

theorem Realization.support (h : Realization θ Φ Γ) (hθ : Angle θ) :
    ∃ u, ContDiff ℝ 2 u ∧ Prescribed θ Φ u ∧ Γ = Round.contact u '' disk n (radius θ) := by
  obtain ⟨K,ν,hs,he⟩ := h
  obtain ⟨Y,hy⟩ := Surface.parametrization hs hθ
  have ht := hy.strict hs hθ
  refine ⟨chartSupport Y,hy.support_reg,⟨ht,fun x hx => ?_⟩,
    hy.surface.image_eq.symm.trans (image_congr hy.positions.symm)⟩
  have hh := he _ ((model_bijective n hθ).mapsTo hx)
  rwa [hy.at_point hs hθ hx,hy.curvature ht.reg hy.positions hx] at hh

end CapillaryCM.Minkowski
