import CapillaryCM.Minkowski.Area
import CapillaryCM.Minkowski.Theorem
import CapillaryCM.Round.HorizontalMoment

/-! # The regular capillary Minkowski problem in terms of measures

The moment computation of §2 proves necessity. For sufficiency, apply
Theorem 1.1 to the reciprocal of the prescribed Gauss curvature.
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

theorem Minkowski.Realization.balanced (h : Minkowski.Realization θ Φ Γ)
    (hθ : Angle θ) (hn : 0 < n) : BalancedOnCap θ Φ := by
  obtain ⟨u,_,hu,_⟩ := h.support hθ
  obtain ⟨σ,he,hσ⟩ := Round.capillary_of_robin hθ hu.reg hu.robin
  intro i
  obtain ⟨h₁,h₂⟩ := Round.horizontal_moment_identity hθ hn le_rfl hσ (e i)
  refine Eq.trans ?_ (h₁.trans h₂)
  refine setIntegral_congr_fun (unitCap_compact n hθ).measurableSet fun q hq => ?_
  obtain ⟨x,hx,rfl⟩ := (model_bijective n hθ).surjOn hq
  rw [he.sigma hθ hu.reg hx le_rfl,Round.scaled_zero,md_top,Nat.choose_self,
    Nat.cast_one,one_mul,hu.equation x hx,mul_comm]

/-- The area measure with density ℓ Φ occurs precisely when the horizontal
moments of Φ vanish. Uniqueness is up to horizontal translation. -/
theorem regular_area_iff (hθ : Round.Nonobtuse θ) (hn : 0 < n)
    (hc : ContDiffOn ℝ 2 Φ (unitCap n θ)) (hp : ∀ q ∈ unitCap n θ, 0 < Φ q) :
    BalancedOnCap θ Φ ↔
      ∃ α : ℝ≥0, 0 < α ∧ α < 1 ∧ ∃ Γ K ν, Surface.FiniteSurface θ Γ K ν ∧
        Surface.Cubic α Γ ν ∧ Round.HasDensity θ Γ ν Φ ∧
        ∀ Λ K ν, Surface.FiniteSurface θ Λ K ν → Round.HasDensity θ Λ ν Φ →
          ∃ a ∈ ground n, Λ = (fun p => p+a) '' Γ := by
  have he := hc.continuousOn
  constructor
  · intro hm
    obtain ⟨α,hα,hα',Γ,K,ν,hΓ,h₃,hg,hu⟩ := theorem_1_1 hθ hn hc hp hm
    refine ⟨α,hα,hα',Γ,K,ν,hΓ,h₃,(Surface.density_iff hθ.angle hΓ he).mpr hg,?_⟩
    exact fun Λ K ν hΛ hd => hu Λ ⟨K,ν,hΛ,(Surface.density_iff hθ.angle hΛ he).mp hd⟩
  rintro ⟨_,_,_,Γ,K,ν,hΓ,_,hd,_⟩
  have hr : Minkowski.Realization θ Φ Γ :=
    ⟨K,ν,hΓ,(Surface.density_iff hθ.angle hΓ he).mp hd⟩
  exact hr.balanced hθ.angle hn

/-- The formulation on p. 3 with density ℓ/f and f positive of class C². -/
theorem capillary_minkowski_measure (hθ : Round.Nonobtuse θ) (hn : 0 < n)
    (hc : ContDiffOn ℝ 2 Φ (unitCap n θ)) (hp : ∀ q ∈ unitCap n θ, 0 < Φ q) :
    (∀ i : Fin n, (∫ q in unitCap n θ, ⟪q,horizontal (e i)⟫ / Φ q ∂μHE[n]) = 0) ↔
    ∃ α : ℝ≥0, 0 < α ∧ α < 1 ∧ ∃ Γ K ν, Surface.FiniteSurface θ Γ K ν ∧
      Surface.Cubic α Γ ν ∧
      (∀ W : Set (E (n+1)), MeasurableSet W → Round.areaOn θ Γ ν W =
        ∫ q in unitCap n θ ∩ W, Wide.weight θ q / Φ q ∂μHE[n]) ∧
      ∀ Λ K ν, Surface.FiniteSurface θ Λ K ν →
        (∀ W : Set (E (n+1)), MeasurableSet W → Round.areaOn θ Λ ν W =
          ∫ q in unitCap n θ ∩ W, Wide.weight θ q / Φ q ∂μHE[n]) →
        ∃ a ∈ ground n, Λ = (fun p => p+a) '' Γ := by
  have hi : ContDiffOn ℝ 2 (fun q => (Φ q)⁻¹) (unitCap n θ) :=
    hc.inv (fun _ hq => (hp _ hq).ne')
  simpa only [BalancedOnCap,capIntegral,Round.HasDensity,div_eq_mul_inv] using
    regular_area_iff hθ hn hi (fun _ hq => inv_pos.mpr (hp _ hq))

end CapillaryCM
