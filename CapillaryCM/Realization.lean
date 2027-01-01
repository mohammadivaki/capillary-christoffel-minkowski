import CapillaryCM.Geometry

/-! # Theorem 2.5. Reconstruction from a capillary function -/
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

structure SmoothCapillary (θ : ℝ) (σ : E (n+1) → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ σ (unitCap n θ)
  robin : ∀ q ∈ unitCap n θ ∩ ground n, capConormal θ σ q = Real.cot θ * σ q

theorem SmoothCapillary.lift (hs : SmoothCapillary θ σ) (hθ : Acute θ)
    (hp : ∀ q ∈ unitCap n θ, ∀ a ≠ (0 : E n), 0 < capTau θ σ q a a) :
    ∃ u, Smooth (Real.tan θ) u ∧ Cap (Real.tan θ) u ∧
      EqOn (support u) (Wide.pull θ σ) (disk n (Real.tan θ)) := by
  obtain ⟨s,hs',he⟩ := extend_pull hθ hs.smooth
  have hm := (zeta_bijective n hθ).mapsTo
  have hc : Smooth (Real.tan θ) (CapillaryLp.lift s) :=
    fun x hx => w_smooth.contDiffAt.mul (hs' x hx)
  refine ⟨CapillaryLp.lift s,hc,⟨hc.reg,?_,?_⟩,?_⟩
  · intro x hx a ha
    have hh := hp _ (hm hx) a ha
    rw [capTau_zeta hθ hx hs'.reg he,tau_eq (hs'.reg x hx)] at hh
    exact (div_pos_iff_of_pos_right (w_pos x)).mp hh
  · intro x hx
    have hh := mem_disk.mpr hx.le
    have hd := hs.robin _ ⟨hm hh,(zeta_ground hθ).mpr hx⟩
    rw [capConormal_zeta hθ hh (hs'.reg.diff hh) he,
      show Real.cot θ = (Real.tan θ)⁻¹ by
        rw [Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,inv_div],
      ← show s x = σ (zeta (Real.tan θ) x) from he hh,mu_iff hθ.tan_pos (hs'.reg.diff hh)] at hd
    exact hd
  intro x hx
  rw [support,CapillaryLp.lift,mul_div_cancel_left₀ _ (w_pos x).ne',he hx]

theorem construction (hn : 0 < n) (hθ : Acute θ) (hs : SmoothCapillary θ σ)
    (hp : ∀ q ∈ unitCap n θ, ∀ a ≠ (0 : E n), 0 < capTau θ σ q a a) :
    ∃ H : E (n+1) → ℝ,
      (∀ r : ℝ, 0 < r → ∀ p, H (r • p) = r * H p) ∧
      (∀ p ∈ directions n θ, ContDiffAt ℝ ∞ H p ∧ H p = σ (p - Real.cos θ • vertical n)) ∧
      ∃ (K : Solid (n+1)) (ν : E (n+1) → E (n+1)),
        CapillarySurface θ (gradient H '' directions n θ) K ν ∧
        EqOn (capSupport θ (gradient H '' directions n θ) ν) σ (unitCap n θ) ∧
        ∃ (h : E n → ℝ) (Ω : Set (E n)),
          IsCompact Ω ∧ StrictConvex ℝ Ω ∧ (interior Ω).Nonempty ∧
          (∀ x : E n, ‖x‖ = 1 →
            h x = σ (Real.sin θ • horizontal x) / Real.sin θ ∧
            IsGreatest ((fun p => ⟪p,x⟫) '' Ω) (h x)) ∧
          IsEmbedding (fun x : sphere (0:E n) 1 => gradient h x) ∧
          gradient h '' sphere 0 1 = frontier Ω ∧
          horizontal '' frontier Ω = (gradient H '' directions n θ) ∩ ground n := by
  obtain ⟨u,hu,hc,he⟩ := hs.lift hθ hp
  obtain ⟨hi,hΓ,h₁,h₂⟩ := theorem_2_5_chart hn hθ hc hu
  refine ⟨homogeneous u,fun _ hr => homogeneous_ray u hr,?_,
    solid (Real.tan θ) u,outerNormal (Real.tan θ) u,?_⟩
  · rw [← direction_image n hθ]
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨homogeneous_regular (hu x hx),?_⟩
    have hh := zeta_rhs hθ x
    rw [translate] at hh
    rw [homogeneous_value,he hx,← hh,add_sub_cancel_right]
    rfl
  rw [hi] at hΓ ⊢
  refine ⟨hΓ,?_,rimHomogeneous (Real.tan θ) u,footprint (Real.tan θ) u,
    footprint_compact hc,strict_footprint hn hθ.tan_pos hc hu,hc.footprint_interior hu hθ.tan_pos,
    fun _ hx => ⟨rim_cap_value hθ he hx,(rim_support hn hθ.tan_pos hc hx).1⟩,
    h₁,rim_frontier hθ.tan_pos hc hu,h₂⟩
  intro q hq
  obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
  exact ((support_chart hΓ hθ hc rfl) hx).symm.trans (he hx)

theorem theorem_2_5 (hn : 0 < n) (hθ : Acute θ) (hs : SmoothCapillary θ σ)
    (hp : ∀ q ∈ unitCap n θ, ∀ a ≠ (0 : E n), 0 < capTau θ σ q a a) :
    ∃ H : E (n+1) → ℝ,
      (∀ r : ℝ, 0 < r → ∀ p, H (r • p) = r * H p) ∧
      (∀ p ∈ directions n θ, ContDiffAt ℝ ∞ H p ∧ H p = σ (p - Real.cos θ • vertical n)) ∧
      ∃ (K : Solid (n+1)) (ν : E (n+1) → E (n+1)),
        CapillarySurface θ (gradient H '' directions n θ) K ν ∧
        EqOn (capSupport θ (gradient H '' directions n θ) ν) σ (unitCap n θ) := by
  obtain ⟨H,h₁,h₂,K,ν,hΓ,he,_⟩ := construction hn hθ hs hp
  exact ⟨H,h₁,h₂,K,ν,hΓ,he⟩

end CapillaryCM
