import CapillaryCM.Selection
import CapillaryCM.Round.Affine

/-! # Support functions before and after the Hausdorff limit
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

theorem canonical_support (θ : ℝ) (u : E n → ℝ) :
    Round.AffineRep θ (support u ∘ coordinates (Real.tan θ)) u := by
  intro x _
  simp only [Wide.pull,Function.comp_apply,coordinates_zeta]

/-- The first support identity on p. 22. -/
theorem cap_support_body (hθ : Angle θ) (h : CapillarySurface θ Γ K ν)
    (hq : q ∈ unitCap n θ) :
    K.innerSupportFun (translate θ q) = capSupport θ Γ ν q := by
  have hp := h.outward _ (inverse_right h hθ hq).1
  rw [normal_inverse h hθ hq] at hp
  exact le_antisymm (ConvexBody.innerSupportFun_le_iff.mpr hp.2)
    (ConvexBody.inner_le_innerSupportFun _ hp.1)

/-- Hausdorff convergence implies uniform convergence on the whole cap,
including its boundary. -/
theorem cap_support_uniform (hθ : Angle θ) {G : ℕ → Set (E (n+1))}
    {N : ℕ → E (n+1) → E (n+1)} {A : ℕ → Solid (n+1)}
    (hs : ∀ i, CapillarySurface θ (G i) (A i) (N i)) (hK : Tendsto A atTop (𝓝 K)) :
    TendstoUniformlyOn (fun i => capSupport θ (G i) (N i))
      (fun q => K.innerSupportFun (translate θ q)) atTop (unitCap n θ) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.mp hK ε hε] with i hi q hq
  rw [← cap_support_body hθ (hs i) hq,dist_comm,Real.dist_eq]
  exact ((A i).abs_innerSupportFun_sub_le_dist K (mem_unitCap.mp hq).2.le).trans_lt hi

theorem affine_support_iff (hθ : Acute θ) (he : Round.AffineRep θ σ u) :
    (∀ q ∈ unitCap n θ, K.innerSupportFun (translate θ q) = σ q) ↔
      EqOn (affineSupport K) u (disk n (Real.tan θ)) := by
  constructor
  · intro h x hx
    rw [affineSupport,← zeta_rhs hθ,h _ ((zeta_bijective n hθ).mapsTo hx),he.eq hx,
      div_mul_cancel₀ _ (w_pos x).ne']
  intro h q hq
  obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
  rw [zeta_rhs hθ,he.eq hx,← h hx,affineSupport,mul_div_cancel_right₀ _ (w_pos x).ne']

/-- The second support identity on p. 22, before applying the full rank theorem. -/
theorem cap_support_limit (hθ : Acute θ) {U : ℕ → E n → ℝ}
    (hu : ∀ i, Cap (Real.tan θ) (U i))
    (hs : ∀ i, CapillarySurface θ (sheet (Real.tan θ) (U i))
      (solid (Real.tan θ) (U i)) (outerNormal (Real.tan θ) (U i)))
    (hK : Tendsto (fun i => solid (Real.tan θ) (U i)) atTop (𝓝 K))
    (hl : TendstoUniformlyOn U u atTop (disk n (Real.tan θ))) (he : Round.AffineRep θ σ u) :
    ∀ q ∈ unitCap n θ, K.innerSupportFun (translate θ q) = σ q := by
  have hh := cap_support_uniform (of_acute hθ) hs hK
  intro q hq
  apply tendsto_nhds_unique (hh.tendsto_at hq)
  obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
  rw [he.eq hx]
  exact ((hl.tendsto_at hx).div_const (w x)).congr (fun i => support_chart (hs i) hθ (hu i) rfl hx)

end CapillaryCM
