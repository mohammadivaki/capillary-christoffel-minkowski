import CapillaryCM.LimitBody
import CapillaryCM.LimitSupport
import CapillaryCM.Round.Center
import PaperLib.Geometry.Convex.PolarSection

/-! # Horizontal translation of the limiting convex body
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

/-- The supporting plane of K − y in each direction of the cap. -/
theorem affine_translation (K : Solid (n+1)) (y x : E n) :
    affineSupport (-horizontal y +ᵥ K) x = affineSupport K x - ⟪y,x⟫ := by
  rw [affineSupport,ConvexBody.innerSupportFun_vadd,inner_neg_left,horizontal,inner_direction,
    plane,add_zero,add_mul,neg_mul,div_mul_cancel₀ _ (w_pos x).ne',affineSupport]
  ring

theorem Round.AffineRep.shift (he : Round.AffineRep θ σ u) (z : E n) :
    Round.AffineRep θ (Round.shifted σ z) (u - ⇑(innerSL ℝ z)) := by
  intro x hx
  change (u x - ⟪z,x⟫) / w x = Round.shifted σ z (zeta (Real.tan θ) x)
  rw [Round.shifted,he.eq hx,horizontal_zeta,sub_div]

/-- A point of positive height above z ensures strict positivity of the support
after translation by −z. The translating point belongs to the interior
of the base. -/
theorem limit_shift (hθ : Acute θ)
    (he : ∀ q ∈ unitCap n θ, K.innerSupportFun (translate θ q) = σ q)
    (hi : ∃ y ∈ interior (sectionBase K), ∃ t > (0:ℝ), ambient n (y,t) ∈ K) :
    ∃ z ∈ interior (sectionBase K), ∀ q ∈ unitCap n θ,
      (-horizontal z +ᵥ K).innerSupportFun (translate θ q) = Round.shifted σ z q ∧
      0 < Round.shifted σ z q := by
  obtain ⟨z,hz,t,ht,hm⟩ := hi
  have hh : t • vertical n ∈ -horizontal z +ᵥ K := by
    rw [ConvexBody.mem_vadd,neg_neg,horizontal,vertical,← map_smul,← map_add]
    simpa [pole] using hm
  refine ⟨z,hz,fun q hq => ?_⟩
  have hs : (-horizontal z +ᵥ K).innerSupportFun (translate θ q) = Round.shifted σ z q := by
    rw [ConvexBody.innerSupportFun_vadd,he q hq,inner_neg_left,translate,inner_add_right,
      real_inner_smul_right,show ⟪horizontal z,vertical n⟫ = 0 from horizontal_ground z,
      mul_zero,add_zero,real_inner_comm,Round.shifted,sub_eq_neg_add]
  refine ⟨hs,lt_of_lt_of_le ?_ ((ConvexBody.inner_le_innerSupportFun _ hh).trans_eq hs)⟩
  rw [real_inner_smul_left,real_inner_comm,translated_height]
  exact mul_pos ht (add_pos_of_nonneg_of_pos (mem_unitCap.mp hq).1 hθ.cos_pos)

end CapillaryCM
