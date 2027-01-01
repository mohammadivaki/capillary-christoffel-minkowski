import CapillaryCM.Rank.Parallel

/-! # Evaluating the tensor on a parallel vector field
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM.Round

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open CapillaryLp.Wide
open scoped Matrix.Norms.Elementwise

variable {θ : ℝ} {Γ Λ : Set (E (n+1))} {K : Solid (n+1)}
    {ν : E (n+1) → E (n+1)} {Φ σ : E (n+1) → ℝ} {φ : E n → ℝ}
    {q : E (n+1)} {z : E n}

variable {a b c d : E n} {Y Z : E n → E (n+1)} {r A B : ℝ}

open Matrix

variable {O : E (n+1) ≃ₗᵢ[ℝ] E (n+1)} {γ v₀ V : ℝ → E n}

/-- Convert the projective coordinates of a tangent vector to its components
in the stereographic orthonormal frame. -/
def inFrame (O : E (n+1) ≃ₗᵢ[ℝ] E (n+1)) (y a : E n) :=
  scale (transition O y) • fderiv ℝ (transition O) y a

theorem inFrame_norm (hy : y ∈ chartRegion O) (a : E n) :
    ‖inFrame O y a‖^2 = metric y a a := by
  rw [inFrame,norm_smul,Real.norm_of_nonneg (scale_pos _).le,CapillaryLp.metric_eq,
    transition_metric hy,multiplier_eq hy,real_inner_self_eq_norm_sq]
  field_simp [(w_pos y).ne']

theorem inFrame_unit (hy : y ∈ chartRegion O) (ha : ‖a‖ = 1) :
    ∃ b, metric y b b = 1 ∧ inFrame O y b = a := by
  obtain ⟨b,hb⟩ := transition_onto hy ((scale (transition O y))⁻¹ • a)
  have he : inFrame O y b = a := by rw [inFrame,hb,smul_inv_smul₀ (scale_pos _).ne']
  exact ⟨b,by rw [← inFrame_norm hy,he,ha,one_pow],he⟩

theorem inFrame_differentiable (hg : InwardGeodesic R y γ v₀) (hp : UnitParallel γ v₀ V)
    (hy : y ∈ chartRegion O) : DifferentiableAt ℝ (fun t => inFrame O (γ t) (V t)) 0 := by
  have hc : ContDiffAt ℝ 2 (transition O) (γ 0) := by
    rw [hg.start]
    exact (transition_cd hy).of_le (by simp)
  have hd := hg.velocity.self_of_nhds.differentiableAt
  have hf := (scale_smooth n).differentiable (by simp)
  have hh := hp.self_of_nhds.1.differentiableAt
  exact ((hf _).comp 0 ((hc.differentiableAt (by simp)).comp 0 hd)).smul
    ((((hc.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero).comp 0 hd).clm_apply hh)

/-- The terms containing the derivative of the moving vector vanish at
a null vector. -/
theorem derivative_null {H : ℝ → Mat n} {J : Mat n}
    (hd : HasDerivAt H J 0) (hp : (H 0).PosSemidef)
    (hv : DifferentiableAt ℝ V 0) (hz : form (H 0) (V 0) (V 0) = 0) :
    HasDerivAt (fun t => form (H t) (V t) (V t)) (form J (V 0) (V 0)) 0 := by
  have he := (((action n).hasFDerivAt.comp_hasDerivAt 0 hd).clm_apply
    hv.hasDerivAt).inner ℝ hv.hasDerivAt
  have hn := null_act hp hz
  change HasDerivAt (fun t => ⟪act (H t) (V t), V t⟫)
    (⟪act (H 0) (V 0),deriv V 0⟫ + ⟪act J (V 0) + act (H 0) (deriv V 0),V 0⟫) 0 at he
  simp only [inner_add_left,act_adjoint hp.isHermitian,hn,
    inner_zero_right,inner_zero_left,add_zero,zero_add] at he
  simp only [inner_act] at he
  exact he

end CapillaryCM.Round
