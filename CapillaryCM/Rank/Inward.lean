import CapillaryCM.Rank.Moving

/-! # The inward derivatives at the point of contact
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

theorem geodesic_test (hR : 0 < R) (hx : ‖x‖ = R)
    (hg : InwardGeodesic R x γ v₀) (A : ℝ) :
    HasDerivAt (fun t => FRT.test A R (γ t))
      (2*A*Real.arctan R * Real.exp (-A * Real.arctan R^2)) 0 := by
  have hn := norm_pos_iff.mp (hR.trans_eq hx.symm)
  have hc : ContDiffAt ℝ 2 (FRT.test A R) (γ 0) := by
    rw [hg.start]
    exact FRT.test_cd hn A R
  have hd := (cd2_diff hc).hasFDerivAt.comp_hasDerivAt 0 hg.velocity.self_of_nhds
  rw [hg.start,hg.inward,mu,map_neg,map_smul,smul_eq_mul,FRT.test_D hn,
    FRT.distanceSq_D hn,FRT.distance_D hn,real_inner_self_eq_norm_sq,w_sq] at hd
  simp only [Function.comp_def] at hd
  convert hd using 1
  simp only [FRT.exponential,FRT.distanceSq,FRT.distance,hx]
  field_simp

theorem geodesic_inward (hy : -x ∈ chartRegion (tilt x)) (hg : InwardGeodesic R (-x) γ v₀) :
    HasDerivAt (fun t => transition (tilt x) (γ t)) ((-(w x ^ 2 / (2*R))) • x) 0 := by
  have ht := hg.velocity.self_of_nhds
  rw [hg.inward] at ht
  have hh : γ 0 ∈ chartRegion (tilt x) := hg.start.symm ▸ hy
  have he := ((transition_cd hh).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 ht
  rw [hg.start,mu,map_neg,map_smul,meridian_D hy,w_neg,smul_smul,← neg_smul] at he
  rw [show -(w x ^ 2 / (2*R)) = -(w x^2 / R * (1/2)) by ring]
  exact he

theorem step_one_unit (h : RankData R k f u) (hx : ‖x‖ = R)
    (hn : ¬ (tensorMat u x).PosDef) :
    ∃ a : E n, ‖a‖ = 1 ∧ form (tensorMat u x) a a = 0 ∧
      0 ≤ form (fderiv ℝ (tensorMat u) x x) a a := by
  obtain ⟨a,ha,h₀,hd⟩ := h.step_one hx hn
  have hscale (H : Mat n) : form H (NormedSpace.normalize a) (NormedSpace.normalize a) =
      ‖a‖⁻¹ * (‖a‖⁻¹ * form H a a) := by
    rw [NormedSpace.normalize,← inner_act]
    change ⟪action n H (‖a‖⁻¹ • a),‖a‖⁻¹ • a⟫ = _
    rw [map_smul,real_inner_smul_left,real_inner_smul_right]
    rfl
  refine ⟨_,NormedSpace.norm_normalize ha,by rw [hscale,h₀,mul_zero,mul_zero],?_⟩
  rw [hscale]
  positivity

theorem geodesic_tensor (h : RankData R k f u) (hx : ‖x‖ = R)
    (hy : -x ∈ chartRegion (tilt x)) (hg : InwardGeodesic R (-x) γ v₀)
    (hp : UnitParallel γ v₀ V) (he : inFrame (tilt x) (-x) (V 0) = a)
    (hz : form (tensorMat u x) a a = 0) :
    HasDerivAt (fun t =>
      form (tensorMat u (transition (tilt x) (γ t)))
        (inFrame (tilt x) (γ t) (V t)) (inFrame (tilt x) (γ t) (V t)))
      (-(w x ^ 2 / (2*R)) * form (fderiv ℝ (tensorMat u) x x) a a) 0 := by
  have hc : transition (tilt x) (γ 0) = x := by rw [hg.start,tilt_rim]
  have hm := mem_disk.mpr hx.le
  have hd := (tensorMat_diff (h.regular _ (hc.symm ▸ hm))).hasFDerivAt.comp_hasDerivAt 0
    (geodesic_inward hy hg)
  have hh := derivative_null hd (by rw [Function.comp_apply,hc]; exact h.semidef x hm)
    (inFrame_differentiable hg hp hy) (by rwa [Function.comp_apply,hc,hg.start,he])
  simp only [Function.comp_def,hg.start,he,tilt_rim] at hh
  erw [map_smul (fderiv ℝ (tensorMat u) x),form_smul] at hh
  exact hh

end CapillaryCM.Round
