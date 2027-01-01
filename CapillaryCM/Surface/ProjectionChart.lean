import CapillaryCM.Surface.InverseHolder

/-! # Differentiating a local graph in terms of its normal
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal Matrix.Norms.Elementwise

namespace CapillaryCM.Surface

open CapillaryLp CapillaryLp.Wide

variable {n : ℕ} {R θ : ℝ} {Γ Λ : Set (E (n+1))} {K : Solid (n+1)}
    {ν : E (n+1) → E (n+1)} {Φ σ : E (n+1) → ℝ} {u v : E n → ℝ}
    {x y : E n} {Y Z : E n → E (n+1)} {F G : E n → E n}
    {q d e₀ a b z : E (n+1)} {r t : ℝ} {α : ℝ≥0}


open DiskSpace CapillaryCM.Round

variable {B : E n →L[ℝ] E (n+1)} {L : E (n+1) →L[ℝ] E n}
    {c : E n} {S : Set (E n)} {D : E n → E n →L[ℝ] E (n+1)}

def graphSlope (B : E n →L[ℝ] E (n+1)) (d : E (n+1)) (y : E n) :=
  B - (⟪stereo y,d⟫)⁻¹ • ((innerSL ℝ (stereo y)).comp B).smulRight d

theorem slope_smooth (B : E n →L[ℝ] E (n+1)) (hd : ⟪stereo y,d⟫ ≠ 0) :
    ContDiffAt ℝ ∞ (graphSlope B d) y := by
  have hs := (stereo_smooth n).contDiffAt (x:=y)
  have he : ContDiffAt ℝ ∞ (fun z => (innerSL ℝ (stereo z)).comp B) y :=
    (show ContDiffAt ℝ ∞ (fun w : E n => innerSL ℝ (stereo w)) y from
      (innerSL ℝ (E:=E (n+1))).contDiff.contDiffAt.comp y hs).clm_comp (contDiffAt_const (c:=B))
  exact contDiffAt_const.sub (((hs.inner ℝ contDiffAt_const).inv hd).smul
    (he.smulRight contDiffAt_const))

theorem identify_slope (hd : ‖d‖ = 1) (hL : L d = 0)
    (hB : L.comp B = ContinuousLinearMap.id ℝ (E n)) (ht : ∀ a, ⟪B a,d⟫ = 0)
    (hy : ⟪stereo y,d⟫ ≠ 0) {P : E n →L[ℝ] E (n+1)}
    (hP : L.comp P = ContinuousLinearMap.id ℝ (E n)) (hp : ∀ a, ⟪P a,stereo y⟫ = 0) :
    P = graphSlope B d y := by
  have hi := (ContinuousLinearMap.leftInverse_of_comp hB).injective
  have he (v : E (n+1)) (hv : L v = 0) : v = ⟪v,d⟫ • d := by
    have hc : ⟪v - ⟪v,d⟫ • d,d⟫ = 0 := by
      rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hd,one_pow,mul_one,sub_self]
    obtain ⟨a,ha⟩ := tangent_range hd hi ht hc
    have hz : a = 0 := by
      calc
        a = L (B a) := (DFunLike.congr_fun hB a).symm
        _ = 0 := by rw [ha,map_sub,hv,map_smul,hL,smul_zero,sub_zero]
    rw [hz,map_zero] at ha
    exact sub_eq_zero.mp ha.symm
  ext1 a
  let v := B a - P a
  have hv : L v = 0 := by
    rw [show v = _ from rfl,map_sub,show L (B a) = a from DFunLike.congr_fun hB a,
      show L (P a) = a from DFunLike.congr_fun hP a,sub_self]
  have h₁ := congrArg (fun w => ⟪stereo y,w⟫) (he v hv)
  rw [real_inner_smul_right] at h₁
  have h₂ : ⟪stereo y,v⟫ = ⟪stereo y,B a⟫ := by
    rw [show v = _ from rfl,inner_sub_right,real_inner_comm (P a) (stereo y),hp,sub_zero]
  rw [h₂] at h₁
  change P a = B a - (⟪stereo y,d⟫)⁻¹ • ⟪stereo y,B a⟫ • d
  rw [smul_smul,h₁,mul_comm ⟪v,d⟫,inv_mul_cancel_left₀ hy,← he _ hv]
  exact (sub_sub_cancel _ _).symm

theorem one_derivative_more (hY : ∀ᶠ z in 𝓝 c, DifferentiableAt ℝ Y z)
    (he : fderiv ℝ Y =ᶠ[𝓝 c] D) (hc : ContDiffAt ℝ 2 D c) :
    ContDiffAt ℝ 3 Y c := by
  have hh : ContDiffAt ℝ ((2:ℕ)+1) Y c := by
    refine contDiffAt_succ_iff_hasFDerivAt.mpr ⟨D,?_,by simpa using hc⟩
    refine ⟨_,(hY.and he),fun z hz => ?_⟩
    rw [← hz.2]
    exact hz.1.hasFDerivAt
  norm_num at hh
  exact hh

end CapillaryCM.Surface
