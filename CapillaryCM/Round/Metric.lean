import CapillaryCM.CapData
import CapillaryLp.LLNChartDerivative
import CapillaryLp.FrameDet

/-! # The round metric in stereographic coordinates

The chart has radius tan(θ/2). It includes the equator at θ = π/2.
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

theorem scale_mul (x : E n) : scale x * (1 + ‖x‖^2) = 2 := by
  rw [scale,div_mul_cancel₀ _ (by positivity)]

theorem scale_D (x a : E n) :
    fderiv ℝ scale x a = -(scale x ^ 2) * ⟪x,a⟫ := by
  have he : (scale * fun y : E n => 1 + ⟪y,y⟫) = fun _ => 2 :=
    funext fun y => by rw [Pi.mul_apply,real_inner_self_eq_norm_sq,scale_mul]
  have hi := hasFDerivAt_id (𝕜:=ℝ) x
  have hh := ((scale_smooth n).differentiable (by simp) x).hasFDerivAt.mul
    ((hi.inner ℝ hi).const_add 1)
  simp only [id_eq] at hh
  rw [he] at hh
  have h := DFunLike.congr_fun (hh.unique (hasFDerivAt_const _ _)) a
  simp [real_inner_comm x a] at h
  have hp : (0:ℝ) < 1 + ‖x‖ ^ 2 := by positivity
  unfold scale at h ⊢
  field_simp at h ⊢
  linarith

theorem stereo_D (x a : E n) :
    fderiv ℝ stereo x a =
      ambient n (scale x • a + (fderiv ℝ scale x a) • x, fderiv ℝ scale x a) := by
  have hs := ((scale_smooth n).differentiable (by simp) x).hasFDerivAt
  have hh := (ambient n).hasFDerivAt.comp x
    ((hs.smul (hasFDerivAt_id x)).prodMk (hs.sub_const 1))
  rw [show fderiv ℝ stereo x = _ from hh.fderiv]
  simp

theorem metric_eq (x a b : E n) : roundMetric x a b = scale x ^ 2 * ⟪a,b⟫ := by
  rw [roundMetric,stereo_D,stereo_D,ambient_inner,dot]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm x a,real_inner_self_eq_norm_sq,scale_D]
  linarith only [congrArg (fun t => scale x ^ 3 * ⟪x,a⟫ * ⟪x,b⟫ * t) (scale_mul x)]

theorem matrix_eq (x : E n) : firstForm stereo x = (scale x ^ 2) • (1 : Mat n) := by
  ext i j
  rw [firstForm,pairMatrix_apply,← roundMetric,metric_eq]
  simp [e,Matrix.one_apply,PiLp.single_apply,eq_comm]

theorem stereo_normDet (x : E n) : (fderiv ℝ stereo x).normDet = scale x ^ n := by
  have hp := scale_pos x
  apply (sq_eq_sq₀ (LinearMap.normDet_nonneg _) (by positivity)).mp
  rw [pairMatrix_det,← firstForm,matrix_eq,Matrix.det_smul,Matrix.det_one,
    Fintype.card_fin,mul_one,← pow_mul,← pow_mul,mul_comm]

theorem model_D (θ : ℝ) (x : E n) :
    fderiv ℝ (modelPoint θ) x = fderiv ℝ stereo x := by
  rw [show modelPoint θ (n:=n) = fun x => stereo x - Real.cos θ • vertical n by rfl,
    fderiv_sub_const]

theorem cap_integral (hθ : Angle θ) (Φ : E (n+1) → ℝ) :
    capIntegral θ Φ = ∫ x in disk n (radius θ), scale x ^ n * Φ (modelPoint θ x) := by
  have hb := model_bijective n hθ
  have he := TauCeti.integral_image_eq_integral_normDet_fderiv_smul
    (disk_compact n (radius θ)).measurableSet
    (fun x _ => (Wide.model_smooth n θ).differentiable (by simp) x)
    (fun x _ => by rw [model_D]; exact stereo_rank x) hb.injOn Φ
  rw [finrank_euclideanSpace_fin,hb.image_eq] at he
  refine he.trans (setIntegral_congr_fun measurableSet_closedBall fun _ _ => ?_)
  rw [model_D,stereo_normDet,smul_eq_mul]

theorem horizontal_inner (θ : ℝ) (x a : E n) :
    ⟪modelPoint θ x,horizontal a⟫ = scale x * ⟪a,x⟫ := by
  rw [real_inner_comm,modelPoint,inner_sub_right,real_inner_smul_right,
    horizontal,vertical_component,stereo,ambient_inner,dot]
  simp [real_inner_smul_right]

theorem scale_rim (hθ : Angle θ) (hx : ‖x‖ = radius θ) :
    scale x = 1 + Real.cos θ := by
  have hp : 0 < 1 + Real.cos θ := by linarith [hθ.lower]
  rw [scale,div_eq_iff (by positivity),hx,radius_sq hθ]
  field_simp
  ring

theorem rim_sin (hθ : Angle θ) (hx : ‖x‖ = radius θ) :
    scale x * radius θ = Real.sin θ := by
  have hp : 0 < 1 + Real.cos θ := by linarith [hθ.lower]
  rw [scale_rim hθ hx,radius_eq_sin_div hθ,mul_div_cancel₀ _ hp.ne']

end CapillaryCM.Round
