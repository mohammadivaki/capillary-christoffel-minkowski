import CapillaryCM.Round.Metric

/-! # The connection and conormal in the stereographic chart -/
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

theorem metric_deriv (x a b c : E n) :
    ⟪roundConnection x a b,c⟫ + ⟪b,roundConnection x a c⟫ =
      -2 * scale x * ⟪x,a⟫ * ⟪b,c⟫ := by
  have hd := fderiv_line ((scale_smooth n).differentiable (by simp) x) a
  have hh := (hd.pow 2).mul_const ⟪b,c⟫
  simp only [zero_smul,add_zero,scale_D] at hh
  have he := round_connection_metric x a b c
  simp only [metric_eq] at he
  have he' := he.unique hh
  have hp := scale_pos x
  apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne')
  norm_num at he'
  linarith only [he']

theorem connection_eq (x a b : E n) :
    roundConnection x a b =
      scale x • (⟪a,b⟫ • x - ⟪x,a⟫ • b - ⟪x,b⟫ • a) := by
  apply ext_inner_right ℝ
  intro c
  have h₁ := metric_deriv x a b c
  have h₂ := metric_deriv x b a c
  have h₃ := metric_deriv x c a b
  rw [round_connection_symm x b a] at h₂
  rw [round_connection_symm x c a,round_connection_symm x c b,
    real_inner_comm b (roundConnection x a c)] at h₃
  rw [real_inner_smul_left,inner_sub_left,inner_sub_left,real_inner_smul_left,
    real_inner_smul_left,real_inner_smul_left]
  linarith only [h₁,h₂,h₃]

theorem scale_second (x a b : E n) :
    D2 scale x a b = 2 * scale x ^ 3 * ⟪x,a⟫ * ⟪x,b⟫ - scale x ^ 2 * ⟪a,b⟫ := by
  have hs : ContDiffAt ℝ 2 scale x := (scale_smooth n).contDiffAt.of_le (by simp)
  have he := along_D_deriv (x:=x) (t:=0) (a:=a) (b:=b) (u:=scale)
    (by simpa using cd2_diffD hs)
  have hd := (fderiv_line (cd2_diff hs) a).pow 2
  have hb := (line_deriv x a 0).inner ℝ (hasDerivAt_const (0:ℝ) b)
  simp only [scale_D,zero_smul,add_zero] at he
  have hh := he.unique (hd.neg.mul hb)
  norm_num [scale_D] at hh
  linarith only [hh]

def rescale (u : E n → ℝ) (x : E n) := scale x * u x

theorem rescale_D (hu : DifferentiableAt ℝ u x) (a : E n) :
    fderiv ℝ (rescale u) x a = scale x * fderiv ℝ u x a -
      scale x ^ 2 * ⟪x,a⟫ * u x := by
  unfold rescale
  rw [fderiv_fun_mul ((scale_smooth n).differentiable (by simp) x) hu]
  simp [scale_D]
  ring

theorem tau_rescale (hu : ContDiffAt ℝ 2 u x) (a b : E n) :
    roundTau (rescale u) x a b = scale x * (D2 u x a b + scale x * height u x * ⟪a,b⟫) := by
  have hs : ContDiffAt ℝ 2 scale x := (scale_smooth n).contDiffAt.of_le (by simp)
  rw [roundTau,rescale_D (cd2_diff hu),connection_eq,metric_eq,rescale,
    show D2 (rescale u) x a b = _ from D2_mul hs hu a b,
    scale_second,scale_D,scale_D,height]
  simp only [map_smul,map_sub,smul_eq_mul,real_inner_smul_right,inner_sub_right,
    real_inner_self_eq_norm_sq]
  linarith only [congrArg (fun t => scale x ^ 2 * ⟪a,b⟫ * u x * t) (scale_mul x)]

theorem robin_rescale (hθ : Angle θ) (hx : ‖x‖ = radius θ) (hu : DifferentiableAt ℝ u x) :
    fderiv ℝ (rescale u) x (stereoOblique θ x) = Real.cot θ * rescale u x ↔
      fderiv ℝ u x x = u x := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hp := scale_pos x
  have he : scale x * ‖x‖^2 + Real.cos θ = 1 := by
    linarith [scale_mul x,scale_rim hθ hx]
  rw [stereoOblique,map_smul,smul_eq_mul,rescale_D hu,real_inner_self_eq_norm_sq,
    Real.cot_eq_cos_div_sin,rescale]
  field_simp
  constructor
  · intro h
    linarith only [h,congrArg (fun t => t * u x) he]
  intro h
  linarith only [h,congrArg (fun t => t * u x) he]

end CapillaryCM.Round
