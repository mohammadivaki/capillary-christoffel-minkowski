import CapillaryCM.Round.Comparison
import CapillaryLp.TraceRim
import CapillaryLp.FullRank

/-! # The radii tensor in an orthonormal stereographic frame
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

def tensorMat (u : E n → ℝ) (x : E n) : Mat n :=
  (scale x)⁻¹ • Hess u x + height u x • (1 : Mat n)

theorem tensorMat_symm (hu : ContDiffAt ℝ 2 u x) : (tensorMat u x).IsHermitian :=
  ((isHermitian_hessianMatrix hu).smul (by exact star_trivial _)).add
    (isHermitian_one.smul (by exact star_trivial _))

theorem tensorMat_form (hu : ContDiffAt ℝ 2 u x) (a b : E n) :
    form (tensorMat u x) a b = formAt u x a b / scale x := by
  rw [tensorMat,form_add,form_smul,form_smul,form_one,form_Hess hu,formAt,altitude]
  field_simp [(scale_pos x).ne']

theorem tensorMat_pair (hu : ContDiffAt ℝ 2 u x) (a b : E n) :
    scale x * form (tensorMat u x) a b = formAt u x a b := by
  rw [tensorMat_form hu,mul_div_cancel₀ _ (scale_pos x).ne']

theorem Represents.matrix (he : Represents θ σ u) (hθ : Angle θ) (hu : C2 (radius θ) u)
    (hx : x ∈ disk n (radius θ)) :
    radiiMatrix θ σ (modelPoint θ x) = scale x ^ 2 • tensorMat u x := by
  ext i j
  have hh := he.tensor_eq hθ hu hx (e i) (e j)
  rw [tensor,translate_model,project_stereo] at hh
  rw [radiiMatrix,roundIndex,translate_model,project_stereo,roundTensor,Matrix.of_apply,hh]
  have hi : ⟪e i,e j⟫ = (1:Mat n) i j := by
    simp [e,Matrix.one_apply,PiLp.single_apply,eq_comm]
  simp only [tensorMat,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,Hess_apply,hi]
  field_simp [(scale_pos x).ne']

theorem hess_w_zero (n : ℕ) : Hess (w (n:=n)) 0 = 1 := by
  apply form_ext
  intro a b
  rw [form_Hess (w_cd2 _),D2_w,w_zero,form_one]
  simp

theorem scaled_zero (k : ℕ) (H : Mat n) :
    scaledSigma k 0 H = (n.choose k:ℝ) * md k H 1 := by
  simp [scaledSigma,flatMetric,hess_w_zero]

theorem Represents.sigma (he : Represents θ σ u) (hθ : Angle θ) (hu : C2 (radius θ) u)
    (hx : x ∈ disk n (radius θ)) (hk : k ≤ n) :
    roundSigma θ k σ (modelPoint θ x) = scaledSigma k 0 (tensorMat u x) := by
  rw [roundSigma,he.matrix hθ hu hx,metricMatrix,roundIndex,translate_model,project_stereo,
    matrix_eq,md_smul k hk,md_smul_right hk,Matrix.det_smul,Fintype.card_fin,
    det_one,mul_one,← mul_assoc ((scale x^2)^k),← pow_add,Nat.add_sub_of_le hk,scaled_zero]
  have h := scale_pos x
  field_simp

theorem Represents.form (he : Represents θ σ u) (hθ : Angle θ) (hu : C2 (radius θ) u)
    (hx : x ∈ disk n (radius θ)) (a b : E n) :
    tensor θ σ (modelPoint θ x) a b = scale x ^ 2 * form (tensorMat u x) a b := by
  rw [pow_two,mul_assoc,tensorMat_pair (hu x hx),he.tensor_eq hθ hu hx]
  rfl

theorem tensorMat_cont (hu : ContDiffAt ℝ 2 u x) : ContinuousAt (tensorMat u) x := by
  have hh : ContinuousAt (Hess u) x := by
    refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
    exact ((cd2_D2_cont hu).clm_apply (continuousAt_const (y:=e i))).clm_apply
      (continuousAt_const (y:=e j))
  exact ((((scale_smooth n).continuous.continuousAt).inv₀ (scale_pos x).ne').smul hh).add
    ((height_diff hu).continuousAt.smul continuousAt_const)

end CapillaryCM.Round
