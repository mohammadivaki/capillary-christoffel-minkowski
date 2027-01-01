import CapillaryCM.Rank.Projective
import CapillaryCM.Rank.Comparison

/-! # The equation on a closed geodesic ball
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

variable {O : E (n+1) ≃ₗᵢ[ℝ] E (n+1)} {S : ℝ}

theorem localLift_Hess (hy : y ∈ chartRegion O) (hu : ContDiffAt ℝ 2 u (transition O y)) :
    Hess (localLift O u) y = (multiplier O y * scale (transition O y)) •
      ((mat (fderiv ℝ (transition O) y))ᵀ * tensorMat u (transition O y) *
        mat (fderiv ℝ (transition O) y)) := by
  ext i j
  rw [Hess_apply,Matrix.smul_apply,smul_eq_mul,mat_congr_entry,
    (localLift_cd hy (by simp) hu |>.isSymmSndFDerivAt (by simp)).eq,localLift_form hy hu]

theorem localMetric (hy : y ∈ chartRegion O) :
    Hess w y = (multiplier O y * scale (transition O y)) •
      ((mat (fderiv ℝ (transition O) y))ᵀ * (1:Mat n) * mat (fderiv ℝ (transition O) y)) := by
  ext i j
  rw [Hess_apply,Matrix.smul_apply,smul_eq_mul,mat_congr_entry,form_one,
    ((w_cd2 y).isSymmSndFDerivAt (by simp)).eq,transition_metric hy]

theorem localLift_area (hy : y ∈ chartRegion O) (hu : ContDiffAt ℝ 2 u (transition O y))
    (hk : k ≤ n) :
    area k (localLift O u) y = (Hess w y).det * md k (tensorMat u (transition O y)) 1 := by
  rw [area,mixedHess,localLift_Hess hy hu,localMetric hy,
    md_smul k hk,md_smul_right hk,md_congr,Matrix.det_smul,Fintype.card_fin,
    det_mul,det_mul,det_transpose,det_one,← mul_assoc ((multiplier O y * scale (transition O y))^k),
    ← pow_add,Nat.add_sub_of_le hk]
  ring

theorem localLift_sigma (hy : y ∈ chartRegion O) (hu : ContDiffAt ℝ 2 u (transition O y))
    (hk : k ≤ n) :
    sigma k (localLift O u) y = scaledSigma k 0 (tensorMat u (transition O y)) := by
  rw [sigma,localLift_area hy hu hk,scaled_zero]
  have h := (Hess_w_pos y).det_pos
  field_simp

theorem RankData.local_equation (h : RankData R k f u)
    (hy : y ∈ chartRegion O) (hz : transition O y ∈ disk n R) :
    0 < scaledSigma k y (Hess (localLift O u) y) ∧
      recipSigma k y (Hess (localLift O u) y) = localLift O f y := by
  have he := scaledSigma_eq h.high.le (localLift O u) y
  rw [localLift_sigma hy (h.regular.c2 _ hz) h.high.le] at he
  have hw := w_pos y
  have hl := h.level _ hz
  have hk : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from h.low)
  have hp := pos_of_mul_pos_left (hl.trans_eq he.symm) (pow_nonneg hw.le _)
  have he' := h.equation _ hz
  rw [recipSigma,← he,rescale,Real.mul_rpow hp.le (by positivity),← Real.rpow_natCast_mul hw.le,
      mul_div_cancel₀ _ hk.ne',Real.rpow_neg_one] at he'
  refine ⟨hp,?_⟩
  rw [localLift,multiplier_eq hy,mul_assoc,← he',recipSigma]
  field_simp

structure Subcap (O : E (n+1) ≃ₗᵢ[ℝ] E (n+1)) (S R : ℝ) : Prop where
  pos : 0 < S
  region : disk n S ⊆ chartRegion O
  maps : MapsTo (transition O) (disk n S) (disk n R)
  strict : ∀ y : E n, ‖y‖ < S → ‖transition O y‖ < R

theorem RankData.on_ball (h : RankData R k f u) (hs : Subcap O S R) :
    FRT.BallEq S k (localLift O f) (localLift O u) where
  radius := hs.pos
  degree := h.low
  dim := h.high
  reg := fun _ hy => localLift_cd (hs.region hy) (by simp) (h.regular _ (hs.maps hy))
  rhs := fun _ hy => localLift_cd (hs.region hy) (by simp) (h.data _ (hs.maps hy))
  nn := by
    intro y hy b
    rw [localLift_form (hs.region hy) (h.regular.c2 _ (hs.maps hy))]
    exact mul_nonneg (mul_pos (multiplier_pos (hs.region hy)) (scale_pos _)).le
      (form_nn (h.semidef _ (hs.maps hy)) _)
  level := fun _ hy => (h.local_equation (hs.region hy) (hs.maps hy)).1
  eqn := fun _ hy => (h.local_equation (hs.region hy) (hs.maps hy)).2
  convex := by
    intro y hy b
    rw [localLift_D2 (hs.region hy) (h.data _ (hs.maps hy))]
    exact mul_nonneg (multiplier_pos (hs.region hy)).le (h.convex _ (hs.maps hy) _)

end CapillaryCM.Round
