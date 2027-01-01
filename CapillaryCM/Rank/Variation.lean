import CapillaryCM.Rank.Kernel
import CapillaryCM.Rank.QuadraticTest

/-! # Varying a direction in a lower test

For z = y − x use the direction a − Lz in the lower test. The derivative
of the mixed term determines L modulo the kernel of the Hessian.
-/
noncomputable section

open Set Metric Filter Topology Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.FRT

open CapillaryLp CapillaryLp.RankEquation

variable {n k : ℕ} {R A C r : ℝ} {a b c x y : E n} {u v f ψ : E n → ℝ}

variable {L : E n →L[ℝ] E n}

theorem first_error (hu : ContDiffAt ℝ 3 u x) (ht : LowerTest u ψ x a)
    (hL : ∀ b c, D2 u x (L b) c = fderiv ℝ (defect u ψ) x b a c)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ y in 𝓝 x, ∀ p : E n,
      D2 u x (L (y-x)) p - defect u ψ y a p ≤ δ * ‖y-x‖ * ‖p‖ := by
  let D := defect u ψ
  have he := ((defect_cd hu ht.smooth).differentiableAt one_ne_zero).hasFDerivAt.isLittleO
  filter_upwards [he.def hd] with y hy p
  let B := D y - D x - fderiv ℝ D x (y-x)
  have hb : ‖B a p‖ ≤ δ * ‖y-x‖ * ‖p‖ := by
    refine (B.le_opNorm₂ a p).trans ?_
    rw [ht.unit,mul_one]
    exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  have hz : D x a p = 0 := by rw [show D x a = 0 from defect_null (cd3_to2 hu) ht]; rfl
  change ‖D y a p - D x a p - fderiv ℝ D x (y-x) a p‖ ≤ _ at hb
  rw [hz,sub_zero,Real.norm_eq_abs] at hb
  rw [hL]
  exact (neg_sub _ _).symm.trans_le (neg_le_abs _ |>.trans hb)

theorem second_error (hu : ContDiffAt ℝ 3 u x) (ht : LowerTest u ψ x a)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ y in 𝓝 x, ∀ p : E n,
      defect u ψ y p p - D2 u x p p ≤ δ * ‖p‖ * ‖p‖ := by
  let D := defect u ψ
  have h := (defect_cd hu ht.smooth).continuousAt
  filter_upwards [Metric.tendsto_nhds.mp h.tendsto δ hd] with y hy p
  rw [dist_eq_norm] at hy
  have hh : ‖(D y - D x) p p‖ ≤ δ * ‖p‖ * ‖p‖ :=
    ((D y - D x).le_opNorm₂ p p).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hy.le (norm_nonneg _))
        (norm_nonneg _))
  have hs : D y p p - D x p p ≤ δ * ‖p‖ * ‖p‖ :=
    (le_abs_self _).trans hh
  have hw : 0 ≤ D2 w x p p := by
    rw [← form_Hess (w_cd2 x)]
    exact form_nn (Hess_w_pos x).posSemidef p
  exact le_trans (sub_le_sub_left (sub_le_self _ (mul_nonneg ht.nonneg hw)) _) hs

theorem variation_lower (hu : ContDiffAt ℝ 3 u x) (ht : LowerTest u ψ x a)
    (hL : ∀ b c, D2 u x (L b) c = fderiv ℝ (defect u ψ) x b a c)
    (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ y in 𝓝 x, y ≠ x → ((ψ * directionForm a) + correctionTerm (D2 u x) L x) y -
      δ * penalty L x y < D2 u y a a := by
  have hp : 0 < δ/4 := by positivity
  filter_upwards [first_error hu ht hL hp,second_error hu ht hp,
    defect_nonneg ht,hu.eventually (by simp)] with y h₁ h₂ h₃ hy hne
  let p := L (y-x)
  have he := h₃ (a-p)
  let H := defect u ψ y
  rw [map_sub,map_sub] at he
  change 0 ≤ H a a - H p a - (H a p - H p p) at he
  have hs : H p a = H a p := defect_symm (cd3_to2 hy) _ _ _
  rw [hs] at he
  have hh : 0 < ‖y-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hi : 2 * (δ/4 * ‖y-x‖ * ‖p‖) + δ/4 * ‖p‖ * ‖p‖ <
      δ * (‖y-x‖^2 + ‖p‖^2) := by
    linarith only [mul_nonneg hd.le (sq_nonneg (‖y-x‖ - ‖p‖)),
      mul_nonneg hd.le (sq_nonneg ‖p‖),mul_pos hd (sq_pos_of_pos hh)]
  change ψ y * D2 w y a a + D2 u x p p - δ * (‖y-x‖^2 + ‖p‖^2) < D2 u y a a
  change 0 ≤ (D2 u y a a - ψ y * D2 w y a a) - H a p - (H a p - H p p) at he
  have hi₁ : D2 u x p p - H a p ≤ δ/4 * ‖y-x‖ * ‖p‖ := h₁ p
  have hi₂ : H p p - D2 u x p p ≤ δ/4 * ‖p‖ * ‖p‖ := h₂ p
  linarith only [he,hi,hi₁,hi₂]

end CapillaryCM.FRT
