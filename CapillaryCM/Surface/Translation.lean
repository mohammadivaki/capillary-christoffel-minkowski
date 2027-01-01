import CapillaryCM.Surface.Contacts

/-! # Positive support after horizontal translation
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


open Matrix CapillaryCM.Round

variable {a₁ b₁ : E n} {c : ℝ}

theorem StrictSupport.pole (h : StrictSupport R u) (hn : 0 < n) (hr : 0 < R) (hR : R ≤ 1) :
    0 < u 0 := by
  let a := R • e (⟨0,hn⟩ : Fin n)
  have ha : ‖a‖ = R := rim_norm hr (norm_e _)
  have hm := mem_disk.mpr ha.le
  have hn' : a ≠ 0 := norm_ne_zero_iff.mp (ha.trans_ne hr.ne')
  have hp := h.separation hr hR hm (zero_mem_disk n hr.le) hn'
  rw [Round.contact,stereo_pair,altitude,height_boundary h.robin ha,Round.rescale] at hp
  simp only [inner_zero_right,mul_zero,zero_mul,add_zero] at hp
  exact pos_of_mul_pos_right hp (scale_pos _).le

theorem StrictSupport.positive (h : StrictSupport R u) (hn : 0 < n) (hr : 0 < R) (hR : R ≤ 1) :
    Positive R (u-⇑(fderiv ℝ u 0)) := by
  intro x hx
  have hh := h.pole hn hr hR
  by_cases hz : x = 0
  · simpa only [hz,Pi.sub_apply,map_zero,sub_zero] using hh
  have ht := h.separation hr hR (zero_mem_disk _ hr.le) hx (Ne.symm hz)
  have hc : 0 ≤ scale x - 1 := by
    rw [scale,sub_nonneg,le_div_iff₀ (by positivity)]
    nlinarith [sq_le_sq₀ (norm_nonneg x) zero_le_one |>.mpr ((mem_disk.mp hx).trans hR)]
  have he : 0 < altitude u 0 := by rw [altitude,height_zero]; exact mul_pos (scale_pos _) hh
  rw [Round.contact,stereo_pair,Round.foot,smul_zero,add_zero,inner_gradient_left,Round.rescale] at ht
  exact sub_pos.mpr ((mul_lt_mul_iff_right₀ (scale_pos x)).mp
    ((le_add_of_nonneg_right (mul_nonneg he.le hc)).trans_lt ht))

theorem translated_height (hu : DifferentiableAt ℝ u x) (L : E n →L[ℝ] ℝ) :
    height (u-⇑L) x = height u x := by
  rw [height,fderiv_sub hu L.differentiableAt,L.hasFDerivAt.fderiv]
  change u x - L x - (fderiv ℝ u x x - L x) = _
  rw [sub_sub_sub_cancel_right,height]

theorem translated_tensor (hu : ContDiffAt ℝ 2 u x) (L : E n →L[ℝ] ℝ) :
    tensorMat (u-⇑L) x = tensorMat u x := by
  rw [tensorMat,Hess_sub hu L.contDiff.contDiffAt,linear_hess,sub_zero,
    translated_height (cd2_diff hu),tensorMat]

theorem StrictSupport.shift (h : StrictSupport R u) (L : E n →L[ℝ] ℝ) : StrictSupport R (u-⇑L) := by
  refine ⟨fun _ hx => (h.reg _ hx).sub L.contDiff.contDiffAt,fun x hx => ?_,fun x hx => ?_⟩
  · rw [fderiv_sub (h.reg.diff (mem_disk.mpr hx.le)) L.differentiableAt,L.hasFDerivAt.fderiv]
    change fderiv ℝ u x x - L x = u x - L x
    rw [h.robin _ hx]
  rw [translated_tensor (h.reg _ hx)]
  exact h.pd _ hx

end CapillaryCM.Surface
