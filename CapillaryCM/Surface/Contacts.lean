import CapillaryCM.Surface.Identification
import CapillaryCM.Round.Wulff
import CapillaryLp.Principal

/-! # Strict separation of distinct contact points

Subtract a small constant before applying the supporting-plane estimate.
The modified support need not satisfy the Robin condition.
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

theorem StrictSupport.form_pos (h : StrictSupport R u) : Round.Strict R u := by
  intro x hx a ha
  have hh : 0 < form (tensorMat u x) a a := by
    simpa [form] using (h.pd x hx).dotProduct_mulVec_pos (show a.ofLp ≠ 0 by simpa)
  rw [← tensorMat_pair (h.reg _ hx)]
  exact mul_pos (scale_pos _) hh

theorem StrictSupport.lower (h : StrictSupport R u) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ disk n R, ∀ b : E n, c * ‖b‖^2 ≤ form (tensorMat u x) b b := by
  have hc : IsCompact (tensorMat u '' disk n R) :=
    (disk_compact _ _).image_of_continuousOn (fun _ hx =>
      (tensorMat_cont (h.reg _ hx)).continuousWithinAt)
  have he : Continuous (fun z : Mat n × E n => form z.1 z.2 z.2) := by
    simp_rw [← inner_act]
    exact (((action n).continuous.comp continuous_fst).clm_apply continuous_snd).inner continuous_snd
  obtain ⟨c,hc',hl⟩ := compact_positive (hc.prod (isCompact_sphere (0:E n) 1)) he.continuousOn (by
    rintro ⟨P,a⟩ ⟨⟨x,hx,rfl⟩,ha⟩
    have hn : a ≠ 0 := norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp ha]; norm_num)
    simpa [form] using (h.pd _ hx).dotProduct_mulVec_pos (show a.ofLp ≠ 0 by simpa))
  exact ⟨c,hc',fun x hx => unit_lower fun b hb => hl (tensorMat u x,b)
    ⟨mem_image_of_mem _ hx,mem_sphere_zero_iff_norm.mpr hb⟩⟩

theorem subtract_const (hu : ContDiffAt ℝ 2 u x) (t : ℝ) :
    tensorMat (u - fun _ => t) x = tensorMat u x - t • 1 := by
  have he : Hess (fun _ : E n => t) x = 0 := by ext; simp
  rw [tensorMat,Hess_sub hu contDiffAt_const,he,sub_zero,tensorMat,height,height,
    fderiv_sub (cd2_diff hu) (differentiableAt_const _),fderiv_fun_const,sub_zero,Pi.sub_apply,
    sub_right_comm,sub_smul,add_sub_assoc]

theorem StrictSupport.shrink (h : StrictSupport R u) :
    ∃ t : ℝ, 0 < t ∧ Round.Strict R (u - fun _ => t) := by
  obtain ⟨c,hc,h₀⟩ := h.lower
  refine ⟨c/2,by positivity,fun x hx b hb => ?_⟩
  have he : ContDiffAt ℝ 2 (u - fun _ => c/2) x := (h.reg _ hx).sub contDiffAt_const
  rw [← tensorMat_pair he,subtract_const (h.reg _ hx),form_sub,form_smul,form_one,
    real_inner_self_eq_norm_sq]
  exact mul_pos (scale_pos _) (sub_pos.mpr ((mul_lt_mul_of_pos_right (half_lt_self hc)
    (sq_pos_of_pos (norm_pos_iff.mpr hb))).trans_le (h₀ _ hx _)))

theorem StrictSupport.separation (h : StrictSupport R u) (hr : 0 < R) (hR : R ≤ 1) (hx : x ∈ disk n R)
    (hy : y ∈ disk n R) (hne : x ≠ y) :
    ⟪Round.contact u x,stereo y⟫ < Round.rescale u y := by
  obtain ⟨t,ht,hs⟩ := h.shrink
  have hc : C2 R (u - fun _ => t) := fun _ hz => (h.reg _ hz).sub contDiffAt_const
  have hh := planes_strict hr hR hc hs hx hy
  rw [stereo_gap,Round.rescale,altitude,height,fderiv_sub (h.reg.diff hx)
    (differentiableAt_const _),fderiv_fun_const,sub_zero,Pi.sub_apply,Pi.sub_apply] at hh
  rw [stereo_gap,Round.rescale,altitude,height]
  have hp := mul_pos (mul_pos (scale_pos y) (mul_pos (scale_pos x) ht))
    (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)))
  linarith only [hh,hp]

theorem StrictSupport.injective (h : StrictSupport R u) (hr : 0 < R) (hR : R ≤ 1) :
    InjOn (Round.contact u) (disk n R) := by
  intro x hx y hy he
  by_contra hne
  have hh := h.separation hr hR hx hy hne
  rw [he,contact_value] at hh
  exact lt_irrefl _ hh

end CapillaryCM.Surface
