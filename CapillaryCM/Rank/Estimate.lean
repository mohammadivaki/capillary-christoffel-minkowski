import CapillaryCM.Rank.Equation

/-! # A uniform constant for all lower tests

The estimates of CapillaryLp.RankEstimate and TestBound only require
continuity of the third derivatives up to the boundary of the ball.
-/
noncomputable section

open Set Metric Filter Topology Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.FRT

open CapillaryLp CapillaryLp.RankEquation

variable {n k : ℕ} {R A C r : ℝ} {a b c x y : E n} {u v f ψ : E n → ℝ}

namespace BallEq

theorem first_cont {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : F → G} {p : F}
    (h : ContDiffAt ℝ 1 g p) : ContinuousAt (fderiv ℝ g) p :=
  (h.fderiv_right (m := 0) (by simp)).continuousAt

section
variable {X : Type*} [TopologicalSpace X] {p : X}
  {l m z : X → E n} {r t : X → ℝ} {A : X → Mat n}

set_option maxHeartbeats 1000000 in
theorem cont_expansion (h : BallEq R k f u) (hl : ContinuousAt l p)
    (hm : ContinuousAt m p) (hr : ContinuousAt r p) (ht : ContinuousAt t p)
    (hz : ContinuousAt z p) (hx : l p ∈ disk n R) (hne : m p ≠ 0) :
    ContinuousAt (fun y => expansion k u (l y) (m y) (r y) (t y) (z y)) p := by
  let L (y : X) := (l y,Hess u (l y))
  have hu := cd3_Hess (h.reg _ hx)
  have hc : ContinuousAt L p := hl.prodMk (hu.continuousAt.comp hl)
  have hg : ContDiffAt ℝ 2 (operator k) (L p) := recipSigma_cd (h.level _ hx)
  have hD := (cd2_D_cont hg).comp (f := L) hc
  have hQ := (cd2_DD_cont hg).comp (f := L) hc
  have hb := ((first_cont hu).comp hl).clm_apply hm
  have ho := cont_omitted hl hm ht hz hne
  have hv := cont_symOuter (cont_act (cont_hw hl) hm) ((drift_cd (l p)).continuousAt.comp hl)
  have h0 : ContinuousAt (fun _ : X => (0:E n)) p := continuousAt_const
  have h1 := (hQ.clm_apply (hm.prodMk (hb.add hb))).clm_apply (h0.prodMk (ht.smul hv))
  have h2 := hD.clm_apply (h0.prodMk (cont_firstPart hl hm ht hz))
  have h3 := (hQ.clm_apply (h0.prodMk ((hb.add hb).sub (hr.smul ho)))).clm_apply (h0.prodMk ho)
  exact (h1.add h2).add h3

set_option maxHeartbeats 600000 in
theorem cont_rankCoeff (h : BallEq R k f u) (hl : ContinuousAt l p)
    (hm : ContinuousAt m p) (hr : ContinuousAt r p) (ht : ContinuousAt t p)
    (hz : ContinuousAt z p) (hx : l p ∈ disk n R) (hne : m p ≠ 0) :
    ContinuousAt (fun y => testCoeff k u (l y) (m y) (r y) (t y) (z y)) p := by
  have hp := cont_wPair hl hm
  have h1 := h.cont_expansion hl hm hr ht hz hx hne
  have hs : ContinuousAt (fun y => Hess u (l y)) p := (cd3_Hess (h.reg _ hx)).continuousAt.comp hl
  have h3 := (cont_lin hl hs (h.level _ hx)).clm_apply (cont_productPart hl hm ht hz)
  exact ((h1.sub h3).div hp (D2_w_pos _ hne).ne')

end

/-- At contact the value and gradient are those of a directional Rayleigh quotient. -/
theorem contact_bound (h : BallEq R k f u) :
    ∃ B : ℝ, ∀ x ∈ disk n R, ∀ ψ a, LowerTest u ψ x a → ψ x + ‖gradient ψ x‖ ≤ B := by
  let S := disk n R ×ˢ sphere (0:E n) 1
  let W (p : E n × E n) := D2 w p.1 p.2 p.2
  let Q (p : E n × E n) := D2 u p.1 p.2 p.2 / W p
  let P (p : E n × E n) := act (fderiv ℝ (Hess u) p.1 p.2) p.2
  let T (p : E n × E n) := act (fderiv ℝ (Hess w) p.1 p.2) p.2
  let F (p : E n × E n) := Q p + ‖(W p)⁻¹ • (P p - Q p • T p)‖
  have hc : ContinuousOn F S := by
    intro p hp
    have hu := h.reg _ hp.1
    have ha : p.2 ≠ 0 := norm_pos_iff.mp
      (by rw [mem_sphere_zero_iff_norm.mp hp.2]; norm_num)
    have hw : ContinuousAt W p := cont_wPair continuousAt_fst continuousAt_snd
    have hn : W p ≠ 0 := (D2_w_pos _ ha).ne'
    have hq : ContinuousAt Q p :=
      ((((cd2_D2_cont (cd3_to2 hu)).comp continuousAt_fst).clm_apply
        continuousAt_snd).clm_apply continuousAt_snd).div hw hn
    have hi : ContinuousAt P p := cont_act
      (((first_cont (cd3_Hess hu)).comp continuousAt_fst).clm_apply continuousAt_snd)
      continuousAt_snd
    have hj : ContinuousAt T p := cont_act (cont_hwD continuousAt_fst continuousAt_snd)
      continuousAt_snd
    exact (hq.add (((hw.inv₀ hn).smul (hi.sub (hq.smul hj))).norm)).continuousWithinAt
  have hs : IsCompact S := (disk_compact n R).prod (isCompact_sphere _ _)
  obtain ⟨B,hB⟩ := hs.bddAbove_image hc
  refine ⟨B,fun x hx ψ a ht => ?_⟩
  have h₁ : F (x,a) ≤ B := hB ⟨(x,a),⟨hx,mem_sphere_zero_iff_norm.mpr ht.unit⟩,rfl⟩
  have hn : W (x,a) ≠ 0 := (D2_w_pos _ ht.ne).ne'
  have hq : Q (x,a) = ψ x := (div_eq_iff hn).mpr ht.contact
  have hi : P (x,a) = W (x,a) • gradient ψ x + ψ x • T (x,a) :=
    ht.third_bound (h.reg _ hx)
  unfold F at h₁
  rwa [hq,hi,add_sub_cancel_right,inv_smul_smul₀ hn] at h₁

theorem test_bound (h : BallEq R k f u) :
    ∃ C : ℝ, 0 ≤ C ∧ TestBound R k u C := by
  obtain ⟨B,hB⟩ := h.contact_bound
  let S := disk n R ×ˢ sphere (0:E n) 1 ×ˢ Icc (0:ℝ) B ×ˢ Icc (0:ℝ) 1 ×ˢ disk n 1
  let F (p : E n × E n × ℝ × ℝ × E n) :=
    testCoeff k u p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  have hc : ContinuousOn F S := by
    intro p hp
    have hn : p.2.1 ≠ 0 := norm_pos_iff.mp
      (by rw [mem_sphere_zero_iff_norm.mp hp.2.1]; norm_num)
    exact (h.cont_rankCoeff continuousAt_fst continuousAt_snd.fst continuousAt_snd.snd.fst
      continuousAt_snd.snd.snd.fst continuousAt_snd.snd.snd.snd hp.1 hn).continuousWithinAt
  have hs : IsCompact S := (disk_compact n R).prod ((isCompact_sphere _ _).prod
    (isCompact_Icc.prod (isCompact_Icc.prod (disk_compact n 1))))
  obtain ⟨C,hC⟩ := hs.bddAbove_image hc
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro x hx ψ a ht
  let r := ψ x + ‖gradient ψ x‖
  have hr : 0 ≤ r := add_nonneg ht.nonneg (norm_nonneg _)
  obtain ⟨t,ht',z,hz,he,hg⟩ := normalize_test ht.nonneg (gradient ψ x)
  have hm : (x,a,r,t,z) ∈ S :=
    ⟨mem_disk.mpr hx.le,mem_sphere_zero_iff_norm.mpr ht.unit,
      ⟨hr,hB _ (mem_disk.mpr hx.le) _ _ ht⟩,ht',hz⟩
  have hle : F (x,a,r,t,z) ≤ C := hC ⟨_,hm,rfl⟩
  exact (h.test_coeff hx ht he hg).trans
    (mul_le_mul_of_nonneg_right (hle.trans (le_max_left _ _)) hr)

end BallEq

end CapillaryCM.FRT
