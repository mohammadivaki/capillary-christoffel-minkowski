import CapillaryCM.Alexandrov.Initial

/-! # Continuation for the weighted equation
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.Alexandrov

open CapillaryLp CapillaryLp.DiskSpace

variable {n k m j : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {u v w₀ f : E n → ℝ} {b d g w : E n → ℝ} {A B : E n → DualMat n} {t : ℝ}

open CapillaryLp.FullDisk

variable {T D : FullDisk.Lin n R α} {L : Low n R α}

def mix {X : Type} [AddCommGroup X] [Module ℝ X] (t : ℝ) (P Q : X) :=
  (1-t) • P + t • Q

theorem op_mix (u : E n → ℝ) (x : E n) (t : ℝ) :
    op (mix t A B) (mix t d g) u x = (1-t) * op A d u x + t * op B g u x := by
  change ((1-t) * A x (Hess u x) + t * B x (Hess u x)) +
    ((1-t) * d x + t * g x) * height u x = _
  unfold op
  ring

theorem Elliptic.pair_mix (h : Elliptic R A d) (h' : Elliptic R B g)
    (hu : Test R u) (hv : Test R v) (t : ℝ) :
    pair R (mix t A B) (mix t d g) u v = (1-t) * pair R A d u v + t * pair R B g u v := by
  have hc : ContinuousOn (fun x => (1-t) * (u x * op A d v x)) (disk n R) :=
    continuousOn_const.mul (hu.reg.cont.mul (h.cont hv))
  have hd : ContinuousOn (fun x => t * (u x * op B g v x)) (disk n R) :=
    continuousOn_const.mul (hu.reg.cont.mul (h'.cont hv))
  unfold pair integralPair
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add (hc.integrableOn_compact (disk_compact _ _)) (hd.integrableOn_compact (disk_compact _ _))]
  refine setIntegral_congr_fun (disk_compact n R).measurableSet fun x _ => ?_
  rw [op_mix]
  ring

theorem Elliptic.segment (h : Elliptic R A d) (h' : Elliptic R B g)
    (ht : t ∈ Icc (0:ℝ) 1) : Elliptic R (mix t A B) (mix t d g) := by
  constructor
  · intro x hx
    have hs (c : ℝ) (P : E n → DualMat n) (hp : ContDiffAt ℝ 1 P x) :
        ContDiffAt ℝ 1 (fun y => c • P y) x :=
      (c • ContinuousLinearMap.id ℝ (DualMat n)).contDiff.contDiffAt.comp x hp
    exact (hs (1-t) A (h.reg _ hx)).add (hs t B (h'.reg _ hx))
  · intro x hx
    exact ((h.lower _ hx).const_smul (1-t)).add ((h'.lower _ hx).const_smul t)
  · intro x hx z hz
    let M := CapillaryLp.outer z z
    change 0 < (1-t) * A x M + t * B x M
    have hl := h.pos x hx z hz
    have hu := h'.pos x hx z hz
    rcases ht.1.eq_or_lt with he|he
    · simpa [← he,M] using hl
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hl.le) (mul_pos he hu)
  · intro x hx M
    change (1-t) * A x _ + t * B x _ = (1-t) * A x M + t * B x M
    rw [h.rim _ hx,h'.rim _ hx]
  · intro u v hu hv
    rw [h.pair_mix h' hu hv,h.pair_mix h' hv hu,h.green hu hv,h'.green hu hv]

theorem Acts.segment (hD : Acts D A d b) (hT : Acts T B g b) (t : ℝ) :
    Acts (mix t D T) (mix t A B) (mix t d g) b := by
  intro u p
  change (1-t) * (D u).val p + t * (T u).val p = _
  rw [hD,hT]
  simp only [shifted,potential,op_mix,div_eq_mul_inv]
  ring

theorem Elliptic.surjective (h : Elliptic R A d) (hn : 0 < n) (hR : 0 < R)
    (hα : 0 < α) (ha : α < 1) (hb : C3 R b) (hr : Robin R b) (hp : Positive R b) :
    ∃ T : FullDisk.Lin n R α, Acts T A d b ∧ Function.Surjective T := by
  obtain ⟨D,hD,hs⟩ := trace_start hn hR hα ha hb hr hp
  obtain ⟨T,hT⟩ := h.realizes hR hα ha.le hb hp
  let L (t : ℝ) := mix t D T
  have hc : ContinuousOn L (Icc 0 1) := by unfold L mix; fun_prop
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ∃ C : ℝ, ∀ v, ‖v‖ ≤ C * ‖L t v‖ :=
    (hD.segment hT t).estimate ((trace_elliptic hn hR).segment h ht) hn hR hα ha hb hr hp
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_forall_norm_le_mul_norm_apply hc he
  have hi : Function.Surjective (L 0) := by simpa [L,mix] using hs
  have ht := (isPreconnected_Icc.surjective_iff_of_forall_norm_le hc hC
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)).mp hi
  exact ⟨T,hT,by simpa [L,mix] using ht⟩

theorem Elliptic.solve (h : Elliptic R A d) (hn : 0 < n) (hR : 0 < R)
    (hb : C3 R b) (hr : Robin R b) (hp : Positive R b)
    (hv : Test R v) (he : pair R A d b v = 0) :
    ∃ u, Test R u ∧ EqOn (op A d u) (potential A d b * (u+v)) (disk n R) := by
  obtain ⟨T,hT,ht⟩ := h.surjective hn hR (by norm_num : (0:ℝ≥0) < 1/2) (by norm_num) hb hr hp
  have hc : Holds (1/2) (potential A d b * v) (disk n R) :=
    holds_c1 (by norm_num) (disk_compact _ _) (fun x hx =>
      (h.potential_reg hb hp hx).mul ((hv.reg x hx).of_le (by norm_num)))
  obtain ⟨z,hz⟩ := into_data (by norm_num : (0:ℝ≥0) < 1/2) hc
  obtain ⟨u,rfl⟩ := ht z
  have hu : Test R (FullDisk.lift u) := ⟨FullDisk.lift_c2 hR _,FullDisk.lift_robin hR _⟩
  refine ⟨_,hu,h.equation hR ⟨hb.c2,hr⟩ hp hu hv (fun x hx => ?_) he⟩
  exact (hT u ⟨x,hx⟩).symm.trans (hz ⟨x,hx⟩)

end CapillaryCM.Alexandrov
