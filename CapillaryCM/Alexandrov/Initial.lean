import CapillaryCM.Alexandrov.Estimate

/-! # Solvability for the normalized trace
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

def tracePart (n : ℕ) (_ : E n) : DualMat n := slot 1 1 1

theorem trace_elliptic (hn : 0 < n) (hR : 0 < R) : Elliptic R (tracePart n) 0 := by
  refine ⟨fun _ _ => contDiffAt_const,fun _ _ => contDiffAt_const,?_,?_,?_⟩
  · intro x hx z hz
    have hi : (1:Mat n).PosDef := Matrix.PosDef.one
    exact FullDisk.slot_pos le_rfl hn hi.posSemidef hi (md_pos hi hi _) hz
  · intro x hx M
    have hz : x ≠ 0 := norm_ne_zero_iff.mp (hR.trans_eq hx.symm).ne'
    simpa only [mirror_one hz,tracePart] using! slot_mirror hz 1 1 1 M
  · intro u v hu hv
    have he (f : E n → ℝ) :
        op (tracePart n) 0 f = mixedVariation 1 (parabola R) (parabola R) f := by
      funext y
      simp only [op,tracePart,mixedVariation,Pi.zero_apply,zero_mul,add_zero,parabola_Hess]
    rw [pair,pair,he,he]
    exact self_adjoint hR le_rfl hn (parabola_cap _ _) (parabola_pos _ hR) (parabola_cap _ _)
      hu.reg hu.robin hv.reg hv.robin

theorem trace_start (hn : 0 < n) (hR : 0 < R) (hα : 0 < α) (ha : α < 1)
    (hb : C3 R b) (hr : Robin R b) (hp : Positive R b) :
    ∃ D : FullDisk.Lin n R α, Acts D (tracePart n) 0 b ∧ Function.Surjective D := by
  have h := trace_elliptic hn hR
  obtain ⟨u,hu,he⟩ := FullDisk.exists_quad n hR ha.le
  let T := FullDisk.linearization 1 u u
  let P := FullDisk.horizontalMoment (n:=n) R hα ha.le
  have hi : (T + P).IsInvertible := ContinuousLinearMap.isInvertible_iff_bijective.mpr
    (FullDisk.corrected_isomorphism hR hα ha le_rfl hn hu hu)
  have ht : FullDisk.Represents T (tracePart n) 0 := by
    refine ⟨h.principal ha.le,holds_c1 ha.le (disk_compact _ _) (fun _ _ => contDiffAt_const),?_⟩
    intro v x hx
    have hh := disk_Hess_eq hR hu.cap.reg (parabola_cap _ _).reg he hx
    rw [raw_apply _ hx,FullDisk.linearization_apply hR hn hu.pos,mixedVariation]
    simp only [hh,parabola_Hess,tracePart,Nat.cast_one,one_mul,Pi.zero_apply,zero_mul,sub_zero]
  obtain ⟨L,hL⟩ := h.order_one hR hα ha.le hb hp
  let D := T + L ∘L FullDisk.inclusion hα.le
  have hd : Acts D (tracePart n) 0 b := acts_add hα ht hL
  have hc : IsCompactOperator ((T + P) - D) := by
    rw [show T + P - D = P - L ∘L FullDisk.inclusion hα.le from add_sub_add_left_eq_sub _ _ _]
    exact (FullDisk.horizontalMoment_compact R hα ha.le).sub
      ((FullDisk.inclusion_compact hα).clm_comp L)
  exact ⟨D,hd,(CapillaryLp.LLN.compact_perturbation hi hc
    (hd.inj h hR ⟨hb.c2,hr⟩ hp)).surjective⟩

end CapillaryCM.Alexandrov
