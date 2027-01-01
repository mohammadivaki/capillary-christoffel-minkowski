import CapillaryCM.Full.Isomorphism
import CapillaryLp.LLNCompactValue

/-! # A compact zeroth order perturbation for the regularity argument

Adapted from the change of exponent and compactness proofs in CapillaryLp for the full
Robin space, including the horizontal translation modes.
-/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.FullDisk

open CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {k : ℕ} {a : ℝ} {w₀ u v : Solution n R α} {z : Argument n R α}

def scalePower (c : ℝ) (z : ℝ × ℝ) := z.1 * z.2 ^ c

def shiftData (c : ℝ) (w : Target n R α × H n R α ℝ) :=
  project (post (scalePower c) (HolderSpace.prodMkL (w.1.val,w.2)))

theorem scalePower_near {z : ℝ × ℝ} (hz : 0 < z.2) (c : ℝ) : SmoothNear (scalePower c) z := by
  filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds hz)] with r hr
  exact contDiffAt_fst.mul (contDiffAt_snd.rpow_const_of_ne (show 0 < r.2 from hr).ne')

theorem shiftData_smooth {w : Target n R α × H n R α ℝ} (hw : ∀ p : disk n R, 0 < w.2 p)
    (c : ℝ) : ContDiffAt ℝ ∞ (shiftData c) w := by
  have hh (p : disk n R) : SmoothNear (scalePower c) (HolderSpace.prodMkL (w.1.val,w.2) p) := by
    rw [HolderSpace.prodMkL_apply]
    exact scalePower_near (hw p) _
  exact project.contDiff.contDiffAt.comp w ((post_smooth hh).1.comp w
    (HolderSpace.prodMkL.contDiff.contDiffAt.comp w
      (((target n R α).subtypeL.contDiff.contDiffAt.comp w contDiffAt_fst).prodMk contDiffAt_snd)))

theorem shiftData_apply (hR : 0 < R) (hu : Pos u) (f : Target n R α) (c : ℝ) (p : disk n R) :
    (shiftData c (f,value u)).val p = f.val p * lift u p ^ c := by
  let G (x : E n) := raw f.val x * lift u x ^ c
  have hh (q : disk n R) :
      SmoothNear (scalePower c) (HolderSpace.prodMkL (f.val,value u) q) := by
    rw [HolderSpace.prodMkL_apply,value_apply,jet_at hR]
    exact scalePower_near (hu _ q.2) _
  have hs (q : disk n R) : post (scalePower c) (HolderSpace.prodMkL (f.val,value u)) q = G q := by
    rw [(post_smooth hh).2.self_of_nhds q,HolderSpace.prodMkL_apply,value_apply,jet_at hR]
    simp only [scalePower,G,raw_coe]
  rw [shiftData,project_eq hs]
  simp only [G,raw_coe]

def powerL (hR : 0 < R) (hu : Pos u) (c : ℝ) : Target n R α →L[ℝ] Target n R α where
  toFun f := shiftData c (f,value u)
  map_add' f g := by
    refine Subtype.ext (HolderSpace.ext fun p => ?_)
    change (shiftData c (f+g,value u)).val p =
      (shiftData c (f,value u)).val p + (shiftData c (g,value u)).val p
    rw [shiftData_apply hR hu,shiftData_apply hR hu,shiftData_apply hR hu]
    exact add_mul _ _ _
  map_smul' t f := by
    refine Subtype.ext (HolderSpace.ext fun p => ?_)
    change (shiftData c (t • f,value u)).val p = t * (shiftData c (f,value u)).val p
    rw [shiftData_apply hR hu,shiftData_apply hR hu]
    exact mul_assoc _ _ _
  cont := by
    apply continuous_iff_continuousAt.mpr
    intro f
    have hh (p : disk n R) : 0 < value u p := by
      rw [value_apply,jet_at hR]
      exact hu _ p.2
    exact (shiftData_smooth (w:=(f,value u)) hh c).continuousAt.comp
      (f:=fun g : Target n R α => (g,value u)) (x:=f)
      (show ContinuousAt (fun g : Target n R α => (g,value u)) f from
        continuousAt_id.prodMk continuousAt_const)

theorem powerL_apply (hR : 0 < R) (hu : Pos u) (c : ℝ) (f : Target n R α)
    (p : disk n R) : (powerL hR hu c f).val p = f.val p * lift u p ^ c :=
  shiftData_apply hR hu f c p

theorem powerL_bijective (hR : 0 < R) (hu : Pos u) (c : ℝ) :
    Function.Bijective (powerL hR hu c) := by
  have he (c : ℝ) (f : Target n R α) : powerL hR hu (-c) (powerL hR hu c f) = f := by
    refine Subtype.ext (HolderSpace.ext fun p => ?_)
    rw [powerL_apply,powerL_apply,mul_assoc,← Real.rpow_add (hu _ p.2),add_neg_cancel,
      Real.rpow_zero,mul_one]
  exact ⟨Function.LeftInverse.injective (he c),fun f => ⟨powerL hR hu (-c) f,by
    simpa only [neg_neg] using he (-c) f⟩⟩

theorem zeroth_compact (hR : 0 < R) (hα : 0 < α) (ha : α ≤ 1)
    (D : Lin n R α) {f : E n → ℝ} (hf : Holds α f (disk n R))
    (he : ∀ v, EqOn (raw (D v).val) (fun x => f x * lift v x) (disk n R)) :
    IsCompactOperator D := by
  apply DiskSpace.LLN.dominated_compact (inclusion_injective hα.le)
    ((inclusion_compact hα).isCompact_closure_image_closedBall 1)
  let I := {v : Solution n R α // ‖FullDisk.inclusion hα.le v‖ ≤ 1}
  have hb (v : I) := jet_bound (M:=1) hR hα.le v.2
  have hv : Uniform α (fun v : I => lift v.val) (disk n R) :=
    ⟨_,1,fun v => ⟨(hb v).val_holder (lift_c2 hR _) ha,(hb v).val⟩⟩
  have hc : Uniform α (fun i : I => raw (D i.val).val) (disk n R) :=
    ((hf.uniform (ι:=I) hα (disk_compact _ _)).mul hv).congr (fun i => (he i.val).symm)
  exact DiskSpace.LLN.holder_norm_bound (v:=fun i : I => (D i.val).val) hc

structure RegularInput (k : ℕ) (z : Argument n R α) : Prop where
  left : Strict z.2
  right : Strict z.1.2
  lo : 0 < z.1.1
  hi : z.1.1 < k

theorem RegularInput.inj (h : RegularInput k z) (hR : 0 < R) (hk : 1 ≤ k)
    (hkn : k ≤ n) : Function.Injective (derivative k z) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  apply solution_ext hR
  rw [map_zero]
  refine linear_kernel_positive hR hk hkn h.left.cap h.left.pos h.right.cap
    (lift_c2 hR v) (lift_robin hR v) h.lo h.hi ?_
  intro x hx
  have he := (derivative_raw hR hkn h.left.pos v hx).symm
  rw [hv,Submodule.coe_zero,raw_zero,Pi.zero_apply,variation] at he
  exact (mul_eq_zero.mp he).resolve_left (Real.rpow_pos_of_pos (h.left.pos _ hx) _).ne'

theorem derivative_surjective (hR : 0 < R) (hα : 0 < α) (ha : α < 1)
    (hk : 1 ≤ k) (hkn : k ≤ n) (h : RegularInput k z) :
    Function.Surjective (derivative k z) := by
  let T := linearization k z.2 z.1.2
  let P := horizontalMoment (n:=n) R hα ha.le
  let A := powerL hR h.left.pos (-z.1.1)
  have hi : (A ∘L (T + P)).IsInvertible :=
    ContinuousLinearMap.isInvertible_iff_bijective.mpr ((powerL_bijective hR h.left.pos _).comp
      (corrected_isomorphism hR hα ha hk hkn h.left h.right))
  have hr := derivative_represents hR hα hk hkn h.left.cap h.left.pos h.right.cap
  have hc : IsCompactOperator ((A ∘L T) - derivative k z) := by
    apply zeroth_compact hR hα ha.le _ hr.lower
    intro v x hx
    rw [raw_apply _ hx]
    change (powerL hR h.left.pos (-z.1.1) (linearization k z.2 z.1.2 v)).val ⟨x,hx⟩ -
      (derivative k z v).val ⟨x,hx⟩ = _
    rw [powerL_apply,linearization_apply hR hkn h.left.pos,
      derivative_apply hR hkn h.left.pos]
    simp only [Function.comp_apply,orderZero,variation,coeffData,mixedHess]
    ring
  have hc' : IsCompactOperator ((A ∘L (T + P)) - derivative k z) := by
    rw [ContinuousLinearMap.comp_add,add_sub_right_comm]
    exact hc.add ((horizontalMoment_compact R hα ha.le).clm_comp A)
  exact (CapillaryLp.LLN.compact_perturbation hi hc' (h.inj hR hk hkn)).surjective

end CapillaryLp.FullDisk
