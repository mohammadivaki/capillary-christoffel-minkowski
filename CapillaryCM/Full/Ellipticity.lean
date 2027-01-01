import CapillaryCM.Full.Curvature
import CapillaryLp.WeakIso
import CapillaryLp.TraceMetric

/-! # Ellipticity through the determinant case

Adapted from the linearization and positive level set proofs in CapillaryLp for the full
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

/-- Ellipticity also holds for k = n on a positive level set. -/
theorem slot_pos (hk : 1 ≤ k) (hkn : k ≤ n)
    {A P : Mat n} (ha : A.PosSemidef) (hp : P.PosDef) (hm : 0 < md k A P) (hx : x ≠ 0) :
    0 < slot k A P (CapillaryLp.outer x x) := by
  rcases hkn.lt_or_eq with h|rfl
  · exact DiskSpace.slot_pos_weak hk h ha hp hm hx
  rw [md_top] at hm
  have hd := ha.posDef_iff_det_ne_zero.mpr hm.ne'
  have hn : 0 < k := hk
  have he : copies k k A P = copies k 1 A A := by
    funext i
    simp [copies,i.isLt]
  rw [slot_apply hn,he,← slot_apply hn]
  have hh : 0 < TraceEstimate.tr A (CapillaryLp.outer x x) := by
    rw [TraceEstimate.tr_outer hn hd,real_inner_comm,inner_act]
    simpa only [form,star_trivial] using hd.inv.dotProduct_mulVec_pos
      (show x.ofLp ≠ 0 by simpa)
  change 0 < ((k:ℝ) / A.det) * slot 1 A A (CapillaryLp.outer x x) at hh
  exact pos_of_mul_pos_right hh (div_nonneg (by positivity) hm.le)

theorem lift_holds (u : Solution n R α) : Holds α (lift u) (disk n R) :=
  ⟨_,(raw_holder _).congr (lift_in u).symm⟩

theorem D2_holds (hR : 0 < R) (u : Solution n R α) : Holds α (D2 (lift u)) (disk n R) :=
  ⟨_,(raw_holder _).congr (second_in hR u).symm⟩

theorem Hess_holds (hR : 0 < R) (u : Solution n R α) : Holds α (Hess (lift u)) (disk n R) :=
  ((D2_holds hR u).clm (matOf n)).congr (fun _ _ => matOf_Hess _ _)

def coeffData (z : Argument n R α) (x : E n) : CoeffData n :=
  (lift z.2 x,Hess (lift z.2) x,Hess (lift z.1.2) x)

theorem coeff_holds (hR : 0 < R) (z : Argument n R α) :
    Holds α (coeffData z) (disk n R) :=
  (lift_holds _).prod ((Hess_holds hR _).prod (Hess_holds hR _))

theorem derivative_represents (hR : 0 < R) (hα : 0 < α) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hu : Cap R (lift z.2)) (hp : Pos z.2) (hw : Cap R (lift z.1.2)) :
    Represents (derivative k z) (leading k z.1.1 ∘ coeffData z)
      (orderZero k z.1.1 ∘ coeffData z) := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · exact (coeff_holds hR z).comp (g:=leading k z.1.1) hα (disk_compact n R)
      (fun _ hx => leading_cd _ _ (hp _ hx))
  · intro x hx b hb
    rw [Function.comp_apply,leading_apply hkn]
    exact mul_pos (Real.rpow_pos_of_pos (hp _ hx) _)
      (mul_pos (by positivity) (slot_pos hk hkn (hu.Hess_posDef hx).posSemidef (hw.Hess_posDef hx)
        (md_pos (hu.Hess_posDef hx) (hw.Hess_posDef hx) k) hb))
  · intro x hx M
    have hn := outer_ne hR (show x ∈ DiskSpace.outer n R from hx.ge)
    have he := slot_mirror hn k (Hess (lift z.2) x) (Hess (lift z.1.2) x) M
    rw [Hess_mirror hR hu.reg (lift_robin hR _) hx,Hess_mirror hR hw.reg (lift_robin hR _) hx] at he
    simp only [Function.comp_apply,leading_apply hkn,coeffData,he]
  · exact (coeff_holds hR z).comp (g:=orderZero k z.1.1) hα (disk_compact n R)
      (fun _ hx => orderZero_cd _ _ (hp _ hx))
  · intro v x hx
    rw [derivative_raw hR hkn hp v hx,Function.comp_apply,Function.comp_apply,leading_apply hkn]
    simp only [variation,mixedVariation,mixedHess,orderZero,coeffData]
    ring

end CapillaryLp.FullDisk
