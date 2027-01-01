import CapillaryCM.Full.Ellipticity
import CapillaryCM.Full.Base

/-! # The unshifted linearization modulo horizontal translations

The finite rank term is the horizontal linear form with coefficients ∫ s ζᵢ dσ.
Self-adjointness forces these coefficients to vanish for balanced data.
-/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.FullDisk

open CapillaryLp.DiskSpace
open Matrix
open scoped Matrix.Norms.Elementwise

variable {n k : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}
    {a : ℝ} {w₀ u v : Solution n R α} {z : Argument n R α}


def linearization (k : ℕ) (u w₀ : Solution n R α) : Lin n R α :=
  derivative k ((0,w₀),u)

theorem linearization_apply (hR : 0 < R) (hk : k ≤ n) (hu : Pos u)
    (w₀ v : Solution n R α) (p : disk n R) :
    (linearization k u w₀ v).val p = (k:ℝ) * mixedVariation k (lift u) (lift w₀) (lift v) p := by
  rw [linearization,derivative_apply hR hk (show Pos ((0,w₀),u).2 from hu)]
  simp [variation]

theorem corrected_injective (hR : 0 < R) (hα : 0 < α) (ha : α ≤ 1) (hk : 1 ≤ k)
    (hkn : k ≤ n) (hu : Strict u) (hw : Strict w₀) :
    Function.Injective (linearization k u w₀ + horizontalMoment (n:=n) R hα ha) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  apply solution_ext hR
  rw [map_zero]
  apply CapillaryCM.corrected_kernel hR (hk.trans hkn) hk hkn hu.cap hu.pos hw.cap (lift_c2 hR v)
    (lift_robin hR _)
  intro x hx
  let p : disk n R := ⟨x,hx⟩
  have he : (linearization k u w₀ v).val p + (horizontalMoment (n:=n) R hα ha v).val p = 0 :=
    congrArg (fun y : Target n R α => y.val p) hv
  rw [linearization_apply hR hkn hu.pos,horizontalMoment_apply] at he
  exact he

theorem corrected_isomorphism (hR : 0 < R) (hα : 0 < α) (ha : α < 1) (hk : 1 ≤ k)
    (hkn : k ≤ n) (hu : Strict u) (hw : Strict w₀) :
    Function.Bijective (linearization k u w₀ + horizontalMoment (n:=n) R hα ha.le) := by
  refine ⟨corrected_injective hR hα ha.le hk hkn hu hw,?_⟩
  obtain ⟨b,hb,he⟩ := exists_quad n hR ha.le
  let U (t : ℝ) := (1-t) • b + t • u
  let W (t : ℝ) := (1-t) • b + t • w₀
  let P := horizontalMoment (n:=n) R hα ha.le
  let D (t : ℝ) := linearization k (U t) (W t) + P
  have hc : ContinuousOn D (Icc 0 1) := by
    intro t ht
    let V (t : ℝ) : Argument n R α := ((0,W t),U t)
    have hd : Continuous V := by unfold V W U; fun_prop
    have hu' : Pos (V t).2 := (hb.mix hu ht).pos
    exact (((derivative_cont k hu').comp hd.continuousAt).add continuousAt_const).continuousWithinAt
  have bound (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ∃ C : ℝ, ∀ v, ‖v‖ ≤ C * ‖D t v‖ := by
    have hu' : Strict (U t) := hb.mix hu ht
    have hw' : Strict (W t) := hb.mix hw ht
    have hr := derivative_represents (z:=((0,W t),U t)) hR hα hk hkn hu'.cap hu'.pos hw'.cap
    obtain ⟨C,_,hC⟩ := corrected_coercive hr (by omega) hR hα ha
      (corrected_injective hR hα ha.le hk hkn hu' hw')
    exact ⟨C,hC⟩
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_forall_norm_le_mul_norm_apply hc bound
  have hbase : Base (linearization k b b) k := by
    intro v p
    have hh := disk_Hess_eq hR hb.cap.reg (parabola_cap _ _).reg he p.2
    rw [linearization_apply hR hkn hb.pos,mixedVariation,hh,parabola_Hess]
    rfl
  have hinit := hbase.surjective (hk.trans hkn) hk hkn hR hα ha
    (derivative_represents (z:=((0,b),b)) hR hα hk hkn hb.cap hb.pos hb.cap)
    (corrected_injective hR hα ha.le hk hkn hb hb)
  have ho : Function.Surjective (D 0) := by simpa [D,U,W,P] using hinit
  have hf := (isPreconnected_Icc.surjective_iff_of_forall_norm_le hc hC
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)).mp ho
  simpa [D,U,W,P] using hf

end CapillaryLp.FullDisk
