import CapillaryCM.Alexandrov.IntervalFlux

/-! # The one-dimensional inequality and equality criterion
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.Alexandrov

open CapillaryLp CapillaryLp.DiskSpace

variable {n k m j : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {u v w₀ f : E n → ℝ} {b d g w : E n → ℝ} {A B : E n → DualMat n} {t : ℝ}

open Matrix CapillaryCM.Round CapillaryLp.Wide

namespace Interval

variable {U V G : E 1 → ℝ} {a : E 1}

theorem remove_origin (hR : 0 < R) (hc : ContinuousOn G (disk 1 R))
    (he : ∀ x ∈ disk 1 R, coord x * G x = 0) : EqOn G 0 (disk 1 R) := by
  have hh (x : E 1) (hx : x ∈ disk 1 R) (hz : x ≠ 0) : G x = 0 := by
    refine (mul_eq_zero.mp (he x hx)).resolve_left ?_
    intro hq
    have := coord_smul x
    rw [hq,zero_smul] at this
    exact hz this.symm
  intro x hx
  by_cases h : x = 0
  · subst x
    have hd : disk 1 R ∈ 𝓝 (0:E 1) := closedBall_mem_nhds _ hR
    have ht := ((hc 0 hx).continuousAt hd).continuousWithinAt (s:=({0}:Set (E 1))ᶜ)
    apply tendsto_nhds_unique ht
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hd] with y hy hm
    exact (hh y hm hy).symm
  exact hh _ hx h

theorem op_kernel (hR : 0 < R) (hu : Test R U) (hz : EqOn (Qop 1 G U) 0 (disk 1 R)) :
    ∃ z : E 1, EqOn U (innerSL ℝ z) (disk 1 R) := by
  apply hu.horizontal_of_tensor zero_lt_one hR
  intro x hx
  have hh : Qop 1 G U x = 0 := hz hx
  rw [op_eq,newton,TraceEstimate.slot_one le_rfl,md_top,det_fin_one] at hh
  have he := (mul_eq_zero.mp hh).resolve_left (pow_pos (scale_pos x) _).ne'
  ext i j
  rw [Subsingleton.elim i (0:Fin 1),Subsingleton.elim j (0:Fin 1)]
  exact he

theorem zero_at_pole (hR : 0 < R) (hg : Test R G) (hu : Test R U) (hz : U 0 = 0) :
    Qform R 1 G U U ≤ 0 ∧ (Qform R 1 G U U = 0 → EqOn (Qop 1 G U) 0 (disk 1 R)) := by
  obtain ⟨V,hv,he⟩ := factor hR hu hz
  have hc : ContinuousOn (fun x => U x * Qop 1 G U x) (disk 1 R) :=
    hu.reg.cont.mul (hg.op_cont hu zero_lt_one _)
  have hi := field_integral hR hu hv he G
  have hd := (remainder_cont hv).continuousOn (s:=disk 1 R)
  rw [integral_add (hc.integrableOn_compact (disk_compact _ _))
    (hd.integrableOn_compact (disk_compact _ _))] at hi
  change Qform R 1 G U U + _ = 0 at hi
  obtain ⟨hl,heq⟩ := ordered_integrals (u:=0) hR continuousOn_const hd fun x _ =>
    mul_nonneg (scale_pos x).le (sq_nonneg _)
  simp only [Pi.zero_apply,integral_zero] at hl heq
  refine ⟨by linarith only [hi,hl],fun h0 => ?_⟩
  have hr := heq (by linarith only [hi,h0])
  have ha : EqOn (altitude U) 0 (disk 1 R) := by
    intro x hx
    have hh : remainder V x = 0 := (hr hx).symm
    rw [remainder] at hh
    have hf := sq_eq_zero_iff.mp ((mul_eq_zero.mp hh).resolve_left (scale_pos x).ne')
    rw [altitude,height_eq hR hu hv he hx,neg_mul,sq,mul_assoc,hf,mul_zero,neg_zero,mul_zero]
    rfl
  refine remove_origin hR (hg.op_cont hu zero_lt_one _) (fun x hx => ?_)
  have hf := disk_deriv_eq hR hx (altitude_diff (hu.reg _ hx)) (differentiableAt_const (0:ℝ)) ha
  have hs := altitude_deriv (hu.reg _ hx) G
  rw [hf,neg_mul] at hs
  rw [fderiv_fun_const] at hs
  exact neg_eq_zero.mp hs.symm

theorem one_direction (hR : 0 < R) (hg : Test R G) (hp : 0 < G 0) :
    OnePositiveDirection R (principal 1 G) (lower 1 G) G := by
  intro U hu
  let c := -(U 0 / G 0)
  refine ⟨c,zero_at_pole hR hg (hu.add (hg.smul c)) ?_⟩
  change U 0 + -(U 0 / G 0) * G 0 = 0
  rw [neg_mul,div_mul_cancel₀ _ hp.ne',add_neg_cancel]

end Interval

end CapillaryCM.Alexandrov
