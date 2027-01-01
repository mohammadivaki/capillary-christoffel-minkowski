import CapillaryCM.Surface.BoundaryImage
import CapillaryLp.SignTransfer
import CapillaryLp.ClosedAlgebra
import CapillaryLp.HolderPatch

/-! # The inverse Gauss map as a regular immersion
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

open DiskSpace

theorem altitude_two (hu : ContDiff ℝ 3 u) : ContDiff ℝ 2 (altitude u) :=
  ((scale_smooth n).of_le (by simp)).mul ((hu.of_le (by norm_num)).sub
    ((hu.fderiv_right (by norm_num)).clm_apply contDiff_id))

theorem contact_two (hu : ContDiff ℝ 3 u) : ContDiff ℝ 2 (Round.contact u) := by
  have hh := altitude_two hu
  have hg : ContDiff ℝ 2 (gradient u) :=
    (InnerProductSpace.toDual ℝ (E n)).symm.contDiff.comp (hu.fderiv_right (by norm_num))
  exact (ambient n).contDiff.comp ((hg.add (hh.smul contDiff_id)).prodMk hh)

theorem contact_regular (hR : 0 < R) (hα : 0 < α) (ha : α ≤ 1) (hu : C2 R u)
    (hc : Regular R α 3 u) :
    Regular R α 2 (Round.contact u) := by
  have hi : Regular R α 2 (@id (E n)) := regular_smooth ha (fun _ _ => contDiffAt_id) _
  have hs : Regular R α 2 (scale (n:=n)) :=
    regular_smooth ha (fun _ _ => (scale_smooth n).contDiffAt) _
  have hd := hc.grad hR hu
  have hg : Regular R α 2 (gradient u) :=
    hd.linear (InnerProductSpace.toDual ℝ (E n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hh : Regular R α 2 (altitude u) :=
    hs.mul (hc.down.sub (hd.ap hi hα)) hα
  exact ((hg.add (hh.smul hi hα)).prod hh).linear (ambient n).toContinuousLinearMap

theorem StrictSupport.rank (h : StrictSupport R u) (hx : x ∈ disk n R) :
    Function.Injective (fderiv ℝ (Round.contact u) x) := by
  refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
  by_contra hn
  have hp := contact_form (h.reg _ hx) a a
  rw [ha,inner_zero_left] at hp
  exact (mul_pos (scale_pos _) (h.form_pos _ hx a hn)).ne hp

theorem StrictSupport.cut (h : StrictSupport R u) (hr : 0 < R) (hu : ContDiff ℝ 3 u) (hx : x ∈ disk n R) :
    ∀ᶠ y in 𝓝 x, Round.contact u y ∈ upperHalf n → y ∈ disk n R := by
  rcases (mem_disk.mp hx).lt_or_eq with hi|he
  · filter_upwards [closedBall_mem_nhds_of_mem (by simpa using hi : x ∈ ball (0:E n) R)]
      with y hy using fun _ => hy
  have hn := norm_ne_zero_iff.mp (he.trans_ne hr.ne')
  have hd : 0 < fderiv ℝ (altitude u) x (-x) := by
    rw [map_neg,altitude_D (h.reg _ hx),neg_mul,neg_neg]
    exact mul_pos (scale_pos _) (h.form_pos _ hx _ hn)
  have hc : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < R - ‖x+t • (-x)‖ := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds] with t ht ht'
    change 0 < t at ht
    rw [show x+t • (-x) = (1-t) • x by module,norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr ht'.le),he]
    nlinarith
  have hs := Wide.sign_near (f:=fun y => R - ‖y‖) (c:=0)
    (Eventually.of_forall fun _ => continuousAt_const.sub continuousAt_id.norm)
    ((altitude_two hu).contDiffAt.of_le (by norm_num)) hd hc
    (Eventually.of_forall fun y hy => by
      rw [altitude,height_boundary h.robin (sub_eq_zero.mp hy).symm,mul_zero])
  filter_upwards [hs] with y hy
  intro ht
  change 0 ≤ ⟪Round.contact u y,vertical n⟫ at ht
  rw [Round.contact,vertical_component] at ht
  exact mem_disk.mpr (le_of_not_gt fun h' => (hy (sub_neg.mpr h')).not_ge ht)

end CapillaryCM.Surface
