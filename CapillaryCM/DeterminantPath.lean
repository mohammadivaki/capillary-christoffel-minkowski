import CapillaryCM.Even
import CapillaryCM.Open

/-! # The linear path for the capillary Minkowski problem -/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


variable {φ : E n → ℝ}

theorem linear_moment (hm : MomentCondition R φ) (hc : Smooth R φ) (t : ℝ) :
    MomentCondition R (blend 1 φ t) := by
  have h₀ : MomentCondition R (fun _ : E n => 1) := moment_even fun _ _ => rfl
  have hf : ContinuousOn (fun x : E n => (Hess w x).det * (1:ℝ)) (disk n R) :=
    (det_w_cont n R).mul continuousOn_const
  have hg := (det_w_cont n R).mul hc.reg.cont
  have hh := Balanced.add (Balanced.smul h₀ (1-t)) (Balanced.smul hm t)
    (continuousOn_const.smul hf) (continuousOn_const.smul hg)
  apply hh.congr
  intro x _
  simp [blend]
  ring

theorem determinant_path (hd : ContDiff ℝ ∞ φ) (hp : Positive R φ)
    (hm : MomentCondition R φ) : Path R n (Icc (0:ℝ) 1) (blend 1 φ) := by
  have hc : ContDiff ℝ ∞ (Function.uncurry (blend 1 φ)) := by
    unfold Function.uncurry blend
    fun_prop
  refine ⟨isCompact_Icc,isPreconnected_Icc,fun _ _ _ _ => Eventually.of_forall
    fun _ => hc.contDiffAt,fun t ht => ⟨?_,blend_pos one_pos ht hp,
      linear_moment hm (fun _ _ => hd.contDiffAt) t,fun h => (lt_irrefl n h).elim⟩⟩
  exact fun x _ => hc.contDiffAt.comp (g:=Function.uncurry (blend 1 φ)) x
    (contDiffAt_const.prodMk contDiffAt_id)

theorem smooth_determinant_chart (hR : 0 < R) (hn : 0 < n) (hd : Smooth R φ)
    (hp : Positive R φ) (hm : MomentCondition R φ) : Attained R n φ := by
  obtain ⟨θ,hθ,rfl⟩ : ∃ θ, Acute θ ∧ Real.tan θ = R :=
    ⟨Real.arctan R,⟨Real.arctan_pos.mpr hR,Real.arctan_lt_pi_div_two R⟩,Real.tan_arctan R⟩
  obtain ⟨f,hf,he⟩ := extend_disk (m:=⊤) hR (f:=φ)
    (fun x hx => (hd x hx).contDiffWithinAt)
  have hh := determinant_path hf (fun x hx => (hp x hx).trans_eq (he hx).symm)
    (hm.congr he.symm)
  obtain ⟨u,hu,_,hs⟩ := round_one hR (by omega : 1 ≤ n) le_rfl
  have h₀ : Attained (Real.tan θ) n (blend 1 f 0) := by
    rw [show blend 1 f 0 = fun _ => 1 by ext; simp [blend]]
    exact (Solution.of_solves hs (fun _ _ => hu.contDiffAt)).normalize (by omega) hR
  let P (t : unitInterval) (q : E (n+1)) :=
    1 - (t:ℝ) + (t:ℝ) * φ (coordinates (Real.tan θ) q)
  have heq (t : unitInterval) :
      EqOn (blend 1 f t) (Wide.pull θ (P t)) (disk n (Real.tan θ)) := by
    intro x hx
    simp [P,Wide.pull,coordinates_zeta,blend,he hx]
  apply (hh.all hθ hn le_rfl (γ:=Subtype.val) continuous_subtypeVal
    (fun s => s.2) heq h₀ 1).congr
  intro x hx
  simp [blend,he hx]

end CapillaryCM
