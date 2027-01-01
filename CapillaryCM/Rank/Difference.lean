import CapillaryCM.Rank.Quotient
import CapillaryLp.LLNFormulaBoundary

/-! # Difference quotients of the first derivative
-/
noncomputable section

open Set Metric Filter Topology Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.FRT

open CapillaryLp CapillaryLp.RankEquation

variable {n k : ℕ} {R A C r : ℝ} {a b c x y : E n} {u v f ψ : E n → ℝ}

open CapillaryLp.DiskSpace.LLN

theorem shift_hessian (h : ContDiffAt ℝ 2 u (x+y)) :
    Hess (fun z => u (z+y)) x = Hess u (x+y) := by
  have he : fderiv ℝ (fun z => u (z+y)) =ᶠ[𝓝 x] fun z => fderiv ℝ u (z+y) := by
    have ht : Tendsto (fun z => z+y) (𝓝 x) (𝓝 (x+y)) :=
      (continuousAt_id.add continuousAt_const).tendsto
    filter_upwards [ht.eventually (h.eventually (by simp))] with z hz
    exact ((cd2_diff hz).hasFDerivAt.comp z ((hasFDerivAt_id z).add_const y)).fderiv
  have hD : D2 (fun z => u (z+y)) x = D2 u (x+y) :=
    he.fderiv_eq.trans (((cd2_diffD h).hasFDerivAt.comp x
      ((hasFDerivAt_id x).add_const y)).fderiv)
  ext i j
  rw [Hess_apply,Hess_apply,hD]

theorem directional_cd (hu : ContDiffAt ℝ 3 u x) (a : E n) :
    ContDiffAt ℝ 2 (directional a u) x :=
  (hu.fderiv_right (m:=2) (by norm_num)).clm_apply contDiffAt_const

theorem directional_hessian (hu : ContDiffAt ℝ 3 u x) (a : E n) :
    Hess (directional a u) x = fderiv ℝ (Hess u) x a := by
  rw [D_Hess hu]
  ext i j
  rw [Hess_apply,D2_directional hu]
  rfl

theorem quotient_cd {t : ℝ} (h : ContDiffAt ℝ 2 u x) (h' : ContDiffAt ℝ 2 u (x+t • a)) :
    ContDiffAt ℝ 2 (quotient u a t) x :=
  (show ContDiffAt ℝ 2 (fun _ : E n => t⁻¹) x from contDiffAt_const).smul ((h'.comp x (f:=fun y => y+t • a)
    (contDiffAt_id.add contDiffAt_const)).sub h)

theorem quotient_hessian {t : ℝ} (hu : ContDiffAt ℝ 3 u x)
    (hv : ContDiffAt ℝ 3 u (x+t • a)) :
    Hess (quotient (directional a u) a t) x =
      t⁻¹ • (fderiv ℝ (Hess u) (x+t • a) a - fderiv ℝ (Hess u) x a) := by
  have hi := directional_cd hu a
  have hj := directional_cd hv a
  have hs : ContDiffAt ℝ 2 (fun y => directional a u (y+t • a)) x :=
    hj.comp x (contDiffAt_id.add contDiffAt_const)
  change Hess (t⁻¹ • ((fun y => directional a u (y+t • a)) - directional a u)) x = _
  rw [Hess_smul (u:=(fun y => directional a u (y+t • a)) - directional a u) (hs.sub hi),Hess_sub hs hi,shift_hessian hj,directional_hessian hu,
    directional_hessian hv]

theorem directional_limit (hu : ContDiffAt ℝ 3 u x) (ha : ‖a‖ = 1) :
    Tendsto (fun p : ℝ × E n => quotient (directional a u) a p.1 p.2)
      (through x) (𝓝 (D2 u x a a)) := by
  rw [← D_directional (cd3_to2 hu)]
  exact quotient_limit ((directional_cd hu a).of_le (by norm_num)) ha

end CapillaryCM.FRT
