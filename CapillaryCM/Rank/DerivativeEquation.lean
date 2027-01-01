import CapillaryCM.Rank.Domain
import CapillaryCM.Rank.Difference

/-! # Differentiating the equation once
-/
noncomputable section

open Set Metric Filter Topology Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.FRT

open CapillaryLp CapillaryLp.RankEquation

variable {n k : ℕ} {R A C r : ℝ} {a b c x y : E n} {u v f ψ : E n → ℝ}

open CapillaryLp.DiskSpace.LLN

scoped instance jointDualGroup : NormedAddCommGroup ((E n × Mat n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (E:=E n × Mat n) (F:=ℝ) (σ₁₂:=RingHom.id ℝ)

scoped instance jointDualSpace : NormedSpace ℝ ((E n × Mat n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (E:=E n × Mat n) (F:=ℝ) (σ₁₂:=RingHom.id ℝ)

def linearization (k : ℕ) (u : E n → ℝ) (x : E n) : E n × Mat n →L[ℝ] ℝ :=
  fderiv ℝ (operator k) (x,Hess u x)

def jetDir (u : E n → ℝ) (a x : E n) := (a,fderiv ℝ (Hess u) x a)

namespace BallEq

theorem first (h : BallEq R k f u) (hx : ‖x‖ < R) (a : E n) :
    directional a f x = linearization k u x (jetDir u a x) := by
  let G (z : E n) := (z,Hess u z)
  have hm := mem_disk.mpr hx.le
  have hc : ContDiffAt ℝ 2 (operator k) (G x) := recipSigma_cd (h.level _ hm)
  have hd := ((cd3_Hess (h.reg _ hm)).differentiableAt one_ne_zero).hasFDerivAt
  have hG := (hasFDerivAt_id x).prodMk hd
  rw [directional,(h.eq_near hx).fderiv_eq]
  exact congrArg (fun L : E n →L[ℝ] ℝ => L a) (((hc.differentiableAt (by simp)).hasFDerivAt.comp
    x hG).fderiv)

theorem linearization_cd (h : BallEq R k f u) (hx : x ∈ disk n R) :
    ContDiffAt ℝ 1 (linearization k u) x := by
  have hg : ContDiffAt ℝ 2 (operator k) (x,Hess u x) := recipSigma_cd (h.level _ hx)
  exact (hg.fderiv_right (m:=1) (by norm_num)).comp x (f:=fun z => (z,Hess u z))
    (contDiffAt_id.prodMk (cd3_Hess (h.reg _ hx)))

theorem linearization_D (h : BallEq R k f u) (hx : x ∈ disk n R) (a : E n) :
    fderiv ℝ (linearization k u) x a =
      DD (operator k) (x,Hess u x) (jetDir u a x) := by
  have hg : ContDiffAt ℝ 2 (operator k) (x,Hess u x) := recipSigma_cd (h.level _ hx)
  have hd := ((cd3_Hess (h.reg _ hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hG := (hasFDerivAt_id x).prodMk hd
  have he := ((hg.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.comp x hG
  exact DFunLike.congr_fun he.fderiv a

theorem difference_eq (h : BallEq R k f u) (hx : ‖x‖ < R) {t : ℝ} (hy : ‖x+t • a‖ < R) :
    lin k x (Hess u x) (Hess (quotient (directional a u) a t) x) =
      quotient (linearization k u) a t x (jetDir u a (x+t • a)) -
        quotient (directional a f) a t x := by
  have hm := mem_disk.mpr hx.le
  have hi := mem_disk.mpr hy.le
  have he : linearization k u x (jetDir u a (x+t • a)) -
      linearization k u x (jetDir u a x) =
      -lin k x (Hess u x) (fderiv ℝ (Hess u) (x+t • a) a - fderiv ℝ (Hess u) x a) := by
    rw [← map_sub,jetDir,jetDir,Prod.mk_sub_mk,sub_self]
    exact D_operator_H (h.level _ hm) _
  rw [quotient_hessian (h.reg _ hm) (h.reg _ hi),map_smul,smul_eq_mul,← neg_neg
    (lin k x (Hess u x) (fderiv ℝ (Hess u) (x+t • a) a - fderiv ℝ (Hess u) x a)),← he]
  have hh : quotient (linearization k u) a t x (jetDir u a (x+t • a)) =
      t⁻¹ * (linearization k u (x+t • a) (jetDir u a (x+t • a)) -
        linearization k u x (jetDir u a (x+t • a))) := rfl
  rw [hh,quotient,h.first hy,h.first hx,smul_eq_mul]
  ring

end BallEq

end CapillaryCM.FRT
