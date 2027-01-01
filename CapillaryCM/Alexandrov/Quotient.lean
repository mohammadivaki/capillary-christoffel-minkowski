import CapillaryCM.Alexandrov.Form

/-! # A positive Robin function and the quotient by it
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.Alexandrov

open CapillaryLp CapillaryLp.DiskSpace

variable {n k m j : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {u v w₀ f : E n → ℝ} {b d g w : E n → ℝ} {A B : E n → DualMat n} {t : ℝ}

theorem deriv_product (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (z : E n) :
    fderiv ℝ (u*v) x z = u x * fderiv ℝ v x z + v x * fderiv ℝ u x z := by
  rw [fderiv_mul hu hv]
  rfl

theorem op_product (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    op A d (u*v) x = u x * op A d v x + v x * op A d u x +
      A x (symOuter (gradient u x) (gradient v x)) - d x * u x * v x := by
  simp only [op,Hess_mul hu hv,map_add,map_smul,smul_eq_mul,height,Pi.mul_apply,
    deriv_product (hu.differentiableAt (by simp)) (hv.differentiableAt (by simp))]
  ring

theorem Test.quotient (hu : Test R u) (hb : Test R b) (hp : Positive R b) :
    C2 R (u/b) :=
  fun x hx => (hu.reg x hx).div (hb.reg x hx) (hp x hx).ne'

theorem quotient_mul (hb : ContinuousAt b x) (hp : 0 < b x) (u : E n → ℝ) :
    (u/b) * b =ᶠ[𝓝 x] u := by
  filter_upwards [hb.eventually (lt_mem_nhds hp)] with y hy
  exact div_mul_cancel₀ _ (show 0 < b y from hy).ne'

theorem Test.square (hu : Test R u) (hb : Test R b) (hp : Positive R b) :
    Test R ((u/b)*u) := by
  have hc := hu.quotient hb hp
  refine ⟨fun x hx => (hc x hx).mul (hu.reg x hx),fun x hx => ?_⟩
  have hd := mem_disk.mpr hx.le
  have he := quotient_mul (hb.reg x hd).continuousAt (hp _ hd) u
  have hl := congrArg (fun L : E n →L[ℝ] ℝ => L x) (he.fderiv_eq (𝕜:=ℝ))
  change fderiv ℝ ((u/b)*b) x x = fderiv ℝ u x x at hl
  rw [deriv_product (hc.diff hd) (hb.reg.diff hd),hb.robin x hx,hu.robin x hx] at hl
  have hz : (u/b) x * b x = u x := he.eq_of_nhds
  rw [hz] at hl
  have h0 := (mul_eq_zero.mp (add_eq_left.mp hl)).resolve_left (hp _ hd).ne'
  rw [deriv_product (hc.diff hd) (hu.reg.diff hd),hu.robin x hx,h0,mul_zero,add_zero,Pi.mul_apply]

theorem sym_product (hb : DifferentiableAt ℝ b x) (hv : DifferentiableAt ℝ v x)
    (he : v*b =ᶠ[𝓝 x] u) :
    symOuter (gradient v x) (gradient u x) =
      v x • symOuter (gradient v x) (gradient b x) +
        (2 * b x) • CapillaryLp.outer (gradient v x) (gradient v x) := by
  apply form_ext
  intro a c
  rw [form_add,form_smul,form_smul,symOuter_form,symOuter_form,outer_form]
  simp only [inner_gradient_left,← he.fderiv_eq (𝕜:=ℝ),deriv_product hv hb]
  ring

theorem op_congr (he : v =ᶠ[𝓝 x] u) : op A d v x = op A d u x := by
  have hh : Hess v x = Hess u x := by
    ext i j
    rw [Hess_apply,Hess_apply,D2,D2,(he.fderiv (𝕜:=ℝ)).fderiv_eq]
  rw [op,op,hh,height,height,he.eq_of_nhds,he.fderiv_eq]

theorem op_square (hu : ContDiffAt ℝ 2 u x) (hb : ContDiffAt ℝ 2 b x)
    (hv : ContDiffAt ℝ 2 v x) (he : v*b =ᶠ[𝓝 x] u) :
    b x * op A d (v*u) x - 2 * (u x * op A d u x) + (v*u) x * op A d b x =
      2 * b x ^ 2 * A x (CapillaryLp.outer (gradient v x) (gradient v x)) := by
  have ho : op A d u x = _ := (op_congr (A:=A) (d:=d) he).symm.trans (op_product hv hb)
  have hc : u x = v x * b x := he.eq_of_nhds.symm
  rw [op_product hv hu,sym_product (hb.differentiableAt (by simp))
    (hv.differentiableAt (by simp)) he,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    Pi.mul_apply,ho,hc]
  ring

end CapillaryCM.Alexandrov
