import CapillaryCM.Regularity.Linear

/-! # Differentiating the equation
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM.Regularity

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}

open TauCeti Matrix
open scoped NNReal ENNReal Matrix.Norms.Elementwise
variable {B r s t : ℝ} {a b z : E n} {α β : ℝ≥0} {p : ℝ≥0∞}
    {L : DualMat n} {A : Mat n} {F : E n → DualMat n}

open DiskSpace
variable {c d m : E n → ℝ} {Φ : ℝ → E n → E n} {V : E n → E n}
    {ι : Type} {T : ι → ℝ}
variable {G : E n → Mat n}

theorem md_D (hkn : k ≤ n) (hG : ContDiffAt ℝ 1 G x) (a : E n) :
    fderiv ℝ (fun z => md k (G z) 1) x a = secant k (G x) (G x) (fderiv ℝ G x a) := by
  have hh := md_hasDeriv hkn (fderiv_line (hG.differentiableAt one_ne_zero) a)
    (hasDerivAt_const (0:ℝ) (1:Mat n))
  simp only [zero_smul,add_zero,map_zero,mul_zero] at hh
  rw [secant_diag hkn]
  exact (fderiv_line ((md_cd hG (contDiffAt_const (c:=(1:Mat n))) k).differentiableAt
    one_ne_zero) a).unique hh

theorem curvature_C1 (hc : ContDiffAt ℝ 1 c x) (hd : ContDiffAt ℝ 1 d x)
    (hu : ContDiffAt ℝ 3 u x) : ContDiffAt ℝ 1 (curvature c d u) x :=
  (hc.smul (cd3_Hess hu)).add (hd.smul contDiffAt_const)

theorem curvature_D (hc : ContDiffAt ℝ 1 c x) (hd : ContDiffAt ℝ 1 d x)
    (hu : ContDiffAt ℝ 3 u x) (a : E n) :
    fderiv ℝ (curvature c d u) x a =
      c x • matOf n (D3 u x a) + fderiv ℝ c x a • Hess u x + fderiv ℝ d x a • (1:Mat n) := by
  have hc' := hc.differentiableAt one_ne_zero
  have hd' := hd.differentiableAt one_ne_zero
  have hh := (cd3_Hess hu).differentiableAt one_ne_zero
  have hf : DifferentiableAt ℝ (fun y => c y • Hess u y) x := hc'.smul hh
  unfold curvature
  erw [fderiv_fun_add hf (hd'.smul_const (1:Mat n)),fderiv_fun_smul hc' hh,
    fderiv_smul_const hd' (1:Mat n)]
  exact congrArg (fun z => c x • z + fderiv ℝ c x a • Hess u x + fderiv ℝ d x a • (1:Mat n))
    (D_Hess hu a)

theorem Equation.derivative (e : Equation R k c d m u) (hx : x ∈ disk n R)
    (hc : C2 R c) (hd : C2 R d) (hm : C2 R m) (hu : C3 R u) (a : E n) :
    fderiv ℝ m x a = secant k (curvature c d u x) (curvature c d u x)
      (c x • matOf n (D3 u x a) + fderiv ℝ c x a • Hess u x + fderiv ℝ d x a • (1:Mat n)) := by
  have hc' := (hc x hx).of_le (show 1 ≤ (2:WithTop ℕ∞) by norm_num)
  have hd' := (hd x hx).of_le (show 1 ≤ (2:WithTop ℕ∞) by norm_num)
  have hg := curvature_C1 hc' hd' (hu x hx)
  have hf := (md_cd hg (contDiffAt_const (c:=(1:Mat n))) k).differentiableAt one_ne_zero
  have he : EqOn (fun z => md k (curvature c d u z) 1) m (disk n R) := e.eq
  rw [← disk_deriv_eq e.pos hx hf (hm.diff hx) he,md_D e.high hg,curvature_D hc' hd' (hu x hx)]

end CapillaryCM.Regularity
