import CapillaryCM.Full.Shifted
import CapillaryLp.RankCoefficient

/-! # The symmetric form on Robin functions
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.Alexandrov

open CapillaryLp CapillaryLp.DiskSpace

variable {n k m j : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {u v w₀ f : E n → ℝ} {b d g w : E n → ℝ} {A B : E n → DualMat n} {t : ℝ}

structure Test (R : ℝ) (u : E n → ℝ) : Prop where
  reg : C2 R u
  robin : Robin R u

theorem Test.add (hu : Test R u) (hv : Test R v) : Test R (u+v) := by
  refine ⟨fun x hx => (hu.reg _ hx).add (hv.reg _ hx),fun x hx => ?_⟩
  have hd := mem_disk.mpr hx.le
  rw [fderiv_add (hu.reg.diff hd) (hv.reg.diff hd)]
  change fderiv ℝ u x x + fderiv ℝ v x x = _
  rw [hu.robin x hx,hv.robin x hx,Pi.add_apply]

theorem Test.smul (hu : Test R u) (a : ℝ) : Test R (a • u) := by
  refine ⟨fun x hx => (hu.reg _ hx).const_smul a,fun x hx => ?_⟩
  rw [fderiv_const_smul (hu.reg.diff (mem_disk.mpr hx.le)) a]
  change a • fderiv ℝ u x x = _
  rw [hu.robin x hx,Pi.smul_apply]

theorem Test.linear (R : ℝ) (L : E n →L[ℝ] ℝ) : Test R L :=
  ⟨linear_c2 R L,linear_robin R L⟩

def op (A : E n → DualMat n) (d f : E n → ℝ) (x : E n) :=
  A x (Hess f x) + d x * height f x

def pair (R : ℝ) (A : E n → DualMat n) (d f g : E n → ℝ) :=
  integralPair R f (op A d g)

def potential (A : E n → DualMat n) (d b : E n → ℝ) (x : E n) :=
  op A d b x / b x

structure Elliptic (R : ℝ) (A : E n → DualMat n) (d : E n → ℝ) : Prop where
  reg : ∀ x ∈ disk n R, ContDiffAt ℝ 1 A x
  lower : ∀ x ∈ disk n R, ContDiffAt ℝ 1 d x
  pos : ∀ x ∈ disk n R, ∀ z : E n, z ≠ 0 → 0 < A x (CapillaryLp.outer z z)
  rim : ∀ x, ‖x‖ = R → ∀ M, A x (conjugate (mirror x) M) = A x M
  green : ∀ {u v}, Test R u → Test R v → pair R A d u v = pair R A d v u

theorem Elliptic.principal (h : Elliptic R A d) (ha : α ≤ 1) : PrincipalPart R α A :=
  ⟨holds_c1 ha (disk_compact _ _) h.reg,h.pos,h.rim⟩

theorem Elliptic.cont (h : Elliptic R A d) (hu : Test R u) :
    ContinuousOn (op A d u) (disk n R) :=
  ((show ContinuousOn A (disk n R) from fun x hx =>
    (h.reg x hx).continuousAt.continuousWithinAt).clm_apply hu.reg.Hess_cont).add
      ((show ContinuousOn d (disk n R) from fun x hx =>
        (h.lower x hx).continuousAt.continuousWithinAt).mul (height_cont hu.reg))

theorem op_add (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    op A d (u+v) x = op A d u x + op A d v x := by
  simp only [op,Hess_add hu hv,map_add,height,
    fderiv_add (hu.differentiableAt (by simp)) (hv.differentiableAt (by simp)),Pi.add_apply]
  change _ + d x * (_ - (fderiv ℝ u x x + fderiv ℝ v x x)) = _
  ring

theorem op_smul (hu : ContDiffAt ℝ 2 u x) (a : ℝ) :
    op A d (a • u) x = a * op A d u x := by
  simp only [op,Hess_smul hu,map_smul,height,
    fderiv_const_smul (hu.differentiableAt (by simp)) a,Pi.smul_apply,smul_eq_mul]
  change _ + d x * (_ - a * fderiv ℝ u x x) = _
  ring

theorem Elliptic.left (h : Elliptic R A d) (hu : Test R u) (hv : Test R v)
    (hf : Test R f) (a : ℝ) :
    pair R A d (u + a • v) f = pair R A d u f + a * pair R A d v f :=
  pair_left_add hu.reg.cont hv.reg.cont (h.cont hf) a

theorem Elliptic.right (h : Elliptic R A d) (hu : Test R u) (hv : Test R v)
    (hf : Test R f) (a : ℝ) :
    pair R A d f (u + a • v) = pair R A d f u + a * pair R A d f v := by
  rw [h.green hf (hu.add (hv.smul a)),h.left hu hv hf,h.green hu hf,h.green hv hf]

theorem pair_congr (he : EqOn (op A d g) f (disk n R)) :
    pair R A d u g = integralPair R u f :=
  setIntegral_congr_fun (disk_compact n R).measurableSet fun _ hx => congrArg (_ * ·) (he hx)

theorem pair_zero (he : EqOn (op A d g) 0 (disk n R)) (u : E n → ℝ) :
    pair R A d u g = 0 := by
  rw [pair_congr he]
  simp [integralPair]

end CapillaryCM.Alexandrov
