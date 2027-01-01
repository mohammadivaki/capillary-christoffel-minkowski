import CapillaryCM.Alexandrov.Form
import CapillaryCM.Green.Identity
import CapillaryCM.Round.FirstVariation

/-! # Green's identity for the mixed discriminant
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.Alexandrov

open CapillaryLp CapillaryLp.DiskSpace

variable {n k m j : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {u v w₀ f : E n → ℝ} {b d g w : E n → ℝ} {A B : E n → DualMat n} {t : ℝ}

open Matrix CapillaryCM.Round CapillaryLp.Wide

theorem Test.tensor_congr (hu : Test R u) (hv : Test R v) (hR : 0 < R)
    (he : EqOn u v (disk n R)) : EqOn (tensorMat u) (tensorMat v) (disk n R) := by
  intro x hx
  rw [tensorMat,tensorMat,disk_Hess_eq hR hu.reg hv.reg he hx,height,height,
    disk_deriv_eq hR hx (hu.reg.diff hx) (hv.reg.diff hx) he,he hx]

theorem Test.green (hg : Test R g) (hu : Test R u) (hv : Test R v)
    (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∫ x in disk n R, interiorTerm k g u v x = 0 := by
  obtain ⟨f,hf,he⟩ := extend_disk (m:=2) hR (f:=g)
    (fun x hx => (hg.reg _ hx).contDiffWithinAt)
  have hc : C2 R f := fun _ _ => hf.contDiffAt
  have ht : Test R f := by
    refine ⟨hc,fun x hx => ?_⟩
    have hd := mem_disk.mpr hx.le
    rw [disk_deriv_eq hR hd (hc.diff hd) (hg.reg.diff hd) he,hg.robin x hx,he hd]
  refine Eq.trans ?_ (green_robin hR hk hkn (show ContDiff ℝ 2 f from hf) hu.reg hv.reg
    ht.robin hu.robin hv.robin)
  refine setIntegral_congr_fun (disk_compact n R).measurableSet fun x hx => ?_
  rw [interiorTerm,interiorTerm,ht.tensor_congr hg hR he hx]

def principal (k : ℕ) (g : E n → ℝ) (x : E n) : DualMat n :=
  scale x ^ n • newton k (tensorMat g x)

def lower (k : ℕ) (g : E n → ℝ) (x : E n) :=
  scale x ^ (n+1) * newton k (tensorMat g x) 1

abbrev Qop (k : ℕ) (g : E n → ℝ) := op (principal k g) (lower k g)

abbrev Qform (R : ℝ) (k : ℕ) (g : E n → ℝ) := pair R (principal k g) (lower k g)

theorem op_eq (g f : E n → ℝ) (x : E n) (k : ℕ) :
    Qop k g f x = scale x ^ (n+1) * newton k (tensorMat g x) (tensorMat f x) := by
  change scale x ^ n * newton k (tensorMat g x) (Hess f x) + lower k g x * height f x = _
  rw [lower,show tensorMat f x = (scale x)⁻¹ • Hess f x + height f x • 1 from rfl,
    map_add,map_smul,map_smul,smul_eq_mul,
    smul_eq_mul,pow_succ]
  field_simp [(scale_pos x).ne']

theorem Test.op_cont (hg : Test R g) (hu : Test R u) (hn : 0 < n) (k : ℕ) :
    ContinuousOn (Qop k g u) (disk n R) := by
  simp_rw [funext fun x => op_eq g u x k]
  exact ((scale_smooth n).continuous.pow _).continuousOn.mul
    (slot_cont hn k (tensor_cont hg.reg) continuousOn_const (tensor_cont hu.reg))

theorem Test.symmetric (hg : Test R g) (hu : Test R u) (hv : Test R v)
    (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n) :
    Qform R k g u v = Qform R k g v u := by
  have hc : ContinuousOn (fun x => u x * Qop k g v x) (disk n R) :=
    hu.reg.cont.mul (hg.op_cont hv (hk.trans hkn) _)
  have hd : ContinuousOn (fun x => v x * Qop k g u x) (disk n R) :=
    hv.reg.cont.mul (hg.op_cont hu (hk.trans hkn) _)
  apply sub_eq_zero.mp
  refine Eq.trans (integral_sub (hc.integrableOn_compact (disk_compact _ _))
    (hd.integrableOn_compact (disk_compact _ _))).symm ?_
  refine Eq.trans ?_ (hg.green hv hu hR hk hkn)
  refine setIntegral_congr_fun (disk_compact n R).measurableSet fun x _ => ?_
  rw [op_eq,op_eq,interiorTerm]
  ring

end CapillaryCM.Alexandrov
