import CapillaryCM.Alexandrov.Integral
import CapillaryCM.Alexandrov.Coefficients

/-! # The integral identity with two free entries
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.Alexandrov

open CapillaryLp CapillaryLp.DiskSpace

variable {n k m j : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {u v w₀ f : E n → ℝ} {b d g w : E n → ℝ} {A B : E n → DualMat n} {t : ℝ}

open Matrix CapillaryCM.Round CapillaryLp.Wide

structure Reference (R : ℝ) (k m : ℕ) (g b : E n → ℝ) : Prop where
  start : 1 ≤ m
  stop : m < n
  test : Test R b
  good : C3 R b
  positive : Positive R b
  definite : Definite R b
  eq : ∀ x ∈ disk n R, ∀ D, two m (tensorMat g x) D (tensorMat b x) =
    newton k (tensorMat g x) D

def quadratic (m : ℕ) (g b v : E n → ℝ) (x : E n) :=
  scale x ^ (n+1) * b x * two m (tensorMat g x) (tensorMat v x) (tensorMat v x)

private theorem continuous_triple {X : Type} [TopologicalSpace X] (F : X → X → X → ℝ)
    (h : Continuous (fun p : X × X × X => F p.1 p.2.1 p.2.2))
    {U V : E n → X} (hu : ContinuousOn U (disk n R)) (hv : ContinuousOn V (disk n R)) :
    ContinuousOn (fun x => F (U x) (V x) (V x)) (disk n R) :=
  h.comp_continuousOn (hu.prodMk (hv.prodMk hv))

theorem Reference.cont (h : Reference R k m g b) (hg : Test R g) (hv : Test R v) :
    ContinuousOn (quadratic m g b v) (disk n R) :=
  ((((scale_smooth n).continuous.pow _).continuousOn).mul h.test.reg.cont).mul
    (continuous_triple (two m) (two_cont m) (tensor_cont hg.reg) (tensor_cont hv.reg))

theorem Reference.identity (h : Reference R k m g b) (hR : 0 < R)
    (hg : Test R g) (hv : Test R v) :
    (∫ x in disk n R, quadratic m g b v x) = Qform R k g v v := by
  have hm := h.start
  have hmn := h.stop
  have hn : 2 ≤ n := by omega
  have k' : 0 < n := by omega
  have hz : (∫ x in disk n R, variation m g v b 0 x) = 0 := by
    refine differentiate_zero (F:=fun t => interiorTerm (m+1) (g+t • v) v b) ?_
      (variation_cont hg hv h.test m) (fun _ hx => variation_deriv hg hv hm hmn b hx) ?_
    · exact fun t => interiorTerm_cont k' _ (hg.add (hv.smul t)).reg hv.reg h.test.reg
    · exact fun t => (hg.add (hv.smul t)).green hv h.test hR (by omega) hmn
  have hc : ContinuousOn (fun x => v x * Qop k g v x) (disk n R) :=
    hv.reg.cont.mul (hg.op_cont hv k' _)
  have he : (m:ℝ) * ((∫ x in disk n R, quadratic m g b v x) - Qform R k g v v) = 0 := by
    refine Eq.trans ?_ hz
    change (m:ℝ) * ((∫ x in disk n R, quadratic m g b v x) - ∫ x in disk n R, v x * Qop k g v x) = _
    rw [← integral_sub ((h.cont hg hv).integrableOn_compact (disk_compact _ _))
      (hc.integrableOn_compact (disk_compact _ _)),← integral_const_mul]
    refine setIntegral_congr_fun (disk_compact n R).measurableSet fun x hx => ?_
    rw [variation,zero_smul,add_zero,two_symm hn m _ (tensorMat b x),h.eq _ hx,
      op_eq,quadratic]
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by positivity))

end CapillaryCM.Alexandrov
