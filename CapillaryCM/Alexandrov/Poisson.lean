import CapillaryCM.Alexandrov.Energy

/-! # The compatibility condition for the weighted Robin equation

In the auxiliary equation we fix the additive multiple of b by requiring u(0) = 0.
Integration against b removes this term for compatible data.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.Alexandrov

open CapillaryLp CapillaryLp.DiskSpace

variable {n k m j : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {u v w₀ f : E n → ℝ} {b d g w : E n → ℝ} {A B : E n → DualMat n} {t : ℝ}

def shifted (A : E n → DualMat n) (d b u : E n → ℝ) (x : E n) :=
  op A d u x - potential A d b x * u x - u 0 * b x

theorem Elliptic.potential_cont (h : Elliptic R A d) (hb : Test R b) (hp : Positive R b) :
    ContinuousOn (potential A d b) (disk n R) :=
  (h.cont hb).div hb.reg.cont (fun x hx => (hp x hx).ne')

theorem Elliptic.test_shifted (h : Elliptic R A d) (hb : Test R b) (hp : Positive R b)
    (hu : Test R u) :
    integralPair R b (shifted A d b u) = -(u 0 * integralPair R b b) := by
  have he : integralPair R b (shifted A d b u) =
      pair R A d b u - pair R A d u b - u 0 * integralPair R b b := by
    have hc : ContinuousOn (fun x => b x * op A d u x) (disk n R) := hb.reg.cont.mul (h.cont hu)
    have hd : ContinuousOn (fun x => u x * op A d b x) (disk n R) := hu.reg.cont.mul (h.cont hb)
    have hf : ContinuousOn (fun x => u 0 * (b x * b x)) (disk n R) :=
      continuousOn_const.mul (hb.reg.cont.mul hb.reg.cont)
    unfold pair integralPair
    rw [← integral_const_mul,← integral_sub (hc.integrableOn_compact (disk_compact _ _))
      (hd.integrableOn_compact (disk_compact _ _))]
    have hh : ContinuousOn (fun x => b x * op A d u x - u x * op A d b x) (disk n R) := hc.sub hd
    rw [← integral_sub (hh.integrableOn_compact (disk_compact _ _))
      (hf.integrableOn_compact (disk_compact _ _))]
    refine setIntegral_congr_fun (disk_compact n R).measurableSet fun x hx => ?_
    unfold shifted potential
    have hn := (hp x hx).ne'
    field_simp
  rw [he,h.green hu hb,sub_self,zero_sub]

theorem Elliptic.compatible (h : Elliptic R A d) (hR : 0 < R) (hb : Test R b)
    (hp : Positive R b) (hu : Test R u) (he : EqOn (shifted A d b u) f (disk n R))
    (hf : integralPair R b f = 0) : u 0 = 0 := by
  have hh : integralPair R b (shifted A d b u) = integralPair R b f :=
    setIntegral_congr_fun (disk_compact n R).measurableSet fun _ hx => congrArg (_ * ·) (he hx)
  rw [h.test_shifted hb hp hu,hf,neg_eq_zero,mul_eq_zero] at hh
  exact hh.resolve_right (integral_pair_positive hR hb.reg.cont hb.reg.cont hp hp).ne'

theorem Elliptic.injective (h : Elliptic R A d) (hR : 0 < R) (hb : Test R b)
    (hp : Positive R b) (hu : Test R u) (he : EqOn (shifted A d b u) 0 (disk n R)) :
    EqOn u 0 (disk n R) := by
  have hz := h.compatible hR hb hp hu he (by simp [integralPair])
  have hh : EqOn (op A d u) (potential A d b * u) (disk n R) := by
    intro x hx
    have hk : shifted A d b u x = 0 := he hx
    rw [shifted,hz,zero_mul,sub_zero] at hk
    exact sub_eq_zero.mp hk
  obtain ⟨c,hc⟩ := (h.energy hR hb hp hu).2 (pair_congr hh)
  have heq : u 0 = c * b 0 := hc (zero_mem_disk n hR.le)
  have h0 := (mul_eq_zero.mp (heq.symm.trans hz)).resolve_right (hp _ (zero_mem_disk n hR.le)).ne'
  rwa [h0,zero_smul] at hc

theorem Elliptic.equation (h : Elliptic R A d) (hR : 0 < R) (hb : Test R b)
    (hp : Positive R b) (hu : Test R u) (hv : Test R v)
    (he : EqOn (shifted A d b u) (potential A d b * v) (disk n R))
    (hv' : pair R A d b v = 0) : EqOn (op A d u) (potential A d b * (u+v)) (disk n R) := by
  have hf : integralPair R b (potential A d b * v) = 0 := by
    rw [h.green hb hv] at hv'
    refine Eq.trans ?_ hv'
    refine setIntegral_congr_fun (disk_compact n R).measurableSet fun x hx => ?_
    rw [Pi.mul_apply,potential]
    have hn := (hp x hx).ne'
    field_simp
  have hz := h.compatible hR hb hp hu he hf
  intro x hx
  have hh := he hx
  rw [shifted,hz,zero_mul,sub_zero,Pi.mul_apply] at hh
  rw [Pi.mul_apply,Pi.add_apply,mul_add]
  linarith only [hh]

end CapillaryCM.Alexandrov
