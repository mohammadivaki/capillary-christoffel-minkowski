import CapillaryCM.Uniqueness

/-! # The translation kernel and the moment conditions

In the affine coordinates x the normal is (x,1)/w(x) and the unknown
is w(x)s(x). Horizontal translations act by linear forms.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}

open CapillaryLp.DiskSpace (variation_cont pair_left_add pair_right_add signed_pair)

def Balanced (R : ℝ) (g : E n → ℝ) : Prop :=
  ∀ L : E n →L[ℝ] ℝ, integralPair R L g = 0

theorem linear_robin (R : ℝ) (L : E n →L[ℝ] ℝ) : Robin R L := by
  intro x _
  rw [L.hasFDerivAt.fderiv]

theorem linear_c2 (R : ℝ) (L : E n →L[ℝ] ℝ) : C2 R L :=
  fun _ _ => L.contDiff.contDiffAt

theorem Balanced.congr (h : Balanced R f) (he : EqOn f g (disk n R)) : Balanced R g := by
  intro L
  refine Eq.trans ?_ (h L)
  exact setIntegral_congr_fun (disk_compact n R).measurableSet
    fun _ hx => congrArg (_ * ·) (he hx).symm

theorem Balanced.smul (h : Balanced R f) (t : ℝ) : Balanced R (t • f) := by
  intro L
  have he : integralPair R L (t • f) = t * integralPair R L f := by
    unfold integralPair
    rw [← integral_const_mul]
    exact setIntegral_congr_fun (disk_compact n R).measurableSet
      fun _ _ => mul_left_comm _ _ _
  rw [he,h L,mul_zero]

theorem Balanced.add (h : Balanced R f) (h' : Balanced R g)
    (hf : ContinuousOn f (disk n R)) (hg : ContinuousOn g (disk n R)) :
    Balanced R (f + g) := by
  intro L
  rw [pair_right_add L.continuous.continuousOn hf hg (a:=1)
    (m:=f+g) (fun _ _ => by simp),h L,h' L]
  simp

/-- Two balanced densities cannot differ by a nonzero horizontal linear form. -/
theorem Balanced.rigid (hR : 0 < R) (hf : ContinuousOn f (disk n R)) (h : Balanced R f)
    (L : E n →L[ℝ] ℝ) (h' : Balanced R (f + ⇑L)) : EqOn (⇑L) 0 (disk n R) := by
  have hh := h' L
  have hc : ContinuousOn (⇑L) (disk n R) := L.continuous.continuousOn
  rw [pair_right_add hc hf hc (a:=1) (m:=f+⇑L) (fun _ _ => by simp),
    h L,zero_add,one_mul] at hh
  have he := eqOn_of_integral_le (u:=fun _ => 0) (v:=fun x => L x * L x)
    hR continuousOn_const (hc.mul hc) (fun _ _ => mul_self_nonneg _) (by
      rw [integral_zero]
      exact hh.le)
  intro x hx
  exact mul_self_eq_zero.mp (he hx).symm

theorem balanced_mixed (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hu : Cap R u) (hp : Positive R u) (hw : Cap R w₀) :
    Balanced R (mixedHess k u w₀) := by
  intro L
  have he := (signed_pair hR hk hkn hu hp hw (linear_c2 R L) (linear_robin R L)).1
  rw [← he,integralPair]
  simp [mixedVariation,linear_hess]

theorem adjoint_cap (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hu : Cap R u) (hp : Positive R u) (hw : Cap R w₀) (hv : Cap R v)
    (hq : Positive R v) (hf : C2 R f) (hr : Robin R f) :
    integralPair R f (mixedVariation k u w₀ v) = integralPair R v (mixedVariation k u w₀ f) := by
  obtain ⟨t,ht,htc,htp⟩ := hu.perturb hp hf hr
  obtain ⟨_,hc,he,_⟩ := mixedVariation_properties hR hk hkn hu hw htc hv htp hq
  obtain ⟨hm,_,he',_⟩ := mixedVariation_properties hR hk hkn hu hw hu hv hp hq
  have hd := variation_cont (by omega) k hu.reg hw.reg hf
  rw [pair_left_add hu.reg.cont hf.cont hc,
    pair_right_add hv.reg.cont hm hd (a:=t) (fun _ hx => mixedVariation_add hu.reg hf t hx),
    he'] at he
  exact mul_left_cancel₀ ht.ne' (add_left_cancel he)

/-- Self-adjointness on all Robin variations, including those which change sign. -/
theorem self_adjoint (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hu : Cap R u) (hp : Positive R u) (hw : Cap R w₀)
    (hf : C2 R f) (hb : Robin R f) (hv : C2 R v) (hr : Robin R v) :
    integralPair R f (mixedVariation k u w₀ v) = integralPair R v (mixedVariation k u w₀ f) := by
  obtain ⟨t,ht,htc,htp⟩ := hu.perturb hp hv hr
  have he := adjoint_cap hR hk hkn hu hp hw htc htp hf hb
  have he' := adjoint_cap hR hk hkn hu hp hw hu hp hf hb
  have hc := variation_cont (by omega) k hu.reg hw.reg hv
  have hm := variation_cont (by omega) k hu.reg hw.reg hu.reg
  have hd := variation_cont (by omega) k hu.reg hw.reg hf
  rw [pair_right_add hf.cont hm hc (a:=t) (fun _ hx => mixedVariation_add hu.reg hv t hx),
    pair_left_add hu.reg.cont hv.cont hd,he'] at he
  exact mul_left_cancel₀ ht.ne' (add_left_cancel he)

/-- The range is orthogonal to the horizontal kernel. -/
theorem balanced_slot (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hu : Cap R u) (hp : Positive R u) (hw : Cap R w₀) (hv : C2 R v) (hr : Robin R v) :
    Balanced R (mixedVariation k u w₀ v) := by
  intro L
  rw [self_adjoint hR hk hkn hu hp hw (linear_c2 R L) (linear_robin R L) hv hr,integralPair]
  simp [mixedVariation,linear_hess]

/-- Lemma 5.4, in the affine chart. Translating either background function
leaves the mixed Hessian unchanged. No sign condition on the support is needed. -/
theorem lemma_5_4 (hR : 0 < R) (hn : 0 < n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hu : Cap R u) (hw : Cap R w₀) (hv : C2 R v) (hr : Robin R v)
    (he : ∀ x ∈ disk n R, mixedVariation k u w₀ v x = 0) :
    EqOn v (fderiv ℝ v 0) (disk n R) := by
  let U : Caps n R := ⟨u,hu⟩
  have hz : ∀ x ∈ disk n R, mixedVariation k (centered U).val w₀ v x = 0 := by
    intro x hx
    rw [mixedVariation,centered_hess U hx]
    exact he x hx
  obtain ⟨L,hL⟩ := kernel_equality hR hn hk hkn (centered U).property
    (centered_pos (by omega) hR U) hw hv hr hz
  have h₀ := zero_mem_disk n hR.le
  rw [disk_deriv_eq hR h₀ (hv.diff h₀) L.differentiableAt hL,L.hasFDerivAt.fderiv]
  exact hL

end CapillaryCM
