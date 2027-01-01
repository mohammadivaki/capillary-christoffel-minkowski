import CapillaryCM.Minkowski.AngleSupport

/-! # Mixed volumes under a change of angle
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal Matrix.Norms.Elementwise

namespace CapillaryCM.Minkowski

open CapillaryLp CapillaryLp.Wide

variable {n : ℕ} {R θ : ℝ} {Γ Λ : Set (E (n+1))} {K : Solid (n+1)}
    {ν : E (n+1) → E (n+1)} {Φ σ : E (n+1) → ℝ} {u v : E n → ℝ}
    {x y : E n} {Y Z : E n → E (n+1)} {F G : E n → E n}
    {q d e₀ a b z : E (n+1)} {r t : ℝ} {α : ℝ≥0}


open Matrix CapillaryLp.TraceEstimate CapillaryCM.Round CapillaryCM.Surface


theorem scale_disk_mem (hr : 0 < r) : r • x ∈ disk n (r*R) ↔ x ∈ disk n R := by
  rw [mem_disk,mem_disk,norm_smul,Real.norm_of_nonneg hr.le,mul_le_mul_iff_right₀ hr]

theorem scale_disk (R : ℝ) (hr : 0 < r) (f : E n → ℝ) :
    (∫ x in disk n (r*R), f x) = r^n * ∫ x in disk n R, f (r • x) := by
  rw [← integral_indicator (disk_compact _ _).measurableSet,
    ← integral_indicator (disk_compact _ _).measurableSet]
  have he : (disk n R).indicator (fun x => f (r • x)) =
      fun x => (disk n (r*R)).indicator f (r • x) := by
    funext x
    by_cases hx : x ∈ disk n R
    · rw [indicator_of_mem hx,indicator_of_mem ((scale_disk_mem hr).mpr hx)]
    rw [indicator_of_notMem hx,indicator_of_notMem (mt (scale_disk_mem hr).mp hx)]
  rw [he,Measure.integral_comp_smul_of_nonneg _ _ _ (hR:=hr.le),smul_eq_mul,
    show Module.finrank ℝ (E n) = n by simp [E],mul_inv_cancel_left₀ (pow_ne_zero _ hr.ne')]

def varying (R : ℝ) (u v : E n → ℝ) (t : ℝ) :=
  pairing (t*R) (dilate t⁻¹ u) (dilate t⁻¹ v)

def varyingTerm (u v : E n → ℝ) (t : ℝ) (x : E n) :=
  scale (t • x) ^ (n + 1) * (v x * (shape (max t (1/2)) u x).det)

theorem varying_eq (hu : ContDiff ℝ 2 u) (ht : 1/2 ≤ t) (v : E n → ℝ) :
    varying R u v t = t^n * ∫ x in disk n R, varyingTerm u v t x := by
  have hp : 0 < t := by linarith
  rw [varying,pairing,scale_disk R hp]
  congr 1
  refine setIntegral_congr_fun (disk_compact _ _).measurableSet fun x _ => ?_
  rw [varyingTerm,max_eq_left ht,undilate_shape hp hu.contDiffAt]
  change _ * (v (t⁻¹ • t • x) * _) = _
  rw [inv_smul_smul₀ hp.ne']

theorem varying_cont (R : ℝ) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    Tendsto (varying R u v) (𝓝 1) (𝓝 (pairing R u v)) := by
  have hc : Continuous (varyingTerm u v).uncurry :=
    (((scale_smooth n).continuous.comp (continuous_fst.smul continuous_snd)).pow _).mul
      ((hv.continuous.comp continuous_snd).mul (shape_cont hu).matrix_det)
  have hi : Continuous (fun t : ℝ => t^n * ∫ x in disk n R, varyingTerm u v t x) :=
    (continuous_id.pow n).mul (continuous_parametric_integral_of_continuous hc (disk_compact n R))
  have hl := hi.tendsto 1
  rw [← varying_eq hu (by norm_num : (1:ℝ)/2 ≤ 1) v] at hl
  have he : varying R u v 1 = pairing R u v := by
    have hh (g : E n → ℝ) : dilate 1 g = g := by ext x; simp [dilate,dilation]
    rw [varying,one_mul,inv_one,hh,hh]
  rw [he] at hl
  exact hl.congr' ((le_mem_nhds (by norm_num : (1:ℝ)/2 < 1)).mono fun _ ht =>
    (varying_eq hu ht v).symm)

end CapillaryCM.Minkowski
