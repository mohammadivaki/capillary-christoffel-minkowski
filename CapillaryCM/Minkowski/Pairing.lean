import CapillaryCM.Minkowski.AngleLimit

/-! # Equality of the two mixed volumes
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


def weighted (u v : E n → ℝ) (x : E n) :=
  scale x ^ (n + 1) * (v x * (tensorMat u x).det)

theorem weighted_cont (hu : C2 R u) (hv : C2 R v) : ContinuousOn (weighted u v) (disk n R) := by
  have hc : ContinuousOn (tensorMat u) (disk n R) :=
    fun _ hx => (tensorMat_cont (hu _ hx)).continuousWithinAt
  have hd : Continuous (fun H : Mat n => H.det) := continuous_id.matrix_det
  exact ((scale_smooth n).continuous.continuousOn.pow _).mul
    (hv.cont.mul (hd.comp_continuousOn hc))

theorem pairing_pos (hr : 0 < R) (hu : StrictSupport R u) (hp : Positive R u) :
    0 < pairing R u u := by
  have hh (x : E n) (hx : x ∈ disk n R) : 0 < weighted u u x :=
    mul_pos (pow_pos (scale_pos _) _) (mul_pos (hp _ hx) (hu.pd _ hx).det_pos)
  exact disk_integral_pos hr (weighted_cont hu.reg hu.reg) (fun _ hx => (hh _ hx).le)
    (zero_mem_disk n hr.le) (hh _ (zero_mem_disk n hr.le))

theorem Prescribed.pairing_eq (hu : Prescribed θ Φ u) (hv : Prescribed θ Φ v) :
    pairing (radius θ) u v = pairing (radius θ) v v := by
  refine setIntegral_congr_fun (disk_compact _ _).measurableSet fun x hx => ?_
  rw [hu.equation _ hx,hv.equation _ hx]

theorem Prescribed.pairing_same (hu : Prescribed θ Φ u) (hv : Prescribed θ Φ v)
    (hθ : Nonobtuse θ) (hn : 0 < n) (hu' : ContDiff ℝ 2 u) (hv' : ContDiff ℝ 2 v)
    (hp : Positive (radius θ) u) (hq : Positive (radius θ) v) :
    pairing (radius θ) u u = pairing (radius θ) v v := by
  have hr := radius_pos hθ.angle
  have ha := nonobtuse_inequality hθ hn hu.toStrictSupport hv.toStrictSupport hu' hv'
  have hb := nonobtuse_inequality hθ hn hv.toStrictSupport hu.toStrictSupport hv' hu'
  rw [hu.pairing_eq hv] at ha
  rw [hv.pairing_eq hu] at hb
  exact le_antisymm (order_of_mixed_bound hn (pairing_pos hr hv.toStrictSupport hq) ha)
    (order_of_mixed_bound hn (pairing_pos hr hu.toStrictSupport hp) hb)

end CapillaryCM.Minkowski
