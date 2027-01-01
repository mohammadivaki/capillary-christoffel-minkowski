import CapillaryCM.Minkowski.Determinant
import CapillaryCM.Minkowski.Pairing

/-! # Equality in the integrated mixed determinant inequalities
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

theorem first_variation_top (hn : 0 < n) (u v : E n → ℝ) (x : E n) :
    interiorTerm n u v u x + weighted u v x =
      scale x ^ (n + 1) * (u x * slot n (tensorMat u x) 1 (tensorMat v x)) := by
  simp only [interiorTerm,newton,weighted,slot_left hn le_rfl,md_top]
  ring

theorem Prescribed.slot_eq (hu : Prescribed θ Φ u) (hv : Prescribed θ Φ v)
    (hr : 0 < radius θ) (hn : 0 < n) (hu' : ContDiff ℝ 2 u) (hp : Positive (radius θ) u)
    (hm : pairing (radius θ) u u = pairing (radius θ) v v)
    (x : E n) (hx : x ∈ disk n (radius θ)) :
    slot n (tensorMat u x) 1 (tensorMat v x) = (tensorMat u x).det := by
  have hc := interiorTerm_cont hn n hu.reg hv.reg hu.reg
  have hd := weighted_cont hu.reg hv.reg
  have he : EqOn (weighted u u) (fun x => interiorTerm n u v u x + weighted u v x)
      (disk n (radius θ)) := by
    refine eqOn_of_integral_le hr (weighted_cont hu.reg hu.reg) (hc.add hd) (fun y hy => ?_) ?_
    · rw [first_variation_top hn,weighted]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (slot_lower hn (hu.pd _ hy) (hv.pd _ hy)
          ((hu.equation _ hy).trans (hv.equation _ hy).symm)) (hp _ hy).le)
        (pow_pos (scale_pos _) _).le
    rw [integral_add (hc.integrableOn_compact (disk_compact _ _))
        (hd.integrableOn_compact (disk_compact _ _)),
      green_robin hr hn le_rfl hu' hv.reg hu.reg hu.robin hv.robin hu.robin,zero_add]
    exact ((hu.pairing_eq hv).trans hm.symm).le
  have hh := he hx
  dsimp only at hh
  rw [first_variation_top hn,weighted] at hh
  exact mul_left_cancel₀ (hp _ hx).ne' (mul_left_cancel₀ (pow_pos (scale_pos _) _).ne' hh.symm)

theorem Prescribed.compare (hu : Prescribed θ Φ u) (hv : Prescribed θ Φ v)
    (hθ : Nonobtuse θ) (hn : 0 < n) (hu' : ContDiff ℝ 2 u) (hv' : ContDiff ℝ 2 v)
    (hp : Positive (radius θ) u) (hq : Positive (radius θ) v) :
    EqOn (tensorMat u) (tensorMat v) (disk n (radius θ)) := by
  have hr := radius_pos hθ.angle
  have hm := hu.pairing_same hv hθ hn hu' hv' hp hq
  intro x hx
  exact trace_difference hn (hu.pd _ hx) (hv.pd _ hx)
    (slot_trace_self hn (hu.pd _ hx) (hu.slot_eq hv hr hn hu' hp hm x hx))
    (slot_trace_self hn (hv.pd _ hx) (hv.slot_eq hu hr hn hv' hq hm.symm x hx))

theorem Prescribed.tensor_eq (hu : Prescribed θ Φ u) (hv : Prescribed θ Φ v)
    (hθ : Nonobtuse θ) (hn : 0 < n) (hu' : ContDiff ℝ 2 u) (hv' : ContDiff ℝ 2 v) :
    EqOn (tensorMat u) (tensorMat v) (disk n (radius θ)) := by
  have hr := radius_pos hθ.angle
  have he := (hu.shift (fderiv ℝ u 0)).compare (hv.shift (fderiv ℝ v 0)) hθ hn
    (hu'.sub (fderiv ℝ u 0).contDiff) (hv'.sub (fderiv ℝ v 0).contDiff)
    (hu.positive hn hr hθ.radius_le) (hv.positive hn hr hθ.radius_le)
  intro x hx
  have hh := he hx
  rwa [translated_tensor (hu.reg _ hx),translated_tensor (hv.reg _ hx)] at hh

end CapillaryCM.Minkowski
