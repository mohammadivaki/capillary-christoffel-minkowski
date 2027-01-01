import CapillaryCM.Minkowski.AngleIntegral
import CapillaryCM.Round.Equality

/-! # The mixed volume inequality at the right angle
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


theorem nonobtuse_inequality (hθ : Nonobtuse θ) (hn : 0 < n)
    (hu : StrictSupport (radius θ) u) (hv : StrictSupport (radius θ) v)
    (hu' : ContDiff ℝ 2 u) (hv' : ContDiff ℝ 2 v) :
    pairing (radius θ) u u ^ ((n:ℝ)/(n+1)) * pairing (radius θ) v v ^ (1/(n+1:ℝ)) ≤
      pairing (radius θ) u v := by
  obtain ⟨T,ha,hT⟩ := acute_sequence hθ
  have hr := radius_pos hθ.angle
  let s := fun i => radius (T i) / radius θ
  have hs : Tendsto s atTop (𝓝 1) := by
    have hh := ((radius_cont hθ.angle).tendsto.comp hT).div_const (radius θ)
    rwa [div_self hr.ne'] at hh
  have h₁ := ((varying_cont (radius θ) hu' hu').comp hs).rpow_const
    (Or.inr (by positivity : 0 ≤ (n:ℝ)/(n+1)))
  have h₂ := ((varying_cont (radius θ) hv' hv').comp hs).rpow_const
    (Or.inr (by positivity : 0 ≤ 1/(n+1:ℝ)))
  refine le_of_tendsto_of_tendsto (h₁.mul h₂) ((varying_cont (radius θ) hu' hv').comp hs) ?_
  filter_upwards [hs.eventually (shape_positive hu hu'),hs.eventually (shape_positive hv hv')]
    with i hi hj
  have hp : 0 < s i := div_pos (radius_pos (of_acute (ha i))) hr
  have he : s i * radius θ = radius (T i) := div_mul_cancel₀ _ hr.ne'
  have hu₁ := angle_support hp hu hi
  have hv₁ := angle_support hp hv hj
  simp only [Function.comp_apply,varying,he] at hu₁ hv₁ ⊢
  exact acute_inequality (ha i) hn hu₁ hv₁ (hu'.comp (dilation _ _).contDiff)
    (hv'.comp (dilation _ _).contDiff)

end CapillaryCM.Minkowski
