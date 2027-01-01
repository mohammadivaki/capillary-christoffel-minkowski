import CapillaryCM.CompactBounds
import CapillaryCM.Round.Affine

/-! # Bounds in the stereographic chart
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM.Round

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open CapillaryLp.Wide
open scoped Matrix.Norms.Elementwise

variable {θ : ℝ} {Γ Λ : Set (E (n+1))} {K : Solid (n+1)}
    {ν : E (n+1) → E (n+1)} {Φ σ : E (n+1) → ℝ} {φ : E n → ℝ}
    {q : E (n+1)} {z : E n}

variable {a b c d : E n} {Y Z : E n → E (n+1)} {r A B : ℝ}

open Matrix

open scoped NNReal
variable {C : ℝ}

theorem stereo_bounds (n : ℕ) (hθ : Acute θ) (m : ℕ) (hC : 0 < C) :
    ∃ B, 0 < B ∧ ∀ u : E n → ℝ, Smooth (Real.tan θ) u →
      ChartBound (Real.tan θ) m C u → ChartBound (radius θ) m B (toRound u) := by
  let g := inverseChangeChart (n:=n)
  let a := fun x => (w (g x) + 1)⁻¹
  have hr := radius_pos (of_acute hθ)
  have hg : ∀ x ∈ disk n (radius θ), ContDiffAt ℝ ∞ g x :=
    fun _ hx => inverseChangeChart_smooth hθ hx
  have ha : Smooth (radius θ) a := by
    intro x hx
    have := w_pos (g x)
    exact ((w_smooth.contDiffAt.comp x (hg _ hx)).add contDiffAt_const).inv
      (by change w (g x) + 1 ≠ 0; positivity)
  obtain ⟨K,hK,hs⟩ := fixed_chart_bound hr m hg
  obtain ⟨D,hD,hd⟩ := fixed_chart_bound hr m ha
  have he : MapsTo g (disk n (radius θ)) (disk n (Real.tan θ)) :=
    fun _ hx => inverseChangeChart_region hθ hx
  have hp : 0 < m.factorial * C * K^m :=
    mul_pos (mul_pos (by exact_mod_cast m.factorial_pos) hC) (by positivity)
  refine ⟨(2:ℝ)^m * (m.factorial * C * K^m) * D,by positivity,?_⟩
  intro u hu hb
  have hu' : Smooth (radius θ) (u ∘ g) := fun x hx => (hu _ (he hx)).comp x (hg _ hx)
  have hh := hb.comp hθ.tan_pos hr hs hu hg he hK hC.le
  exact (hh.mul hr hd hu' ha hp.le).congr fun _ _ => (div_eq_mul_inv _ _).symm

theorem stereo_control (hθ : Acute θ)
    (he : AffineRep θ σ u) (hv : C2 (radius θ) v) (hf : Represents θ σ v)
    (h : ChartBound (radius θ) 2 C (toRound u)) :
    DiskSpace.JetBound (radius θ) C.toNNReal v := by
  have hh : EqOn (toRound u) v (disk n (radius θ)) := by
    intro x hx
    exact mul_left_cancel₀ (scale_pos x).ne' (((he.represents hθ) hx).trans (hf hx).symm)
  exact (h.congr hh).jet (radius_pos (of_acute hθ)) hv le_rfl

end CapillaryCM.Round
