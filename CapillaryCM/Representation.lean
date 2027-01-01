import CapillaryCM.Round.Operator
import CapillaryCM.CapData

/-! # From a Robin solution on the disk to a capillary function
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open CapillaryLp.Wide
open scoped Matrix.Norms.Elementwise

variable {θ : ℝ} {Γ Λ : Set (E (n+1))} {K : Solid (n+1)}
    {ν : E (n+1) → E (n+1)} {Φ σ : E (n+1) → ℝ} {φ : E n → ℝ}
    {q : E (n+1)} {z : E n}

theorem cap_representation (hθ : Acute θ) (hu : Smooth (Real.tan θ) u)
    (hr : Robin (Real.tan θ) u) :
    ∃ σ, Round.AffineRep θ σ u ∧ SmoothCapillary θ σ := by
  let σ := support u ∘ coordinates (Real.tan θ)
  have he : Round.AffineRep θ σ u := by
    intro x _
    simp only [σ,Wide.pull,Function.comp_apply,coordinates_zeta]
  have hs : Smooth (Real.tan θ) (support u) :=
    fun _ hx => (hu _ hx).div w_smooth.contDiffAt (w_pos _).ne'
  refine ⟨σ,he,cap_regular_of_chart le_rfl hθ hs he,?_⟩
  rintro q ⟨hq,hg⟩
  obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
  rw [capConormal_zeta hθ hx (hs.reg.diff hx) he,← show support u x =
    σ (zeta (Real.tan θ) x) from he hx,Real.cot_eq_cos_div_sin,← inv_div,
    ← Real.tan_eq_sin_div_cos,mu_iff hθ.tan_pos (hs.reg.diff hx),lift_support]
  exact hr x ((zeta_ground hθ).mp hg)

theorem Round.AffineRep.strict (he : Round.AffineRep θ σ u) (hθ : Acute θ)
    (hu : Cap (Real.tan θ) u) :
    ∀ q ∈ unitCap n θ, ∀ b ≠ (0 : E n), 0 < Round.tensor θ σ q b b := by
  have hc : C2 (Real.tan θ) (support u) := fun _ hx => support_cd2 (hu.reg _ hx)
  intro q hq b hb
  obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
  obtain ⟨a,rfl⟩ := transition_onto (north_region x) b
  have ha : a ≠ 0 := by rintro rfl; simp at hb
  change 0 < Round.tensor θ σ _ (fderiv ℝ changeChart x a) (fderiv ℝ changeChart x a)
  rw [← he.tensor hθ hu.reg hx,capTau_zeta hθ hx hc he,tau_support (hu.reg _ hx)]
  exact div_pos (hu.pos _ hx a ha) (w_pos _)

end CapillaryCM
