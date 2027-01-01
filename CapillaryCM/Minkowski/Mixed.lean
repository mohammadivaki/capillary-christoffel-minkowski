import CapillaryCM.Minkowski.Existence
import CapillaryCM.Round.MixedIntegral
import CapillaryCM.Rank.Regularity

/-! # The last mixed volume on a nonobtuse cap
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

def pairing (R : ℝ) (u v : E n → ℝ) :=
  ∫ x in disk n R, scale x ^ (n+1) * (v x * (tensorMat u x).det)

theorem representation (hθ : Angle θ) (hu : StrictSupport (radius θ) u)
    (hu' : ContDiff ℝ 2 u) :
    ∃ σ, Represents θ σ u ∧ CapillaryFunction θ σ ∧
      ∀ q ∈ unitCap n θ, ∀ b ≠ (0 : E n), 0 < tensor θ σ q b b := by
  let σ : E (n+1) → ℝ := fun q => rescale u (project (translate θ q))
  have he : Represents θ σ u := by
    intro x _
    simp only [Function.comp_apply,σ,translate_model,project_stereo]
  refine ⟨σ,he,⟨he.regular hθ (by simp) hu',?_⟩,?_⟩
  · rintro q ⟨hq,hg⟩
    obtain ⟨x,hx,rfl⟩ := (model_bijective n hθ).surjOn hq
    have hh := (model_rim hθ).mp hg
    exact (he.boundary_iff hθ hu.reg hh).mpr (hu.robin _ hh)
  intro q hq b hb
  obtain ⟨x,hx,rfl⟩ := (model_bijective n hθ).surjOn hq
  rw [he.tensor_eq hθ hu.reg hx]
  exact mul_pos (scale_pos _) (hu.form_pos x hx b hb)

theorem mixed_integral_top (hθ : Angle θ) (he : Represents θ σ u) (hf : Represents θ Φ v)
    (hu : C2 (radius θ) u) : Round.mixedIntegral θ n σ Φ = pairing (radius θ) u v := by
  rw [Round.mixedIntegral,cap_integral hθ,pairing]
  refine setIntegral_congr_fun (disk_compact _ _).measurableSet fun x hx => ?_
  rw [hf.eq hx,he.sigma hθ hu hx le_rfl,scaled_zero,Nat.choose_self,Nat.cast_one,one_mul,md_top,
    pow_succ]
  ring

theorem acute_inequality (hθ : Acute θ) (hn : 0 < n)
    (hu : StrictSupport (radius θ) u) (hv : StrictSupport (radius θ) v)
    (hu' : ContDiff ℝ 2 u) (hv' : ContDiff ℝ 2 v) :
    pairing (radius θ) u u ^ ((n:ℝ)/(n+1)) * pairing (radius θ) v v ^ (1/(n+1:ℝ)) ≤
      pairing (radius θ) u v := by
  have ha := of_acute hθ
  obtain ⟨σ,he,hs,hp⟩ := representation ha hu hu'
  obtain ⟨Φ,hf,hΦ,hq⟩ := representation ha hv hv'
  rw [← mixed_integral_top ha he he hu.reg,← mixed_integral_top ha hf hf hv.reg,
    ← mixed_integral_top ha he hf hu.reg]
  exact (minkowski_inequality hθ hn le_rfl hs hΦ hp hq).2.1

end CapillaryCM.Minkowski
