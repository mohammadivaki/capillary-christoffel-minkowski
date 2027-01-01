import CapillaryCM.Round.Center

/-! # First and second variations in Lemma 4.3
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

variable {ψ : ℝ → ℝ}

theorem Represents.entropy_second (he : Represents θ σ u) (hθ : Angle θ)
    (hu : Continuous u) (hψ : Center.Admissible ψ) (hz : Center.Inside (radius θ) u z)
    (b c : E n) :
    D2 (entropy θ ψ σ) z b c =
      capIntegral θ (fun q => deriv (deriv ψ) (shifted σ z q) *
        ⟪q,horizontal b⟫ * ⟪q,horizontal c⟫) := by
  have hh : entropy θ ψ σ = Center.functional (radius θ) scale jac ψ u :=
    funext (he.entropy_eq hθ ψ)
  rw [hh,Center.functional_D2 (scale_weight n) (jac_weight n) hψ hu hz,cap_integral hθ]
  refine setIntegral_congr_fun (disk_compact n _).measurableSet fun x hx => ?_
  rw [he.shifted_eq hx,model_pair,model_pair,jac,mul_comm (scale x ^ n)]

theorem entropy_variations (hn : 0 < n) (hθ : Nonobtuse θ) (h : CapillarySurface θ Γ K ν)
    (hψ : Center.Admissible ψ) :
    let s := capSupport θ Γ ν
    let F := entropy θ ψ s
    ContDiffOn ℝ 2 F (interior (sectionBase K)) ∧ ∀ z ∈ interior (sectionBase K),
      (∀ b, fderiv ℝ F z b = -capIntegral θ (fun q =>
        ⟪q,horizontal b⟫ * deriv ψ (shifted s z q))) ∧
      (∀ b c, D2 F z b c = capIntegral θ (fun q => deriv (deriv ψ) (shifted s z q) *
        ⟪q,horizontal b⟫ * ⟪q,horizontal c⟫)) ∧
      (∀ b ≠ (0 : E n), 0 < D2 F z b b) := by
  obtain ⟨u,hu,he⟩ := Represents.extend (m:=2) hθ.angle (lemma_2_2_boundary hθ.angle h).regular
  have hs := he.supported hθ.angle h (fun _ _ => hu.contDiffAt)
  have hc := hs.centered_support hθ hu.continuous h.interior
  have hi : interior (sectionBase K) = {z | Center.Inside (radius θ) u z} := by
    rw [hs.base_eq hn hθ]
    ext y
    exact (Center.inside_iff hu.continuous (hc.zero (radius_pos hθ.angle))).symm
  have hh : entropy θ ψ (capSupport θ Γ ν) = Center.functional (radius θ) scale jac ψ u :=
    funext (he.entropy_eq hθ.angle ψ)
  dsimp only
  rw [hi]
  refine ⟨?_,fun z hz => ⟨?_,he.entropy_second hθ.angle hu.continuous hψ hz,?_⟩⟩
  · rw [hh]
    exact Center.functional_C2 (scale_weight n) (jac_weight n) hψ hu.continuous
  · intro b
    rw [hh,Center.functional_D (scale_weight n) (jac_weight n) hψ hu.continuous hz]
    exact congrArg Neg.neg (he.moment_eq hθ.angle (deriv ψ) z b).symm
  rw [hh]
  exact fun _ hb => Center.functional_D2_pos (radius_pos hθ.angle)
    (scale_weight n) (jac_weight n) hψ hu.continuous hz hb

end CapillaryCM.Round
