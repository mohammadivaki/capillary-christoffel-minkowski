import CapillaryCM.SphericalPath
import CapillaryCM.FirstCases

/-! # The initial datum in the proof of Theorem 1.3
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

def modelDatum (θ : ℝ) (k : ℕ) (q : E (n+1)) := (Wide.weight θ q ^ k)⁻¹

theorem model_data (hθ : Acute θ) (hk : 1 ≤ k) :
    GeneralData (n:=n) θ k (modelDatum θ k) ∧ EvenData (n:=n) θ k (modelDatum θ k) := by
  let R := Real.tan θ
  have he : EqOn (inversePower (n:=n) k (model R)) (Wide.pull θ (modelDatum θ k))
      (disk n R) := by
    intro x _
    change (support (model R) x ^ k)⁻¹ = (Wide.weight θ (zeta (Real.tan θ) x) ^ k)⁻¹
    rw [show Wide.weight θ (zeta (Real.tan θ) x) = support (model R) x from weight_pull hθ x]
  have hs : Smooth R (model (n:=n) R) := fun _ _ => (CapillaryLp.model_smooth R).contDiffAt
  have h₀ := compatible_inverse hθ.tan_pos hk hs
    (cap_weak (model_cap n R) (fun _ hx => (hs _ hx).of_le (by simp)))
    (model_positive n hθ.tan_pos) (model_moment R k n)
  have h := GeneralData.of_chart hθ h₀ he
  refine ⟨h,h.toRegularData, (even_iff hθ he).mpr ?_, h.convex, fun _ hq => (h.conormal _ hq).le⟩
  intro x hx
  simp [inversePower,support,model]

theorem model_solution (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k < n) :
    ∃! Γ, EvenSolution (n:=n) θ k (modelDatum θ k) Γ :=
  theorem_1_2 hθ hk hkn (model_data hθ hk).2

theorem model_solution_unique (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k < n) :
    ∃ Γ, Realizes θ k (modelDatum θ k) Γ ∧ ∀ Λ, Realizes θ k (modelDatum θ k) Λ →
      ∃ a ∈ ground n, Λ = (fun p => p+a) '' Γ :=
  by
    obtain ⟨Γ,⟨K,ν,h,hp,_⟩,_⟩ := model_solution hθ hk hkn
    have hr : Realizes θ k (modelDatum θ k) Γ := ⟨K,ν,h,hp⟩
    exact ⟨Γ,hr,fun _ => unique_translation hθ (by omega) hk hkn.le hr⟩

end CapillaryCM
