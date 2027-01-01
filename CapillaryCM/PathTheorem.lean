import CapillaryCM.PathCenters
import CapillaryCM.PathMinimum
import CapillaryCM.PathBound

/-! # Theorem 5.3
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

theorem path_with_minimum (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k < n)
    (h : GeneralData θ k Φ) :
    ∃ Z : unitInterval → E (n+1), Continuous Z ∧ Z 0 = 0 ∧ Z 1 = 0 ∧
      (∀ t, Z t ∈ ground n) ∧ (∀ t, ∀ q ∈ unitCap n θ, 0 < pathSupport θ k Φ Z t q) ∧
      (∀ t, GeneralData θ k (capPath θ k Φ Z t)) ∧
      (∀ t, ∀ b ∈ ground n, b ≠ Z t →
        (∀ q ∈ unitCap n θ, 0 < pathSupport θ k Φ (fun _ => b) t q) →
          pathFunctional θ k Φ t (Z t) < pathFunctional θ k Φ t b) ∧
      (∀ t : unitInterval, t.val < 1 → ∀ q ∈ unitCap n θ, ∀ b : E n, b ≠ 0 →
        0 < capTau θ (invRoot k (capPath θ k Φ Z t)) q b b) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ t, ∀ q ∈ unitCap n θ,
        1/C ≤ capPath θ k Φ Z t q ∧ capPath θ k Φ Z t q ≤ C := by
  obtain ⟨φ,hφ,he⟩ := h.extend hθ
  obtain ⟨u,Z,hZ⟩ := theorem_5_3_chart (by omega) hθ.tan_pos hk hφ
  have hc : Continuous (horizontal (n:=n)) := by unfold horizontal; fun_prop
  have hp (t) : ∀ q ∈ unitCap n θ, 0 < pathSupport θ k Φ (horizontal ∘ Z) t q := by
    intro q hq
    obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
    exact (support_pos (hZ.positive t) x hx).trans_eq (hZ.formula hθ he t hx)
  have hend : (horizontal ∘ Z) 1 = 0 := by simp [hZ.finish,horizontal]
  refine ⟨horizontal ∘ Z,hc.comp hZ.continuous,?_,hend,fun t => horizontal_ground _,hp,
    fun t => GeneralData.of_chart hθ (hZ.compatible t) (hZ.pull hθ he t),
    hZ.minimizes hθ he hk,fun t ht => path_strict_root hθ hk hkn h ht
      (horizontal_ground (Z t)) (hp t),
    capPath_bounds hθ (by omega) h (hc.comp hZ.continuous) hend (fun _ => horizontal_ground _) hp⟩
  simp [hZ.start,horizontal]

theorem theorem_5_3 (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k < n)
    (h : GeneralData θ k Φ) :
    ∃ Z : unitInterval → E (n+1), Continuous Z ∧ Z 0 = 0 ∧ Z 1 = 0 ∧
      (∀ t, Z t ∈ ground n) ∧ (∀ t, ∀ q ∈ unitCap n θ, 0 < pathSupport θ k Φ Z t q) ∧
      (∀ t, GeneralData θ k (capPath θ k Φ Z t)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ t, ∀ q ∈ unitCap n θ,
        1/C ≤ capPath θ k Φ Z t q ∧ capPath θ k Φ Z t q ≤ C := by
  obtain ⟨Z,hc,h₀,h₁,hz,hp,hd,_,_,hb⟩ := path_with_minimum hθ hk hkn h
  exact ⟨Z,hc,h₀,h₁,hz,hp,hd,hb⟩

end CapillaryCM
