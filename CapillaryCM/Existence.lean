import CapillaryCM.ContinuationPath
import CapillaryCM.UniformSupport

/-! # Solving along the path of Theorem 5.3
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

/-- Solve along the path of Theorem 5.3. The supports with normalization
(4.2) have a common positive lower bound. -/
theorem homotopy_solutions (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k < n)
    (h : GeneralData θ k Φ) :
    ∃ Z : unitInterval → E (n+1), Continuous Z ∧ Z 0 = 0 ∧ Z 1 = 0 ∧
      (∀ t, Z t ∈ ground n) ∧ (∀ t, ∀ q ∈ unitCap n θ, 0 < pathSupport θ k Φ Z t q) ∧
      (∀ t, GeneralData θ k (capPath θ k Φ Z t)) ∧
      (∀ t, Attained (Real.tan θ) k (Wide.pull θ (capPath θ k Φ Z t))) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ t, ∀ {Γ K ν}, CapillarySurface θ Γ K ν →
        Prescribed θ k (capPath θ k Φ Z t) Γ ν → BalancedOnCap θ (capSupport θ Γ ν) →
        ∀ q ∈ unitCap n θ, c ≤ capSupport θ Γ ν q := by
  obtain ⟨Z,hc,h₀,h₁,hz,hp,hd,_⟩ := theorem_5_3 hθ hk hkn h
  obtain ⟨X,D,hX,hD,hf⟩ := continuation_path hθ h hc hz hp hd
  have hfirst := hf 0
  rw [capPath_first θ k Φ h₀] at hfirst
  obtain ⟨Γ,hΓ,_⟩ := model_solution (n:=n) hθ hk hkn
  obtain ⟨u,hu,_,_⟩ := hΓ.to_chart (by omega) hθ hkn.le hfirst
  have hall := hD.all hθ hk hkn.le hX (fun t => mem_range_self t) hf
    (hu.normalize (by omega) hθ.tan_pos)
  obtain ⟨c,hc',hl⟩ := hD.support_lower_on_cap hθ hk hkn.le
  exact ⟨Z,hc,h₀,h₁,hz,hp,hd,fun t => (hall t).congr (hf t),
    c,hc',fun t => hl (X t) (mem_range_self t) (hf t)⟩

theorem theorem_1_3_chart (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k < n)
    (h : GeneralData θ k Φ) (he : EqOn φ (Wide.pull θ Φ) (disk n (Real.tan θ))) :
    Attained (Real.tan θ) k φ := by
  obtain ⟨Z,_,_,h₁,_,_,_,hall,_⟩ := homotopy_solutions hθ hk hkn h
  apply (hall 1).congr
  intro x hx
  exact (capPath_last hk h.toRegularData h₁ ((zeta_bijective n hθ).mapsTo hx)).trans (he hx).symm

theorem attained_general (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k < n)
    (h : Compatible (Real.tan θ) k φ) : Attained (Real.tan θ) k φ := by
  let Φ := φ ∘ coordinates (Real.tan θ)
  have he : EqOn φ (Wide.pull θ Φ) (disk n (Real.tan θ)) := by
    intro x _
    simp only [Φ,Wide.pull,Function.comp_apply,coordinates_zeta]
  exact theorem_1_3_chart hθ hk hkn (GeneralData.of_chart hθ h he) he

theorem existence (hR : 0 < R) (hn : 0 < n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hd : Smooth R φ) (hp : Positive R φ) (hm : MomentCondition R φ)
    (hc : k < n → ConvexRobin R (root k φ)) :
    ∃ u, Normalized R k φ u ∧ Positive R u ∧
      ∀ v, Solution R k φ v → ∃ z, EqOn v (fun x => u x + ⟪z,x⟫) (disk n R) := by
  have hh : Attained R k φ := by
    rcases hkn.lt_or_eq with hl|rfl
    · have ha : Acute (Real.arctan R) :=
        ⟨Real.arctan_pos.mpr hR,Real.arctan_lt_pi_div_two R⟩
      have hh := attained_general (φ:=φ) ha hk hl
      rw [Real.tan_arctan] at hh
      exact hh ⟨hd,hp,hm,hc hl⟩
    exact smooth_determinant_chart hR hn hd hp hm
  obtain ⟨u,hu⟩ := hh
  refine ⟨u,hu,hu.pos (by omega) hR,fun v hv => ⟨gradient (v-u) 0,?_⟩⟩
  intro x hx
  have he := hv.unique hu.toSolution hR hn hk hkn hx
  rw [Pi.sub_apply] at he
  dsimp only
  rw [inner_gradient_left,← he]
  ring

end CapillaryCM
