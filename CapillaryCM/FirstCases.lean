import CapillaryCM.Geometry
import CapillaryCM.Comparison
import CapillaryCM.DeterminantPath

/-! # The first two cases in §5

The prescribed elementary symmetric function is unnormalized.
The support and its derivatives are taken on the translated unit cap.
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

/-- Theorem 1.2. Uniqueness is among hypersurfaces with horizontally even support. -/
theorem theorem_1_2 (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k < n)
    (h : EvenData θ k Φ) : ∃! Γ, EvenSolution θ k Φ Γ := by
  obtain ⟨φ,hd,hp,he,hc,hf⟩ := h.extend hθ
  obtain ⟨u,hu,hu'⟩ := theorem_1_2_chart hθ.tan_pos hk hkn hd hp he hc
  refine ⟨_,hu.even_realizes (by omega) hθ hkn.le hf hu',fun Λ hΛ => ?_⟩
  obtain ⟨v,hv,rfl,hv'⟩ := hΛ.to_chart (by omega) hθ hkn.le hf
  have hh := hv.even_unique hu hθ.tan_pos (by omega) hk hkn.le hv' hu'
  exact image_congr (fun _ hx => position_congr hθ.tan_pos hv.cap.reg hu.cap.reg hh hx)

theorem unique_translation (hθ : Acute θ) (hn : 0 < n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (h : Realizes θ k Φ Γ) (h' : Realizes θ k Φ Λ) :
    ∃ a ∈ ground n, Λ = (fun p => p+a) '' Γ := by
  obtain ⟨u,hu,rfl⟩ := h.to_chart (by omega) hθ hkn (φ:=Wide.pull θ Φ) (fun _ _ => rfl)
  obtain ⟨v,hv,rfl⟩ := h'.to_chart (by omega) hθ hkn (φ:=Wide.pull θ Φ) (fun _ _ => rfl)
  refine ⟨_,horizontal_ground (gradient (v-u) 0),
    sheet_shift hθ.tan_pos hu.cap.reg hv.cap.reg ?_⟩
  intro x hx
  have he := hv.unique hu hθ.tan_pos hn hk hkn hx
  rw [Pi.sub_apply] at he
  dsimp only
  rw [inner_gradient_left,← he]
  ring

def MinkowskiSolution (θ : ℝ) (Φ : E (n+1) → ℝ) (Γ : Set (E (n+1))) : Prop :=
  ∃ K ν, CapillarySurface θ Γ K ν ∧
    ∀ q ∈ unitCap n θ, 1 / gaussCurvature Γ ν (inverseNormal θ Γ ν q) = Φ q

theorem minkowski_iff (hθ : Acute θ) (hn : 0 < n) :
    MinkowskiSolution θ Φ Γ ↔ Realizes θ n Φ Γ := by
  constructor
  · rintro ⟨K,ν,h,he⟩
    exact ⟨K,ν,h,fun q hq =>
      (radii_top h hn hθ (inverse_right h (of_acute hθ) hq).1).trans (he q hq)⟩
  rintro ⟨K,ν,h,he⟩
  exact ⟨K,ν,h,fun q hq =>
    (radii_top h hn hθ (inverse_right h (of_acute hθ) hq).1).symm.trans (he q hq)⟩

/-- The case of Theorem 1.1 proved in §5, for smooth data and acute angle. -/
theorem smooth_minkowski (hθ : Acute θ) (hn : 0 < n) (h : RegularData θ Φ)
    (hb : BalancedOnCap θ Φ) :
    ∃ Γ, MinkowskiSolution θ Φ Γ ∧ ∀ Λ, MinkowskiSolution θ Φ Λ →
      ∃ a ∈ ground n, Λ = (fun p => p+a) '' Γ := by
  obtain ⟨φ,hd,hp,he⟩ := h.extend hθ
  obtain ⟨u,hu⟩ := smooth_determinant_chart hθ.tan_pos hn hd hp
    ((balance_iff hθ hd.reg.cont he).mp hb)
  have hs := hu.toSolution.realizes (by omega) hθ le_rfl he
  exact ⟨_,(minkowski_iff hθ (by omega)).mpr hs,fun _ hΛ =>
    unique_translation hθ hn (by omega) le_rfl hs ((minkowski_iff hθ (by omega)).mp hΛ)⟩

end CapillaryCM
