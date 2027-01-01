import CapillaryCM.Main

/-! # The main theorems with the hypotheses on the cap written out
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

/-- The smooth acute case of Theorem 1.1 proved by the first continuity
argument in §5. -/
theorem smooth_minkowski_on_cap (h₀ : 0 < θ) (h₁ : θ < Real.pi / 2) (hn : 0 < n)
    (hs : ContDiffOn ℝ ∞ Φ (unitCap n θ)) (hp : ∀ q ∈ unitCap n θ, 0 < Φ q)
    (hm : ∀ i : Fin n, (∫ q in unitCap n θ, ⟪q,horizontal (e i)⟫ * Φ q ∂μHE[n]) = 0) :
    ∃ Γ : Set (E (n+1)), (∃ K ν, CapillarySurface θ Γ K ν ∧
      ∀ q ∈ unitCap n θ, 1 / gaussCurvature Γ ν (inverseNormal θ Γ ν q) = Φ q) ∧
      ∀ Λ K ν, CapillarySurface θ Λ K ν →
        (∀ q ∈ unitCap n θ, 1 / gaussCurvature Λ ν (inverseNormal θ Λ ν q) = Φ q) →
        ∃ a ∈ ground n, Λ = (fun p => p+a) '' Γ := by
  obtain ⟨Γ,hΓ,hu⟩ := smooth_minkowski (Φ:=Φ) ⟨h₀,h₁⟩ hn ⟨hs,hp⟩ hm
  exact ⟨Γ,hΓ,fun Λ K ν hΛ h' => hu Λ ⟨K,ν,hΛ,h'⟩⟩

/-- Theorem 1.2. The support function of the hypersurface is horizontally
even, as is the prescribed function. Uniqueness is in this class. -/
theorem theorem_1_2_on_cap (h₀ : 0 < θ) (h₁ : θ < Real.pi / 2)
    (hk : 1 ≤ k) (hkn : k < n)
    (hs : ContDiffOn ℝ ∞ Φ (unitCap n θ)) (hp : ∀ q ∈ unitCap n θ, 0 < Φ q)
    (he : ∀ q ∈ unitCap n θ, Φ (horizontalReflection q) = Φ q)
    (hc : ∀ q ∈ unitCap n θ, ∀ b, 0 ≤ Round.tensor θ (invRoot k Φ) q b b)
    (hb : ∀ q ∈ unitCap n θ ∩ ground n,
      Round.conormal θ (invRoot k Φ) q ≤ Real.cot θ * invRoot k Φ q) :
    ∃! Γ : Set (E (n+1)), ∃ K ν, CapillarySurface θ Γ K ν ∧
      (∀ q ∈ unitCap n θ, (principalRadii Γ ν (inverseNormal θ Γ ν q)).esymm k = Φ q) ∧
      ∀ q ∈ unitCap n θ, capSupport θ Γ ν (horizontalReflection q) = capSupport θ Γ ν q := by
  have hθ : Acute θ := ⟨h₀,h₁⟩
  have hd : ContDiffOn ℝ 2 (invRoot k Φ) (unitCap n θ) :=
    (hs.of_le (by simp)).rpow_const_of_ne fun _ hq => (hp _ hq).ne'
  exact theorem_1_2 hθ hk hkn ⟨⟨hs,hp⟩,he,(Round.tensor_nn hθ hd).mpr hc,
    fun _ hq => (Round.normal_eq hθ hd hq).trans_le (hb _ hq)⟩

/-- Theorem 1.3. We prescribe the unnormalized elementary symmetric function
of the principal radii at the inverse capillary Gauss map. -/
theorem theorem_1_3_on_cap (h₀ : 0 < θ) (h₁ : θ < Real.pi / 2)
    (hk : 1 ≤ k) (hkn : k < n)
    (hs : ContDiffOn ℝ ∞ Φ (unitCap n θ)) (hp : ∀ q ∈ unitCap n θ, 0 < Φ q)
    (hm : ∀ i : Fin n, (∫ q in unitCap n θ, ⟪q,horizontal (e i)⟫ * Φ q ∂μHE[n]) = 0)
    (hc : ∀ q ∈ unitCap n θ, ∀ b, 0 ≤ Round.tensor θ (invRoot k Φ) q b b)
    (hb : ∀ q ∈ unitCap n θ ∩ ground n,
      Round.conormal θ (invRoot k Φ) q = Real.cot θ * invRoot k Φ q) :
    ∃ Γ : Set (E (n+1)), (∃ K ν, CapillarySurface θ Γ K ν ∧
      ∀ q ∈ unitCap n θ, (principalRadii Γ ν (inverseNormal θ Γ ν q)).esymm k = Φ q) ∧
      ∀ Λ K ν, CapillarySurface θ Λ K ν →
        (∀ q ∈ unitCap n θ, (principalRadii Λ ν (inverseNormal θ Λ ν q)).esymm k = Φ q) →
        ∃ a ∈ ground n, Λ = (fun p => p+a) '' Γ := by
  have hθ : Acute θ := ⟨h₀,h₁⟩
  have hd : ContDiffOn ℝ 2 (invRoot k Φ) (unitCap n θ) :=
    (hs.of_le (by simp)).rpow_const_of_ne fun _ hq => (hp _ hq).ne'
  obtain ⟨Γ,hΓ,hu⟩ := theorem_1_3 hθ hk hkn (Φ:=Φ)
    ⟨⟨hs,hp⟩,hm,(Round.tensor_nn hθ hd).mpr hc,
      fun _ hq => (Round.normal_eq hθ hd hq).trans (hb _ hq)⟩
  exact ⟨Γ,hΓ,fun Λ K ν hΛ he => hu Λ ⟨K,ν,hΛ,he⟩⟩

end CapillaryCM
