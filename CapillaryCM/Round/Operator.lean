import CapillaryCM.Round.Affine

/-! # Intrinsic tensor and conormal in the affine chart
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

theorem AffineRep.tensor (he : AffineRep θ σ u) (hθ : Acute θ) (hu : C2 (Real.tan θ) u)
    (hx : x ∈ disk n (Real.tan θ)) (a b : E n) :
    capTau θ σ (zeta (Real.tan θ) x) a b =
      Round.tensor θ σ (zeta (Real.tan θ) x) (fderiv ℝ changeChart x a)
        (fderiv ℝ changeChart x b) := by
  have hc : C2 (radius θ) (toRound u) := fun _ hz => toRound_reg hθ (by simp) hu hz
  have hs : C2 (Real.tan θ) (support u) := fun _ h => support_cd2 (hu _ h)
  have hz := changeChart_region hθ hx
  have hh := localLift_D2 (north_region x) (hc _ hz) a b
  rw [north_toRound,multiplier_eq (north_region x)] at hh
  rw [capTau_zeta hθ hx hs he,tau_support (hu x hx),← model_change hθ,
    (he.represents hθ).tensor_eq (of_acute hθ) hc hz,hh,mul_assoc,mul_div_cancel_left₀ _ (w_pos x).ne']
  rfl

theorem AffineRep.normal (he : AffineRep θ σ u) (hθ : Acute θ) (hu : C2 (Real.tan θ) u)
    (hx : ‖x‖ = Real.tan θ) :
    capConormal θ σ (zeta (Real.tan θ) x) = conormal θ σ (zeta (Real.tan θ) x) := by
  have hc : C2 (radius θ) (toRound u) := fun _ hz => toRound_reg hθ (by simp) hu hz
  have hs : C2 (Real.tan θ) (support u) := fun _ h => support_cd2 (hu _ h)
  have ht := mem_disk.mpr hx.le
  have hz := changeChart_region hθ ht
  have ha := cd2_diff (rescale_regular (hc _ hz))
  have hh : EqOn (rescale (toRound u) ∘ changeChart) (support u) (disk n (Real.tan θ)) :=
    fun x _ => toRound_rescale u x
  have hd := (changeChart_smooth x).differentiableAt (by simp)
  have hl := disk_deriv_eq hθ.tan_pos ht (ha.comp x hd) (hs.diff ht) hh
  rw [fderiv_comp _ ha hd] at hl
  rw [capConormal_zeta hθ ht (hs.diff ht) he,← model_change hθ,conormal,translate_model,
    project_stereo]
  dsimp only
  rw [disk_fderivWithin_eq (radius_pos (of_acute hθ)) hz ha (he.represents hθ),
    ← hl,ContinuousLinearMap.comp_apply,changeChart_mu hθ hx]

theorem normal_eq (hθ : Acute θ) (hs : ContDiffOn ℝ 2 σ (unitCap n θ))
    (hq : q ∈ unitCap n θ ∩ ground n) : capConormal θ σ q = conormal θ σ q := by
  obtain ⟨u,hu,he⟩ := AffineRep.extend hθ hs
  obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq.1
  exact he.normal hθ hu ((zeta_ground hθ).mp hq.2)

theorem tensor_change (hθ : Acute θ) (hs : ContDiffOn ℝ 2 σ (unitCap n θ))
    (hx : x ∈ disk n (Real.tan θ)) (a b : E n) :
    capTau θ σ (zeta (Real.tan θ) x) a b =
      tensor θ σ (zeta (Real.tan θ) x) (fderiv ℝ changeChart x a) (fderiv ℝ changeChart x b) := by
  obtain ⟨u,hu,he⟩ := AffineRep.extend hθ hs
  exact he.tensor hθ hu hx a b

theorem tensor_nn (hθ : Acute θ) (hs : ContDiffOn ℝ 2 σ (unitCap n θ)) :
    (∀ q ∈ unitCap n θ, ∀ b, 0 ≤ capTau θ σ q b b) ↔
      ∀ q ∈ unitCap n θ, ∀ b, 0 ≤ tensor θ σ q b b := by
  constructor
  · intro h q hq b
    obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
    obtain ⟨a,rfl⟩ := transition_onto (north_region x) b
    exact (h _ hq a).trans_eq (tensor_change hθ hs hx a a)
  intro h q hq b
  obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
  rw [tensor_change hθ hs hx]
  exact h _ hq _

theorem smooth_capillary (hθ : Acute θ) (hs : ContDiffOn ℝ ∞ σ (unitCap n θ)) :
    SmoothCapillary θ σ ↔ CapillaryFunction θ σ := by
  have hd := hs.of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)
  constructor
  · intro h
    exact ⟨hd,fun q hq => (normal_eq hθ hd hq).symm.trans (h.robin q hq)⟩
  intro h
  exact ⟨hs,fun q hq => (normal_eq hθ hd hq).trans (h.boundary q hq)⟩

theorem theorem_2_5 (hn : 0 < n) (hθ : Acute θ) (hs : ContDiffOn ℝ ∞ σ (unitCap n θ))
    (hb : CapillaryFunction θ σ)
    (hp : ∀ q ∈ unitCap n θ, ∀ a ≠ (0 : E n), 0 < tensor θ σ q a a) :
    ∃ H : E (n+1) → ℝ,
      (∀ r : ℝ, 0 < r → ∀ p, H (r • p) = r * H p) ∧
      (∀ p ∈ directions n θ, ContDiffAt ℝ ∞ H p ∧ H p = σ (p - Real.cos θ • vertical n)) ∧
      ∃ (K : Solid (n+1)) (ν : E (n+1) → E (n+1)),
        CapillarySurface θ (gradient H '' directions n θ) K ν ∧
        EqOn (capSupport θ (gradient H '' directions n θ) ν) σ (unitCap n θ) := by
  apply CapillaryCM.theorem_2_5 hn hθ ((smooth_capillary hθ hs).mpr hb)
  intro q hq a ha
  obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
  rw [tensor_change hθ hb.regular hx]
  exact hp _ hq _ ((map_ne_zero_iff _ (transition_inj (north_region x))).mpr ha)

end CapillaryCM.Round
