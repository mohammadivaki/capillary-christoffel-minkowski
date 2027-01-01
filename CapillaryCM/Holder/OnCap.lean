import CapillaryCM.Holder.MomentPhi
import CapillaryCM.Holder.EvenPhi

/-! # Local inversion at a capillary function
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.Holder

open CapillaryLp CapillaryLp.DiskSpace

variable {n k m j : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {u v w₀ f : E n → ℝ} {a b : E n} {A : E n → DualMat n}

open CapillaryLp.Wide (unitCap zeta_bijective roundSigma)
open Round (AffineRep CapillaryFunction)
variable {θ : ℝ} {σ Φ : E (n+1) → ℝ} {C : Condition n}

variable {M : HolderModel n (Real.tan θ) α (m+2) ℝ} {N : HolderModel n (Real.tan θ) α m ℝ}

open CapillaryLp.Wide (radiiMatrix_congr of_acute)
open HolderModel (build)

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ρ : V → E (n+1) → ℝ} {δ : W → E (n+1) → ℝ} {p : V}

theorem sigma_congr (hθ : Acute θ) (he : EqOn σ Φ (unitCap n θ)) :
    EqOn (roundSigma θ k σ) (roundSigma θ k Φ) (unitCap n θ) := by
  intro q hq
  rw [roundSigma,roundSigma,radiiMatrix_congr (of_acute hθ) he hq]

theorem linearized_congr {f g : E (n+1) → ℝ} (hθ : Acute θ)
    (he : EqOn σ Φ (unitCap n θ)) (hw : EqOn f g (unitCap n θ)) :
    EqOn (Round.linearized θ k σ f) (Round.linearized θ k Φ g) (unitCap n θ) := by
  intro q hq
  have hh (t : ℝ) : EqOn (σ + t • f) (Φ + t • g) (unitCap n θ) := by
    intro x hx
    simp only [Pi.add_apply,Pi.smul_apply,he hx,hw hx]
  exact congrArg (fun h : ℝ → ℝ => deriv h 0) (funext fun t => sigma_congr hθ (hh t) hq)

theorem LocalPhi.transform (h : LocalPhi θ k m α C ρ δ p) (hθ : Acute θ)
    (hs : B₁ θ m α C σ) : B₂ θ m α C (roundSigma θ k σ) := by
  obtain ⟨v,hv⟩ := (h.dom.mem _).mp hs
  obtain ⟨b,hb⟩ := (h.target.mem _).mp (h.maps v)
  exact (h.target.mem _).mpr ⟨b,hb.trans (sigma_congr hθ hv)⟩

theorem LocalPhi.solve (h : LocalPhi θ k m α C ρ δ p) (hθ : Acute θ)
    (he : EqOn (ρ p) σ (unitCap n θ)) (hf : B₂ θ m α C Φ) :
    ∃ v, B₁ θ m α C v ∧ EqOn (Round.linearized θ k σ v) Φ (unitCap n θ) ∧
      ∀ w, B₁ θ m α C w → EqOn (Round.linearized θ k σ w) Φ (unitCap n θ) →
        EqOn w v (unitCap n θ) := by
  obtain ⟨v,hv,hu⟩ := h.bijective_linearization Φ hf
  have hv' : EqOn (Round.linearized θ k σ (ρ v)) Φ (unitCap n θ) :=
    (linearized_congr hθ he.symm (show EqOn (ρ v) (ρ v) _ from fun _ _ => rfl)).trans hv
  refine ⟨ρ v,h.dom.coe v,hv',fun w hw hh => ?_⟩
  obtain ⟨b,hb⟩ := (h.dom.mem _).mp hw
  have hi := hu b ((linearized_congr hθ he hb).trans hh)
  exact hi ▸ hb.symm

theorem moment_inverse_on_cap (hθ : Acute θ) (hα : 0 < α) (ha : α < 1)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hs : B₁ θ m α (BalancedOnCap θ) σ) (hp : Definite θ σ) :
    ∃! p : FullDisk.sourceSpace (build n (Real.tan θ) α (m+2) ℝ),
      EqOn (momentSupport p) σ (unitCap n θ) ∧
      LocalPhi θ k m α (BalancedOnCap θ) momentSupport
        (momentDatum (N:=build n (Real.tan θ) α m ℝ) k) p := by
  let M := build n (Real.tan θ) α (m+2) ℝ
  obtain ⟨p,he,hu⟩ := ((moment_domain M hθ ⟨hθ.tan_pos,hα,ha⟩).unique _).mp hs
  have he' := (source_iff hθ p).mp he
  have hc := he'.cap hθ (FullDisk.lift_c2 hθ.tan_pos _) hs.2.1 hp
  exact ⟨p,⟨he,moment_phi _ hθ hα ha hk hkn p ((source_rep _ p).strict hθ hc)⟩,
    fun v hv => hu v hv.1⟩

theorem even_inverse_on_cap (hθ : Acute θ) (hα : 0 < α) (ha : α < 1)
    (hk : 1 ≤ k) (hkn : k < n) (hs : B₁ θ m α (EvenOnCap θ) σ) (hp : Definite θ σ) :
    ∃! p : evenSource (build n (Real.tan θ) α (m+2) ℝ),
      EqOn (evenSupport p) σ (unitCap n θ) ∧
      LocalPhi θ k m α (EvenOnCap θ) evenSupport
        (evenDatum (N:=build n (Real.tan θ) α m ℝ) k) p := by
  let M := build n (Real.tan θ) α (m+2) ℝ
  obtain ⟨p,he,hu⟩ := ((even_domain M hθ ⟨hθ.tan_pos,hα,ha⟩).unique _).mp hs
  have he' := (source_iff hθ p).mp he
  have hc := he'.cap hθ (lift_c2 hθ.tan_pos _) hs.2.1 hp
  exact ⟨p,⟨he,even_phi _ hθ hα ha hk hkn p ((source_rep _ p).strict hθ hc)⟩,
    fun v hv => hu v hv.1⟩

end CapillaryCM.Holder
