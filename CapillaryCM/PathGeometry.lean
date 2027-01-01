import CapillaryCM.SphericalPath
import CapillaryCM.Representation
import CapillaryCM.Round.WeakBody

/-! # The supporting hypersurfaces in the proof of Theorem 5.3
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

open Center (Centered)

variable {ψ : ℝ → ℝ}

theorem affine_center (hθ : Acute θ) (he : Round.AffineRep θ σ u)
    (hc : Continuous u) (hψ : Center.Admissible ψ)
    (hp : ∀ q ∈ unitCap n θ, 0 < Round.shifted σ z q)
    (hb : BalancedOnCap θ (deriv ψ ∘ Round.shifted σ z)) :
    Centered (Real.tan θ) factor sphericalDensity (deriv ψ) u z := by
  have hm := (zeta_bijective n hθ).mapsTo
  have hs : Round.AffineRep θ (Round.shifted σ z) (Center.gap u z) := by
    intro x hx
    simp only [support,Center.gap,Wide.pull,Function.comp_apply,Round.shifted,he.eq hx,
      horizontal_zeta,sub_div]
  have hi : Positive (Real.tan θ) (Center.gap u z) := by
    intro x hx
    have hh := hp _ (hm hx)
    rw [hs.eq hx] at hh
    exact (div_pos_iff_of_pos_right (w_pos x)).mp hh
  have hw : Continuous (support (Center.gap u z)) := by
    unfold support Center.gap
    exact (hc.sub (continuous_const.inner continuous_id)).div w_smooth.continuous
      (fun _ => (w_pos _).ne')
  refine (centered_iff _ _ _ _).mpr ⟨hi,(balance_iff hθ
    (hψ.derivatives.1.cont.comp hw.continuousOn (fun _ hx => support_pos hi _ hx)) ?_).mp hb⟩
  exact fun _ hx => congrArg (deriv ψ) (hs hx)

theorem strict_cap_center (hn : 0 < n) (hθ : Acute θ) (hu : ContDiff ℝ ∞ u)
    (hv : Cap (Real.tan θ) u) (hψ : Center.Admissible ψ) :
    ∃ z, Centered (Real.tan θ) factor sphericalDensity (deriv ψ) u z := by
  obtain ⟨σ,he,hs⟩ := cap_representation hθ (u:=u) (fun _ _ => hu.contDiffAt) hv.robin
  obtain ⟨H,_,_,K,ν,hΓ,hE⟩ := Round.theorem_2_5 hn hθ hs.smooth
    ((Round.smooth_capillary hθ hs.smooth).mp hs) (he.strict hθ hv)
  have hc := Round.lemma_4_3 hn ⟨hθ.1,hθ.2.le⟩ hΓ hψ
  obtain ⟨z,hz,_⟩ := hc.1
  refine ⟨z,affine_center hθ ?_ hu.continuous hψ (hc.2 _ hz).1 hz.2⟩
  exact fun x hx => (he hx).trans (hE ((zeta_bijective n hθ).mapsTo hx)).symm

theorem weak_cap_center (hn : 0 < n) (hθ : Acute θ) (hu : ContDiff ℝ ∞ u)
    (hv : ConvexRobin (Real.tan θ) u) (hp : Positive (Real.tan θ) u)
    (hψ : Center.Admissible ψ) :
    ∃ z, Centered (Real.tan θ) factor sphericalDensity (deriv ψ) u z := by
  obtain ⟨σ,he,hs⟩ := cap_representation hθ (u:=u) (fun _ _ => hu.contDiffAt) hv.robin
  have hσ := (Round.smooth_capillary hθ hs.smooth).mp hs
  have ht : ∀ q ∈ unitCap n θ, ∀ b, 0 ≤ Round.tensor θ σ q b b := by
    apply (Round.tensor_nn hθ hσ.regular).mp
    have hc : C2 (Real.tan θ) (support u) := fun _ hx => support_cd2 (hv.reg.c2 _ hx)
    intro q hq b
    obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
    rw [capTau_zeta hθ hx hc he,tau_support (hv.reg.c2 _ hx)]
    exact div_nonneg (hv.nn _ hx _) (w_pos _).le
  have hpos : ∀ q ∈ unitCap n θ, 0 < σ q := by
    intro q hq
    obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
    rw [he.eq hx]
    exact div_pos (hp _ hx) (w_pos _)
  obtain ⟨K,_,_,_,_,⟨z,hz,_⟩,hh⟩ :=
    Round.theorem_4_4 hn hθ hs.smooth hσ.boundary hpos ht hψ
  exact ⟨z,affine_center hθ he hu.continuous hψ (hh _ hz) hz.2⟩

end CapillaryCM
