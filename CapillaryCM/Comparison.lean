import CapillaryCM.Representation
import CapillaryCM.Round.Equality

/-! # Equality of the support functions up to a horizontal translation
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

theorem Solution.unique (h : Solution R k φ u) (h' : Solution R k φ v)
    (hR : 0 < R) (_hn : 0 < n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    EqOn (u-v) (fderiv ℝ (u-v) 0) (disk n R) := by
  obtain ⟨θ,hθ,rfl⟩ : ∃ θ, Acute θ ∧ R = Real.tan θ :=
    ⟨Real.arctan R,⟨Real.arctan_pos.mpr hR,Real.arctan_lt_pi_div_two R⟩,(Real.tan_arctan R).symm⟩
  obtain ⟨s,hs,hs'⟩ := cap_representation hθ h.smooth h.cap.robin
  obtain ⟨t,ht,ht'⟩ := cap_representation hθ h'.smooth h'.cap.robin
  have he : EqOn (roundSigma θ k t) (roundSigma θ k s) (unitCap n θ) := by
    intro q hq
    obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
    rw [ht.sigma hθ h'.cap.reg hx hkn,hs.sigma hθ h.cap.reg hx hkn,h'.equation hx,h.equation hx]
  obtain ⟨p,hp,hpt⟩ := Round.unique_support hθ hk hkn
    ((Round.smooth_capillary hθ ht'.smooth).mp ht') ((Round.smooth_capillary hθ hs'.smooth).mp hs')
    (ht.strict hθ h'.cap) (hs.strict hθ h.cap) he
  obtain ⟨L,hL⟩ := (ht.homothetic hs hθ 1).mpr
    ⟨p,hp,fun q hq => by simpa only [one_mul] using hpt q hq⟩
  rw [one_smul] at hL
  have hh : EqOn (u-v) L (disk n (Real.tan θ)) := fun x hx => by
    rw [Pi.sub_apply,hL hx,Pi.add_apply,add_sub_cancel_left]
  have h₀ := zero_mem_disk n hR.le
  rw [disk_deriv_eq hR h₀ ((h.cap.reg.diff h₀).sub (h'.cap.reg.diff h₀))
    L.differentiableAt hh,L.hasFDerivAt.fderiv]
  exact hh

theorem Normalized.unique (h : Normalized R k φ u) (h' : Normalized R k φ v)
    (hR : 0 < R) (hn : 0 < n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    EqOn u v (disk n R) := by
  have hh := h.toSolution.unique h'.toSolution hR hn hk hkn
  have he := (h.steiner.sub h'.steiner h.cap.reg.cont h'.cap.reg.cont).linear_zero hR _ hh
  exact fun _ hx => sub_eq_zero.mp (he hx)

theorem Solution.even_unique (h : Solution R k φ u) (h' : Solution R k φ v)
    (hR : 0 < R) (hn : 0 < n) (hk : 1 ≤ k) (hkn : k ≤ n) (hu : EvenOn R u) (hv : EvenOn R v) :
    EqOn u v (disk n R) := by
  have hh := h.unique h' hR hn hk hkn
  intro x hx
  have h₁ := hh hx
  have h₂ := hh (show -x ∈ disk n R by simpa using hx)
  rw [Pi.sub_apply] at h₁
  rw [Pi.sub_apply,hu x hx,hv x hx,map_neg] at h₂
  linarith

end CapillaryCM
