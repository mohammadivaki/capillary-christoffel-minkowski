import CapillaryCM.GradientImage
import CapillaryCM.Radii
import CapillaryCM.Normalization

/-! # The capillary Christoffel–Minkowski equation on the hypersurface -/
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

def Prescribed (θ : ℝ) (k : ℕ) (Φ : E (n+1) → ℝ)
    (Γ : Set (E (n+1))) (ν : E (n+1) → E (n+1)) : Prop :=
  ∀ q ∈ unitCap n θ, (principalRadii Γ ν (inverseNormal θ Γ ν q)).esymm k = Φ q

def Realizes (θ : ℝ) (k : ℕ) (Φ : E (n+1) → ℝ) (Γ : Set (E (n+1))) : Prop :=
  ∃ K ν, CapillarySurface θ Γ K ν ∧ Prescribed θ k Φ Γ ν

def EvenSolution (θ : ℝ) (k : ℕ) (Φ : E (n+1) → ℝ) (Γ : Set (E (n+1))) : Prop :=
  ∃ K ν, CapillarySurface θ Γ K ν ∧ Prescribed θ k Φ Γ ν ∧
    EvenOnCap θ (capSupport θ Γ ν)

theorem position_maps (hg : Γ = sheet R u) : MapsTo (position u) (disk n R) Γ :=
  hg.symm ▸ fun _ hx => mem_image_of_mem _ hx

theorem outerNormal_position (hu : Cap R u) (hx : x ∈ disk n R) :
    outerNormal R u (position u x) = direction x := by
  rw [outerNormal,normalIndex_position hu hx]

theorem prescribed_iff (h : CapillarySurface θ Γ K ν) (hn : 0 < n) (hθ : Acute θ)
    (hkn : k ≤ n) (hu : Cap (Real.tan θ) u) (hg : Γ = sheet (Real.tan θ) u)
    (he : ∀ y ∈ disk n (Real.tan θ), ν (position u y) = direction y)
    (hf : EqOn φ (Wide.pull θ Φ) (disk n (Real.tan θ))) :
    Prescribed θ k Φ Γ ν ↔ EqOn (sigma k u) φ (disk n (Real.tan θ)) := by
  have hh (x : E n) (hx : x ∈ disk n (Real.tan θ)) :
      (principalRadii Γ ν (inverseNormal θ Γ ν (zeta (Real.tan θ) x))).esymm k = sigma k u x := by
    rw [inverse_position h hθ (position_maps hg) he hx]
    exact principal_radii_position h hn hθ hu (position_maps hg) he hx hkn
  constructor
  · intro hm x hx
    rw [← hh x hx,hm _ ((zeta_bijective n hθ).mapsTo hx),hf hx]
    rfl
  intro hm q hq
  obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
  exact ((hh _ hx).trans (hm hx)).trans (hf hx)

theorem support_chart (h : CapillarySurface θ Γ K ν) (hθ : Acute θ)
    (hu : Cap (Real.tan θ) u) (hg : Γ = sheet (Real.tan θ) u) :
    EqOn (support u) (Wide.pull θ (capSupport θ Γ ν)) (disk n (Real.tan θ)) :=
  (show Supports (Real.tan θ) Γ (support u) from hg.symm ▸ hu.supports).unique (support_pull h hθ)

theorem even_support_chart (h : CapillarySurface θ Γ K ν) (hθ : Acute θ)
    (hu : Cap (Real.tan θ) u) (hg : Γ = sheet (Real.tan θ) u) :
    EvenOnCap θ (capSupport θ Γ ν) ↔ EvenOn (Real.tan θ) u := by
  rw [even_iff hθ (support_chart h hθ hu hg)]
  constructor
  · intro he x hx
    have hh := he x hx
    rw [support,support,w_neg] at hh
    exact (div_left_inj₀ (w_pos x).ne').mp hh
  intro he x hx
  rw [support,support,w_neg,he _ hx]

theorem Solution.realizes (h : Solution (Real.tan θ) k φ u) (hn : 0 < n) (hθ : Acute θ)
    (hkn : k ≤ n) (hf : EqOn φ (Wide.pull θ Φ) (disk n (Real.tan θ))) :
    Realizes θ k Φ (sheet (Real.tan θ) u) := by
  obtain ⟨hi,hs,_,_⟩ := theorem_2_5_chart hn hθ h.cap h.smooth
  rw [hi] at hs
  exact ⟨_,_,hs,(prescribed_iff hs hn hθ hkn h.cap rfl
    (fun _ hx => outerNormal_position h.cap hx) hf).mpr h.equation⟩

theorem Realizes.to_chart (h : Realizes θ k Φ Γ) (hn : 0 < n) (hθ : Acute θ)
    (hkn : k ≤ n) (hf : EqOn φ (Wide.pull θ Φ) (disk n (Real.tan θ))) :
    ∃ u, Solution (Real.tan θ) k φ u ∧ Γ = sheet (Real.tan θ) u := by
  obtain ⟨K,ν,hs,hq⟩ := h
  obtain ⟨u,hu,hd,hg,_,he⟩ := hs.parametrization hθ hn
  exact ⟨u,⟨hd,hu,(prescribed_iff hs hn hθ hkn hu hg he hf).mp hq⟩,hg⟩

theorem Solution.even_realizes (h : Solution (Real.tan θ) k φ u) (hn : 0 < n)
    (hθ : Acute θ) (hkn : k ≤ n) (hf : EqOn φ (Wide.pull θ Φ) (disk n (Real.tan θ)))
    (he : EvenOn (Real.tan θ) u) : EvenSolution θ k Φ (sheet (Real.tan θ) u) := by
  obtain ⟨K,ν,hs,hq⟩ := h.realizes hn hθ hkn hf
  exact ⟨K,ν,hs,hq,(even_support_chart hs hθ h.cap rfl).mpr he⟩

theorem EvenSolution.to_chart (h : EvenSolution θ k Φ Γ) (hn : 0 < n) (hθ : Acute θ)
    (hkn : k ≤ n) (hf : EqOn φ (Wide.pull θ Φ) (disk n (Real.tan θ))) :
    ∃ u, Solution (Real.tan θ) k φ u ∧ Γ = sheet (Real.tan θ) u ∧ EvenOn (Real.tan θ) u := by
  obtain ⟨K,ν,hs,hq,hh⟩ := h
  obtain ⟨u,hu,hd,hg,_,he⟩ := hs.parametrization hθ hn
  exact ⟨u,⟨hd,hu,(prescribed_iff hs hn hθ hkn hu hg he hf).mp hq⟩,hg,
    (even_support_chart hs hθ hu hg).mp hh⟩

theorem position_congr (hR : 0 < R) (hu : C2 R u) (hv : C2 R v)
    (he : EqOn u v (disk n R)) (hx : x ∈ disk n R) : position u x = position v x := by
  have hh := disk_deriv_eq hR hx (hu.diff hx) (hv.diff hx) he
  have hg : gradient u x = gradient v x := by
    apply ext_inner_right ℝ
    intro b
    rw [inner_gradient_left,inner_gradient_left,hh]
  rw [position,position,point,point,hg,height,height,hh,he hx]

theorem position_shift (hu : DifferentiableAt ℝ u x) (z : E n) :
    position (u+⇑(innerSL ℝ z)) x = position u x + horizontal z := by
  have hl := (innerSL ℝ z).hasFDerivAt (x:=x)
  have he : point (innerSL ℝ z) x = (z,0) := by
    apply Prod.ext
    · apply ext_inner_right ℝ
      intro b
      simp [point]
    simp [point,height]
  rw [position,position,point_add hu hl.differentiableAt,he,map_add,horizontal]

theorem sheet_shift (hR : 0 < R) (hu : C2 R u) (hv : C2 R v)
    (he : EqOn v (fun x => u x + ⟪z,x⟫) (disk n R)) :
    sheet R v = (fun p => p + horizontal z) '' sheet R u := by
  rw [sheet,sheet,image_image]
  apply image_congr
  intro x hx
  have hg : C2 R (u+⇑(innerSL ℝ z)) := fun y hy =>
    (hu y hy).add (innerSL ℝ z).contDiff.contDiffAt
  exact (position_congr hR hv hg he hx).trans (position_shift (hu.diff hx) z)

theorem necessary (h : Realizes θ k Φ Γ) (hθ : Acute θ) (hk : 1 ≤ k)
    (hkn : k ≤ n) (hd : ContDiffOn ℝ ∞ Φ (unitCap n θ)) : BalancedOnCap θ Φ := by
  obtain ⟨φ,hφ,he⟩ := extend_pull hθ hd
  obtain ⟨u,hu,_⟩ := h.to_chart (by omega) hθ hkn he
  exact (balance_iff hθ hφ.reg.cont he).mpr (hu.necessary hθ.tan_pos hk hkn)

end CapillaryCM
