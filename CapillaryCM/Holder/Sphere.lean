import CapillaryCM.Holder.Classes
import CapillaryCM.EvenOpen

/-! # The solvability sets on the spherical cap in §5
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

open scoped NNReal
open CapillaryLp.DiskSpace (Regular regular_smooth)
open Round (AffineRep CapillaryFunction)
variable {α : ℝ≥0} {m : ℕ}

theorem Solution.on_cap (hθ : Acute θ) (hkn : k ≤ n) (ha : α ≤ 1) (m : ℕ)
    (h : Solution (Real.tan θ) k φ u) (he : EqOn φ (Wide.pull θ Φ) (disk n (Real.tan θ))) :
    ∃ σ, HolderSolution θ k m α Φ σ ∧ AffineRep θ σ u := by
  obtain ⟨σ,hs,hh⟩ := cap_representation hθ h.smooth h.cap.robin
  have hd : Smooth (Real.tan θ) (support u) :=
    fun x hx => (h.smooth x hx).div w_smooth.contDiffAt (w_pos _).ne'
  refine ⟨σ,⟨(regular_smooth ha hd _).congr hs,(Round.smooth_capillary hθ hh.smooth).mp hh,
    hs.strict hθ h.cap,?_⟩,hs⟩
  intro q hq
  obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
  exact (hs.sigma hθ h.cap.reg hx hkn).trans ((h.equation hx).trans (he hx))

theorem HolderSolution.chart (h : HolderSolution θ k m α Φ σ)
    (hθ : Acute θ) (hkn : k ≤ n) (hα : 0 < α) (ha : α ≤ 1)
    (he : EqOn φ (Wide.pull θ Φ) (disk n (Real.tan θ))) :
    ∃ u, Regular (Real.tan θ) α (m+2) u ∧ Cap (Real.tan θ) u ∧
      EqOn (sigma k u) φ (disk n (Real.tan θ)) ∧ AffineRep θ σ u := by
  obtain ⟨u,hu,hs⟩ := AffineRep.extend hθ h.capillary.regular
  refine ⟨u,(hs.regular hα ha).mp h.regular,hs.cap hθ hu h.capillary h.strict,?_,hs⟩
  intro x hx
  rw [← hs.sigma hθ hu hx hkn,h.equation ((zeta_bijective n hθ).mapsTo hx),he hx]
  rfl

variable {P : unitInterval → E (n+1) → ℝ} {t : unitInterval}

theorem mem_momentSet (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hα : 0 < α) (ha : α ≤ 1) (hd : Smooth (Real.tan θ) φ)
    (hp : Positive (Real.tan θ) φ)
    (he : EqOn φ (Wide.pull θ (P t)) (disk n (Real.tan θ))) :
    t ∈ momentSet θ k m α P ↔ Attained (Real.tan θ) k φ := by
  constructor
  · rintro ⟨σ,hs,hb⟩
    obtain ⟨u,hu,hc,hf,hr⟩ := hs.chart hθ hkn hα ha he
    exact (attained_iff_regular hθ.tan_pos hk hkn hα ha hd hp m).mpr
      ⟨u,hu,hc,(hr.balanced hθ hc.reg).mp hb,hf⟩
  rintro ⟨u,hu⟩
  obtain ⟨σ,hs,hr⟩ := hu.toSolution.on_cap hθ hkn ha m he
  exact ⟨σ,hs,(hr.balanced hθ hu.cap.reg).mpr hu.steiner⟩

theorem mem_evenSet (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k < n)
    (hα : 0 < α) (ha : α ≤ 1) (hd : Smooth (Real.tan θ) φ)
    (hp : Positive (Real.tan θ) φ)
    (he : EqOn φ (Wide.pull θ (P t)) (disk n (Real.tan θ))) :
    t ∈ evenSet θ k m α P ↔ DiskSpace.Attained (Real.tan θ) k 1 φ := by
  constructor
  · rintro ⟨σ,hs,hb⟩
    obtain ⟨u,hu,hc,hf,hr⟩ := hs.chart hθ hkn.le hα ha he
    exact (DiskSpace.attained_even_iff_regular hθ.tan_pos hk hkn hα ha hd hp m).mpr
      ⟨u,hu,hc,(hr.even hθ).mp hb,hf⟩
  rintro ⟨u,hu,hu',hs⟩
  have hc := Solution.of_solves hs (fun _ _ => hu.contDiffAt)
  obtain ⟨σ,hs,hr⟩ := hc.on_cap hθ hkn.le ha m he
  exact ⟨σ,hs,(hr.even hθ).mpr hu'⟩

end CapillaryCM
