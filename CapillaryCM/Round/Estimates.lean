import CapillaryCM.Round.Affine
import CapillaryCM.Round.Center
import CapillaryCM.Geometry
import CapillaryCM.InscribedCap
import CapillaryCM.Higher
import CapillaryLp.PowerEquation

/-! # The estimates for the support function on the spherical cap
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

variable {p d : E (n+1)} {t M δ : ℝ}

def SolvesOnCap (θ : ℝ) (k : ℕ) (Φ : E (n+1) → ℝ)
    (Γ : Set (E (n+1))) (K : Solid (n+1)) (ν : E (n+1) → E (n+1)) :=
  CapillarySurface θ Γ K ν ∧ EqOn (roundSigma θ k (capSupport θ Γ ν)) Φ (unitCap n θ)

theorem solvesOnCap_iff (hθ : Angle θ) (hk : k ≤ n) :
    SolvesOnCap θ k Φ Γ K ν ↔ CapillarySurface θ Γ K ν ∧ Prescribed θ k Φ Γ ν := by
  refine and_congr_right fun h => ?_
  exact ⟨fun he q hq => (radii_esymm hθ h hq hk).trans (he hq),
    fun he q hq => (radii_esymm hθ h hq hk).symm.trans (he q hq)⟩

theorem SolvesOnCap.chart (h : SolvesOnCap θ k Φ Γ K ν) (hn : 0 < n) (hθ : Acute θ)
    (hk : k ≤ n) (hf : EqOn φ (Wide.pull θ Φ) (disk n (Real.tan θ))) :
    ∃ u, Solution (Real.tan θ) k φ u ∧ AffineRep θ (capSupport θ Γ ν) u ∧
      K = solid (Real.tan θ) u := by
  obtain ⟨u,hu,hd,hg,hs,he⟩ := h.1.parametrization hθ hn
  exact ⟨u,⟨hd,hu,(prescribed_iff h.1 hn hθ hk hu hg he hf).mp
    ((solvesOnCap_iff (of_acute hθ) hk).mp h).2⟩,support_chart h.1 hθ hu hg,hs⟩

theorem AffineRep.steiner (he : AffineRep θ σ u) (hθ : Acute θ) (hu : C2 (Real.tan θ) u)
    (hb : BalancedOnCap θ σ) : CapillaryCM.Steiner (Real.tan θ) u :=
  (balance_iff hθ (support_cont hu) he).mp hb

open DiskSpace in
theorem smooth_sigma (hu : Smooth R u) (k : ℕ) : Smooth R (sigma k u) := by
  have hw : Smooth R (w (n:=n)) := fun _ _ => w_smooth.contDiffAt
  have he : sigma k u = fun x => sigmaFactor k x * md k (Hess u x) (Hess w x) :=
    funext fun _ => (jetValue_hess _ _ _).symm
  rw [he]
  exact fun _ hx => (sigmaFactor_cd n k).contDiffAt.mul
    (md_cd (hu.hessian _ hx) (hw.hessian _ hx) k)

theorem chart_data (hn : 0 < n) (hθ : Acute θ) (hk : k ≤ n) (Φ : E (n+1) → ℝ) :
    ∃ φ, Smooth (Real.tan θ) φ ∧ Positive (Real.tan θ) φ ∧
      ∀ {Γ K ν}, SolvesOnCap θ k Φ Γ K ν →
        EqOn φ (Wide.pull θ Φ) (disk n (Real.tan θ)) := by
  by_cases hh : ∃ Γ K ν, SolvesOnCap θ k Φ Γ K ν
  · obtain ⟨Γ,K,ν,h⟩ := hh
    obtain ⟨u,hu,_⟩ := h.chart hn hθ hk (φ:=Wide.pull θ Φ) (fun _ _ => rfl)
    have hp : Positive (Real.tan θ) (sigma k u) := by
      intro x hx
      rw [sigma]
      have := area_pos hu.cap k hx
      have := (Hess_w_pos x).det_pos
      have : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hk
      positivity
    exact ⟨_,smooth_sigma hu.smooth k,hp,fun _ => hu.equation⟩
  exact ⟨fun _ => 1,fun _ _ => contDiffAt_const,fun _ _ => zero_lt_one,
    fun h => (hh ⟨_,_,_,h⟩).elim⟩

theorem singleton_family (hd : Smooth R φ) (hp : Positive R φ) :
    Family R ({0} : Set ℝ) (fun _ => φ) :=
  ⟨isCompact_singleton,fun _ _ x hx => ((hd x hx).of_le (by simp)).comp _ contDiffAt_snd,
    fun _ _ => hp⟩

theorem lemma_4_6 (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k ≤ n) (Φ : E (n+1) → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Γ K ν}, SolvesOnCap θ k Φ Γ K ν →
      BalancedOnCap θ (capSupport θ Γ ν) →
      ∀ q ∈ unitCap n θ, 0 < capSupport θ Γ ν q ∧ capSupport θ Γ ν q ≤ C := by
  obtain ⟨φ,hd,hp,hf⟩ := chart_data (hk.trans hkn) hθ hkn Φ
  obtain ⟨C,hC,hh⟩ := (singleton_family hd hp).support_bound hθ.tan_pos hk hkn
  refine ⟨C,hC,?_⟩
  intro Γ K ν h hb q hq
  obtain ⟨u,hu,he,_⟩ := h.chart (hk.trans hkn) hθ hkn (hf h)
  obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
  rw [he.eq hx]
  exact hh 0 (mem_singleton _) u hu.cap (he.positive_at_center (hk.trans hkn) hθ h.1 hb) hu.equation x hx

theorem lemma_4_6_top (hn : 0 < n) (hθ : Acute θ) (Φ : E (n+1) → ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Γ K ν}, SolvesOnCap θ n Φ Γ K ν →
      BalancedOnCap θ (capSupport θ Γ ν) → ∃ z ∈ sectionBase K,
      ∀ q ∈ unitCap n θ, c ≤ shifted (capSupport θ Γ ν) z q ∧
        shifted (capSupport θ Γ ν) z q ≤ C := by
  obtain ⟨φ,hd,hp,hf⟩ := chart_data hn hθ le_rfl Φ
  obtain ⟨c,C,hc,hC,hh⟩ := (singleton_family hd hp).determinant_support_bound hn hθ.tan_pos
  refine ⟨c,C,hc,hC,?_⟩
  intro Γ K ν h hb
  obtain ⟨u,hu,he,hK⟩ := h.chart hn hθ le_rfl (hf h)
  obtain ⟨z,hz,hb'⟩ := hh 0 (mem_singleton _) u hu.cap (he.positive_at_center hn hθ h.1 hb) hu.equation
  refine ⟨z,by rw [hK]; exact hz,fun q hq => ?_⟩
  obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
  rw [shifted,he.eq hx,horizontal_zeta,← sub_div]
  exact hb' _ hx

end CapillaryCM.Round
