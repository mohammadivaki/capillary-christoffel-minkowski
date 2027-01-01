import CapillaryCM.Round.Noncollapse
import CapillaryCM.Round.RadiusBound

/-! # The horizontal Hausdorff limit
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

open scoped NNReal
variable {M : ℝ≥0} {δ : ℝ} {S : ℕ → Set (E (n+1))} {N : ℕ → E (n+1) → E (n+1)}
    {C : ℕ → Solid (n+1)} {U : ℕ → E n → ℝ} {p : E (n+1)}

theorem Controlled.radius (h : Controlled θ k M δ Γ K ν) (hn : 0 < n) (hθ : Nonobtuse θ)
    (hp : p ∈ K) : ‖p‖ ≤ 2*M / Real.sin θ :=
  radius_of_support hn hθ h.surface (by positivity) (fun _ hq => h.bound.val hθ.angle hq) hp

theorem selection (hn : 0 < n) (hθ : Nonobtuse θ)
    (h : ∀ i, Controlled θ k M δ (S i) (C i) (N i)) :
    ∃ (K : Solid (n+1)) (ψ : ℕ → ℕ), StrictMono ψ ∧ Tendsto (C ∘ ψ) atTop (𝓝 K) :=
  ConvexBody.blaschke_selection (K:=C) (R:=2 * M / Real.sin θ)
    (div_nonneg (by positivity) hθ.sin.le) (fun i _ hp => (h i).radius hn hθ hp)

def Flat (K : Solid (n+1)) := ∀ p ∈ K, ⟪p,vertical n⟫ = 0

theorem limit_flat (h : ∀ i, Controlled θ k M δ (S i) (C i) (N i))
    (hK : Tendsto C atTop (𝓝 K))
    (hz : Tendsto (fun i => (C i).innerSupportFun (vertical n)) atTop (𝓝 0)) :
    Flat K := by
  intro p hp
  have ha := tendsto_nhds_unique (ordinary_limit hK (vertical_unit n).le) hz
  refine ((ConvexBody.inner_le_innerSupportFun _ hp).trans_eq ha).antisymm ?_
  exact ge_of_tendsto ((point_limit hK hp).inner tendsto_const_nhds)
    (Eventually.of_forall fun i => (h i).surface.upper (CapillaryLp.Steiner.foot_mem _ _))

theorem Flat.height (hk : Flat K) {z : Space n} (hp : ambient n z ∈ K) : z.2 = 0 :=
  (vertical_component z).symm.trans (hk _ hp)

theorem Flat.affine (hk : Flat K) (z : Space n) :
    K.innerSupportFun (ambient n z) = affineSupport K z.1 := by
  have he (y : Space n) (hy : ambient n y ∈ K) :
      ⟪ambient n y,ambient n z⟫ = plane y z.1 := by
    rw [ambient_inner,dot,plane,hk.height hy,zero_mul,add_zero]
  refine le_antisymm (ConvexBody.innerSupportFun_le_iff.mpr (fun p hp => ?_)) ?_
  · obtain ⟨y,rfl⟩ := (ambient n).surjective p
    rw [he _ hp]
    exact affine_plane hp _
  obtain ⟨p,hp,hq⟩ := K.exists_mem_inner_eq_innerSupportFun (direction z.1)
  obtain ⟨y,rfl⟩ := (ambient n).surjective p
  rw [affineSupport,← hq,inner_direction,div_mul_cancel₀ _ (w_pos _).ne',← he y hp]
  exact ConvexBody.inner_le_innerSupportFun _ hp

theorem Flat.stereo_value (hk : Flat K) (x : E n) :
    K.innerSupportFun (stereo x) = scale x * affineSupport K x := by
  have he (y : Space n) (hy : ambient n y ∈ K) :
      ⟪ambient n y,stereo x⟫ = scale x * plane y x := by
    rcases y with ⟨a,t⟩
    rw [stereo_pair,plane]
    have ht : t = 0 := hk.height hy
    simp [ht]
  refine le_antisymm (ConvexBody.innerSupportFun_le_iff.mpr fun p hp => ?_) ?_
  · obtain ⟨y,rfl⟩ := (ambient n).surjective p
    rw [he _ hp]
    exact mul_le_mul_of_nonneg_left (affine_plane hp _) (scale_pos _).le
  obtain ⟨p,hp,hq⟩ := K.exists_mem_inner_eq_innerSupportFun (direction x)
  obtain ⟨y,rfl⟩ := (ambient n).surjective p
  rw [affineSupport,← hq,inner_direction,div_mul_cancel₀ _ (w_pos _).ne',← he y hp]
  exact ConvexBody.inner_le_innerSupportFun _ hp

theorem Flat.support_limit (hk : Flat K) (hK : Tendsto C atTop (𝓝 K))
    (hs : ∀ i, Supported R (U i) (C i)) (hx : x ∈ disk n R) :
    Tendsto (fun i => U i x) atTop (𝓝 (affineSupport K x)) := by
  have hl := (ordinary_limit hK (stereo_unit x).le).div_const (scale x)
  rw [hk.stereo_value,mul_div_cancel_left₀ _ (scale_pos _).ne'] at hl
  exact hl.congr fun i => by
    rw [(hs i).support_eq hx,rescale,mul_div_cancel_left₀ _ (scale_pos _).ne']

end CapillaryCM.Round
