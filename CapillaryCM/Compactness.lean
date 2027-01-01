import CapillaryCM.LimitJets
import CapillaryCM.LimitShift

/-! # Convergence of the supports and their convex bodies -/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open scoped NNReal Matrix.Norms.Elementwise
open CapillaryLp.DiskSpace (SmoothNear)

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : Set Y} {Φ : Y → E n → ℝ} {a : Y} {φ : E n → ℝ}

variable {α β : ℝ≥0} {v : FullDisk.Solution n R α} {U : ℕ → E n → ℝ} {s : ℕ → Y}

variable [FiniteDimensional ℝ Y]

theorem Path.bounds (h : Path R k S Φ) (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ (α : ℝ≥0) (M : ℝ), 0 < α ∧ α < 1 ∧
      ∀ a ∈ S, ∀ u, Normalized R k (Φ a) u →
      ∃ v : FullDisk.Solution n R α, EqOn (FullDisk.lift v) u (disk n R) ∧ ‖v‖ ≤ M ∧
        FullDisk.Level k 0 (prescribed k Φ a) v := by
  obtain ⟨B,_,hb⟩ := h.estimates.affine_bounds hR hk hkn 3
  let α : ℝ≥0 := 3/4
  let D := B.toNNReal
  let C := D+2*D
  have hα : 0 < α := by unfold α; norm_num
  have ha : α < 1 := by unfold α; norm_num
  refine ⟨α,(D:ℝ) + (max (D+2*D) (max (D+2*D) C) : ℝ≥0),hα,ha,?_⟩
  intro t ht u hu
  obtain ⟨v,hv⟩ := FullDisk.bundle_c3 ha.le hu.c4.c3 hu.cap.robin
  have hj := (hb t ht u hu).jet hR hu.cap.reg (by decide)
  have hf := ((hb t ht u hu).second_holder hR hu.smooth ha.le).congr
    (EK.D2_eq hR hu.cap.reg (FullDisk.lift_c2 hR v) hv.symm)
  exact ⟨v,hv,FullDisk.jet_norm hR ha.le
    (FullDisk.jet_bound_transfer hR hu.cap.reg hj hv) hf,
    level_of_solution hR hk hkn (h.data _ ht).pos hu hv⟩

variable {K : Solid (n+1)}

structure HasVolume (R : ℝ) (u : E n → ℝ) (K : Solid (n+1)) : Prop where
  support : EqOn (affineSupport K) u (disk n R)
  positive : 0 < volume.real (K : Set (E (n+1)))
  base : ∃ y ∈ interior (sectionBase K), ∃ t > (0:ℝ), ambient n (y,t) ∈ K

theorem HasVolume.positive_translation (h : HasVolume R u K) (hR : 0 < R) :
    ∃ y ∈ interior (sectionBase K),
      EqOn (affineSupport (-horizontal y +ᵥ K)) (u - ⇑(innerSL ℝ y)) (disk n R) ∧
      Positive R (u - ⇑(innerSL ℝ y)) := by
  obtain ⟨θ,hθ,rfl⟩ : ∃ θ, Acute θ ∧ R = Real.tan θ :=
    ⟨Real.arctan R,⟨Real.arctan_pos.mpr hR,Real.arctan_lt_pi_div_two R⟩,(Real.tan_arctan R).symm⟩
  have he := canonical_support θ u
  obtain ⟨y,hy,hp⟩ := limit_shift hθ ((affine_support_iff hθ he).mpr h.support) h.base
  refine ⟨y,hy,fun x hx => ?_,fun x hx => ?_⟩
  · rw [affine_translation,h.support hx]
    rfl
  have hh := (hp _ ((Wide.zeta_bijective n hθ).mapsTo hx)).2
  rw [(he.shift y).eq hx] at hh
  exact (div_pos_iff_of_pos_right (w_pos x)).mp hh

theorem HasVolume.positive_even (h : HasVolume R u K) (he : EvenOn R u) :
    Positive R u := by
  obtain ⟨y,_,t,ht,hm⟩ := h.base
  intro x hx
  have hp := (affine_plane hm x).trans_eq (h.support hx)
  have hn := (affine_plane hm (-x)).trans_eq (h.support (by simpa using hx))
  rw [plane,inner_neg_right,he x hx] at hn
  rw [plane] at hp
  linarith only [ht,hp,hn]

theorem Path.volume (h : Path R k S Φ) (hR : 0 < R) (hk : 1 ≤ k)
    (hkn : k ≤ n) (hs : ∀ i, s i ∈ S) (hu : ∀ i, Normalized R k (Φ (s i)) (U i))
    (hl : Converges R U u) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ K : Solid (n+1),
      Tendsto (fun i => solid R (U (ψ i))) atTop (𝓝 K) ∧ HasVolume R u K := by
  obtain ⟨θ,hθ,rfl⟩ : ∃ θ, Acute θ ∧ R = Real.tan θ :=
    ⟨Real.arctan R,⟨Real.arctan_pos.mpr hR,Real.arctan_lt_pi_div_two R⟩,(Real.tan_arctan R).symm⟩
  have hn := hk.trans hkn
  obtain ⟨M,δ,hδ,he⟩ := h.hypersurfaces hθ hk hkn
  have hh (i) := he _ (hs i) _ (hu i)
  have hc (i) := (hu i).cap
  have hθ' : Round.Nonobtuse θ := ⟨hθ.1,hθ.2.le⟩
  obtain ⟨K,ψ,hψ,hK⟩ := Round.selection hn hθ' hh
  have hr := canonical_support θ u
  have heq := cap_support_limit (U:=U ∘ ψ) hθ (fun i => hc (ψ i)) (fun i => (hh (ψ i)).surface)
    hK (hl.subsequence hψ).value hr
  have hsup := (affine_support_iff hθ hr).mp heq
  have hv := limit_volume hθ hk hkn hδ (fun i => hc (ψ i)) (fun i => hh (ψ i)) hK
  exact ⟨ψ,hψ,K,hK,hsup,hv,limit_interior hn hR (fun i => hc (ψ i)) hK hv⟩

set_option maxHeartbeats 650000 in
theorem Path.subsequence (h : Path R k S Φ) (hR : 0 < R) (hk : 1 ≤ k)
    (hkn : k ≤ n) (hs : ∀ i, s i ∈ S) (ha : a ∈ S) (ht : Tendsto s atTop (𝓝 a))
    (hu : ∀ i, Normalized R k (Φ (s i)) (U i)) :
    ∃ (β : ℝ≥0) (v : FullDisk.Solution n R β) (w : ℕ → ℕ),
      0 < β ∧ β ≤ 1 ∧ StrictMono w ∧ Converges R (U ∘ w) (FullDisk.lift v) ∧
      LimitEquation k (Φ a) v := by
  obtain ⟨α,M,hα,hα',hb⟩ := h.bounds hR hk hkn
  obtain ⟨β,hβ,hβα⟩ := exists_between hα
  choose V he hM hV using fun i => hb _ (hs i) _ (hu i)
  obtain ⟨v,w,hw,hv⟩ := FullDisk.bounded_subsequence hβα hM
  have he' (i) : EqOn (FullDisk.lift (FullDisk.inclusion hβα.le (V (w i)))) (U (w i)) (disk n R) :=
    by rw [FullDisk.lift_inclusion]; exact he (w i)
  have hl := convergence_of_jets (U:=U ∘ w) hR (fun i => (hu (w i)).cap.reg) he' hv
  have hm := h.limit hR hkn ha (ht.comp hw.tendsto_atTop) hv
    (fun i => (hu (w i)).steiner.congr (he' i).symm) (fun i => (hV (w i)).lower hβα.le)
  exact ⟨β,_,w,hβ,hβα.le.trans hα'.le,hw,hl,hm⟩

end CapillaryCM
