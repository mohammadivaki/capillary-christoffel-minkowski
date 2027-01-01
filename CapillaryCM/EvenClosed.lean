import CapillaryCM.Closed
import CapillaryCM.Holder.Sphere

/-! # Closedness on the space of horizontally even supports -/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


variable {Φ : ℝ → E n → ℝ} {t : ℝ}

theorem symmetric_path (h : DiskSpace.Continuation R k 1 (fun _ => 1) Φ) :
    Path R k (Icc (0:ℝ) 1) Φ := by
  refine ⟨isCompact_Icc,isPreconnected_Icc,h.joint,fun t ht =>
    ⟨?_,h.pos t ht,moment_even (h.even t ht),fun _ => h.convex _ ht⟩⟩
  exact fun x hx => (h.joint t ht _ hx).self_of_nhds.comp (g:=Function.uncurry Φ) x
    (contDiffAt_const.prodMk contDiffAt_id)

theorem even_closed_support (h : DiskSpace.Continuation R k 1 (fun _ => 1) Φ)
    (hR : 0 < R) (hk : 1 ≤ k) (hkn : k < n) {s : ℕ → ℝ} {U : ℕ → E n → ℝ}
    (hs : ∀ i, s i ∈ Icc (0:ℝ) 1) (ht' : t ∈ Icc (0:ℝ) 1) (ht : Tendsto s atTop (𝓝 t))
    (hU : ∀ i, Normalized R k (Φ (s i)) (U i)) (hE : ∀ i, EvenOn R (U i)) :
    ∃ (w : ℕ → ℕ) (u : E n → ℝ) (K : Solid (n+1)), StrictMono w ∧
      ContDiff ℝ ∞ u ∧ EvenOn R u ∧ Normalized R k (Φ t) u ∧ Converges R (U ∘ w) u ∧
      Tendsto (fun i => solid R (U (w i))) atTop (𝓝 K) ∧ HasVolume R u K := by
  have ha := symmetric_path h
  have hd := ha.data t ht'
  obtain ⟨β,v,w,hβ,hβ',hw,hv,hl⟩ := ha.subsequence hR hk hkn.le hs ht' ht hU
  obtain ⟨ψ,hψ,K,hK,hvol⟩ := ha.volume (U:=U ∘ w) hR hk hkn.le
    (fun i => hs (w i)) (fun i => hU (w i)) hv
  have hh := hv.even (fun i => hE (w i))
  have hp := hvol.positive_even hh
  obtain ⟨u,hu,hu',huv⟩ := solution_of_level hR hk hkn.le hβ hβ' hd (hl.positive hd.pos hkn.le hp)
  have hc := (hv.congr hR (FullDisk.lift_c2 hR _) hu'.cap.reg huv.symm).subsequence hψ
  exact ⟨w ∘ ψ,u,K,hw.comp hψ,hu,hc.even (fun i => hE (w (ψ i))),
    ⟨hu',hl.steiner.congr huv.symm⟩,hc,hK,hvol.support.trans huv.symm,hvol.positive,hvol.base⟩

theorem symmetric_closed (h : DiskSpace.Continuation R k 1 (fun _ => 1) Φ)
    (hR : 0 < R) (hk : 1 ≤ k) (hkn : k < n) :
    IsClosed (DiskSpace.solvable R k (fun _ => 1) Φ) := by
  refine IsSeqClosed.isClosed ?_
  intro s t hs ht
  have ht' : t ∈ Icc (0:ℝ) 1 := isClosed_Icc.mem_of_tendsto ht (Eventually.of_forall fun i => (hs i).1)
  have he (i) : ∃ u, Normalized R k (Φ (s i)) u ∧ EvenOn R u := by
    obtain ⟨u,hu,hu',hh⟩ := (hs i).2
    exact ⟨u,⟨Solution.of_solves hh (fun _ _ => hu.contDiffAt),steiner_even hu'⟩,hu'⟩
  choose U hU hE using he
  obtain ⟨_,u,_,_,hu,hsym,hu',_⟩ := even_closed_support h hR hk hkn
    (fun i => (hs i).1) ht' ht hU hE
  exact ⟨ht',u,hu,hsym,hu'.solves (by omega) hR⟩

open scoped NNReal

variable {θ : ℝ} {P : unitInterval → E (n+1) → ℝ}

/-- The relatively open and closed set S of even solutions in §5. -/
theorem symmetric_all_orders (h : DiskSpace.Continuation (Real.tan θ) k 1 (fun _ => 1) Φ)
    (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k < n) {α : ℝ≥0} (m : ℕ)
    (hα : 0 < α) (ha : α < 1)
    (hf : ∀ s : unitInterval, EqOn (Φ s) (Wide.pull θ (P s)) (disk n (Real.tan θ))) :
    evenSet θ k m α P = univ := by
  let S := evenSet θ k m α P
  have hS (s : unitInterval) : s ∈ S ↔ DiskSpace.Attained (Real.tan θ) k 1 (Φ s) :=
    mem_evenSet hθ hk hkn hα ha.le ((symmetric_path h).data s s.2).smooth (h.pos s s.2) (hf s)
  have hc : IsClosed S := by
    have he : S = (Subtype.val : unitInterval → ℝ) ⁻¹'
        DiskSpace.solvable (Real.tan θ) k (fun _ => 1) Φ := by
      ext s
      exact (hS s).trans ⟨fun hs => ⟨s.2,hs⟩,fun hs => hs.2⟩
    rw [he]
    exact (symmetric_closed h hθ.tan_pos hk hkn).preimage continuous_subtypeVal
  have ho : IsOpen S := by
    refine isOpen_iff_mem_nhds.mpr fun s hs => ?_
    have he := h.even_neighborhood hθ hk hkn m hα ha (t:=s) ⟨s.2,(hS s).mp hs⟩
    exact ((continuous_subtypeVal.tendsto s).eventually he).mono fun u hu =>
      (hS u).mpr (hu u.2).2
  exact IsClopen.eq_univ ⟨hc,ho⟩ ⟨0,(hS 0).mpr h.start⟩

theorem symmetric_all (h : DiskSpace.Continuation R k 1 (fun _ => 1) Φ)
    (hR : 0 < R) (hk : 1 ≤ k) (hkn : k < n) (ht : t ∈ Icc (0:ℝ) 1) :
    DiskSpace.Attained R k 1 (Φ t) := by
  obtain ⟨θ,hθ,rfl⟩ : ∃ θ, Acute θ ∧ Real.tan θ = R :=
    ⟨Real.arctan R,⟨Real.arctan_pos.mpr hR,Real.arctan_lt_pi_div_two R⟩,Real.tan_arctan R⟩
  let P (s : unitInterval) := Φ s ∘ coordinates (Real.tan θ)
  have hf (s : unitInterval) : EqOn (Φ s) (Wide.pull θ (P s)) (disk n (Real.tan θ)) := by
    intro x _
    simp only [P,Wide.pull,Function.comp_apply,coordinates_zeta]
  let α : ℝ≥0 := 1/2
  have hα : 0 < α := by unfold α; norm_num
  have ha : α < 1 := by unfold α; norm_num
  have hall := symmetric_all_orders h hθ hk hkn 2 hα ha hf
  apply (mem_evenSet (m:=2) hθ hk hkn hα ha.le
    ((symmetric_path h).data t ht).smooth (h.pos t ht) (hf ⟨t,ht⟩)).mp
  rw [hall]
  exact mem_univ _

end CapillaryCM
