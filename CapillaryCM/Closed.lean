import CapillaryCM.Compactness

/-! # Closedness for the determinant and for general data -/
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

def solvable (R : ℝ) (k : ℕ) (S : Set Y) (Φ : Y → E n → ℝ) :=
  {a ∈ S | Attained R k (Φ a)}

/-- Along a subsequence the original supports converge in C² to a normalized
solution. For k < n the bodies converge in Hausdorff distance along the
same subsequence and their limit has positive volume. -/
theorem Path.closed_support [FiniteDimensional ℝ Y] (h : Path R k S Φ) (hR : 0 < R)
    (hk : 1 ≤ k) (hkn : k ≤ n) {s : ℕ → Y} {U : ℕ → E n → ℝ}
    (hs : ∀ i, s i ∈ S) (ha : a ∈ S) (ht : Tendsto s atTop (𝓝 a))
    (hu : ∀ i, Normalized R k (Φ (s i)) (U i)) :
    ∃ (w : ℕ → ℕ) (u : E n → ℝ), StrictMono w ∧ Normalized R k (Φ a) u ∧
      Converges R (U ∘ w) u ∧ (k < n → ∃ K : Solid (n+1),
        Tendsto (fun i => solid R (U (w i))) atTop (𝓝 K) ∧ HasVolume R u K) := by
  obtain ⟨β,v,w,hβ,hβ',hw,hv,hl⟩ := h.subsequence hR hk hkn hs ha ht hu
  have hd := h.data _ ha
  rcases hkn.lt_or_eq with he|rfl
  · obtain ⟨ψ,hψ,K,hK,hvol⟩ := h.volume (U:=U ∘ w) hR hk hkn
      (fun i => hs (w i)) (fun i => hu (w i)) hv
    obtain ⟨y,_,_,hp⟩ := hvol.positive_translation hR
    obtain ⟨u,hsol,hu'⟩ := hl.recover hR hk hkn hβ hβ' hd (innerSL ℝ y) hp
    have hc := hv.congr hR (FullDisk.lift_c2 hR _) hsol.cap.reg hu'.symm
    exact ⟨w ∘ ψ,u,hw.comp hψ,hsol,hc.subsequence hψ,
      fun _ => ⟨K,hK,hvol.support.trans hu'.symm,hvol.positive,hvol.base⟩⟩
  obtain ⟨u,hsol,hu'⟩ := hl.recover_top hR hk hβ hβ' hd
  exact ⟨w,u,hw,hsol,hv.congr hR (FullDisk.lift_c2 hR _) hsol.cap.reg hu'.symm,
    fun h => (lt_irrefl _ h).elim⟩

theorem Path.closed [FiniteDimensional ℝ Y] (h : Path R k S Φ) (hR : 0 < R)
    (hk : 1 ≤ k) (hkn : k ≤ n) : IsClosed (solvable R k S Φ) := by
  refine IsSeqClosed.isClosed ?_
  intro s t hs ht
  have ht' : t ∈ S := h.compact.isClosed.mem_of_tendsto ht (Eventually.of_forall fun i => (hs i).1)
  have he (i) : ∃ u, Normalized R k (Φ (s i)) u := (hs i).2
  choose U hU using he
  obtain ⟨_,u,_,hu,_⟩ := h.closed_support hR hk hkn (fun i => (hs i).1) ht' ht hU
  exact ⟨ht',u,hu⟩

end CapillaryCM
