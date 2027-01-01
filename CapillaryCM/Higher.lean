import CapillaryCM.Bounds
import CapillaryCM.Full.AllOrders

/-! # Proposition 4.10. Uniform estimates of every order -/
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

open CapillaryLp.DiskSpace (RegularFamily Bounded Orders)
variable [FiniteDimensional ℝ Y] {ι : Type} {T : ι → Y} {U : ι → E n → ℝ}
    {α : ℝ≥0} {d : Orders n}

theorem SmoothFamily.rhs_bounds (h : SmoothFamily R S Φ) (hkn : k ≤ n)
    (ht : ∀ i, T i ∈ S) (hu : ∀ i, Solution R k (Φ (T i)) (U i))
    (hf : Bounded R α d U) : Bounded R α d (fun i => area k (U i)) := by
  obtain ⟨B,hB⟩ := h.family.compact.exists_bound_of_continuousOn (continuousOn_id (α:=Y))
  have hs := Bounded.constant (f:=T) (n:=n) (M:=B.toNNReal) hf.range
    (fun i => (hB _ (ht i)).trans (Real.le_coe_toNNReal _)) d
  have hc := hs.prod (Bounded.position hf.range d)
  have hg := hc.map_compact (g:=Function.uncurry (prescribed k Φ))
    (h.family.compact.prod (disk_compact n R))
    (fun i _ hx => ⟨ht i,hx⟩)
    (fun _ hz => (h.near hkn hz.1 hz.2).self_of_nhds)
  exact hg.congr (fun i => (hf.smooth i).area k) fun i _ hx => ((hu i).area_eq hkn hx).symm

theorem SmoothFamily.regularity (h : SmoothFamily R S Φ) (hR : 0 < R)
    (hk : 1 ≤ k) (hkn : k ≤ n) (ht : ∀ i, T i ∈ S)
    (hu : ∀ i, Normalized R k (Φ (T i)) (U i)) :
    ∃ α, RegularFamily R k α U := by
  obtain ⟨D,hj⟩ := h.jets hR hk hkn
  obtain ⟨b,_,hpos,ha⟩ := h.area_bounds hkn
  obtain ⟨α,C,hα,hl,hc⟩ := h.holder hR hk hkn
  have hv (i : ι) := hj _ (ht i) _ (hu i)
  have hd (i : ι) := (hu i).cap.reg
  exact ⟨α,⟨hR,hα,hl⟩,hk,hkn,fun i => (hu i).cap,fun i => (hu i).smooth,
    ⟨_,D,fun i => ⟨(hv i).val_holder (hd i) hl.le,(hv i).val⟩⟩,
    ⟨_,D,fun i => ⟨(hv i).first_holder (hd i) hl.le,(hv i).first⟩⟩,
    ⟨C,D,fun i => ⟨hc _ (ht i) _ (hu i),(hv i).second⟩⟩,
    ⟨b,hpos,fun i => (ha _ (ht i) _ (hu i).toSolution).1⟩,
    fun _ => h.rhs_bounds hkn ht (fun i => (hu i).toSolution)⟩

theorem SmoothFamily.proposition_4_10 (h : SmoothFamily R S Φ) (hR : 0 < R)
    (hk : 1 ≤ k) (hkn : k ≤ n) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ S, ∀ u, Normalized R k (Φ t) u →
      ∀ j ≤ m, ∀ x ∈ disk n R, ‖iteratedFDeriv ℝ j (support u) x‖ ≤ C := by
  let I := Member R k S Φ
  obtain ⟨α,ha⟩ := h.regularity (T:=fun i : I => i.a) (U:=fun i : I => i.u)
    hR hk hkn (fun i => i.mem) (fun i => i.sol)
  choose K C hc using ha.support_bound
  refine ⟨1 + ↑((Finset.range (m+1)).sup C),by positivity,?_⟩
  intro t ht u hu j hj x hx
  have hb : C j ≤ (Finset.range (m+1)).sup C :=
    Finset.le_sup (f:=C) (Finset.mem_range.mpr (by omega))
  exact ((hc j ⟨t,u,ht,hu⟩).2 _ hx).trans
    ((NNReal.coe_le_coe.mpr hb).trans (le_add_of_nonneg_left zero_le_one))

omit [FiniteDimensional ℝ Y] in
theorem proposition_4_10 (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hd : Smooth R φ) (hp : Positive R φ) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u, Normalized R k φ u →
      ∀ j ≤ m, ∀ x ∈ disk n R, ‖iteratedFDeriv ℝ j (support u) x‖ ≤ C := by
  obtain ⟨f,hf,he⟩ := extend_disk (m:=⊤) hR (f:=φ)
    (fun x hx => (hd x hx).contDiffWithinAt)
  have hc : ContDiff ℝ ∞ (Function.uncurry (fun _ : ℝ => f)) := hf.comp contDiff_snd
  have hh : SmoothFamily R ({0} : Set ℝ) (fun _ => f) :=
    ⟨⟨isCompact_singleton,fun _ _ _ _ => hc.contDiffAt.of_le (by simp),
        fun _ _ _ hx => (hp _ hx).trans_eq (he hx).symm⟩,
      fun _ _ _ _ => Eventually.of_forall fun _ => hc.contDiffAt⟩
  obtain ⟨C,hC,hb⟩ := hh.proposition_4_10 hR hk hkn m
  exact ⟨C,hC,fun u hu => hb _ (mem_singleton _) u
    ⟨⟨hu.smooth,hu.cap,hu.equation.trans he.symm⟩,hu.steiner⟩⟩

end CapillaryCM
