import CapillaryCM.CapEstimates
import CapillaryCM.EvansKrylov
import CapillaryCM.Full.Limit

/-! # Uniform C² and Hölder bounds for the continuity method -/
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

structure SmoothFamily (R : ℝ) (S : Set Y) (Φ : Y → E n → ℝ) : Prop where
  family : Family R S Φ
  regular : ∀ t ∈ S, ∀ x ∈ disk n R, SmoothNear (Function.uncurry Φ) (t,x)

theorem Path.estimates (h : Path R k S Φ) : SmoothFamily R S Φ :=
  ⟨h.family,h.regular⟩

def prescribed (k : ℕ) (Φ : Y → E n → ℝ) (a : Y) := weight k 0 (Φ a)

theorem SmoothFamily.near (h : SmoothFamily R S Φ) (hkn : k ≤ n) (ha : a ∈ S) (hx : x ∈ disk n R) :
    SmoothNear (Function.uncurry (prescribed k Φ)) (a,x) := by
  have he : Function.uncurry (prescribed k Φ) = fun z : Y × E n =>
      (w z.2 ^ (n + 2))⁻¹ * Function.uncurry Φ z / (n.choose k : ℝ) := by
    ext z
    simp [Function.uncurry,prescribed,weight,det_Hess_w]
  rw [he]
  filter_upwards [h.regular _ ha _ hx] with z hz
  have hw : ContDiffAt ℝ ∞ (fun z : Y × E n => w z.2) z :=
    w_smooth.contDiffAt.comp _ contDiffAt_snd
  have hp := w_pos z.2
  have hn := Nat.choose_pos hkn
  exact (((hw.pow _).inv (by positivity)).mul hz).div contDiffAt_const (by positivity)

theorem SmoothFamily.prescribed_smooth (h : SmoothFamily R S Φ) (hkn : k ≤ n) (ha : a ∈ S) :
    Smooth R (prescribed k Φ a) := fun x hx =>
  (h.near hkn ha hx).self_of_nhds.comp x (contDiffAt_const.prodMk contDiffAt_id)

theorem SmoothFamily.area_bounds (h : SmoothFamily R S Φ) (hkn : k ≤ n) :
    ∃ (δ : ℝ) (C : ℝ≥0), 0 < δ ∧ ∀ a ∈ S, ∀ u, Solution R k (Φ a) u →
      (∀ x ∈ disk n R, δ ≤ area k u x) ∧ LipschitzOnWith C (area k u) (disk n R) := by
  have hv := h.family.compact.prod (disk_compact n R)
  have hc : ∀ p ∈ S ×ˢ disk n R, ContDiffAt ℝ 1 (Function.uncurry (prescribed k Φ)) p :=
    fun p hp => (h.near hkn hp.1 hp.2).self_of_nhds.of_le (by simp)
  obtain ⟨C,hC⟩ := DiskSpace.compact_lipschitz hv hc
  obtain ⟨δ,hδ,hl⟩ := compact_positive hv hC.continuousOn
    (fun p hp => DiskSpace.weight_pos hkn (h.family.pos _ hp.1) 0 p.2 hp.2)
  refine ⟨δ,C,hδ,fun a ha u hu => ⟨fun x hx =>
    (hl (a,x) ⟨ha,hx⟩).trans_eq (hu.area_eq hkn hx).symm,?_⟩⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [hu.area_eq hkn hx,hu.area_eq hkn hy]
  simpa only [Prod.dist_eq,dist_self,max_eq_right dist_nonneg] using!
    hC.dist_le_mul (a,x) ⟨ha,hx⟩ (a,y) ⟨ha,hy⟩

theorem SmoothFamily.jets (h : SmoothFamily R S Φ) (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ D : ℝ≥0, ∀ a ∈ S, ∀ u, Normalized R k (Φ a) u →
      DiskSpace.JetBound R D u := by
  obtain ⟨θ,hθ,rfl⟩ : ∃ θ, Acute θ ∧ R = Real.tan θ :=
    ⟨Real.arctan R,⟨Real.arctan_pos.mpr hR,Real.arctan_lt_pi_div_two R⟩,(Real.tan_arctan R).symm⟩
  exact h.family.uniform_c2 hθ hk hkn

structure Member (R : ℝ) (k : ℕ) (S : Set Y) (Φ : Y → E n → ℝ) where
  a : Y
  u : E n → ℝ
  mem : a ∈ S
  sol : Normalized R k (Φ a) u

theorem SmoothFamily.holder (h : SmoothFamily R S Φ) (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ (α C : ℝ≥0), 0 < α ∧ α < 1 ∧ ∀ a ∈ S, ∀ u, Normalized R k (Φ a) u →
      HolderOnWith C α (D2 u) (disk n R) := by
  obtain ⟨D,hj⟩ := h.jets hR hk hkn
  obtain ⟨b,B,hb,he⟩ := h.area_bounds hkn
  let I := Member R k S Φ
  have h₁ (i : I) := hj i.a i.mem i.u i.sol
  have h₂ (i : I) := he i.a i.mem i.u i.sol.toSolution
  obtain ⟨α,C,hα,ha,hc⟩ := EK.uniform_estimate_top (U:=fun i : I => i.u) hR hk hkn hb
    (fun i => i.sol.cap) (fun i => i.sol.c4.c3) h₁
    (fun i => (h₂ i).1) (fun i => (h₂ i).2)
  exact ⟨α,C,hα,ha,fun t ht u hu => hc ⟨t,u,ht,hu⟩⟩

end CapillaryCM
