import CapillaryCM.Regularity.Openness

/-! # The coefficients for the tangential difference quotients
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM.Regularity

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}

open TauCeti Matrix
open scoped NNReal ENNReal Matrix.Norms.Elementwise
variable {B r s t : ℝ} {a b z : E n} {α β : ℝ≥0} {p : ℝ≥0∞}
    {L : DualMat n} {A : Mat n} {F : E n → DualMat n}

open DiskSpace
variable {c d m : E n → ℝ} {Φ : ℝ → E n → E n} {V : E n → E n}
    {ι : Type} {T : ι → ℝ}

def linearization (k : ℕ) (c d u : E n → ℝ) (Φ : ℝ → E n → E n)
    (t : ℝ) (x : E n) : DualMat n :=
  c x • secant k (curvature c d (u ∘ Φ t) x) (curvature c d u x)

def transport (k : ℕ) (c d u : E n → ℝ) (Φ : ℝ → E n → E n)
    (t : ℝ) (x : E n) : DualMat n :=
  secant k (curvature c d (u ∘ Φ t) x) (curvature c d u (Φ t x))

theorem scalar_holder {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {H : X → ℝ} {G : X → Y} {s : Set X} (hs : IsCompact s) (hα : 0 < α)
    (hH : Holds α H s) (hG : Holds α G s) : Holds α (fun p => H p • G p) s :=
  (hH.prod hG).comp hα hs (g:=fun p => p.1 • p.2)
    (fun _ _ => contDiffAt_fst.smul contDiffAt_snd)

theorem pair_holder {X Y Z : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Y] [NormedSpace ℝ Z]
    {H G : X → Y} {s : Set X} (hs : IsCompact s) (hα : 0 < α)
    (hH : Holds α H s) (hG : Holds α G s) (L : Y → Y → Z)
    (hL : ContDiff ℝ 1 (fun p : Y × Y => L p.1 p.2)) :
    Holds α (fun p => L (H p) (G p)) s :=
  (hH.prod hG).comp hα hs (g:=fun p => L p.1 p.2) (fun _ _ => hL.contDiffAt)

theorem secant_holder {X : Type} [NormedAddCommGroup X] {H G : X → Mat n} {s : Set X}
    (hs : IsCompact s) (hα : 0 < α) (hH : Holds α H s) (hG : Holds α G s) (k : ℕ) :
    Holds α (fun p => secant k (H p) (G p)) s :=
  pair_holder hs hα hH hG (secant k) (secant_smooth k)

theorem linearization_holds (h : Moves R r Φ V) (hr : RangeCondition R α)
    (hu : C2 R u) (hf : Regular R α 2 u)
    (hc : Holds α c (disk n R)) (hd : Holds α d (disk n R)) :
    Holds α (Function.uncurry (linearization k c d u Φ)) (Icc 0 r ×ˢ disk n R) := by
  have ha := motion_curvature h hr hu hf hc hd
  have hb := fixed_holds (fixed_curvature hr hu hf hc hd) r
  have hh := secant_holder (isCompact_Icc.prod (disk_compact _ _)) hr.low ha hb k
  exact (scalar_holder (isCompact_Icc.prod (disk_compact _ _)) hr.low (fixed_holds hc r) hh).congr
    (fun _ _ => rfl)

theorem transport_holds (h : Moves R r Φ V) (hr : RangeCondition R α)
    (hu : C2 R u) (hf : Regular R α 2 u)
    (hc : Holds α c (disk n R)) (hd : Holds α d (disk n R)) :
    Holds α (Function.uncurry (transport k c d u Φ)) (Icc 0 r ×ˢ disk n R) := by
  have ha := motion_curvature h hr hu hf hc hd
  have hb := h.pre (fixed_curvature hr hu hf hc hd)
  exact (secant_holder (isCompact_Icc.prod (disk_compact _ _)) hr.low ha hb k).congr
    (fun _ _ => rfl)

theorem curvature_mirror (hu : C2 R u) (hr : Robin R u) (hR : 0 < R) (hx : ‖x‖ = R)
    (c d : E n → ℝ) :
    conjugate (mirror x) (curvature c d u x) = curvature c d u x := by
  have hn := norm_ne_zero_iff.mp (hx.trans_ne hR.ne')
  rw [curvature,map_add,map_smul,map_smul,Hess_mirror hR hu hr hx,mirror_one hn]

theorem motion_robin (h : Moves R r Φ V) (hu : C2 R u) (hr : Robin R u)
    (ht : t ∈ Icc 0 r) : Robin R (u ∘ Φ t) := by
  intro x hx
  have hm := mem_disk.mpr hx.le
  rw [fderiv_comp _ (hu.diff (h.maps _ ht hm)) ((h.smooth ht _ hm).differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply,h.radial _ ht x hx,hr _ (h.sphere t ht x hx)]
  rfl

theorem Equation.common (e : Equation R k c d m u) (h : Moves R r Φ V)
    (hr : RangeCondition R α) (hf : Regular R α 2 u)
    (hc : Holds α c (disk n R)) (hd : Holds α d (disk n R)) :
    ∃ s ∈ Ioc 0 r, ∀ {T : ι → ℝ}, (∀ i, T i ∈ Ioc 0 s) →
      Common R α (fun i => linearization k c d u Φ (T i)) := by
  apply elliptic_range h.pos hr.low (linearization_holds h hr e.reg hf hc hd)
  · intro x hx
    rw [linearization,h.zero,Function.comp_id]
    exact (e.elliptic hx).smul (e.coeff x hx)
  intro t ht x hx D
  have hn := norm_ne_zero_iff.mp (hx.trans_ne e.pos.ne')
  have hm := curvature_mirror (h.compose e.reg ht) (motion_robin h e.reg e.robin ht)
    e.pos hx c d
  exact congrArg (fun z : ℝ => c x • z)
    (secant_mirror e.high hn hm (curvature_mirror e.reg e.robin e.pos hx c d) D)

end CapillaryCM.Regularity
