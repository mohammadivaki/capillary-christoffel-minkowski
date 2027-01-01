import CapillaryCM.Moments
import CapillaryCM.Trace

/-! # The prescribed function and its reciprocal root

At degree n no convexity assumption on the datum is needed. In the
lower degrees the full rank theorem uses the one-sided conormal
inequality. Equality will be used to construct the path.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open Center (gap)

variable {φ : E n → ℝ} {a z : E n} {t : ℝ}

def root (k : ℕ) (φ : E n → ℝ) := lift (transform k 1 φ)

structure Data (R : ℝ) (k : ℕ) (φ : E n → ℝ) : Prop where
  smooth : Smooth R φ
  pos : Positive R φ
  balance : MomentCondition R φ
  convex : k < n → ConvexDatum R (root k φ)

structure Compatible (R : ℝ) (k : ℕ) (φ : E n → ℝ) : Prop where
  smooth : Smooth R φ
  pos : Positive R φ
  balance : MomentCondition R φ
  robin : ConvexRobin R (root k φ)

theorem root_eq (k : ℕ) (φ : E n → ℝ) (x : E n) :
    root k φ x = w x * φ x ^ (-(1/(k:ℝ))) := by
  rw [root,lift,transform,show (1:ℝ) + k - 1 = k by ring]

theorem root_pos (k : ℕ) (hp : Positive R φ) : Positive R (root k φ) :=
  fun x hx => mul_pos (w_pos x) (Real.rpow_pos_of_pos (hp x hx) _)

theorem root_smooth (k : ℕ) (hc : Smooth R φ) (hp : Positive R φ) :
    Smooth R (root k φ) :=
  fun x hx => cd_lift ((hc x hx).rpow_const_of_ne (hp x hx).ne')

theorem inverse_root (hk : 1 ≤ k) (hp : Positive R φ) :
    EqOn (inversePower k (root k φ)) φ (disk n R) := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  intro x hx
  rw [inversePower,support,root_eq,mul_div_cancel_left₀ _ (w_pos x).ne',
    ← Real.rpow_natCast,← Real.rpow_mul (hp _ hx).le,
    show -(1/(k:ℝ)) * k = -1 by field_simp,Real.rpow_neg_one,inv_inv]

theorem root_inverse (hk : 1 ≤ k) (hp : Positive R u) :
    EqOn (root k (inversePower k u)) u (disk n R) := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  intro x hx
  have h := support_pos hp _ hx
  rw [root_eq,inversePower,← Real.rpow_natCast,← Real.rpow_neg h.le,
    ← Real.rpow_mul h.le,show -(k:ℝ) * -(1/k) = 1 by field_simp,Real.rpow_one,
    support,mul_div_cancel₀ _ (w_pos x).ne']

theorem inverse_smooth (k : ℕ) (hu : Smooth R u) (hp : Positive R u) :
    Smooth R (inversePower k u) := fun x hx =>
  (((hu x hx).div w_smooth.contDiffAt (w_pos x).ne').pow k).inv
    (pow_ne_zero _ (support_pos hp _ hx).ne')

theorem weak_congr (hR : 0 < R) (hu : ConvexRobin R u) (hv : C3 R v)
    (he : EqOn v u (disk n R)) : ConvexRobin R v := by
  refine ⟨hv,fun x hx => ?_,fun x hx a => ?_⟩
  · have hm := mem_disk.mpr hx.le
    rw [disk_deriv_eq hR hm (hv.c2.diff hm) (hu.reg.c2.diff hm) he,he hm,hu.robin _ hx]
  rw [← form_Hess (hv.c2 _ hx),disk_Hess_eq hR hv.c2 hu.reg.c2 he hx,
    form_Hess (hu.reg.c2 _ hx)]
  exact hu.nn _ hx a

theorem weak_gap (hu : ConvexRobin R u) (z : E n) : ConvexRobin R (gap u z) := by
  let L : E n →L[ℝ] ℝ := innerSL ℝ z
  change ConvexRobin R (u-⇑L)
  have hc : C3 R (u-⇑L) := fun x hx => (hu.reg x hx).sub L.contDiff.contDiffAt
  refine ⟨hc,fun x hx => ?_,fun x hx a => ?_⟩
  · rw [fderiv_sub (hu.reg.c2.diff (mem_disk.mpr hx.le)) L.differentiableAt,
      L.hasFDerivAt.fderiv]
    change fderiv ℝ u x x - L x = u x - L x
    rw [hu.robin _ hx]
  rw [← form_Hess (hc.c2 _ hx),Hess_sub (hu.reg.c2 _ hx) L.contDiff.contDiffAt,
    linear_hess,sub_zero,form_Hess (hu.reg.c2 _ hx)]
  exact hu.nn _ hx a

theorem smooth_gap (hu : Smooth R u) (z : E n) : Smooth R (gap u z) :=
  fun x hx => (hu x hx).sub (innerSL ℝ z).contDiff.contDiffAt

theorem Compatible.data (h : Compatible R k φ) : Data R k φ := by
  refine ⟨h.smooth,h.pos,h.balance,fun _ =>
    ⟨h.robin.reg.c2,root_pos _ h.pos,h.robin.nn,fun x hx => ?_⟩⟩
  rw [height,h.robin.robin _ hx,sub_self]

theorem compatible_inverse (hR : 0 < R) (hk : 1 ≤ k) (hs : Smooth R u)
    (hu : ConvexRobin R u) (hp : Positive R u) (hm : MomentCondition R (inversePower k u)) :
    Compatible R k (inversePower k u) := by
  have hc := inverse_smooth k hs hp
  have hq : Positive R (inversePower k u) :=
    fun x hx => inv_pos.mpr (pow_pos (support_pos hp x hx) _)
  exact ⟨hc,hq,hm,weak_congr hR hu
    (fun x hx => (root_smooth k hc hq _ hx).of_le (by simp)) (root_inverse hk hp)⟩

theorem cap_weak (hu : Cap R u) (hc : C3 R u) : ConvexRobin R u := by
  refine ⟨hc,hu.robin,fun x hx a => ?_⟩
  by_cases hn : a = 0
  · simp [hn]
  exact (hu.pos _ hx a hn).le

theorem join_smooth (hu : Smooth R u) (t : ℝ) : Smooth R (join R u t) :=
  fun x hx => (contDiffAt_const.smul (model_smooth R).contDiffAt).add
    (contDiffAt_const.smul (hu x hx))

theorem join_weak (hu : ConvexRobin R u) (ht : t ∈ Icc (0:ℝ) 1) :
    ConvexRobin R (join R u t) := by
  rcases ht.2.lt_or_eq with h|h
  · exact cap_weak (join_strict hu ⟨ht.1,h⟩)
      (fun x hx => (contDiffAt_const.smul
        ((model_smooth R).contDiffAt.of_le (by simp : (3:WithTop ℕ∞) ≤ ∞))).add
        (contDiffAt_const.smul (hu.reg x hx)))
  rwa [h,join_one]

end CapillaryCM
