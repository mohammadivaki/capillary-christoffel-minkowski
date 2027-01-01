import CapillaryCM.Normalization
import CapillaryCM.Rank.Apply

/-! # The positive-support conclusion of Theorem 3.1

We apply Theorem 3.1 on the cap and return to the affine chart of §5.
For the determinant, positivity is immediate.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open scoped Matrix.Norms.Elementwise

variable {φ : E n → ℝ}

theorem determinant_rank (hr : C2 R u) (hb : Robin R u) (h : ∀ x ∈ disk n R, ∀ b, 0 ≤ D2 u x b b)
    (hp : Positive R (sigma n u)) : Cap R u := by
  refine ⟨hr,fun x hx => posAt_of_pd (hr _ hx) ?_,hb⟩
  have hh : (Hess u x).PosSemidef := by
    refine psd_form (Matrix.isHermitian_hessianMatrix (hr _ hx)) fun b => ?_
    rw [form_Hess (hr x hx)]
    exact h x hx b
  apply hh.posDef_iff_det_ne_zero.mpr
  intro he
  have h := hp x hx
  rw [sigma,area,mixedHess,md_top,he,mul_zero,zero_div] at h
  exact lt_irrefl _ h

theorem theorem_3_1_positive (hR : 0 < R) (hk : 1 ≤ k) (hkn : k < n)
    (hp : Positive R φ) (hf : ConvexDatum R (root k φ))
    (hsmooth : Smooth R u) (hu : ConvexRobin R u) (hpos : Positive R u)
    (he : EqOn (sigma k u) φ (disk n R)) :
    Cap R u := by
  have ha : Acute (Real.arctan R) := ⟨Real.arctan_pos.mpr hR,Real.arctan_lt_pi_div_two R⟩
  have hh := Round.affine_rank (n:=n) (φ:=φ) (u:=u) ha hk hkn
  rw [Real.tan_arctan] at hh
  exact hh hp hf hsmooth hu hpos he

theorem Data.full_rank (h : Data R k φ) (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hsmooth : Smooth R u) (hu : ConvexRobin R u) (hpos : Positive R u)
    (he : EqOn (sigma k u) φ (disk n R)) :
    Cap R u := by
  rcases hkn.lt_or_eq with hl|rfl
  · exact theorem_3_1_positive hR hk hl h.pos (h.convex hl) hsmooth hu hpos he
  exact determinant_rank hu.reg.c2 hu.robin hu.nn (fun x hx => (h.pos x hx).trans_eq (he hx).symm)

end CapillaryCM
