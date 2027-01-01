import CapillaryCM.Regularity.Reflection
import CapillaryLp.TangentHolder

/-! # Hölder regularity up to the boundary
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

open DiskSpace EK
variable {c d m : E n → ℝ} 

structure Equation (R : ℝ) (k : ℕ) (c d m u : E n → ℝ) : Prop where
  low : 1 ≤ k
  high : k ≤ n
  pos : 0 < R
  reg : C2 R u
  robin : Robin R u
  coeff : ∀ x ∈ disk n R, 0 < c x
  semidef : ∀ x ∈ disk n R, (curvature c d u x).PosSemidef
  rhs : ∀ x ∈ disk n R, 0 < m x
  eq : ∀ x ∈ disk n R, md k (curvature c d u x) 1 = m x

theorem Equation.elliptic (h : Equation R k c d m u) (hx : x ∈ disk n R) :
    Elliptic (secant k (curvature c d u x) (curvature c d u x)) :=
  secant_elliptic h.low h.high (h.semidef _ hx) ((h.rhs _ hx).trans_eq (h.eq _ hx).symm)

theorem Equation.range (h : Equation R k c d m u) : RangeCondition R (exponent n) :=
  ⟨h.pos,exponent_pos n,exponent_lt (h.low.trans h.high)⟩

theorem Equation.pair (h : Equation R k c d m u) (hc : Holds 1 c (disk n R))
    (hd : Holds 1 d (disk n R)) (hm : Holds 1 m (disk n R)) :
    ∃ P, PairEstimate R (kelvin R u) P := by
  obtain ⟨ha,hb⟩ := reflected_lip h.pos h.reg h.robin hc hd
  obtain ⟨_,hf⟩ := foot_lip n h.pos
  have he := reflect_equation h.pos h.reg h.robin h.eq
  refine ⟨_,regular_pair h.low h.high ((of_c2 h.reg h.robin).kelvin_cd h.pos)
    ha hb (hm.pre hf (fun _ _ => foot_mem h.pos _)) ?_ ?_ ?_ (fun _ _ => he _)⟩
  · exact fun _ _ => div_pos (h.coeff _ (foot_mem h.pos _)) (shrink_strict h.pos _)
  · intro x hx
    rw [reflect_curvature h.pos h.reg h.robin]
    simpa only [reflect,glue,ite_eq_left (mem_disk.mp hx)] using h.semidef x hx
  intro x _
  rw [he]
  exact h.rhs _ (foot_mem h.pos _)

theorem Equation.holder (h : Equation R k c d m u) (hc : Holds 1 c (disk n R))
    (hd : Holds 1 d (disk n R)) (hm : Holds 1 m (disk n R)) :
    Regular R (exponent n) 2 u := by
  obtain ⟨P,hP⟩ := h.pair hc hd hm
  have hh := hP.holder (h.low.trans h.high) h.pos
  have hu : C2 R (kelvin R u) := fun _ _ => hP.regular.contDiffAt
  exact Regular.of_hess (m:=0) h.range.high.le h.reg (hh.congr fun x hx =>
    disk_deriv_eq h.pos hx (hu.diffD hx) (h.reg.diffD hx)
      (fun _ hy => disk_deriv_eq h.pos hy (hu.diff hy) (h.reg.diff hy) kelvin_in))

end CapillaryCM.Regularity
