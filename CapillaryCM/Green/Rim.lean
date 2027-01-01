import CapillaryCM.Green.Trace

/-! # The tangential flux at the rim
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
open scoped Matrix.Norms.Elementwise

variable {H P D G : Mat n}

theorem normal_reflection (hx : x ≠ 0) : DiskSpace.mirror x x = -x := by
  rw [DiskSpace.mirror_apply,real_inner_self_eq_norm_sq,div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hx)),
    two_smul]
  abel

theorem newton_tangent (hR : 0 < R) (hg : C2 R g) (hr : Robin R g) (hx : ‖x‖ = R)
    (hd : ⟪x,d⟫ = 0) (k : ℕ) : newton k (tensorMat g x) (outer x d) = 0 := by
  have hn := norm_pos_iff.mp (hR.trans_eq hx.symm)
  have he : DiskSpace.conjugate (DiskSpace.mirror x) (tensorMat g x) = tensorMat g x := by
    rw [tensorMat,height_boundary hr hx,zero_smul,add_zero,map_smul,DiskSpace.Hess_mirror hR hg hr hx]
  have ht : DiskSpace.mirror x d = d := by rw [DiskSpace.mirror_apply,hd,mul_zero,zero_smul,sub_zero]
  have hh := DiskSpace.slot_mirror hn k (tensorMat g x) 1 (outer x d)
  have hneg : outer (-x) d = -outer x d := by
    ext i j
    simp [outer,vecMulVec_apply]
  rw [he,DiskSpace.mirror_one hn,DiskSpace.mirror_outer hn,ht,normal_reflection hn,hneg,map_neg] at hh
  unfold newton
  linarith

theorem sphere_mul {a : sphere (0:E n) 1} (hR : 0 < R) : ‖R • (a:E n)‖ = R := by
  rw [norm_smul,Real.norm_of_nonneg hR.le,mem_sphere_zero_iff_norm.mp a.2,mul_one]

theorem rimTerm_zero (hR : 0 < R) (hg : C2 R g) (hr : Robin R g) (hu : Robin R u)
    (hv : Robin R v) (k : ℕ) (a : sphere (0:E n) 1) : rimTerm R k g u v a = 0 := by
  have hx := sphere_mul (a:=a) hR
  have ht : ⟪R • (a:E n),current u v (R • (a:E n))⟫ = 0 := by
    rw [current_height,height_boundary hu hx,height_boundary hv hx,mul_zero,mul_zero,sub_zero]
  have hh := flux_inner k g u v (R • (a:E n)) (R • (a:E n))
  rw [newton_tangent hR hg hr hx ht,mul_zero,real_inner_smul_right] at hh
  exact (mul_eq_zero.mp hh).resolve_left hR.ne'

end CapillaryCM.Round
