import CapillaryCM.Green.Minkowski
import CapillaryCM.Round.MaximumRadius
import CapillaryCM.Round.Center

/-! # Uniform bounds in the stereographic chart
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

open scoped NNReal
variable {M : ℝ≥0} {δ : ℝ} {S : ℕ → Set (E (n+1))} {N : ℕ → E (n+1) → E (n+1)}
    {C : ℕ → Solid (n+1)} {U : ℕ → E n → ℝ} {p : E (n+1)}

/-- In a fixed stereographic chart the support is `scale * u`. The scale
is smooth and bounded away from zero on the closed disk. -/
def C2Bound (θ : ℝ) (M : ℝ≥0) (σ : E (n+1) → ℝ) : Prop :=
  ∃ u, ContDiff ℝ 2 u ∧ Represents θ σ u ∧ DiskSpace.JetBound (radius θ) M u

theorem scale_upper (x : E n) : scale x ≤ 2 := by
  rw [scale,div_le_iff₀ (by positivity : 0 < 1+‖x‖^2)]
  nlinarith [sq_nonneg ‖x‖]

theorem C2Bound.val (h : C2Bound θ M σ) (hθ : Angle θ) (hq : q ∈ unitCap n θ) :
    |σ q| ≤ 2*M := by
  obtain ⟨u,_,he,hj⟩ := h
  obtain ⟨x,hx,rfl⟩ := (model_bijective n hθ).surjOn hq
  rw [he.eq hx,abs_mul,abs_of_pos (scale_pos x)]
  exact mul_le_mul (scale_upper x) (by simpa using hj.val _ hx) (abs_nonneg _) (by norm_num)

theorem jet_form (hθ : Nonobtuse θ) (hc : C2 (radius θ) u)
    (hj : DiskSpace.JetBound (radius θ) M u) (hx : x ∈ disk n (radius θ)) (a : E n) :
    form (tensorMat u x) a a ≤ 3 * M * ‖a‖^2 := by
  have hd := (fderiv ℝ u x).le_opNorm x
  have hl := hd.trans (mul_le_mul (hj.first x hx) ((mem_disk.mp hx).trans hθ.radius_le)
    (norm_nonneg _) M.coe_nonneg)
  have hh : height u x ≤ 2*M := by
    have hu := hj.val x hx
    rw [height]
    rw [Real.norm_eq_abs] at hu hl
    linarith [(abs_le.mp hl).1,(abs_le.mp hu).2]
  have ha := ((D2 u x a).le_opNorm a).trans (mul_le_mul_of_nonneg_right
    (((D2 u x).le_opNorm a).trans (mul_le_mul_of_nonneg_right (hj.second x hx)
      (norm_nonneg a))) (norm_nonneg a))
  rw [Real.norm_eq_abs,mul_assoc,← sq] at ha
  have hs : (scale x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (sub_nonneg.mp (hθ.up hx))
  rw [tensorMat,form_add,form_smul,form_Hess (hc x hx),form_smul,form_one,
    real_inner_self_eq_norm_sq]
  have hm := mul_le_mul_of_nonneg_left ((le_abs_self _).trans ha) (inv_pos.mpr (scale_pos x)).le
  linarith only [hm,mul_le_mul_of_nonneg_right hs (show 0 ≤ (M:ℝ) * ‖a‖^2 by positivity),
    mul_le_mul_of_nonneg_right hh (sq_nonneg ‖a‖)]

theorem jet_order (hθ : Nonobtuse θ) (hc : C2 (radius θ) u)
    (hj : DiskSpace.JetBound (radius θ) M u) (hx : x ∈ disk n (radius θ)) :
    ((3 * (M:ℝ)) • (1 : Mat n) - tensorMat u x).PosSemidef := by
  refine psd_form ((isHermitian_one.smul (by exact star_trivial _)).sub
    (tensorMat_symm (hc x hx))) fun a => ?_
  rw [form_sub,form_smul,form_one,real_inner_self_eq_norm_sq,sub_nonneg]
  exact jet_form hθ hc hj hx a

theorem jet_taylor (hR : 0 < R) (hu : C2 R u) (hj : DiskSpace.JetBound R M u)
    (hx : x ∈ disk n R) :
    ‖u x - u 0 - fderiv ℝ u 0 x‖ ≤ M * ‖x‖^2 := by
  let V := disk n R ∩ closedBall (0:E n) ‖x‖
  have hv : Convex ℝ V := (disk_convex n R).inter (convex_closedBall _ _)
  have hz := zero_mem_disk n hR.le
  have hd (y) (hy : y ∈ V) : ‖fderiv ℝ u y - fderiv ℝ u 0‖ ≤ M * ‖x‖ := by
    rw [← dist_eq_norm]
    have hl := (hj.first_lip hu).dist_le_mul y hy.1 0 hz
    exact hl.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hy.2) M.coe_nonneg)
  have hh := hv.norm_image_sub_le_of_norm_fderiv_le' (fun y (hy : y ∈ V) => hu.diff hy.1)
    hd ⟨hz,mem_closedBall_self (norm_nonneg _)⟩ ⟨hx,mem_closedBall_zero_iff.mpr le_rfl⟩
  rwa [sub_zero,mul_assoc,← sq] at hh

end CapillaryCM.Round
