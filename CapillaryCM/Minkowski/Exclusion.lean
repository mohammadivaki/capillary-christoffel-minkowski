import CapillaryCM.Minkowski.Boundary
import CapillaryLp.LLNChartDerivative

/-! # A maximum off the rim

For this supplement we maximize the trace plus a multiple of the height.
The multiple is independent of the acute angle.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM.Minkowski

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open CapillaryLp.Wide CapillaryCM.Round
open scoped Matrix.Norms.Elementwise NNReal

variable {θ : ℝ} {Γ Λ : Set (E (n+1))} {K : Solid (n+1)}
    {ν : E (n+1) → E (n+1)} {Φ σ : E (n+1) → ℝ} {φ : E n → ℝ}
    {q : E (n+1)} {z : E n}

variable {a b c d : E n} {Y Z : E n → E (n+1)} {r A B : ℝ}

variable {U V : ℕ → E n → ℝ} {M D : ℝ≥0}

variable {T : ℕ → ℝ} {β : ℝ} {i : ℕ}

open Matrix CapillaryLp.TraceEstimate

variable {H P Q : Mat n} {F : E n → ℝ}


def test (B : ℝ) (u : E n → ℝ) := sigma 1 u + B • height u

theorem test_radial (hu : ContDiffAt ℝ 3 u x) (B : ℝ) :
    DifferentiableAt ℝ (test B u) x ∧
    fderiv ℝ (test B u) x x = fderiv ℝ (sigma 1 u) x x - B * D2 u x x x := by
  have hh := height_diff (cd3_to2 hu)
  have hs := (sigma_deriv hu 1).1
  refine ⟨hs.add (hh.const_smul B),?_⟩
  rw [test,fderiv_add hs (hh.const_smul B),fderiv_const_smul hh]
  simp [D_height (cd3_to2 hu),sub_eq_add_neg]

theorem test_boundary (hn : 1 ≤ n) (hR : 0 < R) (hu : Cap R u) (hc : C3 R u)
    (hx : ‖x‖ = R) (hp : 0 < sigma n u x) (hm : IsMaxOn (test B u) (disk n R) x) :
    B * (‖x‖ / w x)^2 * sigma n u x ≤ w x * fderiv ℝ (sigma n u) x x := by
  have hx' := mem_disk.mpr hx.le
  obtain ⟨r,hr,he⟩ := radial_radius hR hu hx
  have hh := boundary_log hn hR hu hc hx he
  obtain ⟨hd,hD⟩ := test_radial (hc x hx') B
  have h := min_radial_nonpos hd.neg hx' (fun y hy => neg_le_neg (hm hy))
  rw [fderiv_neg] at h
  change -fderiv ℝ (test B u) x x ≤ 0 at h
  rw [neg_nonpos,hD,he,w_radial,sub_nonneg] at h
  have ht := (mul_le_mul_of_nonneg_right h hp.le).trans hh
  have hw := w_pos x
  field_simp at ht ⊢
  linarith

theorem chart_radial (θ : ℝ) (x : E n) :
    fderiv ℝ (chart θ) x x = (w x)⁻¹ • chart θ x := by
  have hc := (changeChart_smooth x).differentiableAt (by simp)
  have he : chart (n:=n) θ = (radius θ)⁻¹ • changeChart := rfl
  rw [he,fderiv_const_smul hc]
  simp [changeChart_radial,smul_comm (radius θ)⁻¹ (w x)⁻¹]

theorem radial_bound (hθ : Acute θ) (hf : C2 1 f) (hb : DiskSpace.JetBound 1 D f)
    (hx : x ∈ disk n (Real.tan θ)) :
    |w x * fderiv ℝ (f ∘ chart θ) x x| ≤ D := by
  have hz := chart_mem hθ hx
  rw [fderiv_comp _ (hf.diff hz) ((chart_reg θ x).differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply,chart_radial,map_smul,smul_eq_mul,
    mul_inv_cancel_left₀ (w_pos x).ne']
  exact ((fderiv ℝ f _).le_of_opNorm_le (hb.first _ hz) _).trans
    (mul_le_of_le_one_right D.coe_nonneg (mem_disk.mp hz))

theorem Approximants.no_boundary (h : Approximants T U V β D)
    (hB : 0 < B) (hL : (D:ℝ) < B * β^2 * β)
    (hx : x ∈ disk n (Real.tan (T i))) (hm : IsMaxOn (test B (V i)) (disk n (Real.tan (T i))) x) :
    ‖x‖ < Real.tan (T i) := by
  rcases (mem_disk.mp hx).lt_or_eq with hh | hr
  · exact hh
  have hn := h.dim
  have hθ := h.acute i
  have hu := h.normal i
  have hf : C2 1 (U i) := fun _ _ => ((h.reg _).of_le (by simp)).contDiffAt
  have he := disk_deriv_eq hθ.tan_pos hx (sigma_deriv (hu.c4.c3 _ hx) n).1
    ((hf.diff (chart_mem hθ hx)).comp x ((chart_reg (T i) x).differentiableAt (by simp))) hu.equation
  have hl := (h.between i _ hx).1.trans_eq (hu.equation hx).symm
  have hb := test_boundary hn hθ.tan_pos hu.cap hu.c4.c3 hr (h.pos.trans_le hl) hm
  rw [he] at hb
  have hs : β ≤ ‖x‖ / w x := by
    refine ((h.angle i).trans (radius_bounds hθ).1).trans_eq ?_
    have he' : (w x)⁻¹ = Real.cos (T i) := contact_angle hθ.cos_pos hr
    rw [div_eq_mul_inv,he',hr,Real.tan_eq_sin_div_cos,
      div_mul_cancel₀ _ hθ.cos_pos.ne']
  have := h.pos
  exact False.elim (hL.not_ge ((mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ h.pos.le hs 2) hB.le) hl h.pos.le (by positivity)).trans
      (hb.trans ((le_abs_self _).trans (radial_bound hθ hf (h.bounded i) hx)))))

end CapillaryCM.Minkowski
