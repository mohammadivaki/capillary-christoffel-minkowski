import CapillaryCM.CapData
import CapillaryLp.ConstructSurface
import CapillaryLp.GraphDuality

/-! # The homogeneous extensions used in Theorem 2.5 -/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open CapillaryLp.Wide
open scoped Matrix.Norms.Elementwise

variable {θ : ℝ} {Γ Λ : Set (E (n+1))} {K : Solid (n+1)}
    {ν : E (n+1) → E (n+1)} {Φ σ : E (n+1) → ℝ} {φ : E n → ℝ}
    {q : E (n+1)} {z : E n}

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def perspective (u : E n → ℝ) (P : V →L[ℝ] E n) (r : V → ℝ) (p : V) :=
  r p * u ((r p)⁻¹ • P p)

theorem perspective_D (P : V →L[ℝ] E n) {r : V → ℝ} {p : V}
    (hr : DifferentiableAt ℝ r p) (h₀ : r p ≠ 0) (he : (r p)⁻¹ • P p = x)
    (hu : DifferentiableAt ℝ u x) (a : V) :
    fderiv ℝ (perspective u P r) p a =
      fderiv ℝ u x (P a) + height u x * fderiv ℝ r p a := by
  let G (q : V) := (r q)⁻¹ • P q
  have hh : DifferentiableAt ℝ G p := (hr.inv h₀).smul P.differentiableAt
  have he' : G p = x := he
  have ht : (fun q => r q • G q) =ᶠ[𝓝 p] P := by
    filter_upwards [hr.continuousAt.eventually_ne h₀] with q hq
    exact smul_inv_smul₀ hq _
  have hv := DFunLike.congr_fun (ht.fderiv_eq (𝕜:=ℝ)) a
  rw [fderiv_fun_smul hr hh,P.fderiv] at hv
  change r p • fderiv ℝ G p a + fderiv ℝ r p a • G p = P a at hv
  have hh' : DifferentiableAt ℝ u (G p) := he'.symm ▸ hu
  change fderiv ℝ (fun q => r q * (u ∘ G) q) p a = _
  rw [fderiv_fun_mul hr (hh'.comp p hh),fderiv_comp p hh' hh,← hv]
  change r p * fderiv ℝ u (G p) (fderiv ℝ G p a) + u (G p) * fderiv ℝ r p a = _
  rw [he',map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,height]
  ring

end

def horizontalPart (n : ℕ) : E (n+1) →L[ℝ] E n :=
  (ContinuousLinearMap.fst ℝ (E n) ℝ).comp (ambient n).symm.toContinuousLinearMap

def verticalPart (n : ℕ) : E (n+1) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (E n) ℝ).comp (ambient n).symm.toContinuousLinearMap

def homogeneous (u : E n → ℝ) := perspective u (horizontalPart n) (verticalPart n)

def rimHomogeneous (R : ℝ) (u : E n → ℝ) :=
  perspective u (ContinuousLinearMap.id ℝ (E n)) (fun p => ‖p‖/R)

theorem homogeneous_point (x : E n) :
    (verticalPart n (direction x))⁻¹ • horizontalPart n (direction x) = x := by
  simp [horizontalPart,verticalPart,direction,normal,smul_inv_smul₀ (w_pos x).ne']

theorem homogeneous_value (u : E n → ℝ) (x : E n) :
    homogeneous u (direction x) = support u x := by
  rw [homogeneous,perspective,homogeneous_point]
  simp [verticalPart,direction,normal,support,div_eq_inv_mul]

theorem homogeneous_gradient (hu : DifferentiableAt ℝ u x) :
    gradient (homogeneous u) (direction x) = position u x := by
  refine ext_inner_right ℝ (fun p => ?_)
  obtain ⟨p,rfl⟩ := (ambient n).surjective p
  have h₀ : verticalPart n (direction x) ≠ 0 := by
    simp [verticalPart,direction,normal,(w_pos x).ne']
  rw [inner_gradient_left,homogeneous,
    perspective_D _ (verticalPart n).differentiableAt h₀ (homogeneous_point x) hu,
    (verticalPart n).fderiv,position,ambient_inner,dot]
  simp [horizontalPart,verticalPart,point,inner_gradient_left]

theorem rim_coord (_hR : 0 < R) (hx : ‖x‖ = 1) :
    (‖x‖/R)⁻¹ • (ContinuousLinearMap.id ℝ (E n)) x = R • x := by simp [hx]

theorem rim_norm (hR : 0 < R) (hx : ‖x‖ = 1) : ‖R • x‖ = R := by
  rw [norm_smul,hx,mul_one,Real.norm_of_nonneg hR.le]

theorem rim_gradient (hR : 0 < R) (hu : Cap R u) (hx : ‖x‖ = 1) :
    gradient (rimHomogeneous R u) x = gradient u (R • x) := by
  have hz : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; norm_num)
  have he : DifferentiableAt ℝ (fun y : E n => ‖y‖/R) x :=
    by
      simp only [div_eq_mul_inv]
      exact (differentiableAt_id.norm ℝ hz).fun_mul (differentiableAt_const R⁻¹)
  have hr := rim_norm hR hx
  refine ext_inner_right ℝ (fun a => ?_)
  rw [inner_gradient_left,inner_gradient_left,rimHomogeneous,
    perspective_D _ he (by simp [hx,hR.ne']) (rim_coord hR hx)
      (hu.reg.diff (mem_disk.mpr hr.le)),height_boundary hu.robin hr,zero_mul,add_zero]
  rfl

end CapillaryCM
