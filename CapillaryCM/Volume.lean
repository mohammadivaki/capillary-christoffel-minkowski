import CapillaryCM.Height

/-! # The support of the horizontal section on the rim
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open scoped NNReal


theorem sectionBase_eq (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) :
    sectionBase (solid R u) = Center.base R u := by
  ext p
  exact (mem_solid hn hR hu).trans base_body_iff.symm

theorem baseSupport_edge (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (hx : ‖x‖ = R) :
    Round.sectionSupport (solid R u) (R⁻¹ • x) = u x / R := by
  rw [Round.sectionSupport,sectionBase_eq hn hR hu]
  refine IsGreatest.csSup_eq ⟨⟨_,base_gradient hn hu (mem_disk.mpr hx.le),?_⟩,?_⟩
  · dsimp only
    rw [real_inner_smul_right,edge_value hu hx,div_eq_inv_mul]
  rintro _ ⟨p,hp,rfl⟩
  dsimp only
  rw [real_inner_smul_right,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hp _ (mem_disk.mpr hx.le)) (inv_nonneg.mpr hR.le)

theorem large_section (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (hx : ‖x‖ = R)
    {c : ℝ} (hc : c ≤ u x) : Round.BaseLower (solid R u) (c/R) := by
  refine ⟨R⁻¹ • x,?_,?_⟩
  · rw [norm_smul,hx,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hR.ne']
  rw [baseSupport_edge hn hR hu hx]
  exact div_le_div_of_nonneg_right hc hR.le

end CapillaryCM
