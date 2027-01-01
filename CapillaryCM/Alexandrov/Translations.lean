import CapillaryCM.Alexandrov.Comparison
import CapillaryCM.Green.Balance
import CapillaryCM.Round.Support

/-! # Functions with vanishing raised tensor
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.Alexandrov

open CapillaryLp CapillaryLp.DiskSpace

variable {n k m j : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {u v w₀ f : E n → ℝ} {b d g w : E n → ℝ} {A B : E n → DualMat n} {t : ℝ}

open Matrix CapillaryCM.Round CapillaryLp.Wide

variable {θ : ℝ} {Γ : Set (E (n+1))} {K : Solid (n+1)} {ν : E (n+1) → E (n+1)}
    {Φ σ : E (n+1) → ℝ} {q : E (n+1)} {z : E n}

theorem Test.rim (hg : Test R g) (hx : ‖x‖ = R) :
    Round.contact g x = horizontal (gradient g x) := by
  simp [Round.contact,Round.foot,altitude,height_boundary hg.robin hx,horizontal]

theorem Test.horizontal_of_tensor (hu : Test R u) (hn : 0 < n) (hR : 0 < R)
    (he : EqOn (tensorMat u) 0 (disk n R)) :
    ∃ z : E n, EqOn u (innerSL ℝ z) (disk n R) := by
  have hd (x : E n) (hx : x ∈ disk n R) : fderiv ℝ (Round.contact u) x = 0 := by
    ext1 a
    have hh : formMap u x a = 0 := by
      apply ext_inner_right ℝ
      intro c
      rw [formMap_pair (hu.reg _ hx),← tensorMat_pair (hu.reg _ hx),he hx,Pi.zero_apply]
      simp [form]
    rw [contact_D (hu.reg _ hx),hh,smul_zero,map_zero]
    rfl
  let y := R • e (⟨0,hn⟩ : Fin n)
  have hy : ‖y‖ = R := rim_norm hR (norm_e _)
  have hc : ∀ x ∈ disk n R, Round.contact u x = Round.contact u y := by
    intro x hx
    refine (disk_convex n R).is_const_of_fderivWithin_eq_zero
      (fun z hz => (contact_diff (hu.reg _ hz)).differentiableWithinAt) ?_ hx (mem_disk.mpr hy.le)
    intro z hz
    rw [(contact_diff (hu.reg _ hz)).fderivWithin (disk_unique n hR z hz),hd _ hz]
  refine ⟨gradient u y,fun x hx => ?_⟩
  have hl := contact_value u x
  rw [hc _ hx,hu.rim hy,horizontal,stereo_pair,zero_mul,add_zero,Round.rescale] at hl
  exact mul_left_cancel₀ (scale_pos x).ne' hl.symm

theorem Test.tensor_of_horizontal (hu : Test R u) (hR : 0 < R)
    (he : ∃ z : E n, EqOn u (innerSL ℝ z) (disk n R)) :
    EqOn (tensorMat u) 0 (disk n R) := by
  obtain ⟨z,hz⟩ := he
  intro x hx
  rw [hu.tensor_congr (Test.linear _ _) hR hz hx,linear_tensor]
  rfl

theorem op_zero_of_tensor (he : EqOn (tensorMat u) 0 (disk n R)) (k : ℕ) (g : E n → ℝ) :
    EqOn (Qop k g u) 0 (disk n R) := by
  intro x hx
  rw [op_eq,he hx,Pi.zero_apply,map_zero,mul_zero]
  rfl

theorem Reference.horizontal (h : Reference R k m g b) (hR : 0 < R)
    (hg : Test R g) (hp : Definite R g) (hu : Test R u) :
    EqOn (Qop k g u) 0 (disk n R) ↔ ∃ z : E n, EqOn u (innerSL ℝ z) (disk n R) := by
  have hn := h.start.trans_lt h.stop
  exact ⟨fun he => hu.horizontal_of_tensor (by omega) hR (h.null hR hg hp hu he),
    fun he => op_zero_of_tensor (hu.tensor_of_horizontal hR he) _ _⟩

end CapillaryCM.Alexandrov
