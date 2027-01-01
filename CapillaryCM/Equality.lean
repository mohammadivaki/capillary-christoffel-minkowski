import CapillaryLp.MixedEqualityCase

/-! # Equality in the mixed-volume inequality, including plane curves

The equality case reduces to proportional mixed densities. For a curve the mixed density is the single entry of the Hessian.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open Matrix

theorem curve_density (X : Fin 0 → Caps 1 R) (A : Caps 1 R) (x : E 1) :
    mixedDensity (Fin.cons A X) x = Hess A.val x 0 0 := by
  have he : (fun i : Fin 1 => Hess ((Fin.cons A X : Fin 1 → Caps 1 R) i).val x) =
      fun _ => Hess A.val x := by
    funext i
    rw [show i = 0 by omega,Fin.cons_zero]
  rw [mixedDensity,he,mixedDiscriminant_const,det_fin_one]

theorem mixed_equality_all (hR : 0 < R)
    {X : Fin n → Caps (n+1) R} {A B : Caps (n+1) R}
    (he : mixedPair X A A * mixedPair X B B = mixedPair X A B ^ 2) :
    ∃ (c : ℝ) (L : E (n+1) →L[ℝ] ℝ), 0 < c ∧
      EqOn B.val (c • A.val + ⇑L) (disk (n+1) R) := by
  cases n with
  | succ n => exact mixed_af_equality hR he
  | zero =>
    obtain ⟨c,hc,hd⟩ := mixed_proportional (X:=X) hR (centered_pos (by decide) hR A)
      (centered_pos (by decide) hR B) (by simpa only [mixedPair_centered hR] using he)
    have hA := A.property.smul hc
    have hh : ∀ x ∈ disk 1 R, Hess (B.val - c • A.val) x = 0 := by
      intro x hx
      have ha := hd hx
      rw [Pi.smul_apply,curve_density,curve_density,centered_hess A hx,centered_hess B hx] at ha
      rw [Hess_sub (B.property.reg _ hx) (hA.reg _ hx),Hess_smul (A.property.reg _ hx),
        sub_eq_zero]
      ext i j
      rw [show i = 0 by omega,show j = 0 by omega]
      exact ha
    have hL := robin_flat (by decide) hR (fun _ hx => (B.property.reg _ hx).sub
      (hA.reg _ hx)) (B.property.robin_sub hA) hh
    exact ⟨c,fderiv ℝ (B.val - c • A.val) 0,hc,fun x hx =>
      sub_eq_iff_eq_add'.mp (hL hx)⟩

end CapillaryCM
