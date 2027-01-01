import CapillaryCM.Regularity.Morrey
import CapillaryLp.Encode

/-! # Difference quotients of the first derivatives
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

open DiskSpace

def difference (u : E n → ℝ) (b : E n) (t : ℝ) : E n → ℝ :=
  t⁻¹ • ((fun x => u (x+t • b)) - u)

theorem shift_C2 (hu : ContDiff ℝ 2 u) (b : E n) :
    ContDiff ℝ 2 (fun x => u (x+b)) := hu.comp (contDiff_id.add contDiff_const)

theorem difference_C2 (hu : ContDiff ℝ 2 u) (b : E n) (t : ℝ) :
    ContDiff ℝ 2 (difference u b t) := contDiff_const.smul ((shift_C2 hu _).sub hu)

theorem difference_hess (hu : ContDiff ℝ 2 u) (b : E n) (t : ℝ) (x : E n) :
    Hess (difference u b t) x = t⁻¹ • (Hess u (x+t • b) - Hess u x) := by
  have hh : Hess (fun z => u (z+t • b)) x = Hess u (x+t • b) := by
    ext i j
    rw [Hess_apply,Hess_apply,Interior.translated_D2 hu]
  rw [difference,Hess_smul (u:=(fun z => u (z+t • b)) - u)
    ((shift_C2 hu (t • b)).contDiffAt.sub hu.contDiffAt),
    Hess_sub (shift_C2 hu _).contDiffAt hu.contDiffAt,hh]

theorem difference_limit (hu : ContDiff ℝ 2 u) (b x : E n) :
    Tendsto (fun t => fderiv ℝ (difference u b t) x) (𝓝[>] 0) (𝓝 (D2 u x b)) := by
  have hd : HasDerivAt (fun t : ℝ => fderiv ℝ u (x + t • b)) (D2 u x b) 0 :=
    (cd2_diffD (hu.contDiffAt (x:=x))).hasFDerivAt.hasLineDerivAt b
  refine (hd.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)).congr ?_
  intro t
  rw [zero_add,zero_smul,add_zero]
  have hh : HasFDerivAt (fun z => u (z+t • b)) (fderiv ℝ u (x+t • b)) x :=
    (hu.differentiable (by simp) _).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const _)
  exact ((hh.sub (hu.differentiable (by simp) x).hasFDerivAt).const_smul t⁻¹).fderiv.symm

theorem hessian_of_difference {D : ℝ≥0} {s : Set (E n)} (hu : ContDiff ℝ 2 u)
    (h : ∀ b : E n, ‖b‖ = 1 → ∀ᶠ t in 𝓝[>] (0:ℝ),
      HolderOnWith D α (fderiv ℝ (difference u b t)) s) : HolderOnWith D α (D2 u) s := by
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  rw [dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
  by_cases ha : a = 0
  · simp [ha]
  let b := NormedSpace.normalize a
  have hb : ‖b‖ = 1 := NormedSpace.norm_normalize ha
  have hh : dist (D2 u x b) (D2 u y b) ≤ D * dist x y ^ (α:ℝ) :=
    le_of_tendsto ((difference_limit hu b x).dist (difference_limit hu b y))
      ((h b hb).mono fun _ ht => ht.dist_le hx hy)
  have he : ‖a‖ • b = a := NormedSpace.norm_smul_normalize a
  rw [dist_eq_norm] at hh
  calc
    _ = ‖(D2 u x - D2 u y) (‖a‖ • b)‖ := by rw [he]
    _ = ‖D2 u x b - D2 u y b‖ * ‖a‖ := by
      rw [map_smul,norm_smul,Real.norm_of_nonneg (norm_nonneg _),mul_comm]
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right hh (norm_nonneg _)

theorem difference_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : E n → Y}
    (ht : 0 < t) (hb : ‖b‖ = 1) (hl : ‖f (x+t • b) - f x‖ ≤ B * dist (x+t • b) x) :
    ‖t⁻¹ • (f (x+t • b) - f x)‖ ≤ B := by
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,hb,mul_one,Real.norm_of_nonneg ht.le] at hl
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le),inv_mul_le_iff₀ ht,mul_comm]
  exact hl

end CapillaryCM.Regularity
