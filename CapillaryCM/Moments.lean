import CapillaryCM.Center.Densities
import CapillaryCM.Convex
import CapillaryCM.Translations

/-! # The cap measure, horizontal translations and the moment conditions

In the chart x the horizontal components of the normal are x/w and
the area element is w det(D²w) dx. The product cancels w.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open Center

variable {b z : E n} {φ : E n → ℝ} {j : ℝ → ℝ}

def factor (x : E n) := (w x)⁻¹

theorem factor_weight (n : ℕ) : Weight (factor (n:=n)) := by
  refine ⟨w_smooth.continuous.inv₀ (fun _ => (w_pos _).ne'),fun _ => inv_pos.mpr (w_pos _),?_⟩
  intro x y he
  rw [factor,factor,w_formula,w_formula,he]

theorem area_weight (n : ℕ) : Weight (sphericalDensity (n:=n)) := by
  refine ⟨?_,sphericalDensity_pos,?_⟩
  · have he : sphericalDensity (n:=n) = fun x => w x * (w x ^ (n + 2))⁻¹ :=
      funext fun x => by rw [sphericalDensity,det_Hess_w]
    rw [he]
    exact w_smooth.continuous.mul ((w_smooth.continuous.pow _).inv₀ (fun _ =>
      pow_ne_zero _ (w_pos _).ne'))
  intro x y he
  rw [sphericalDensity,sphericalDensity,det_Hess_w,det_Hess_w,w_formula,w_formula,he]

theorem chart_value (u : E n → ℝ) (z x : E n) :
    value factor u z x = support (gap u z) x := (div_eq_inv_mul _ _).symm

def MomentCondition (R : ℝ) (φ : E n → ℝ) : Prop :=
  Balanced R (fun x => (Hess w x).det * φ x)

theorem moment_iff (R : ℝ) (φ : E n → ℝ) : MomentCondition R φ ↔
    ∀ b : E n, (∫ x in disk n R, ⟪b,x⟫ * ((Hess w x).det * φ x)) = 0 := by
  refine ⟨fun h b => h (innerSL ℝ b),?_⟩
  intro h L
  obtain ⟨b,rfl⟩ := (InnerProductSpace.toDual ℝ (E n)).surjective L
  exact h b

theorem MomentCondition.congr (hh : MomentCondition R u) (he : EqOn u v (disk n R)) :
    MomentCondition R v :=
  Balanced.congr hh (fun _ hx => congrArg (_ * ·) (he hx))

theorem MomentCondition.weight (hh : MomentCondition R φ) (k : ℕ) :
    Balanced R (CapillaryLp.weight k 0 φ) := by
  apply (Balanced.smul hh (n.choose k : ℝ)⁻¹).congr
  intro x _
  simp [CapillaryLp.weight,div_eq_inv_mul]

theorem moment_even (he : EvenOn R φ) : MomentCondition R φ := by
  intro L
  let g (x : E n) := L x * ((Hess w x).det * φ x)
  have hh : ∫ x in disk n R, g x = -∫ x in disk n R, g x := by
    rw [← integral_neg,← integral_isometry R (LinearIsometryEquiv.neg ℝ) g]
    apply setIntegral_congr_fun (disk_compact n R).measurableSet
    intro x hx
    change g (-x) = -g x
    simp [g,he _ hx,det_Hess_w]
  change ∫ x in disk n R, g x = 0
  linarith

theorem moment_identity (R : ℝ) (u : E n → ℝ) (j : ℝ → ℝ) (z b : E n) :
    moment R factor sphericalDensity j u z b =
      ∫ x in disk n R, ⟪b,x⟫ * ((Hess w x).det * j (support (gap u z) x)) := by
  apply setIntegral_congr_fun (disk_compact n R).measurableSet
  intro x _
  rw [Center.density,chart_value,sphericalDensity,factor]
  field_simp [(w_pos x).ne']

theorem centered_iff (R : ℝ) (u : E n → ℝ) (j : ℝ → ℝ) (z : E n) :
    Centered R factor sphericalDensity j u z ↔
    Positive R (gap u z) ∧ MomentCondition R (j ∘ support (gap u z)) := by
  rw [Centered,moment_iff]
  simp only [moment_identity,Function.comp_apply,Inside]

theorem centered_congr (he : EqOn u v (disk n R))
    (h : Centered R factor sphericalDensity j u z) : Centered R factor sphericalDensity j v z := by
  have hh : EqOn (gap u z) (gap v z) (disk n R) :=
    fun _ hx => by rw [gap,gap,he hx]
  rw [centered_iff] at h ⊢
  exact ⟨fun x hx => (h.1 x hx).trans_eq (hh hx),h.2.congr
    (fun x hx => by simp only [Function.comp_apply,support,hh hx])⟩

def inversePower (k : ℕ) (u : E n → ℝ) (x : E n) := (support u x ^ k)⁻¹

theorem centered_inv_iff (R : ℝ) (k : ℕ) (u : E n → ℝ) (z : E n) :
    Centered R factor sphericalDensity (negInvPow k) u z ↔
      Positive R (gap u z) ∧ MomentCondition R (inversePower k (gap u z)) := by
  rw [centered_iff,moment_iff,moment_iff]
  simp only [Function.comp_apply,negInvPow,inversePower,mul_neg,integral_neg,neg_eq_zero]

theorem center_weak (hn : 0 < n) (hR : 0 < R) (hu : ConvexRobin R u) (hp : Positive R u)
    (hj : EntropyDerivative j) : ∃! z, Centered R factor sphericalDensity j u z := by
  obtain ⟨v,hv,he⟩ := extend_disk (m:=2) hR (f:=u)
    (fun x hx => (hu.reg.c2 x hx).contDiffWithinAt)
  obtain ⟨z,hz,hz'⟩ := EntropyDerivative.unique hR (factor_weight n) (area_weight n) hj
    (weak_support hn hR hu hp hv.continuous he)
  exact ⟨z,centered_congr he hz,fun _ h => hz' _ (centered_congr he.symm h)⟩

theorem center_strict (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (hj : EntropyDerivative j) :
    ∃! z, Centered R factor sphericalDensity j u z := by
  obtain ⟨v,hv,he⟩ := extend_disk (m:=2) hR (f:=u)
    (fun x hx => (hu.reg x hx).contDiffWithinAt)
  have hc : Cap R v := by
    have hr : C2 R v := fun _ _ => hv.contDiffAt
    refine ⟨hr,fun x hx a ha => ?_,fun x hx => ?_⟩
    · rw [← form_Hess (hr _ hx),disk_Hess_eq hR hr hu.reg he hx,form_Hess (hu.reg _ hx)]
      exact hu.pos _ hx a ha
    · have hm := mem_disk.mpr hx.le
      rw [disk_deriv_eq hR hm (hr.diff hm) (hu.reg.diff hm) he,he hm,hu.robin _ hx]
  obtain ⟨z,hz,hz'⟩ := EntropyDerivative.unique hR (factor_weight n) (area_weight n) hj
    (Support.of_cap hn hR hv.continuous hc)
  exact ⟨z,centered_congr he hz,fun _ h => hz' _ (centered_congr he.symm h)⟩

end CapillaryCM
