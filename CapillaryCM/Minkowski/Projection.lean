import CapillaryCM.Minkowski.Rescale

/-! # Correction of the horizontal moments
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

def moment (g : E n → ℝ) : E n :=
  ∫ x in disk n 1, g x • x

theorem moment_inner (hg : Continuous g) (a : E n) :
    ⟪a,moment g⟫ = ∫ x in disk n 1, ⟪a,x⟫ * g x := by
  have hi : IntegrableOn (fun x => g x • x) (disk n 1) volume :=
    (hg.smul continuous_id).continuousOn.integrableOn_compact (disk_compact n 1)
  rw [moment,← integral_inner (𝕜:=ℝ) hi]
  exact setIntegral_congr_fun (disk_compact _ _).measurableSet
    fun _ _ => by rw [real_inner_smul_right,mul_comm]

theorem moment_zero (hg : Continuous g) :
    moment g = 0 ↔ ZeroMoment g := by
  constructor
  · intro hm i
    rw [← moment_inner hg,hm,inner_zero_right]
  intro hz
  have he := moment_of_components hg.continuousOn hz (moment g)
  rw [← moment_inner hg] at he
  exact inner_self_eq_zero.mp he

theorem moment_sub (hf : Continuous f) (hg : Continuous g) :
    moment (f - g) = moment f - moment g := by
  refine ext_inner_left ℝ fun a => ?_
  have hi (g : E n → ℝ) (hg : Continuous g) :
      IntegrableOn (fun x => ⟪a,x⟫ * g x) (disk n 1) volume :=
    ((continuous_const.inner continuous_id).mul hg).continuousOn.integrableOn_compact
      (disk_compact n 1)
  rw [inner_sub_right,moment_inner (hf.sub hg),moment_inner hf,moment_inner hg,
    ← integral_sub (hi f hf) (hi g hg)]
  simp only [Pi.sub_apply,mul_sub]

def gram (n : ℕ) : E n →ₗ[ℝ] E n where
  toFun a := moment (fun x => ⟪a,x⟫)
  map_add' a b := by
    have hi (b : E n) : IntegrableOn (fun x => ⟪b,x⟫ • x) (disk n 1) volume :=
      (show Continuous (fun x : E n => ⟪b,x⟫ • x) by fun_prop).continuousOn.integrableOn_compact
        (disk_compact n 1)
    simp only [moment,inner_add_left,add_smul,integral_add (hi a) (hi b)]
  map_smul' t a := by
    change moment (fun x => ⟪t • a,x⟫) = t • moment (fun x => ⟪a,x⟫)
    simp only [moment,real_inner_smul_left,mul_smul,integral_smul]

theorem gram_injective (n : ℕ) : Function.Injective (gram n) := by
  refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
  by_contra hn
  obtain ⟨x,hx,hp⟩ := Center.exists_positive zero_lt_one hn
  have hc : Continuous (fun x => ⟪a,x⟫) := continuous_const.inner continuous_id
  have he := eqOn_of_integral_le (u:=fun _ => 0) zero_lt_one continuousOn_const
    (hc.mul hc).continuousOn (fun _ _ => mul_self_nonneg _)
    (by simp only [Pi.mul_apply]
        rw [← moment_inner hc,show moment (fun x => ⟪a,x⟫) = 0 from ha,inner_zero_right,
          integral_zero])
  exact (mul_pos hp hp).ne (he hx)

def liftMoment (n : ℕ) : E n ≃L[ℝ] E n :=
  (LinearEquiv.ofInjectiveEndo (gram n) (gram_injective n)).symm.toContinuousLinearEquiv

def offset (g : E n → ℝ) := liftMoment n (moment g)

def corrected (g : E n → ℝ) := g - (⇑(innerSL ℝ (offset g)) : E n → ℝ)

theorem corrected_zero (hg : Continuous g) : ZeroMoment (corrected g) := by
  rw [corrected,← moment_zero (hg.sub (innerSL ℝ (offset g)).continuous),
    moment_sub hg (innerSL ℝ (offset g)).continuous,sub_eq_zero]
  let L := LinearEquiv.ofInjectiveEndo (gram n) (gram_injective n)
  exact (L.apply_symm_apply (moment g)).symm

theorem corrected_smooth (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (corrected g) :=
  hg.sub (innerSL ℝ (offset g)).contDiff

end CapillaryCM.Minkowski
