import CapillaryCM.Steiner

/-! # Horizontal moments of the Robin variations
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


def momentForm (x : E n) : E n →L[ℝ] ℝ := momentWeight x • innerSL ℝ x

theorem momentForm_cont (n : ℕ) (R : ℝ) :
    ContinuousOn (momentForm (n:=n)) (disk n R) :=
  (momentWeight_cont _ _).smul (innerSL ℝ).continuous.continuousOn

/-- The horizontal linear form with coefficients ∫ s ζᵢ dσ. -/
def firstMoment (R : ℝ) (u : E n → ℝ) : E n →L[ℝ] ℝ :=
  ∫ x in disk n R, u x • momentForm x

theorem moment_integrable (hu : ContinuousOn u (disk n R)) :
    IntegrableOn (fun x => u x • momentForm x) (disk n R) volume :=
  (hu.smul (momentForm_cont n R)).integrableOn_compact (disk_compact _ _)

theorem firstMoment_apply (hu : ContinuousOn u (disk n R)) (b : E n) :
    firstMoment R u b = integralPair R (innerSL ℝ b) (fun x => momentWeight x * u x) := by
  rw [firstMoment,ContinuousLinearMap.integral_apply (moment_integrable hu),integralPair]
  refine setIntegral_congr_fun (disk_compact n R).measurableSet fun x _ => ?_
  change u x * (momentWeight x * ⟪x,b⟫) = ⟪b,x⟫ * (momentWeight x * u x)
  rw [real_inner_comm x b]
  ring

theorem firstMoment_congr (he : EqOn u v (disk n R)) : firstMoment R u = firstMoment R v :=
  setIntegral_congr_fun (disk_compact n R).measurableSet fun _ hx =>
    congrArg (· • momentForm _) (he hx)

theorem firstMoment_add (hu : ContinuousOn u (disk n R)) (hv : ContinuousOn v (disk n R)) :
    firstMoment R (u+v) = firstMoment R u + firstMoment R v := by
  unfold firstMoment
  simp only [Pi.add_apply,add_smul]
  exact integral_add (moment_integrable hu) (moment_integrable hv)

theorem firstMoment_smul (R : ℝ) (u : E n → ℝ) (t : ℝ) :
    firstMoment R (t • u) = t • firstMoment R u := by
  unfold firstMoment
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [← integral_smul]
  simp only [smul_smul]

theorem firstMoment_zero (hu : ContinuousOn u (disk n R)) :
    firstMoment R u = 0 ↔ Steiner R u := by
  rw [steiner_iff,ContinuousLinearMap.ext_iff]
  constructor
  · intro h L
    obtain ⟨b,rfl⟩ := (InnerProductSpace.toDual ℝ (E n)).surjective L
    exact (firstMoment_apply hu b).symm.trans (h b)
  intro h b
  exact (firstMoment_apply hu b).trans (h _)

theorem steiner_of_firstMoment (hR : 0 < R) (hu : ContinuousOn u (disk n R))
    (he : EqOn (⇑(firstMoment R u)) 0 (disk n R)) : Steiner R u := by
  have hm := zero_mem_disk n hR.le
  have hd := disk_deriv_eq hR hm (firstMoment R u).differentiableAt
    (differentiableAt_const (c:=(0:ℝ))) he
  rw [(firstMoment R u).hasFDerivAt.fderiv] at hd
  apply (firstMoment_zero hu).mp
  exact hd.trans (hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) (0:E n)).fderiv

/-- The finite rank term vanishes precisely on the domain in §5. -/
theorem corrected_kernel (hR : 0 < R) (hn : 0 < n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hu : Cap R u) (hp : Positive R u) (hw : Cap R w₀) (hv : C2 R v) (hr : Robin R v)
    (he : ∀ x ∈ disk n R, (k : ℝ) * mixedVariation k u w₀ v x + firstMoment R v x = 0) :
    EqOn v 0 (disk n R) := by
  let l := mixedVariation k u w₀ v
  have hc : ContinuousOn ((k : ℝ) • l) (disk n R) :=
    (DiskSpace.variation_cont (by omega) k hu.reg hw.reg hv).const_smul _
  have hb : Balanced R ((k : ℝ) • l + ⇑(firstMoment R v)) := by
    intro L
    rw [integralPair]
    have hz : EqOn (fun x => L x * ((k : ℝ) • l + ⇑(firstMoment R v)) x)
        (fun _ => 0) (disk n R) := by
      intro x hx
      change L x * ((k : ℝ) * l x + firstMoment R v x) = 0
      rw [show (k : ℝ) * l x + firstMoment R v x = 0 from he x hx,mul_zero]
    rw [setIntegral_congr_fun (disk_compact n R).measurableSet hz,integral_zero]
  have hL := ((balanced_slot hR hk hkn hu hp hw hv hr).smul (k:ℝ)).rigid hR hc _ hb
  have hs := steiner_of_firstMoment hR hv.cont hL
  refine hs.linear_zero hR _ (lemma_5_4 hR hn hk hkn hu hw hv hr ?_)
  intro x hx
  have hh := he x hx
  rw [hL hx,Pi.zero_apply,add_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by positivity)

end CapillaryCM
