import CapillaryCM.Round.SphereMoment

/-! # Positivity of the support at the Steiner point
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

variable {p d : E (n+1)} {t M δ : ℝ}

open Double (mirror mirror_apply unionSet reflected)

theorem sphere_strict (hc : Continuous Φ) (hp : ∀ x, 0 ≤ Φ x)
    (hd : ‖d‖ = 1) (hm : 0 < Φ d) :
    0 < ∫ x in sphere 0 1, Φ x ∂μHE[n] := by
  let d' : sphere (0:E (n+1)) 1 := ⟨d,mem_sphere_zero_iff_norm.mpr hd⟩
  have hi := sphere_integrable hc
  rw [IntegrableOn,sphere_angular,Steiner.angular,integrable_map_measure hc.aestronglyMeasurable
    measurable_subtypeVal.aemeasurable] at hi
  rw [sphere_angular,Steiner.angular,integral_map measurable_subtypeVal.aemeasurable
    hc.aestronglyMeasurable]
  exact integral_pos_of_integrable_nonneg_ne_zero (x:=d') (hc.comp continuous_subtypeVal)
    hi (fun x => hp x) hm.ne'

theorem reflected_le (hs : K.innerSupportFun d ≤ 0) (hp : 0 ≤ ⟪d,p⟫) :
    K.innerSupportFun p ≤ K.innerSupportFun (Center.reflect d p) := by
  refine ConvexBody.innerSupportFun_le_iff.mpr fun q hq => ?_
  have hq' := (ConvexBody.inner_le_innerSupportFun d hq).trans hs
  refine le_trans ?_ (ConvexBody.inner_le_innerSupportFun (Center.reflect d p) hq)
  rw [Center.reflect_formula,inner_sub_right,real_inner_smul_right]
  have hl := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ 2 * (⟪d,p⟫ / ‖d‖ ^ 2) by positivity) hq'
  linarith only [hl]

theorem reflected_sign (hd : ‖d‖ = 1) (hs : K.innerSupportFun d ≤ 0)
    (p : E (n+1)) :
    linearMoment K d p + linearMoment K d (Center.reflect d p) ≤ 0 := by
  have hn : d ≠ 0 := norm_ne_zero_iff.mp (by rw [hd]; norm_num)
  have he (p : E (n+1)) (hp : 0 ≤ ⟪d,p⟫) :
      linearMoment K d p + linearMoment K d (Center.reflect d p) ≤ 0 := by
    have hu := mul_le_mul_of_nonneg_left (reflected_le hs hp) hp
    rw [linearMoment,linearMoment,real_inner_comm d p,real_inner_comm d (Center.reflect d p),
      Center.inner_reflect hn]
    linarith only [hu]
  rcases le_total 0 ⟪d,p⟫ with h|h
  · exact he p h
  have hh := he (Center.reflect d p) (by rw [Center.inner_reflect hn]; exact neg_nonneg.mpr h)
  rwa [Center.reflect_involutive,add_comm] at hh

/-- The spherical first moment about the origin is zero. In every direction
the two reflected halves then force the supporting plane away from the origin. -/
theorem steiner_support (hi : (interior (K : Set (E (n+1)))).Nonempty)
    (hm : ∀ b, (∫ p in sphere 0 1, linearMoment K b p ∂μHE[n]) = 0)
    (hd : ‖d‖ = 1) : 0 < K.innerSupportFun d := by
  by_contra! hs
  obtain ⟨p,hp⟩ := hi
  have hm' : ⟪p,d⟫ < 0 := by
    refine lt_of_lt_of_le ((ConvexBody.inner_le_innerSupportFun d (interior_subset hp)).lt_of_ne
      (fun he => ?_)) hs
    exact (supporting_frontier hd (K:=K) (q:=p) ⟨interior_subset hp,fun _ hq =>
      (ConvexBody.inner_le_innerSupportFun d hq).trans_eq he.symm⟩).2 hp
  have hh : 0 < K.innerSupportFun (-d) :=
    lt_of_lt_of_le (by rw [inner_neg_right]; exact neg_pos.mpr hm')
      (ConvexBody.inner_le_innerSupportFun (-d) (interior_subset hp))
  let L := Center.reflect d
  let F := linearMoment K d
  have hc := linearMoment_cont K d
  have ht := sphere_strict (Φ:=fun q => -(F q + F (L q)))
    (hc.add (hc.comp L.continuous)).neg (fun q => neg_nonneg.mpr (reflected_sign hd hs q)) hd
  have he : L d = -d := by
    unfold L
    rw [Center.reflect_formula,real_inner_self_eq_norm_sq,hd,one_pow,div_one,mul_one,two_smul]
    abel
  have hh' : 0 < -(F d + F (L d)) := by
    rw [he]
    simp only [F,linearMoment,inner_neg_left,real_inner_self_eq_norm_sq,hd,one_pow]
    linarith
  have hl := ht hh'
  have hu := hausdorff_image L.isometry (sphere 0 1) F
  rw [sphere_image] at hu
  rw [integral_neg,integral_add (f:=F) (g:=fun p => F (L p)) (sphere_integrable hc)
    (sphere_integrable (hc.comp L.continuous)),← hu,show (∫ p in sphere 0 1, F p ∂μHE[n]) = 0
      from hm d,zero_add,neg_zero] at hl
  exact lt_irrefl _ hl

end CapillaryCM.Round
