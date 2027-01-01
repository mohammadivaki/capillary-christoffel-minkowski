import CapillaryCM.Translations

/-! # The local Aleksandrov–Fenchel inequality without a choice of origin
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open CapillaryLp.DiskSpace (variation_cont signed_pair)

theorem centered_pairing (U : Caps n R)
    (hc : ContinuousOn f (disk n R)) (hb : Balanced R f) :
    integralPair R (centered U).val f = integralPair R U.val f := by
  let L := fderiv ℝ U.val 0
  have hi : IntegrableOn (fun x => U.val x * f x) (disk n R) volume := (U.property.reg.cont.mul hc).integrableOn_compact (disk_compact n R)
  have hj : IntegrableOn (fun x => L x * f x) (disk n R) volume := (L.continuous.continuousOn.mul hc).integrableOn_compact (disk_compact n R)
  change (∫ x in disk n R, (U.val x - L x) * f x) = _
  simp_rw [sub_mul]
  rw [integral_sub hi hj,show (∫ x in disk n R, L x * f x) = 0 from hb L,sub_zero]
  rfl

theorem affine_part (U : Caps n R) (v : E n → ℝ) :
    (∃ (a : ℝ) (L : E n →L[ℝ] ℝ), EqOn v (a • (centered U).val + ⇑L) (disk n R)) ↔
      ∃ (a : ℝ) (L : E n →L[ℝ] ℝ), EqOn v (a • U.val + ⇑L) (disk n R) := by
  let D := fderiv ℝ U.val 0
  constructor
  · rintro ⟨a,L,h⟩
    refine ⟨a,L-a • D,fun x hx => ?_⟩
    rw [h hx]
    change a * (U.val x - D x) + L x = a * U.val x + (L x - a * D x)
    ring
  rintro ⟨a,L,h⟩
  refine ⟨a,L+a • D,fun x hx => ?_⟩
  rw [h hx]
  change a * U.val x + L x = a * (U.val x - D x) + (L x + a * D x)
  ring

theorem signed_af (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hu : Cap R u) (hw : Cap R w₀) (hv : C2 R v) (hr : Robin R v) :
    integralPair R u (mixedVariation k u w₀ v) = integralPair R v (mixedHess k u w₀) ∧
    integralPair R u (mixedHess k u w₀) * integralPair R v (mixedVariation k u w₀ v) ≤
      integralPair R v (mixedHess k u w₀) ^ 2 ∧
    (integralPair R u (mixedHess k u w₀) * integralPair R v (mixedVariation k u w₀ v) =
      integralPair R v (mixedHess k u w₀) ^ 2 ↔
      ∃ (a : ℝ) (L : E n →L[ℝ] ℝ), EqOn v (a • u + ⇑L) (disk n R)) := by
  let U : Caps n R := ⟨u,hu⟩
  have hn : 0 < n := hk.trans hkn
  have hp := centered_pos hn hR U
  have hc := (centered U).property
  have hm := centered_pairing U (mixedHess_cont hc.reg hw.reg k)
    (balanced_mixed hR hk hkn hc hp hw)
  have hl := centered_pairing U (variation_cont (by omega) k hc.reg hw.reg hv)
    (balanced_slot hR hk hkn hc hp hw hv hr)
  have eq (g : E n → ℝ) : integralPair R g (mixedHess k (centered U).val w₀) =
      integralPair R g (mixedHess k u w₀) :=
    setIntegral_congr_fun (disk_compact n R).measurableSet fun _ hx => by
      rw [mixedHess,centered_hess U hx]; rfl
  have eq' (g : E n → ℝ) : integralPair R g (mixedVariation k (centered U).val w₀ v) =
      integralPair R g (mixedVariation k u w₀ v) :=
    setIntegral_congr_fun (disk_compact n R).measurableSet fun _ hx => by
      rw [mixedVariation,centered_hess U hx]; rfl
  have hs := (signed_pair hR hk hkn hc hp hw hv hr).1
  have hi := local_af hR hk hkn hc hp hw hv hr
  have he := local_af_iff hR hn hk hkn hc hp hw hv hr
  rw [hl,eq',eq] at hs
  rw [hm,eq,eq',eq] at hi he
  rw [affine_part] at he
  exact ⟨hs,hi,he⟩

end CapillaryCM
