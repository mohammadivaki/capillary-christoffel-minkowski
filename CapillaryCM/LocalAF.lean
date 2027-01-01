import CapillaryCM.Equality
import CapillaryLp.MixedCharacterization
import CapillaryLp.SignedPair

/-! # The local Aleksandrov–Fenchel inequality and equality for signed variations

The equality case for a variation v follows by applying the capillary inequality
to the supports u and u + t v, where t is positive and sufficiently small.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open CapillaryLp.DiskSpace (variation_cont pair_left_add pair_right_add signed_pair)

theorem equality_for_caps (hR : 0 < R) (hn : 0 < n) (hk : 1 ≤ k)
    (hu : Cap R u) (hw : Cap R w₀) (hv : Cap R v)
    (he : integralPair R u (mixedVariation k u w₀ u) *
        integralPair R v (mixedVariation k u w₀ v) =
      integralPair R u (mixedVariation k u w₀ v) ^ 2) :
    ∃ (a : ℝ) (L : E n →L[ℝ] ℝ), 0 < a ∧ EqOn v (a • u + ⇑L) (disk n R) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
  let A : Caps (m+1) R := ⟨u,hu⟩
  let B : Caps (m+1) R := ⟨v,hv⟩
  let C : Caps (m+1) R := ⟨w₀,hw⟩
  apply mixed_equality_all (X:=copies m j A C) (A:=A) (B:=B) hR
  have hh : mixedVariation (j+1) u w₀ u = _ := mixedVariation_cons j A C A
  have hl : mixedVariation (j+1) u w₀ v = _ := mixedVariation_cons j A C B
  rw [hh,hl] at he
  exact he

theorem local_af (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hu : Cap R u) (hp : Positive R u) (hw : Cap R w₀) (hv : C2 R v) (hr : Robin R v) :
    integralPair R u (mixedHess k u w₀) * integralPair R v (mixedVariation k u w₀ v) ≤
      integralPair R v (mixedHess k u w₀) ^ 2 := by
  obtain ⟨he,h⟩ := signed_pair hR hk hkn hu hp hw hv hr
  rwa [he] at h

theorem local_af_equality (hR : 0 < R) (hn : 0 < n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hu : Cap R u) (hp : Positive R u) (hw : Cap R w₀) (hv : C2 R v) (hr : Robin R v)
    (he : integralPair R u (mixedHess k u w₀) * integralPair R v (mixedVariation k u w₀ v) =
      integralPair R v (mixedHess k u w₀) ^ 2) :
    ∃ (a : ℝ) (L : E n →L[ℝ] ℝ), EqOn v (a • u + ⇑L) (disk n R) := by
  obtain ⟨t,ht,htc,_⟩ := hu.perturb hp hv hr
  have hs := (signed_pair hR hk hkn hu hp hw hv hr).1
  have hm := mixedHess_cont hu.reg hw.reg k
  have hl := variation_cont (by omega) k hu.reg hw.reg hv
  have ha := variation_cont (by omega) k hu.reg hw.reg htc.reg
  have hc (x) (hx : x ∈ disk n R) : mixedVariation k u w₀ (u + t • v) x =
      mixedHess k u w₀ x + t * mixedVariation k u w₀ v x := by
    rw [mixedVariation_add hu.reg hv t hx,mixedVariation_left hk hkn]
  have hh : integralPair R u (mixedVariation k u w₀ u) *
      integralPair R (u + t • v) (mixedVariation k u w₀ (u + t • v)) =
      integralPair R u (mixedVariation k u w₀ (u + t • v)) ^ 2 := by
    rw [mixedVariation_left hk hkn,pair_left_add hu.reg.cont hv.cont ha,
      pair_right_add hu.reg.cont hm hl hc,pair_right_add hv.cont hm hl hc,hs]
    linear_combination t ^ 2 * he
  obtain ⟨a,L,_,hL⟩ := equality_for_caps hR hn hk hu hw htc hh
  refine ⟨(a-1)/t,t⁻¹ • L,fun x hx => ?_⟩
  have h := hL hx
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h
  change v x = (a-1)/t * u x + t⁻¹ * L x
  field_simp
  linarith

theorem variation_scale (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hu : Cap R u) (hv : C2 R v) {a : ℝ} {L : E n →L[ℝ] ℝ}
    (he : EqOn v (a • u + ⇑L) (disk n R)) (hx : x ∈ disk n R) :
    mixedVariation k u w₀ v x = a * mixedHess k u w₀ x := by
  have hh : C2 R (a • u) := fun _ h => contDiffAt_const.smul (hu.reg _ h)
  have hc : C2 R (a • u + ⇑L) := fun _ h => (hh _ h).add L.contDiff.contDiffAt
  rw [mixedVariation,disk_Hess_eq hR hv hc he hx,Hess_add (hh _ hx) L.contDiff.contDiffAt,
    Hess_smul (hu.reg _ hx),linear_hess,add_zero,map_smul,slot_left hk hkn]
  rfl


theorem local_af_iff (hR : 0 < R) (hn : 0 < n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hu : Cap R u) (hp : Positive R u) (hw : Cap R w₀) (hv : C2 R v) (hr : Robin R v) :
    integralPair R u (mixedHess k u w₀) * integralPair R v (mixedVariation k u w₀ v) =
      integralPair R v (mixedHess k u w₀) ^ 2 ↔
      ∃ (a : ℝ) (L : E n →L[ℝ] ℝ), EqOn v (a • u + ⇑L) (disk n R) := by
  refine ⟨local_af_equality hR hn hk hkn hu hp hw hv hr,?_⟩
  rintro ⟨a,L,he⟩
  have hh (g : E n → ℝ) : integralPair R g (mixedVariation k u w₀ v) =
      a * integralPair R g (mixedHess k u w₀) := by
    rw [integralPair,integralPair,← integral_const_mul]
    exact setIntegral_congr_fun (disk_compact n R).measurableSet fun _ hx => by
      rw [variation_scale hR hk hkn hu hv he hx,mul_left_comm]
  have hs := (signed_pair hR hk hkn hu hp hw hv hr).1
  rw [hh] at hs
  rw [hh,← hs]
  ring

theorem kernel_equality (hR : 0 < R) (hn : 0 < n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hu : Cap R u) (hp : Positive R u) (hw : Cap R w₀) (hv : C2 R v) (hr : Robin R v)
    (he : ∀ x ∈ disk n R, mixedVariation k u w₀ v x = 0) :
    ∃ L : E n →L[ℝ] ℝ, EqOn v L (disk n R) := by
  have hz (g : E n → ℝ) : integralPair R g (mixedVariation k u w₀ v) = 0 := by
    have hh : EqOn (fun x => g x * mixedVariation k u w₀ v x) (fun _ => 0) (disk n R) :=
      fun x hx => by simp only [he x hx,mul_zero]
    rw [integralPair,setIntegral_congr_fun (disk_compact n R).measurableSet hh,integral_zero]
  have hs := (signed_pair hR hk hkn hu hp hw hv hr).1
  obtain ⟨a,L,hL⟩ := (local_af_iff hR hn hk hkn hu hp hw hv hr).mp (by
    rw [← hs,hz,hz]; ring)
  have h₀ := zero_mem_disk n hR.le
  have hh := he _ h₀
  rw [variation_scale hR hk hkn hu hv hL h₀] at hh
  have hpos : 0 < mixedHess k u w₀ 0 :=
    md_pos (hu.Hess_posDef h₀) (hw.Hess_posDef h₀) _
  obtain rfl := (mul_eq_zero.mp hh).resolve_right hpos.ne'
  exact ⟨L,by simpa only [zero_smul,zero_add] using hL⟩

end CapillaryCM
