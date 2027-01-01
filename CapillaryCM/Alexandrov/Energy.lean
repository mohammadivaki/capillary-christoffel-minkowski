import CapillaryCM.Alexandrov.Quotient

/-! # The quadratic form after division by a positive Robin function
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.Alexandrov

open CapillaryLp CapillaryLp.DiskSpace

variable {n k m j : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {u v w₀ f : E n → ℝ} {b d g w : E n → ℝ} {A B : E n → DualMat n} {t : ℝ}

def mass (R : ℝ) (g u : E n → ℝ) := integralPair R u (g*u)

theorem mass_eq (_hp : Positive R b) (A : E n → DualMat n) (d u : E n → ℝ) :
    mass R (potential A d b) u = pair R A d ((u/b)*u) b := by
  refine setIntegral_congr_fun (disk_compact n R).measurableSet fun x _ => ?_
  simp only [Pi.mul_apply,potential,Pi.div_apply]
  ring

theorem ordered_integrals (hR : 0 < R) (hu : ContinuousOn u (disk n R))
    (hv : ContinuousOn v (disk n R)) (h : ∀ x ∈ disk n R, u x ≤ v x) :
    (∫ x in disk n R, u x) ≤ ∫ x in disk n R, v x ∧
    ((∫ x in disk n R, u x) = ∫ x in disk n R, v x → EqOn u v (disk n R)) :=
  ⟨setIntegral_mono_on (hu.integrableOn_compact (disk_compact _ _))
    (hv.integrableOn_compact (disk_compact _ _)) (disk_compact n R).measurableSet h,
    fun he => eqOn_of_integral_le hR hu hv h he.ge⟩

theorem Test.multiple_of_gradient (hR : 0 < R) (hu : Test R u) (hb : Test R b)
    (hp : Positive R b) (he : ∀ x ∈ disk n R, gradient (u/b) x = 0) :
    ∃ c : ℝ, EqOn u (c • b) (disk n R) := by
  have hd {z : E n} (hz : z ∈ disk n R) := (hu.quotient hb hp).diff hz
  refine ⟨(u/b) 0,fun x hx => ?_⟩
  have hc : (u/b) x = (u/b) 0 := by
    refine (disk_convex n R).is_const_of_fderivWithin_eq_zero
      (fun z hz => (hd hz).differentiableWithinAt) ?_ hx (zero_mem_disk n hR.le)
    intro z hz
    rw [(hd hz).fderivWithin (disk_unique n hR z hz)]
    exact gradient_eq_zero_iff.mp (he z hz)
  exact (div_eq_iff (hp _ hx).ne').mp hc

theorem Elliptic.energy (h : Elliptic R A d) (hR : 0 < R) (hb : Test R b)
    (hp : Positive R b) (hu : Test R u) :
    pair R A d u u ≤ mass R (potential A d b) u ∧
    (pair R A d u u = mass R (potential A d b) u → ∃ c : ℝ, EqOn u (c • b) (disk n R)) := by
  let v := u/b
  let f (x : E n) := 2 * (u x * op A d u x)
  let g (x : E n) := b x * op A d (v*u) x + (v*u) x * op A d b x
  have hs : Test R (v*u) := hu.square hb hp
  have hc : ContinuousOn f (disk n R) := continuousOn_const.mul (hu.reg.cont.mul (h.cont hu))
  have hd : ContinuousOn (fun x => b x * op A d (v*u) x) (disk n R) := hb.reg.cont.mul (h.cont hs)
  have he : ContinuousOn (fun x => (v*u) x * op A d b x) (disk n R) := hs.reg.cont.mul (h.cont hb)
  have hid (x : E n) (hx : x ∈ disk n R) :
      g x - f x = 2 * b x ^ 2 * A x (CapillaryLp.outer (gradient v x) (gradient v x)) := by
    rw [← op_square (hu.reg _ hx) (hb.reg _ hx) (hu.quotient hb hp _ hx)
      (quotient_mul (hb.reg _ hx).continuousAt (hp _ hx) u)]
    unfold f g v
    ring
  have hz (x : E n) (hx : x ∈ disk n R) : 0 ≤ g x - f x ∧
      (g x - f x = 0 → gradient v x = 0) := by
    rw [hid x hx]
    by_cases h0 : gradient v x = 0
    · simp [h0,CapillaryLp.outer]
    have hn := mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) (pow_pos (hp x hx) 2))
      (h.pos x hx _ h0)
    exact ⟨hn.le,fun h1 => False.elim (hn.ne' h1)⟩
  have hf : (∫ x in disk n R, f x) = 2 * pair R A d u u := integral_const_mul _ _
  have hg : (∫ x in disk n R, g x) = 2 * mass R (potential A d b) u := by
    unfold g
    rw [mass_eq hp,integral_add (hd.integrableOn_compact (disk_compact _ _))
      (he.integrableOn_compact (disk_compact _ _))]
    change pair R A d b (v*u) + pair R A d (v*u) b = _
    rw [h.green hb hs,two_mul]
  obtain ⟨hl,heq⟩ := ordered_integrals (u:=f) (v:=g) hR hc (hd.add he)
    (fun x hx => sub_nonneg.mp (hz x hx).1)
  rw [hf,hg] at hl heq
  refine ⟨by linarith only [hl],fun h1 => hu.multiple_of_gradient hR hb hp (fun x hx => ?_)⟩
  exact (hz _ hx).2 (sub_eq_zero.mpr (heq (by rw [h1]) hx).symm)

end CapillaryCM.Alexandrov
