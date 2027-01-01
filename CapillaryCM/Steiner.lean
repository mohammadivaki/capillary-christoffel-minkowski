import CapillaryCM.Moments

/-! # The horizontal normalization used in §§4 and 5 -/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


def Steiner (R : ℝ) (u : E n → ℝ) : Prop := MomentCondition R (support u)

def momentWeight (x : E n) := (Hess w x).det / w x

theorem momentWeight_cont (n : ℕ) (R : ℝ) :
    ContinuousOn (momentWeight (n:=n)) (disk n R) :=
  (det_w_cont n R).div w_smooth.continuous.continuousOn (fun x _ => (w_pos x).ne')

theorem steiner_iff (R : ℝ) (u : E n → ℝ) :
    Steiner R u ↔ Balanced R (fun x => momentWeight x * u x) := by
  have he : (fun x => (Hess w x).det * support u x) = fun x => momentWeight x * u x := by
    funext x
    rw [support,momentWeight,div_mul_eq_mul_div,← mul_div_assoc]
  rw [Steiner,MomentCondition,he]

theorem Steiner.congr (hu : Steiner R u) (he : EqOn u v (disk n R)) : Steiner R v :=
  MomentCondition.congr hu (fun x hx => by rw [support,support,he hx])

theorem Steiner.smul (hu : Steiner R u) (t : ℝ) : Steiner R (t • u) := by
  rw [steiner_iff] at hu ⊢
  exact (hu.smul t).congr (fun _ _ => mul_left_comm _ _ _)

theorem Steiner.add (hu : Steiner R u) (hv : Steiner R v) (hc : ContinuousOn u (disk n R))
    (hd : ContinuousOn v (disk n R)) : Steiner R (u+v) := by
  rw [steiner_iff] at hu hv ⊢
  exact (hu.add hv ((momentWeight_cont _ _).mul hc) ((momentWeight_cont _ _).mul hd)).congr
    (fun _ _ => (mul_add _ _ _).symm)

theorem Steiner.sub (hu : Steiner R u) (hv : Steiner R v) (hc : ContinuousOn u (disk n R))
    (hd : ContinuousOn v (disk n R)) : Steiner R (u-v) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hu.add (hv.smul (-1)) hc (continuousOn_const.smul hd)

theorem Steiner.linear_zero (hR : 0 < R) (hu : Steiner R u) (L : E n →L[ℝ] ℝ)
    (he : EqOn u L (disk n R)) : EqOn u 0 (disk n R) := by
  have hh := ((steiner_iff R L).mp (hu.congr he)) L
  have hc : ContinuousOn (⇑L) (disk n R) := L.continuous.continuousOn
  have hp (x : E n) : 0 < momentWeight x := div_pos (Hess_w_pos x).det_pos (w_pos x)
  have he' := eqOn_of_integral_le (u:=fun _ => 0) (v:=fun x => L x * (momentWeight x * L x))
    hR continuousOn_const (hc.mul ((momentWeight_cont _ _).mul hc))
    (fun x _ => by rw [mul_left_comm]; exact mul_nonneg (hp x).le (mul_self_nonneg _))
    (by rw [integral_zero]; exact hh.le)
  intro x hx
  have h : L x * (momentWeight x * L x) = 0 := (he' hx).symm
  rw [mul_left_comm] at h
  exact (he hx).trans (mul_self_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (hp x).ne'))

theorem steiner_exists (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) :
    ∃ L : E n →L[ℝ] ℝ, Positive R (u-⇑L) ∧ Steiner R (u-⇑L) := by
  obtain ⟨z,hz,_⟩ := center_strict hn hR hu Center.square_derivative
  exact ⟨innerSL ℝ z,(centered_iff _ _ _ _).mp hz⟩

theorem steiner_positive (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (hs : Steiner R u) :
    Positive R u := by
  obtain ⟨L,hp,hm⟩ := steiner_exists hn hR hu
  have hz := (hs.sub hm hu.reg.cont (hu.sub_linear _).reg.cont).linear_zero hR L
    (fun x _ => sub_sub_cancel _ _)
  intro x hx
  have he : u x - (u x - L x) = 0 := hz hx
  exact (hp x hx).trans_eq (sub_eq_zero.mp he).symm

theorem steiner_even (hh : EvenOn R u) : Steiner R u :=
  moment_even fun x hx => by rw [support,support,w_neg,hh _ hx]

theorem steiner_variation (hn : 0 < n) (hR : 0 < R) (hu : Cap R u)
    (hp : Positive R u) (hs : Steiner R u) (hv : C2 R v) (hr : Robin R v) :
    ∃ L : E n →L[ℝ] ℝ, Steiner R (v-⇑L) := by
  obtain ⟨t,ht,hc,_⟩ := hu.perturb hp hv hr
  obtain ⟨L,_,hm⟩ := steiner_exists hn hR hc
  refine ⟨t⁻¹ • L,?_⟩
  apply ((hm.sub hs (hc.sub_linear _).reg.cont hu.reg.cont).smul t⁻¹).congr
  intro x _
  change t⁻¹ * (u x + t * v x - L x - u x) = v x - t⁻¹ * L x
  field_simp
  ring

end CapillaryCM
