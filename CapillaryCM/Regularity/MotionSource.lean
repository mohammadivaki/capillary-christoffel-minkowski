import CapillaryCM.Regularity.MotionCoefficients

/-! # The equation of the tangential difference quotient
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
variable {c d m : E n → ℝ} {Φ : ℝ → E n → E n} {V : E n → E n}
    {ι : Type} {T : ι → ℝ}

theorem linearization_trace (hkn : k ≤ n) (hu : ContDiffAt ℝ 2 u x)
    (hv : ContDiffAt ℝ 2 (u ∘ Φ t) x) :
    linearization k c d u Φ t x (Hess (sec Φ u t) x) =
      t⁻¹ * (md k (curvature c d (u ∘ Φ t) x) 1 - md k (curvature c d u x) 1) := by
  let L := secant k (curvature c d (u ∘ Φ t) x) (curvature c d u x)
  rw [← secant_sub hkn,sec,Hess_smul (u:=u ∘ Φ t - u) (hv.sub hu),Hess_sub hv hu]
  change c x * L (t⁻¹ • (Hess (u ∘ Φ t) x - Hess u x)) =
    t⁻¹ * L (curvature c d (u ∘ Φ t) x - curvature c d u x)
  simp only [curvature,map_add,map_smul,map_sub,smul_eq_mul]
  ring

theorem transport_trace (hkn : k ≤ n) (c d u : E n → ℝ)
    (Φ : ℝ → E n → E n) (t : ℝ) (x : E n) :
    t⁻¹ * (md k (curvature c d (u ∘ Φ t) x) 1 - md k (curvature c d u (Φ t x)) 1) =
      (c x * transport k c d u Φ t x (matOf n (motionError Φ u t x)) -
        t⁻¹ * (c (Φ t x)-c x) * transport k c d u Φ t x (Hess u (Φ t x))) -
        t⁻¹ * (d (Φ t x)-d x) * transport k c d u Φ t x 1 := by
  let L := transport k c d u Φ t x
  rw [← secant_sub hkn,motionError,map_smul,map_sub (matOf n),matOf_Hess,matOf_Hess]
  change t⁻¹ * L (curvature c d (u ∘ Φ t) x - curvature c d u (Φ t x)) =
    (c x * L (t⁻¹ • (Hess (u ∘ Φ t) x - Hess u (Φ t x))) -
      t⁻¹ * (c (Φ t x)-c x) * L (Hess u (Φ t x))) - t⁻¹ * (d (Φ t x)-d x) * L 1
  simp only [curvature,map_add,map_smul,map_sub,smul_eq_mul]
  ring

theorem Equation.trace (e : Equation R k c d m u) (h : Moves R r Φ V)
    (ht : t ∈ Icc 0 r) (hx : x ∈ disk n R) :
    linearization k c d u Φ t x (Hess (sec Φ u t) x) =
      t⁻¹ * (m (Φ t x)-m x) +
      ((c x * transport k c d u Φ t x (matOf n (motionError Φ u t x)) -
        t⁻¹ * (c (Φ t x)-c x) * transport k c d u Φ t x (Hess u (Φ t x))) -
        t⁻¹ * (d (Φ t x)-d x) * transport k c d u Φ t x 1) := by
  rw [linearization_trace e.high (e.reg x hx) (h.compose e.reg ht x hx),
    ← transport_trace e.high,e.eq _ hx,e.eq _ (h.maps _ ht hx)]
  ring

theorem Equation.source (e : Equation R k c d m u) (h : Moves R r Φ V)
    (hr : RangeCondition R α) (ht : ∀ i, T i ∈ Ioc 0 r) (hf : Regular R α 2 u)
    (hc : Regular R α 1 c) (hd : Regular R α 1 d) (hm : Regular R α 1 m) :
    Uniform α (principalTrace (fun i => linearization k c d u Φ (T i))
      (fun i => sec Φ u (T i))) (disk n R) := by
  have ht' (i) := Ioc_subset_Icc_self (ht i)
  have hl := uniform_slice hr.low ht'
    (transport_holds (k:=k) h hr e.reg hf hc.holds hd.holds)
  have h₁ := hc.holds.uniform (ι:=ι) hr.low (disk_compact _ _)
  have h₂ := (h.error_bound hr ht e.reg hf).linear (matOf n)
  have h₃ := ((hf.hess hr.pos e.reg).holds.clm (matOf n)).congr
    (g:=Hess u) (fun _ _ => matOf_Hess u _)
  have h₄ := uniform_slice hr.low ht' (h.pre h₃)
  have hp := h₁.mul (Uniform.ap (X:=Mat n) (Y:=ℝ) hl h₂)
  have hq := (hc.quotient hr ht h).mul (Uniform.ap (X:=Mat n) (Y:=ℝ) hl h₄)
  have hs := (hd.quotient hr ht h).mul (Uniform.eval (X:=Mat n) (Y:=ℝ) hl 1)
  refine ((hm.quotient hr ht h).add ((hp.sub hq).sub hs)).congr ?_
  intro i x hx
  simp only [DiskSpace.quotient,Function.comp_apply,h.zero,id_eq,smul_eq_mul]
  exact (e.trace h (ht' i) hx).symm

theorem Equation.direction (e : Equation R k c d m u)
    (hr : RangeCondition R α) (hf : Regular R α 2 u)
    (hc : Regular R α 1 c) (hd : Regular R α 1 d) (hm : Regular R α 1 m) (a : E n) :
    Regular R α 2 (fun x => fderiv ℝ u x (dir R a x)) := by
  obtain ⟨r,h⟩ := dir_moves hr.pos a
  obtain ⟨s,hs,hS⟩ := e.common (ι:=ℕ) h hr hf hc.holds hd.holds
  obtain ⟨T,ht,hl⟩ := secant_sequence hs.1
  have ht' (i) : T i ∈ Ioc 0 r := ⟨(ht i).1,(ht i).2.trans hs.2⟩
  have hu (i) := h.sec_c2 e.reg (Ioc_subset_Icc_self (ht' i))
  have he (i) := h.sec_robin e.reg e.robin (Ioc_subset_Icc_self (ht' i))
  have hv := h.sec_uniform hr ht' e.reg hf
  have hg := h.sec_gradient hr ht' e.reg hf
  have hn : 0 < n := e.low.trans e.high
  have hh := (hS ht).schauder hn hr.pos hr.low hr.high hu he hv hg (e.source h hr ht' hf hc hd hm)
  exact uniform_closed_two hr.low hu hv hg hh (fun _ hx => h.limit hl e.reg hx)

end CapillaryCM.Regularity
