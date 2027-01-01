import CapillaryCM.Regularity.Three
import CapillaryLp.ClosedCommutator

/-! # Linear regularity with once differentiable coefficients

Adapted from CapillaryLp.MotionSource, CapillaryLp.TangentHolder and
CapillaryLp.ClosedRecovery. A first derivative in the Hölder class suffices for
the quotient estimate on the coefficients.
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

theorem linear_source (h : Moves R r Φ V) (hr : RangeCondition R α) (ht : ∀ i, T i ∈ Ioc 0 r)
    (hu : C2 R u) (hf : Regular R α 2 u) (ha : Regular R α 1 F)
    (hs : Regular R α 1 (linearOp F u)) :
    Uniform α (principalTrace (fun _ => F) (fun i => sec Φ u (T i))) (disk n R) := by
  have h₁ := hs.quotient hr ht h
  have h₂ := @Regular.quotient ι n R α (DualMat n) _ _ F r T Φ V
    (inferInstanceAs (CompleteSpace (DualMat n))) ha hr ht h
  have hh := ((hf.hess hr.pos hu).holds.clm (matOf n)).congr
    (g:=Hess u) (fun _ _ => matOf_Hess u _)
  have hc := uniform_slice hr.low (fun i => Ioc_subset_Icc_self (ht i)) (h.pre hh)
  have h₃ := Uniform.ap (X:=Mat n) (Y:=ℝ) h₂ hc
  have hb := ha.holds.uniform (ι:=ι) hr.low (disk_compact _ _)
  have he := (h.error_bound hr ht hu hf).linear (matOf n)
  have h₄ := Uniform.ap (X:=Mat n) (Y:=ℝ) hb he
  refine ((h₁.sub h₃).add h₄).congr ?_
  intro i x hx
  have hh' := h.error_eq hu (Ioc_subset_Icc_self (ht i)) hx F
  simp only [DiskSpace.quotient,Function.comp_apply,h.zero,id_eq,smul_eq_mul]
  exact hh'.symm

theorem linear_tangential (h : Moves R r Φ V) (hr : RangeCondition R α)
    (hn : 0 < n) (ha : PrincipalPart R α F) (hs : Regular R α 1 F)
    (hu : C2 R u) (hb : Robin R u) (hf : Regular R α 2 u)
    (hg : Regular R α 1 (linearOp F u)) :
    Regular R α 2 (fun x => fderiv ℝ u x (V x)) := by
  obtain ⟨T,ht,hl⟩ := secant_sequence h.pos
  have hc (i) := h.sec_c2 hu (Ioc_subset_Icc_self (ht i))
  have he (i) := h.sec_robin hu hb (Ioc_subset_Icc_self (ht i))
  have hv := h.sec_uniform hr ht hu hf
  have hd := h.sec_gradient hr ht hu hf
  have hh := (ha.common hr.low).schauder hn hr.pos hr.low hr.high hc he hv hd
    (linear_source h hr ht hu hf hs hg)
  exact uniform_closed_two hr.low hc hv hd hh (fun _ hx => h.limit hl hu hx)

theorem linear_radial (hr : RangeCondition R α) (ha : PrincipalPart R α F)
    (hs : Regular R α 1 F) (ht : Regular R α 1 (fun x => residue R x (D2 u x)))
    (hg : Regular R α 1 (linearOp F u)) : Regular R α 1 (fun x => D2 u x x x) := by
  have hh := Regular.ap (X:=Mat n) (Y:=ℝ) hs
    (ht.linear (matOf n)) hr.low
  have hi := regular_smooth (n:=n) (R:=R) (f:=id) hr.high.le (fun _ _ => contDiffAt_id) 1
  have hc := (((stretch_reg hr n 1).mul hg hr.low).sub hh).add ((ht.ap hi hr.low).ap hi hr.low)
  have he (x) (hx : x ∈ disk n R) := (normalCoeff_pos hr.pos hx (ha.pos x hx)).ne'
  refine (hc.div (regular_coefficient hr hs) hr.low he).congr ?_
  intro x hx
  simp only [id_eq]
  rw [div_eq_iff (he x hx),mul_comm (D2 u x x x),normalCoeff_mul,matOf_Hess]
  rfl

theorem linear_three (hr : RangeCondition R α) (hn : 0 < n) (ha : PrincipalPart R α F)
    (hs : Regular R α 1 F) (hu : C2 R u) (hb : Robin R u) (hf : Regular R α 2 u)
    (hg : Regular R α 1 (linearOp F u)) : Regular R α 3 u := by
  have ht (a : E n) : Regular R α 2 (fun x => fderiv ℝ u x (dir R a x)) := by
    obtain ⟨_,h⟩ := dir_moves hr.pos a
    exact linear_tangential h hr hn ha hs hu hb hf hg
  have hh := residue_reg hr hu hf ht
  exact recover_regular hr hu hh (linear_radial hr ha hs hh hg)

end CapillaryCM.Regularity
