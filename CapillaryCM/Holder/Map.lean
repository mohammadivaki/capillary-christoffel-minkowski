import CapillaryCM.Holder.Product
import CapillaryCM.Holder.Principal

/-! # The curvature map in Hölder spaces

The proof follows CapillaryLp.HolderHessian and CapillaryLp.HolderSigma
on the full space. The second argument is a fixed C^{m+2,α} function.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.Holder

open CapillaryLp CapillaryLp.DiskSpace

variable {n k m j : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {u v w₀ f : E n → ℝ} {a b : E n} {A : E n → DualMat n}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {ι : Type}
    {M : HolderModel n R α (m+2) ℝ} {N : HolderModel n R α m ℝ}
    {F G : X → E n → ℝ}

open Matrix

def hessian (M : HolderModel n R α (m+2) ℝ) (v : M.Carrier) (x : E n) :=
  matOf n (raw (M.snd v) x)

theorem hessian_eq (hR : 0 < R) (z : M.Carrier)
    (he : EqOn (raw (M.store z)) u (disk n R)) (hu : C2 R u) :
    EqOn (hessian M z) (Hess u) (disk n R) := by
  have hg : EqOn (raw (M.fst z)) (fderiv ℝ u) (disk n R) := fun _ hx =>
    (disk_unique n hR _ hx).eq (M.has (by omega) _ _ hx)
      ((hu.diff hx).hasFDerivAt.hasFDerivWithinAt.congr he (he hx))
  intro x hx
  have hh : raw (M.snd z) x = D2 u x := (disk_unique n hR _ hx).eq (M.hasD (by omega) _ _ hx)
    ((hu.diffD hx).hasFDerivAt.hasFDerivWithinAt.congr hg (hg hx))
  rw [hessian,hh,matOf_Hess]

theorem representative (hr : RangeCondition R α) (z : M.Carrier) :
    ∃ u, C2 R u ∧ Regular R α (m+2) u ∧ EqOn (raw (M.store z)) u (disk n R) := by
  obtain ⟨u,hu,he,hf⟩ := (M.reg z).extension hr.pos hr.low
  exact ⟨u,fun x _ => hu.contDiffAt.of_le (by exact_mod_cast (show 2 ≤ m + 2 by omega)),hf,he.symm⟩

namespace Field

theorem entry (M : HolderModel n R α (m+2) ℝ) (N : HolderModel n R α m ℝ)
    (hr : RangeCondition R α) (i j : Fin n) : Field N (fun z x => hessian M z x i j) := by
  let P (p : disk n R) := pairOf (e i) (e j) ∘L HolderSpace.evalCLM p ∘L M.snd
  have he (z : M.Carrier) (p : disk n R) : P p z = hessian M z p i j := by
    simp [P,hessian]
    rfl
  have hh (z : M.Carrier) : ∃! v, ∀ p : disk n R, P p z = eval N p v := by
    obtain ⟨u,hc,hu,heq⟩ := representative hr z
    have hu' : Regular R α m (fun x => Hess u x i j) :=
      (((hu.hess hr.pos hc).eval (e i)).eval (e j)).congr fun x _ => (Hess_apply _ _ _ _).symm
    obtain ⟨v,hv⟩ := N.represent hr.low _ hu'
    have h (p : disk n R) : P p z = eval N p v := by
      rw [he,hessian_eq hr.pos z heq hc p.2,eval_eq,hv p.2]
    exact ⟨v,h,fun u hu => ext hr.pos fun p => (hu p).symm.trans (h p)⟩
  obtain ⟨L,hL⟩ := relation_map P (eval N) hh
  exact ⟨L,L.contDiff,fun z p => (hL z p).symm.trans (he z p)⟩

theorem discriminant (hr : RangeCondition R α) {A : X → E n → Fin n → Mat n}
    (hA : ∀ l i j : Fin n, Field N (fun z x => A z x l i j)) :
    Field N (fun z x => mixedDiscriminant (A z x)) := by
  simp only [mixedDiscriminant_eq_sum_perm]
  refine (const hr _).mul (sum hr _ (fun τ => sum hr _ (fun σ => ?_))) hr
  exact (const hr _).mul (prod hr _ (fun i => hA (τ i) (σ i) i)) hr

theorem mixed (M : HolderModel n R α (m+2) ℝ) (N : HolderModel n R α m ℝ)
    (hr : RangeCondition R α) (hw : C2 R w₀) (hg : Regular R α (m+2) w₀) (k : ℕ) :
    Field N (fun z x => md k (hessian M z x) (Hess w₀ x)) := by
  apply discriminant hr (A:=fun z x => copies n k (hessian M z x) (Hess w₀ x))
  intro l i j
  by_cases h : l.val < k
  · simpa only [copies,h,ite_true] using entry M N hr i j
  simp only [copies,h,ite_false]
  exact fixed hr ((((hg.hess hr.pos hw).eval (e i)).eval (e j)).congr
    fun _ _ => (Hess_apply _ _ _ _).symm)

end Field

end CapillaryCM.Holder
