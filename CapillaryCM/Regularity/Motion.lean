import CapillaryCM.Regularity.Equation

/-! # Changes of variables preserving the rim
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

abbrev PullFields (n : ℕ) := (Bil n × (E n →L[ℝ] ℝ)) ×
  (E n →L[ℝ] E n) × (E n →L[ℝ] E n →L[ℝ] E n)

def pull (p : PullFields n) : Bil n :=
  (((ContinuousLinearMap.compL ℝ (E n) (E n) ℝ).flip p.2.1).comp (p.1.1.comp p.2.1)) +
  ((ContinuousLinearMap.compL ℝ (E n) (E n) ℝ p.1.2).comp p.2.2)

theorem pull_smooth (n : ℕ) : ContDiff ℝ 1 (pull (n:=n)) := by
  let L := ContinuousLinearMap.compL ℝ (E n) (E n) ℝ
  exact ((L.flip.contDiff.comp contDiff_snd.fst).clm_comp
    (contDiff_fst.fst.clm_comp contDiff_snd.fst)).add
    ((L.contDiff.comp contDiff_fst.snd).clm_comp contDiff_snd.snd)

theorem pull_holds (h : Moves R r Φ V) (hr : RangeCondition R α)
    (hu : C2 R u) (hf : Regular R α 2 u) :
    Holds α (Function.uncurry (fun t => Hess (u ∘ Φ t))) (Icc 0 r ×ˢ disk n R) := by
  have hh := h.pre (hf.hess hr.pos hu).holds
  have hg := h.pre (hf.grad hr.pos hu).holds
  have hp := h.isJoint.spatial.holder hr.high.le
  have hq := h.isJoint.spatial.spatial.holder hr.high.le
  have he := ((hh.prod hg).prod (hp.prod hq)).comp (g:=pull) hr.low
    (isCompact_Icc.prod (disk_compact _ _)) (fun _ _ => (pull_smooth n).contDiffAt)
  refine (he.clm (matOf n)).congr ?_
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  ext i j
  exact (D2_comp (hu _ (h.maps t ht hx)) ((h.smooth ht x hx).of_le (by simp))
    (e i) (e j)).symm

theorem fixed_holds {X : Type} [NormedAddCommGroup X] {g : E n → X}
    (h : Holds α g (disk n R)) (r : ℝ) :
    Holds α (Function.uncurry (fun _ : ℝ => g)) (Icc 0 r ×ˢ disk n R) :=
  h.pre LipschitzWith.prod_snd.lipschitzOnWith (fun _ hx => hx.2)

theorem curvature_holds {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : Set X} {c d : X → ℝ} {H : X → Mat n} (hs : IsCompact s) (hα : 0 < α)
    (hc : Holds α c s) (hd : Holds α d s) (hh : Holds α H s) :
    Holds α (fun x => c x • H x + d x • (1:Mat n)) s :=
  ((hc.prod hd).prod hh).comp (g:=fun p => p.1.1 • p.2 + p.1.2 • (1:Mat n)) hα hs
    (fun _ _ => (contDiffAt_fst.fst.smul contDiffAt_snd).add
      (contDiffAt_fst.snd.smul contDiffAt_const))

theorem motion_curvature (h : Moves R r Φ V) (hr : RangeCondition R α)
    (hu : C2 R u) (hf : Regular R α 2 u)
    (hc : Holds α c (disk n R)) (hd : Holds α d (disk n R)) :
    Holds α (Function.uncurry (fun t => curvature c d (u ∘ Φ t))) (Icc 0 r ×ˢ disk n R) :=
  curvature_holds (isCompact_Icc.prod (disk_compact _ _)) hr.low
    (fixed_holds hc r) (fixed_holds hd r) (pull_holds h hr hu hf)

theorem fixed_curvature (hr : RangeCondition R α) (hu : C2 R u) (hf : Regular R α 2 u)
    (hc : Holds α c (disk n R)) (hd : Holds α d (disk n R)) :
    Holds α (curvature c d u) (disk n R) :=
  curvature_holds (disk_compact _ _) hr.low hc hd
    (((hf.hess hr.pos hu).holds.clm (matOf n)).congr (fun _ _ => matOf_Hess u _))

end CapillaryCM.Regularity
