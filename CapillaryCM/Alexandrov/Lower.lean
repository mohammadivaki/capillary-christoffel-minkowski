import CapillaryCM.Alexandrov.Evaluation

/-! # Compactness of the terms of order at most one
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.Alexandrov

open CapillaryLp CapillaryLp.DiskSpace

variable {n k m j : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {u v w₀ f : E n → ℝ} {b d g w : E n → ℝ} {A B : E n → DualMat n} {t : ℝ}

open CapillaryLp.FullDisk

variable {T D : FullDisk.Lin n R α} {L : Low n R α}

def orderOne (A : E n → DualMat n) (d b u : E n → ℝ) (x : E n) :=
  d x * height u x - potential A d b x * u x - u 0 * b x

theorem Elliptic.potential_reg (h : Elliptic R A d) (hb : C3 R b) (hp : Positive R b)
    (hx : x ∈ disk n R) : ContDiffAt ℝ 1 (potential A d b) x := by
  have hh : ContDiffAt ℝ 1 (height b) x := (point_reg (hb.c2 _ hx)).snd
  exact (((h.reg _ hx).clm_apply (cd3_Hess (hb _ hx))).add ((h.lower _ hx).mul hh)).div
    ((hb x hx).of_le (by norm_num)) (hp x hx).ne'

theorem Elliptic.order_one (h : Elliptic R A d) (hR : 0 < R) (hα : 0 < α) (ha : α ≤ 1)
    (hb : C3 R b) (hp : Positive R b) :
    ∃ L : Low n R α, ∀ u, ∀ p : disk n R, (L u).val p = orderOne A d b (FullDisk.lift u) p := by
  let V (p : disk n R) := ContinuousLinearMap.fst ℝ ℝ (Form n × Bil n) ∘L jetEval 0 p
  let G (p : disk n R) := (ContinuousLinearMap.apply ℝ ℝ (p:E n)) ∘L
    ContinuousLinearMap.fst ℝ (Form n) (Bil n) ∘L
    ContinuousLinearMap.snd ℝ ℝ (Form n × Bil n) ∘L jetEval 0 p
  let p₀ : disk n R := ⟨0,zero_mem_disk n hR.le⟩
  let F (p : disk n R) := d p • (V p - G p) - potential A d b p • V p - b p • V p₀
  have he (u : Source n R 0) (p : disk n R) :
      F p u = orderOne A d b (FullDisk.lift u) p := by
    change d p * ((jetEval 0 p u).1 - (jetEval 0 p u).2.1 p) -
      potential A d b p * (jetEval 0 p u).1 - b p * (jetEval 0 p₀ u).1 = _
    rw [jetEval_eq hR,jetEval_eq hR,orderOne,height,mul_comm (b p)]
  have hh (u : Source n R 0) : Holds α (orderOne A d b (FullDisk.lift u)) (disk n R) := by
    refine holds_c1 ha (disk_compact _ _) (fun x hx => ?_)
    have hu := FullDisk.lift_c2 hR u x hx
    have hc : ContDiffAt ℝ 1 (height (FullDisk.lift u)) x := (point_reg hu).snd
    exact (((h.lower x hx).mul hc).sub ((h.potential_reg hb hp hx).mul
      (hu.of_le (by norm_num)))).sub (contDiffAt_const.mul ((hb x hx).of_le (by norm_num)))
  simp_rw [← he]
  exact data_linear F fun u => by simp_rw [he]; exact into_data hα (hh u)

def Acts (D : FullDisk.Lin n R α) (A : E n → DualMat n) (d b : E n → ℝ) :=
  ∀ u, ∀ p : disk n R, (D u).val p = shifted A d b (FullDisk.lift u) p

theorem acts_add (hα : 0 < α) (hT : FullDisk.Represents T A 0)
    (hL : ∀ u, ∀ p : disk n R, (L u).val p = orderOne A d b (FullDisk.lift u) p) :
    Acts (T + L ∘L FullDisk.inclusion hα.le) A d b := by
  intro u p
  change (T u).val p + (L (FullDisk.inclusion hα.le u)).val p = _
  rw [← raw_coe,hT.equation _ _ p.2,hL,FullDisk.lift_inclusion,Pi.zero_apply,
    zero_mul,sub_zero,orderOne,shifted,op]
  ring

theorem Acts.inj (hD : Acts D A d b) (h : Elliptic R A d) (hR : 0 < R)
    (hb : Test R b) (hp : Positive R b) : Function.Injective D := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  apply FullDisk.solution_ext hR
  rw [map_zero]
  refine h.injective hR hb hp ⟨FullDisk.lift_c2 hR _,FullDisk.lift_robin hR _⟩ (fun x hx => ?_)
  exact (hD u ⟨x,hx⟩).symm.trans (congrArg (fun y : Data n R α => y.val ⟨x,hx⟩) hu)

end CapillaryCM.Alexandrov
