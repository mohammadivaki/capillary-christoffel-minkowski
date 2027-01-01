import CapillaryCM.Regularity.Field

/-! # A second differentiation and the fourth derivatives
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

theorem Equation.four (e : Equation R k c d m u) (hr : RangeCondition R α)
    (hc : C2 R c) (hd : C2 R d) (hm : C2 R m) (hu : C3 R u)
    (hC : Regular R α 2 c) (hD : Regular R α 2 d) (hM : Regular R α 2 m)
    (hf : Regular R α 3 u) : Regular R α 4 u := by
  have hn : 0 < n := e.low.trans e.high
  have hp := e.part hr hC.down hD.down hf
  have hg := regular_curvature hr hC.down hD.down e.reg hf
  have hs := regular_symbol hr hC.down hg k
  apply e.up hr hC hD hM hf
  intro a
  have hv := dir_tangent R a
  have ht := e.direction hr hf.down hC.down hD.down hM.down a
  apply linear_three hr hn hp hs _ (hv.robin hr.pos e.reg e.robin) ht
    (e.field hr hc hd hm hu hC hD hM hf hv.reg)
  intro x hx
  exact ((hu x hx).fderiv_right (m:=2) (by norm_num)).clm_apply ((hv.reg _ hx).of_le (by simp))

theorem regular_height {j : ℕ} (hr : RangeCondition R α) (hu : C2 R u)
    (hf : Regular R α (j+2) u) : Regular R α (j+1) (height u) := by
  have hi := regular_smooth (n:=n) (R:=R) (f:=id) hr.high.le (fun _ _ => contDiffAt_id) (j+1)
  exact hf.down.sub ((hf.grad hr.pos hu).ap hi hr.low)

theorem c1_height (hu : ContDiffAt ℝ 2 u x) : ContDiffAt ℝ 1 (height u) x :=
  (hu.of_le (by norm_num)).sub ((hu.fderiv_right (by norm_num)).clm_apply contDiffAt_id)

theorem c2_height (hu : ContDiffAt ℝ 3 u x) : ContDiffAt ℝ 2 (height u) x :=
  (hu.of_le (by norm_num)).sub ((hu.fderiv_right (by norm_num)).clm_apply contDiffAt_id)

theorem c3_regular (ha : α ≤ 1) (hu : C3 R u) : Regular R α 2 u :=
  Regular.of_hess (m:=0) ha hu.c2
    (holds_c1 ha (disk_compact _ _) fun _ hx => cd3_D2 (hu _ hx))

theorem Equation.congr (e : Equation R k c (height u) m u)
    (hv : C2 R v) (he : EqOn v u (disk n R)) :
    Equation R k c (height v) m v := by
  have hh (x) (hx : x ∈ disk n R) : curvature c (height v) v x = curvature c (height u) u x := by
    rw [curvature,curvature,disk_Hess_eq e.pos hv e.reg he hx,height,height,he hx,
      disk_deriv_eq e.pos hx (hv.diff hx) (e.reg.diff hx) he]
  refine ⟨e.low,e.high,e.pos,hv,?_,e.coeff,fun x hx => ?_,e.rhs,fun x hx => ?_⟩
  · intro x hx
    have hm := mem_disk.mpr hx.le
    rw [disk_deriv_eq e.pos hm (hv.diff hm) (e.reg.diff hm) he,he hm,e.robin x hx]
  · rw [hh x hx]
    exact e.semidef x hx
  rw [hh x hx,e.eq x hx]

theorem c2_regular (ha : α ≤ 1) (hu : C2 R u) : Regular R α 1 u :=
  ⟨holds_c1 ha (disk_compact _ _) (fun _ hx => (hu _ hx).of_le (by norm_num)),fderiv ℝ u,
    holds_c1 ha (disk_compact _ _) (fun _ hx => (hu _ hx).fderiv_right (by norm_num)),
    fun _ hx => (hu.diff hx).hasFDerivAt.hasFDerivWithinAt⟩

theorem Equation.cubic (e : Equation R k c (height u) m u) (hc : C2 R c) (hm : C2 R m) :
    Regular R (exponent n) 3 u := by
  have hr := e.range
  have hf := e.holder (c2_regular le_rfl hc).holds
    (holds_c1 le_rfl (disk_compact _ _) fun _ hx => c1_height (e.reg _ hx))
    (c2_regular le_rfl hm).holds
  exact e.three hr (c2_regular hr.high.le hc) (regular_height (j:=0) hr e.reg hf)
    (c2_regular hr.high.le hm) hf

theorem Equation.upgrade (e : Equation R k c (height u) m u) (hc : C3 R c) (hm : C3 R m) :
    ∃ v, ContDiff ℝ 4 v ∧ EqOn v u (disk n R) := by
  have hr := e.range
  have hC := c3_regular hr.high.le hc
  have hM := c3_regular hr.high.le hm
  have hg := e.cubic hc.c2 hm.c2
  obtain ⟨v,hv,he,hv'⟩ := hg.extension hr.pos hr.low
  have hv₃ : C3 R v := fun _ _ => by simpa using hv.contDiffAt
  have hd : C2 R (height v) := fun _ hx => c2_height (hv₃ _ hx)
  have hh := (e.congr hv₃.c2 he).four hr hc.c2 hd hm.c2 hv₃ hC
    (regular_height (j:=1) hr hv₃.c2 hv') hM hv'
  obtain ⟨w,hw,hw',_⟩ := hh.extension hr.pos hr.low
  exact ⟨w,by simpa using hw,hw'.trans he⟩

end CapillaryCM.Regularity
