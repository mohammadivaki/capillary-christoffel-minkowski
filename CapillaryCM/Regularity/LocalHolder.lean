import CapillaryCM.Regularity.Differences

/-! # Hölder continuity of the Hessian from the two-point equation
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

variable {P : E n × E n → DualMat n}

/-- The linearization between the values at x and y. Positivity on
the diagonal suffices since the interior estimate is local. -/
structure PairEstimate (R : ℝ) (u : E n → ℝ) (P : E n × E n → DualMat n) : Prop where
  regular : ContDiff ℝ 2 u
  cont : ContinuousOn P (disk n (2*R) ×ˢ disk n (2*R))
  pos : ∀ x ∈ disk n R, Elliptic (P (x,x))
  bounded : ∃ B : ℝ, ∀ x ∈ disk n (2*R), ∀ y ∈ disk n (2*R),
    |P (x,y) (Hess u y - Hess u x)| ≤ B * dist y x

theorem near_disk (hz : z ∈ disk n R) (hr : 2*r ≤ R) (hx : x ∈ ball z (2*r)) :
    x ∈ disk n (2*R) := by
  rw [disk,mem_closedBall]
  exact (dist_triangle x z 0).trans (by linarith [mem_ball.mp hx,mem_closedBall.mp hz])

theorem small_shift (hx : x ∈ ball z r) (ht : t ∈ Ioo (0:ℝ) r) (hb : ‖b‖ = 1) :
    x + t • b ∈ ball z (2*r) := by
  have hh : dist (x+t • b) x = t := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,hb,mul_one,Real.norm_of_nonneg ht.1.le]
  exact mem_ball.mpr ((dist_triangle _ x _).trans_lt (by linarith [mem_ball.mp hx,ht.2]))

theorem PairEstimate.local_holder (h : PairEstimate R u P) (hn : 0 < n) (hR : 0 < R)
    (hz : z ∈ disk n R) :
    ∃ r > (0:ℝ), Holds (exponent n) (D2 u) (closedBall z r) := by
  obtain ⟨ε,hε,he⟩ := first_estimate hn (h.pos _ hz)
  have hc := (principal n).continuous.comp_continuousOn h.cont
  have hz' : z ∈ disk n (2*R) := mem_disk.mpr ((mem_disk.mp hz).trans (by linarith))
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousWithinAt_iff.mp
    (hc (z,z) ⟨hz',hz'⟩) ε hε
  let r := min R δ / 2
  have hr : 0 < r := by unfold r; positivity
  have hr' : 2*r ≤ R := by unfold r; linarith [min_le_left R δ]
  have hr'' : 2*r ≤ δ := by unfold r; linarith [min_le_right R δ]
  have hs : ball z r ⊆ ball z (2*r) := ball_subset_ball (by linarith)
  obtain ⟨B,hB⟩ := h.bounded
  obtain ⟨K,hK⟩ := compact_lipschitz (f:=u) (disk_compact n (2*R))
    (fun _ _ => h.regular.contDiffAt.of_le (by norm_num))
  obtain ⟨D,hD⟩ := he z r (max K B) hr
  refine ⟨r/2/4,by positivity,D,hessian_of_difference h.regular (fun b hb => ?_)⟩
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht
  have hm (x) (hx : x ∈ ball z r) :
      (x,x+t • b) ∈ disk n (2*R) ×ˢ disk n (2*R) :=
    ⟨near_disk hz hr' (hs hx),near_disk hz hr' (small_shift hx ht hb)⟩
  apply hD _ (fun x => P (x,x+t • b)) (difference_C2 h.regular b t)
  · exact h.cont.comp (f:=fun x => (x,x+t • b))
      (continuous_id.prodMk (continuous_id.add continuous_const)).continuousOn (fun _ hx => hm _ hx)
  · intro x hx
    refine (hd (hm x hx) ?_).le
    rw [Prod.dist_eq]
    exact max_lt ((mem_ball.mp (hs hx)).trans_le hr'')
      ((mem_ball.mp (small_shift hx ht hb)).trans_le hr'')
  · intro x hx
    have hh := hK.dist_le_mul _ (hm x hx).2 _ (hm x hx).1
    rw [dist_eq_norm] at hh
    rw [← Real.norm_eq_abs]
    exact le_max_of_le_left (difference_le ht.1 hb hh)
  · intro x hx
    rw [difference_hess h.regular,map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr ht.1)]
    refine le_max_of_le_right ((inv_mul_le_iff₀ ht.1).mpr ?_)
    have hl := hB _ (hm x hx).1 _ (hm x hx).2
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.1.le,hb,mul_one,
      mul_comm B] at hl
    exact hl

theorem PairEstimate.holder (h : PairEstimate R u P) (hn : 0 < n) (hR : 0 < R) :
    Holds (exponent n) (D2 u) (disk n R) := by
  choose! r hr ht using fun z hz => h.local_holder hn hR (z:=z) hz
  choose! c hc using ht
  obtain ⟨B,hB⟩ := (disk_compact n R).exists_bound_of_continuousOn
    (D2_continuous h.regular).continuousOn
  obtain ⟨D,hD⟩ := (disk_compact n R).exists_holderOnWith_of_forall_holderOnWith_ball_inter
    (α:=exponent n) (Y:=Bil n) hr c
  let b := max 1 B.toNNReal
  have hb : (1:ℝ≥0) ≤ b := le_max_left _ _
  refine ⟨_,hD (B:=b) (f:=D2 u) (fun x hx =>
    (hB x hx).trans ((Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr (le_max_right _ _)))) ?_⟩
  exact fun z hz => ((hc z hz).mono (inter_subset_left.trans ball_subset_closedBall)).mono_const
    (le_mul_of_one_le_right (by positivity) hb)

end CapillaryCM.Regularity
