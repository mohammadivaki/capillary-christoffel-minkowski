import CapillaryCM.Alexandrov.Lower

/-! # The Schauder estimate for the weighted equation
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

theorem Acts.unique (hD : Acts D A d b) (hT : Acts T A d b) : D = T := by
  ext1 u
  refine Subtype.ext (HolderSpace.ext fun p => ?_)
  rw [hD u p,hT u p]

theorem Elliptic.realizes (h : Elliptic R A d) (hR : 0 < R) (hα : 0 < α) (ha : α ≤ 1)
    (hb : C3 R b) (hp : Positive R b) :
    ∃ D : FullDisk.Lin n R α, Acts D A d b := by
  obtain ⟨T,hT⟩ := h.order_two hR hα ha
  obtain ⟨L,hL⟩ := h.order_one hR hα ha hb hp
  exact ⟨_,acts_add hα hT hL⟩

private theorem estimate_add (hT : FullDisk.Represents T A 0) (hn : 0 < n) (hR : 0 < R)
    (hα : 0 < α) (ha : α < 1)
    (hi : Function.Injective (T + L ∘L FullDisk.inclusion hα.le)) :
    ∃ C : ℝ, 0 < C ∧ ∀ v, ‖v‖ ≤ C * ‖(T + L ∘L FullDisk.inclusion hα.le) v‖ := by
  obtain ⟨C,hC⟩ := hT.estimate hn hR hα ha
  let D := T + L ∘L FullDisk.inclusion hα.le
  have hh (v) : ‖v‖ ≤ |C| * (1 + ‖L‖) * (‖D v‖ + ‖FullDisk.inclusion hα.le v‖) := by
    have he : T v = D v - L (FullDisk.inclusion hα.le v) := by
      change T v = T v + _ - _
      exact (add_sub_cancel_right _ _).symm
    have hb := norm_sub_le (D v) (L (FullDisk.inclusion hα.le v))
    rw [← he] at hb
    refine (hC v).trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans ?_)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    nlinarith only [hb,L.le_opNorm (FullDisk.inclusion hα.le v),mul_nonneg (norm_nonneg L) (norm_nonneg (D v))]
  obtain ⟨_,_,hK,hb⟩ :=
    ContinuousLinearMap.exists_compact_estimate_of_norm_le_mul_add_norm (FullDisk.inclusion_compact hα) hh
  have hd : Disjoint D.ker ⊤ := by rw [LinearMap.ker_eq_bot.mpr hi]; exact disjoint_bot_left
  obtain ⟨a,ha',he⟩ := D.exists_pos_mul_norm_le_of_compact_estimate hK hb
    (M:=⊤) (by rw [Submodule.top_coe]; exact isClosed_univ) hd
  refine ⟨a⁻¹,by positivity,fun v => ?_⟩
  rw [le_inv_mul_iff₀ ha']
  exact he v Submodule.mem_top

theorem Acts.estimate (hD : Acts D A d b) (h : Elliptic R A d) (hn : 0 < n) (hR : 0 < R)
    (hα : 0 < α) (ha : α < 1) (hb : C3 R b) (hr : Robin R b) (hp : Positive R b) :
    ∃ C : ℝ, ∀ v, ‖v‖ ≤ C * ‖D v‖ := by
  obtain ⟨T,hT⟩ := h.order_two hR hα ha.le
  obtain ⟨L,hL⟩ := h.order_one hR hα ha.le hb hp
  have he := acts_add hα hT hL
  rw [hD.unique he]
  obtain ⟨C,_,hc⟩ := estimate_add hT hn hR hα ha (he.inj h hR ⟨hb.c2,hr⟩ hp)
  exact ⟨C,hc⟩

end CapillaryCM.Alexandrov
