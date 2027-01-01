import CapillaryCM.Shear

/-! # The horizontal sections of a right cone
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open scoped NNReal
variable {Ω : Set (E n)} {G : E n → E n} {M r : ℝ} {p q z : E n}


variable {K : Set (Space n)} {H t : ℝ}

theorem coneHull_right (hr : 0 < r) :
    (x,t) ∈ coneHull z r z H ↔
      ∃ a ∈ Icc (0:ℝ) 1, t = (1-a)*H ∧ ∃ y ∈ closedBall z r, x = z + a • (y-z) := by
  let S := (fun y => (y,(0:ℝ))) '' closedBall z r
  have hc : Convex ℝ S := (convex_closedBall z r).linear_image
    (LinearMap.inl ℝ (E n) ℝ)
  have he : S.Nonempty := ⟨_,mem_image_of_mem _ (mem_closedBall_self hr.le)⟩
  change (x,t) ∈ convexHull ℝ (insert (z,H) S) ↔ _
  rw [convexHull_insert he,hc.convexHull_eq,convexJoin_singleton_left,mem_iUnion₂]
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,h⟩
    rw [segment_eq_image] at h
    obtain ⟨a,ha,he⟩ := h
    have hh := congrArg Prod.snd he
    have hx := congrArg Prod.fst he
    simp only [Prod.smul_snd,Prod.snd_add,smul_eq_mul,mul_zero,add_zero] at hh
    refine ⟨a,ha,hh.symm,y,hy,?_⟩
    change (1-a) • z + a • y = x at hx
    rw [← hx,sub_smul,one_smul,smul_sub]
    abel
  rintro ⟨a,ha,rfl,y,hy,rfl⟩
  refine ⟨(y,0),mem_image_of_mem _ hy,?_⟩
  rw [segment_eq_image]
  refine ⟨a,ha,Prod.ext ?_ ?_⟩
  · change (1-a) • z + a • y = z + a • (y-z)
    rw [sub_smul,one_smul,smul_sub]
    abel
  simp

theorem cone_level (hr : 0 < r) (hH : 0 < H) (h : (x,t) ∈ coneHull z r z H) :
    t ∈ Icc 0 H := by
  obtain ⟨a,ha,rfl,_⟩ := (coneHull_right hr).mp h
  exact ⟨mul_nonneg (sub_nonneg.mpr ha.2) hH.le,
    mul_le_of_le_one_left hH.le (sub_le_self _ ha.1)⟩

theorem cone_section (z : E n) (hr : 0 < r) (hH : 0 < H) (ht : t ∈ Icc 0 H) :
    (fun y => (y,t)) ⁻¹' coneHull z r z H = closedBall z ((1-t/H)*r) := by
  have h₀ : 0 ≤ t/H := div_nonneg ht.1 hH.le
  have h₁ : t/H ≤ 1 := (div_le_one hH).mpr ht.2
  ext x
  rw [mem_preimage,coneHull_right hr,mem_closedBall,dist_eq_norm]
  constructor
  · rintro ⟨a,ha,rfl,y,hy,rfl⟩
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ha.1,
      mul_div_cancel_right₀ _ hH.ne',sub_sub_cancel]
    exact mul_le_mul_of_nonneg_left (by rwa [mem_closedBall,dist_eq_norm] at hy) ha.1
  intro hx
  refine ⟨1-t/H,⟨sub_nonneg.mpr h₁,sub_le_self _ h₀⟩,
    by rw [sub_sub_cancel,div_mul_cancel₀ _ hH.ne'],?_⟩
  rcases (sub_nonneg.mpr h₁).eq_or_lt with he|ha
  · rw [← he,zero_mul] at hx
    have hh := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hx (norm_nonneg _)))
    exact ⟨z,mem_closedBall_self hr.le,by simp [hh]⟩
  refine ⟨z+(1-t/H)⁻¹ • (x-z),?_,?_⟩
  · rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg (by positivity),← div_eq_inv_mul,div_le_iff₀' ha]
    exact hx
  rw [add_sub_cancel_left,smul_inv_smul₀ ha.ne',add_sub_cancel]

end CapillaryCM
