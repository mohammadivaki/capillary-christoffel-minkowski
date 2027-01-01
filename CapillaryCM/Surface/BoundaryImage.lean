import CapillaryCM.Surface.Contacts

/-! # The curved part of the boundary of the Wulff shape
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal Matrix.Norms.Elementwise

namespace CapillaryCM.Surface

open CapillaryLp CapillaryLp.Wide

variable {n : ℕ} {R θ : ℝ} {Γ Λ : Set (E (n+1))} {K : Solid (n+1)}
    {ν : E (n+1) → E (n+1)} {Φ σ : E (n+1) → ℝ} {u v : E n → ℝ}
    {x y : E n} {Y Z : E n → E (n+1)} {F G : E n → E n}
    {q d e₀ a b z : E (n+1)} {r t : ℝ} {α : ℝ≥0}


open Matrix CapillaryCM.Round

variable {a₁ b₁ : E n} {c : ℝ}

theorem active (hu : C2 R u) (hf : q ∈ frontier (Wulff R u)) (hq : 0 < ⟪q,vertical n⟫) :
    ∃ x ∈ disk n R, ⟪q,stereo x⟫ = Round.rescale u x := by
  have hm := (wulff_closed _ _).frontier_subset hf
  by_contra! hne
  have hc : ContinuousOn (fun x => Round.rescale u x - ⟪q,stereo x⟫) (disk n R) :=
    ((scale_smooth n).continuous.continuousOn.mul hu.cont).sub
      (continuous_const.inner (stereo_smooth n).continuous).continuousOn
  obtain ⟨δ,hδ,hl⟩ := compact_positive (disk_compact _ _) hc
    (fun x hx => sub_pos.mpr ((hm.2 _ hx).lt_of_ne (hne _ hx)))
  apply hf.2
  refine mem_interior_iff_mem_nhds.mpr ?_
  have hh : ∀ᶠ p in 𝓝 q, 0 < ⟪p,vertical n⟫ :=
    (continuous_id.inner continuous_const).continuousAt.eventually (lt_mem_nhds hq)
  filter_upwards [hh,ball_mem_nhds q hδ] with p hp hp'
  refine ⟨hp.le,fun y hy => ?_⟩
  have ht := real_inner_le_norm (p-q) (stereo y)
  rw [inner_sub_left,stereo_unit,mul_one] at ht
  rw [mem_ball,dist_eq_norm] at hp'
  linarith only [ht,hp',hl _ hy]

theorem active_point (hu : C2 R u) (hr : Robin R u) (hm : q ∈ Wulff R u)
    (hq : 0 < ⟪q,vertical n⟫) (hx : x ∈ disk n R) (he : ⟪q,stereo x⟫ = Round.rescale u x) :
    Round.contact u x = q := by
  let f (z : E n) := ⟪q,stereo z⟫ - Round.rescale u z
  have ht : IsMaxOn f (disk n R) x := by
    intro y hy
    change ⟪q,stereo y⟫ - Round.rescale u y ≤ ⟪q,stereo x⟫ - Round.rescale u x
    rw [he,sub_self]
    exact sub_nonpos.mpr (hm.2 _ hy)
  have hc := (stereo_smooth n).differentiable (by simp) x
  have hd := cd2_diff (rescale_regular (hu x hx))
  have h₀ : DifferentiableAt ℝ f x := ((differentiableAt_const _).inner ℝ hc).sub hd
  have df (v : E n) :
      fderiv ℝ f x v = ⟪q,fderiv ℝ stereo x v⟫ - ⟪Round.contact u x,fderiv ℝ stereo x v⟫ := by
    unfold f
    rw [fderiv_fun_sub ((differentiableAt_const _).inner ℝ hc) hd]
    change fderiv ℝ (fun z => ⟪q,stereo z⟫) x v - fderiv ℝ (Round.rescale u) x v = _
    rw [fderiv_inner_apply ℝ (differentiableAt_const _) hc,contact_pairing (hu _ hx)]
    simp
  have hi : ‖x‖ < R := by
    refine (mem_disk.mp hx).lt_of_ne fun h => ?_
    have hb : ⟪Round.contact u x,vertical n⟫ = 0 := by
      rw [Round.contact,vertical_component]
      change altitude u x = 0
      rw [altitude,height_boundary hr h,mul_zero]
    have hn : x ≠ 0 := by
      rintro rfl
      have hh := hr 0 h
      rw [map_zero] at hh
      have hz : stereo (0:E n) = vertical n := by norm_num [stereo,vertical,scale]
      rw [hz,Round.rescale,← hh,mul_zero] at he
      exact hq.ne' he
    have hh := max_on_disk (a:=-x) h₀ hx ht (fun _ => by
      rw [inner_neg_right,real_inner_self_eq_norm_sq]
      exact neg_neg_of_pos (sq_pos_of_pos (norm_pos_iff.mpr hn)))
    rw [map_neg,neg_nonpos,df,Round.radial,inner_sub_right,inner_sub_right,
      real_inner_smul_right,real_inner_smul_right,he,contact_value,hb] at hh
    linarith
  have hl := ht.isLocalMax (closedBall_mem_nhds_of_mem (by simpa using hi))
  have hz (v : E n) : fderiv ℝ (Round.rescale u) x v = ⟪q,fderiv ℝ stereo x v⟫ := by
    have hh := df v
    rw [hl.fderiv_eq_zero] at hh
    rw [contact_pairing (hu _ hx)]
    exact (sub_eq_zero.mp hh.symm).symm
  exact (decompose _ _ (contact_value u x).symm (contact_pairing (hu _ hx))).trans
    (decompose x q he.symm hz).symm

theorem StrictSupport.frontier (h : StrictSupport (radius θ) u) (hθ : Nonobtuse θ)
    (hp : Positive (radius θ) u) :
    frontier (Round.body θ u : Set (E (n+1))) =
      (Round.contact u '' disk n (radius θ)) ∪
        ((Round.body θ u : Set (E (n+1))) ∩ ground n) := by
  have hs := strict_supported hθ h.reg hp h.robin h.form_pos
  ext q
  constructor
  · intro hf
    have hm := (Round.body θ u).isCompact.isClosed.frontier_subset hf
    rcases (show 0 ≤ ⟪q,vertical n⟫ from hs.upper hm).eq_or_lt with he|hq
    · exact Or.inr ⟨hm,he.symm⟩
    rw [body_eq hθ h.reg hp] at hf hm
    obtain ⟨x,hx,he⟩ := active h.reg hf hq
    exact Or.inl ⟨x,hx,active_point h.reg h.robin hm hq hx he⟩
  rintro (⟨x,hx,rfl⟩|⟨hm,hg⟩)
  · exact supporting_frontier (stereo_unit _) (hs.planes _ hx)
  apply supporting_frontier (show ‖-vertical n‖ = 1 by rw [norm_neg,vertical_unit])
  refine ⟨hm,fun p ht => ?_⟩
  rw [inner_neg_right,inner_neg_right,neg_le_neg_iff,show ⟪q,vertical n⟫ = 0 from hg]
  exact hs.upper ht

end CapillaryCM.Surface
