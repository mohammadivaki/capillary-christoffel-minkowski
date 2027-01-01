import CapillaryCM.Regularity.Motion

/-! # Uniform ellipticity for small variations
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

variable {P : ℝ → E n → DualMat n}

set_option maxHeartbeats 650000 in
theorem near_elliptic (hr : 0 < r)
    (hc : ContinuousOn (Function.uncurry P) (Icc 0 r ×ˢ disk n R))
    (h : ∀ x ∈ disk n R, Elliptic (P 0 x)) :
    ∃ s ∈ Ioc 0 r, ∀ t ∈ Icc 0 s, ∀ x ∈ disk n R, Elliptic (P t x) := by
  let f (z : (ℝ × E n) × E n) := form (principal n (P z.1.1 z.1.2)) z.2 z.2
  have hh : ContinuousOn f ((Icc 0 r ×ˢ disk n R) ×ˢ sphere (0:E n) 1) := by
    have hu : ContinuousOn (Function.uncurry P ∘ Prod.fst)
        ((Icc 0 r ×ˢ disk n R) ×ˢ sphere (0:E n) 1) :=
      hc.comp continuousOn_fst (fun _ hz => hz.1)
    unfold f
    simp_rw [← inner_act]
    exact (((action n).continuous.comp_continuousOn
      ((principal n).continuous.comp_continuousOn hu)).clm_apply continuousOn_snd).inner
      continuousOn_snd
  have hs := (isCompact_Icc (a:=0) (b:=r)).prod (disk_compact n R) |>.prod (isCompact_sphere (0:E n) 1)
  have he : MapsTo (fun z : E n × E n => (((0:ℝ),z.1),z.2)) (disk n R ×ˢ sphere (0:E n) 1)
      ((Icc 0 r ×ˢ disk n R) ×ˢ sphere (0:E n) 1) :=
    fun z hz => ⟨⟨left_mem_Icc.mpr hr.le,hz.1⟩,hz.2⟩
  have hm := hh.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd).continuousOn he
  obtain ⟨c,hc',hl⟩ := compact_positive ((disk_compact n R).prod (isCompact_sphere (0:E n) 1)) hm
    (by
      rintro ⟨x,a⟩ ⟨hx,ha⟩
      change 0 < form (principal n (P 0 x)) a a
      rw [principal_form]
      exact h x hx a (norm_ne_zero_iff.mp
        (by rw [mem_sphere_zero_iff_norm.mp ha]; exact one_ne_zero)))
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    (hs.uniformContinuousOn_of_continuous hh) (c/2) (by linarith)
  refine ⟨min r (δ/2),⟨by positivity,min_le_left _ _⟩,fun t ht x hx b hb => ?_⟩
  have hs' : t ∈ Icc 0 r := ⟨ht.1,ht.2.trans (min_le_left _ _)⟩
  have hz (a : E n) (ha : ‖a‖ = 1) : c/2 ≤ form (principal n (P t x)) a a := by
    have h₀ : (x,a) ∈ disk n R ×ˢ sphere (0:E n) 1 :=
      ⟨hx,mem_sphere_zero_iff_norm.mpr ha⟩
    have h₁ := hl (x,a) h₀
    have h₂ := hd ((0,x),a) ⟨⟨left_mem_Icc.mpr hr.le,hx⟩,h₀.2⟩ ((t,x),a) ⟨⟨hs',hx⟩,h₀.2⟩ (by
      simp only [Prod.dist_eq,dist_self,dist_zero_left,Real.norm_of_nonneg ht.1]
      have := ht.2.trans (min_le_right _ _)
      exact max_lt (max_lt (by linarith) hδ) hδ)
    rw [Real.dist_eq,abs_lt] at h₂
    exact show c/2 ≤ f ((t,x),a) by
      change c ≤ f ((0,x),a) at h₁
      linarith
  have hb' := unit_lower hz b
  rw [principal_form] at hb'
  exact lt_of_lt_of_le (by positivity) hb'

theorem elliptic_range (hr : 0 < r) (hα : 0 < α)
    (hc : Holds α (Function.uncurry P) (Icc 0 r ×ˢ disk n R))
    (h : ∀ x ∈ disk n R, Elliptic (P 0 x))
    (hb : ∀ t ∈ Icc 0 r, ∀ x, ‖x‖ = R → ∀ D,
      P t x (conjugate (mirror x) D) = P t x D) :
    ∃ s ∈ Ioc 0 r, ∀ {T : ι → ℝ}, (∀ i, T i ∈ Ioc 0 s) → Common R α (fun i => P (T i)) := by
  obtain ⟨s,hs,hp⟩ := near_elliptic hr (hc.cont hα) h
  have hi : Icc (0:ℝ) s ×ˢ disk n R ⊆ Icc (0:ℝ) r ×ˢ disk n R :=
    Set.prod_mono (Icc_subset_Icc_right hs.2) (Subset.refl _)
  have hc' := (isCompact_Icc.prod (disk_compact n R)).image_of_continuousOn
    ((hc.cont hα).mono hi)
  refine ⟨s,hs,fun {T} ht => ?_⟩
  have ht' (i) : T i ∈ Icc 0 r := ⟨(ht i).1.le,(ht i).2.trans hs.2⟩
  refine ⟨uniform_slice hα ht' hc,⟨_,hc',fun i x hx =>
    ⟨(T i,x),⟨Ioc_subset_Icc_self (ht i),hx⟩,rfl⟩,?_⟩,fun i => hb _ (ht' i)⟩
  rintro _ ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩
  exact hp _ ht _ hx

end CapillaryCM.Regularity
