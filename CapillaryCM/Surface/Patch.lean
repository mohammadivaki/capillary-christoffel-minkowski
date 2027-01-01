import CapillaryCM.Surface.Gauss

/-! # The inverse Gauss map and the second fundamental form

Adapted from CapillaryLp.LocalSecondForm, SmoothGauss, StereoGauss,
PatchForms and PatchMatrix.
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


theorem FiniteChart.transition_to {Z Y : E n → E (n+1)} (C : FiniteChart Γ ν (Y x))
    (hR : 0 < R) (hx : x ∈ disk n R) (hY : DifferentiableAt ℝ Y x)
    (hm : MapsTo Y (disk n R) Γ) (hn : ∀ y ∈ disk n R, ν (Y y) = Z y)
    (hz : DifferentiableAt ℝ Z x) (hi : ∀ a ≠ 0, fderiv ℝ Z x a ≠ 0) :
    ∃ B : E n ≃ₗ[ℝ] E n, ∀ a, fderiv ℝ C.X C.center (B a) = fderiv ℝ Y x a ∧
      fderiv ℝ C.N C.center (B a) = fderiv ℝ Z x a := by
  have ht := hY.continuousAt.continuousWithinAt.tendsto_nhdsWithin hm
  let B₀ := C.Y ∘ Y
  have he : B₀ x = C.center := C.coord
  have hd : DifferentiableAt ℝ B₀ x :=
    (C.smoothY.differentiableAt (by norm_num)).comp x hY
  have hc : DifferentiableAt ℝ C.X (B₀ x) := by
    rw [he]
    exact C.smoothX.differentiableAt (by norm_num)
  have hn' : DifferentiableAt ℝ C.N (B₀ x) := by
    rw [he]
    exact C.smoothN.differentiableAt (by norm_num)
  have hh := ht.eventually C.right
  have h₁ := disk_deriv_near hR hx (hc.comp x hd) hY (hh.mono fun _ hy => hy.1)
  have h₂ := disk_deriv_near hR hx (hn'.comp x hd) hz (by
    filter_upwards [hh,self_mem_nhdsWithin] with y hy hy'
    exact hy.2.trans (hn _ hy'))
  rw [fderiv_comp _ hc hd,he] at h₁
  rw [fderiv_comp _ hn' hd,he] at h₂
  let A := (fderiv ℝ B₀ x).toLinearMap
  have hiA : Function.Injective A := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro a ha
    by_contra hb
    apply hi a hb
    rw [← h₂,ContinuousLinearMap.comp_apply,show fderiv ℝ B₀ x a = 0 from ha,map_zero]
  let B := LinearEquiv.ofBijective A ⟨hiA,LinearMap.injective_iff_surjective.mp hiA⟩
  exact ⟨B,fun a => ⟨DFunLike.congr_fun h₁ a,DFunLike.congr_fun h₂ a⟩⟩

namespace FiniteSurface



theorem pullback_smooth (h : FiniteSurface θ Γ K ν) (hi : InjOn ν Γ)
    (hZ : ∀ x ∈ disk n R, ContDiffAt ℝ 2 Z x) (hm : MapsTo Y (disk n R) Γ)
    (he : ∀ x ∈ disk n R, ν (Y x) = Z x) :
    ContDiffOn ℝ 2 Y (disk n R) := by
  intro x hx
  obtain ⟨F,hF,hl⟩ := h.local_normal_inverse (hm hx)
  rw [he _ hx] at hF
  rw [eventually_nhdsWithin_iff] at hl
  obtain ⟨U,hu,hU,hxU⟩ := _root_.mem_nhds_iff.mp hl
  have hc := (h.compact.diff hU).image_of_continuousOn (h.normal_cont.mono sdiff_subset)
  have hn : Z x ∉ ν '' (Γ \ U) := by
    rintro ⟨p,hp,hp'⟩
    exact hp.2 ((hi hp.1 (hm hx) (hp'.trans (he _ hx).symm)).symm ▸ hxU)
  have ht := (hZ x hx).continuousAt.continuousWithinAt
    (s:=disk n R) |>.tendsto
  refine (hF.comp x (hZ x hx)).contDiffWithinAt.congr_of_eventuallyEq_of_mem
    ?_ hx
  filter_upwards [ht.eventually (hc.isClosed.isOpen_compl.eventually_mem hn),
    self_mem_nhdsWithin] with y hy hy'
  have hU' : Y y ∈ U := by
    by_contra hb
    exact hy ⟨_,⟨hm hy',hb⟩,he y hy'⟩
  have hf : F (ν (Y y)) = Y y := hu hU' (hm hy')
  rw [he _ hy'] at hf
  exact hf.symm

theorem pullback_exists (h : FiniteSurface θ Γ K ν) (hi : InjOn ν Γ)
    (hR : 0 < R) (hZ : ∀ x ∈ disk n R, ContDiffAt ℝ 2 Z x) (hm : MapsTo Z (disk n R) (ν '' Γ)) :
    ∃ Y : E n → E (n+1), ContDiff ℝ 2 Y ∧ MapsTo Y (disk n R) Γ ∧
      ∀ x ∈ disk n R, ν (Y x) = Z x := by
  let G := Function.invFunOn ν Γ ∘ Z
  have hg (x : E n) (hx : x ∈ disk n R) : G x ∈ Γ ∧ ν (G x) = Z x := by
    exact Function.invFunOn_pos (hm hx)
  have hd := h.pullback_smooth hi hZ (Y:=G) (fun _ hx => (hg _ hx).1) (fun _ hx => (hg _ hx).2)
  obtain ⟨Y,hY,he⟩ := extend_disk (m:=2) hR hd
  refine ⟨Y,hY,fun x hx => ?_,fun x hx => ?_⟩
  · rw [he hx]
    exact (hg _ hx).1
  · rw [he hx]
    exact (hg _ hx).2

end FiniteSurface

structure FinitePatch (R : ℝ) (Γ : Set (E (n+1))) (ν : E (n+1) → E (n+1))
    (Y Z : E n → E (n+1)) : Prop where
  positive : 0 < R
  surface : BijOn Y (disk n R) Γ
  normal : ∀ x ∈ disk n R, ν (Y x) = Z x
  unit : ∀ x ∈ disk n R, ‖Z x‖ = 1
  charts : ∀ x ∈ disk n R, Nonempty (FiniteChart Γ ν (Y x))
  smoothY : ContDiff ℝ 2 Y
  smoothZ : ContDiff ℝ 2 Z
  rank : ∀ x ∈ disk n R, Function.Injective (fderiv ℝ Z x)

theorem parametrization (h : FiniteSurface θ Γ K ν) (hθ : Angle θ) :
    ∃ Y, FinitePatch (radius θ) Γ ν Y stereo := by
  have hi := normal_bijective h hθ
  have hz := stereo_bijective n hθ
  have hm : MapsTo stereo (disk n (radius θ)) (ν '' Γ) := by
    rw [hi.image_eq]
    exact hz.mapsTo
  obtain ⟨Y,hY,hy,he⟩ := h.pullback_exists hi.injOn (radius_pos hθ)
    (fun _ _ => (stereo_smooth n).contDiffAt.of_le (by simp)) hm
  refine ⟨Y,radius_pos hθ,⟨hy,?_,?_⟩,he,fun _ _ => stereo_unit _,fun _ hx =>
    h.charts _ (hy hx),hY,(stereo_smooth n).of_le (by simp),fun x _ => stereo_rank x⟩
  · intro x hx y hy he'
    apply stereo_inj n
    rw [← he _ hx,← he _ hy,he']
  · intro q hq
    obtain ⟨x,hx,hx'⟩ := hz.surjOn (hi.mapsTo hq)
    exact ⟨x,hx,hi.injOn (hy hx) hq ((he _ hx).trans hx')⟩

namespace FinitePatch

theorem diffY (h : FinitePatch R Γ ν Y Z) (x : E n) : DifferentiableAt ℝ Y x :=
  h.smoothY.differentiable (by norm_num) _

theorem diffZ (h : FinitePatch R Γ ν Y Z) (x : E n) : DifferentiableAt ℝ Z x :=
  h.smoothZ.differentiable (by norm_num) _

theorem transition (h : FinitePatch R Γ ν Y Z) (hx : x ∈ disk n R)
    (C : FiniteChart Γ ν (Y x)) :
    ∃ B : E n ≃ₗ[ℝ] E n, ∀ a, fderiv ℝ C.X C.center (B a) = fderiv ℝ Y x a ∧
      fderiv ℝ C.N C.center (B a) = fderiv ℝ Z x a :=
  C.transition_to h.positive hx (h.diffY _) h.surface.mapsTo h.normal (h.diffZ _)
    (fun _ ha h₀ => ha (h.rank _ hx (h₀.trans (map_zero _).symm)))



variable {a₁ b₁ : E n}

theorem orthogonal (h : FinitePatch R Γ ν Y Z) (hx : x ∈ disk n R) (a : E n) :
    ⟪fderiv ℝ Y x a,Z x⟫ = 0 ∧ ⟪fderiv ℝ Z x a,Z x⟫ = 0 := by
  obtain ⟨C⟩ := h.charts _ hx
  obtain ⟨B,hB⟩ := h.transition hx C
  rw [← (hB a).1,← (hB a).2,← h.normal _ hx]
  exact ⟨C.tangent _,C.tangentN _⟩

theorem second (h : FinitePatch R Γ ν Y Z) (hx : x ∈ disk n R) (ha : a₁ ≠ 0) :
    0 < ⟪fderiv ℝ Y x a₁,fderiv ℝ Z x a₁⟫ := by
  obtain ⟨C⟩ := h.charts _ hx
  obtain ⟨B,hB⟩ := h.transition hx C
  rw [← (hB a₁).1,← (hB a₁).2]
  exact C.second _ (fun h => ha (B.injective (h.trans (map_zero _).symm)))

theorem immersion (h : FinitePatch R Γ ν Y Z) (hx : x ∈ disk n R) :
    Function.Injective (fderiv ℝ Y x) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  by_contra hn
  have hp := h.second hx hn
  rw [ha,inner_zero_left] at hp
  exact lt_irrefl _ hp

theorem weingarten (h : FinitePatch R Γ ν Y Z) (hx : x ∈ disk n R) (a b : E n) :
    ⟪fderiv ℝ Y x a,fderiv ℝ Z x b⟫ = -⟪fderiv ℝ (fderiv ℝ Y) x b a,Z x⟫ := by
  let F (z : E n) := ⟪fderiv ℝ Y z a,Z z⟫
  have he : EqOn F (fun _ => 0) (disk n R) := fun _ hz => (h.orthogonal hz a).1
  have hd := (h.smoothY.contDiffAt (x:=x) |>.fderiv_right (m:=1)
    (by norm_num)).differentiableAt one_ne_zero
  have ha := hd.clm_apply (differentiableAt_const (𝕜:=ℝ) (x:=x) a)
  have hc : DifferentiableAt ℝ F x := ha.inner ℝ (h.diffZ _)
  have hh := DFunLike.congr_fun (disk_deriv_eq h.positive hx hc (differentiableAt_const _) he) b
  unfold F at hh
  rw [fderiv_inner_apply ℝ ha (h.diffZ _),fderiv_clm_apply hd (differentiableAt_const a)] at hh
  simp at hh
  linarith

theorem second_symm (h : FinitePatch R Γ ν Y Z) (hx : x ∈ disk n R) (a b : E n) :
    ⟪fderiv ℝ Y x a,fderiv ℝ Z x b⟫ = ⟪fderiv ℝ Y x b,fderiv ℝ Z x a⟫ := by
  have hc : ContDiffAt ℝ 2 Y x := h.smoothY.contDiffAt.of_le (by simp)
  rw [h.weingarten hx,h.weingarten hx,(hc.isSymmSndFDerivAt (by simp)).eq b a]

theorem first_pos (h : FinitePatch R Γ ν Y Z) (hx : x ∈ disk n R) :
    (firstForm Y x).PosDef := by
  apply pairMatrix_pd (fun a b => real_inner_comm _ _)
  intro a ha
  have hh : fderiv ℝ Y x a ≠ 0 := fun he => ha (h.immersion hx (he.trans (map_zero _).symm))
  rw [real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr hh)

theorem second_pos (h : FinitePatch R Γ ν Y Z) (hx : x ∈ disk n R) :
    (secondForm Y Z x).PosDef :=
  pairMatrix_pd (h.second_symm hx) (fun _ ha => h.second hx ha)

end FinitePatch

end CapillaryCM.Surface
