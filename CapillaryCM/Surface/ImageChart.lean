import CapillaryCM.Surface.GraphHolder

/-! # Local charts on the image of the inverse Gauss map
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


open DiskSpace CapillaryCM.Round

variable {B : E n →L[ℝ] E (n+1)} {L : E (n+1) →L[ℝ] E n}
    {c : E n} {S : Set (E n)} {D : E n → E n →L[ℝ] E (n+1)}

def imageNormal (R : ℝ) (Y : E n → E (n+1)) :=
  stereo ∘ Function.invFunOn Y (disk n R)

theorem imageNormal_apply (hi : InjOn Y (disk n R)) (hx : x ∈ disk n R) :
    imageNormal R Y (Y x) = stereo x :=
  congrArg stereo (hi.leftInvOn_invFunOn hx)

theorem Graph.localize (h : Graph Y L G x) (hi : InjOn Y (disk n R)) (hx : x ∈ disk n R) :
    ∀ᶠ p in 𝓝[Y '' disk n R] (Y x),
      (Y ∘ G) (L p) = p ∧ (stereo ∘ G) (L p) = imageNormal R Y p := by
  obtain ⟨U,hU,ho,hxU⟩ := _root_.mem_nhds_iff.mp h.left
  have hc := ((disk_compact n R).diff ho).image h.reg.continuous
  have hm : Y x ∈ (Y '' (disk n R \ U))ᶜ := by
    rintro ⟨y,hy,he⟩
    exact hy.2 ((hi hy.1 hx he).symm ▸ hxU)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (hc.isClosed.isOpen_compl.mem_nhds hm)] with p hp hp'
  obtain ⟨y,hy,rfl⟩ := hp
  have hyU : y ∈ U := by
    by_contra hn
    exact hp' ⟨y,⟨hy,hn⟩,rfl⟩
  have he : G (L (Y y)) = y := hU hyU
  simp only [Function.comp_apply,he,imageNormal_apply hi hy,and_self]

theorem Graph.normal_diff (h : Graph Y L G x) :
    Function.Injective (fderiv ℝ G (L (Y x))) := by
  have he := diff_identity ((L.contDiff.comp h.reg).differentiable (by norm_num) _)
    (h.inv.differentiableAt (by norm_num)) h.right
  exact (ContinuousLinearMap.leftInverse_of_comp he.1).injective

theorem Graph.chart (h : Graph Y L G x)
    (hi : InjOn Y (disk n R)) (hx : x ∈ disk n R)
    (hcut : ∀ᶠ y in 𝓝 x, Y y ∈ upperHalf n → y ∈ disk n R)
    (hp : ∀ a, a ≠ 0 → 0 < ⟪fderiv ℝ Y x a,fderiv ℝ stereo x a⟫) :
    ∃ C : FiniteChart (Y '' disk n R) (imageNormal R Y) (Y x),
      C.X = Y ∘ G ∧ C.center = L (Y x) := by
  have hd := h.inv.differentiableAt (by norm_num)
  have he := fderiv_comp _ (h.reg.differentiable (by norm_num) _) hd
  have hn := fderiv_comp _ ((stereo_smooth n).differentiable (by simp) _) hd
  rw [h.center] at he hn
  have ht := imageNormal_apply hi hx
  refine ⟨⟨L (Y x),Y ∘ G,L,stereo ∘ G,h.base,rfl,?_,h.cubic.of_le (by norm_num),
    L.contDiff.contDiffAt,((stereo_smooth n).contDiffAt.of_le (by simp)).comp _ h.inv,
    h.right,h.localize hi hx,?_,?_,?_,?_⟩,rfl,rfl⟩
  · rw [Function.comp_apply,h.center,ht]
  · have hm : ∀ᶠ z in 𝓝 (L (Y x)), Y (G z) ∈ upperHalf n → G z ∈ disk n R :=
      h.inv.continuousAt.eventually (by rw [h.center]; exact hcut)
    filter_upwards [hm] with z hz
    exact fun hu => ⟨⟨G z,hz hu,rfl⟩,(imageNormal_apply hi (hz hu)).symm⟩
  · intro a
    rw [he,ht,ContinuousLinearMap.comp_apply,h.tangent]
  · intro a
    rw [hn,ht,ContinuousLinearMap.comp_apply,stereo_orthogonal]
  · intro a ha'
    rw [he,hn,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
    exact hp _ (h.normal_diff.ne (by simpa using ha') |>.trans_eq (map_zero _))

theorem StrictSupport.local_graph (h : StrictSupport R u) (hr : 0 < R) (hR : R ≤ 1)
    (hu : ContDiff ℝ 3 u) (hx : x ∈ disk n R) :
    ∃ C : FiniteChart (Round.contact u '' disk n R) (imageNormal R (Round.contact u))
      (Round.contact u x), ∃ L G, Graph (Round.contact u) L G x ∧
        C.X = Round.contact u ∘ G ∧ C.center = L (Round.contact u x) := by
  obtain ⟨L,G,hg⟩ := h.graph hu hx
  obtain ⟨C,hX,hc⟩ := hg.chart (h.injective hr hR) hx (h.cut hr hu hx) (by
    intro a ha
    rw [contact_form (h.reg _ hx)]
    exact mul_pos (scale_pos _) (h.form_pos _ hx a ha))
  exact ⟨C,L,G,hg,hX,hc⟩

theorem StrictSupport.charts (h : StrictSupport R u) (hr : 0 < R) (hR : R ≤ 1)
    (hu : ContDiff ℝ 3 u) :
    ∀ q ∈ Round.contact u '' disk n R,
      ∃ C : FiniteChart (Round.contact u '' disk n R) (imageNormal R (Round.contact u)) q,
        ContDiffAt ℝ 3 C.X C.center := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨C,L,G,hg,hX,hc⟩ := h.local_graph hr hR hu hx
  exact ⟨C,by rw [hX,hc]; exact hg.cubic⟩

theorem StrictSupport.cubic (h : StrictSupport R u) (hr : 0 < R) (hR : R ≤ 1)
    (hα : 0 < α) (ha : α ≤ 1) (hu : ContDiff ℝ 3 u) (hc : Regular R α 3 u) :
    Cubic α (Round.contact u '' disk n R) (imageNormal R (Round.contact u)) := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨C,L,G,hg,hX,hc'⟩ := h.local_graph hr hR hu hx
  refine ⟨C,?_⟩
  rw [FiniteChart.IsCubic,hX,hc']
  exact ⟨hg.cubic,hg.holder hr hα ha (contact_regular hr hα ha h.reg hc) (h.cut hr hu hx)⟩

end CapillaryCM.Surface
