import CapillaryCM.Homogeneous

/-! # The strictly convex boundary of the reconstructed surface -/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open CapillaryLp.Wide
open scoped Matrix.Norms.Elementwise

variable {θ : ℝ} {Γ Λ : Set (E (n+1))} {K : Solid (n+1)}
    {ν : E (n+1) → E (n+1)} {Φ σ : E (n+1) → ℝ} {φ : E n → ℝ}
    {q : E (n+1)} {z : E n}

theorem scaled_sphere (hR : 0 < R) (hx : ‖x‖ = R) :
    ∃ a : E n, ‖a‖ = 1 ∧ R • a = x := by
  refine ⟨R⁻¹ • x,?_,smul_inv_smul₀ hR.ne' _⟩
  rw [norm_smul,hx,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hR.ne']

theorem rim_support (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (hx : ‖x‖ = 1) :
    IsGreatest ((fun p => ⟪p,x⟫) '' footprint R u) (rimHomogeneous R u x) ∧
    ∀ p ∈ footprint R u, ⟪p,x⟫ = rimHomogeneous R u x →
      p = gradient (rimHomogeneous R u) x := by
  have hr := rim_norm hR hx
  have hm := mem_disk.mpr hr.le
  have he : R * rimHomogeneous R u x = u (R • x) := by
    rw [rimHomogeneous,perspective,rim_coord hR hx,hx]
    field_simp
  have h₀ : ⟪gradient u (R • x),x⟫ = rimHomogeneous R u x := by
    apply mul_left_cancel₀ hR.ne'
    rw [he,← real_inner_smul_right,inner_gradient_left,hu.robin _ hr]
  have lt (y : E n) (hy : y ∈ disk n R) (hne : y ≠ R • x) :
      ⟪gradient u y,x⟫ < rimHomogeneous R u x := by
    have hh := hu.strict hy hm hne
    rw [plane,point,real_inner_smul_right,← he] at hh
    exact (mul_lt_mul_iff_right₀ hR).mp ((le_add_of_nonneg_right (hu.height_nn hn hy)).trans_lt hh)
  refine ⟨⟨⟨_,mem_image_of_mem _ hm,h₀⟩,?_⟩,?_⟩
  · rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    rcases eq_or_ne y (R • x) with rfl|hne
    · exact h₀.le
    exact (lt y hy hne).le
  rintro _ ⟨y,hy,rfl⟩ hy'
  rw [rim_gradient hR hu hx]
  exact congrArg (gradient u) (by_contra fun hne => (lt y hy hne).ne hy')

theorem rim_embedding (hR : 0 < R) (hu : Cap R u) :
    IsEmbedding (fun x : sphere (0:E n) 1 => gradient (rimHomogeneous R u) x) := by
  let G (x : sphere (0:E n) 1) := R • (x : E n)
  have hc : Continuous G := by unfold G; fun_prop
  have hm (x : sphere (0:E n) 1) : G x ∈ disk n R :=
    mem_disk.mpr (rim_norm hR (mem_sphere_zero_iff_norm.mp x.property)).le
  have he : (fun x : sphere (0:E n) 1 => gradient (rimHomogeneous R u) x) = gradient u ∘ G :=
    funext fun x => rim_gradient hR hu (mem_sphere_zero_iff_norm.mp x.property)
  rw [he]
  refine ((hu.reg.grad_cont.comp_continuous hc hm).isClosedEmbedding ?_).isEmbedding
  intro x y hxy
  exact Subtype.ext (smul_right_injective _ hR.ne' (hu.grad_inj (hm x) (hm y) hxy))

theorem rim_frontier (hR : 0 < R) (hu : Cap R u) (hs : Smooth R u) :
    gradient (rimHomogeneous R u) '' sphere 0 1 = frontier (footprint R u) := by
  ext p
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hx' := mem_sphere_zero_iff_norm.mp hx
    have hm := rim_norm hR hx'
    rw [rim_gradient hR hu hx']
    exact (hu.grad_boundary hs hR (mem_disk.mpr hm.le)).mpr hm
  intro hp
  obtain ⟨y,hy,rfl⟩ := (show p ∈ footprint R u from
    (footprint_compact hu).isClosed.frontier_subset hp)
  obtain ⟨a,ha,he⟩ := scaled_sphere hR ((hu.grad_boundary hs hR hy).mp hp)
  exact ⟨a,mem_sphere_zero_iff_norm.mpr ha,(rim_gradient hR hu ha).trans
    (congrArg (gradient u) he)⟩

theorem strict_footprint (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (hs : Smooth R u) :
    StrictConvex ℝ (footprint R u) := by
  intro p hp q hq hpq a b ha hb hab
  by_contra hf
  have ht : a • p + b • q ∈ frontier (footprint R u) :=
    ⟨subset_closure (footprint_convex hn hR hu hp hq ha.le hb.le hab),hf⟩
  rw [← rim_frontier hR hu hs] at ht
  obtain ⟨x,hx,he⟩ := ht
  obtain ⟨⟨⟨d,hd,hd'⟩,hm⟩,heq⟩ := rim_support hn hR hu (mem_sphere_zero_iff_norm.mp hx)
  have he' := (heq d hd hd').trans he
  change ⟪d,x⟫ = rimHomogeneous R u x at hd'
  rw [he',inner_add_left,real_inner_smul_left,real_inner_smul_left] at hd'
  have h₁ := hm (mem_image_of_mem (fun z => ⟪z,x⟫) hp)
  have h₂ := hm (mem_image_of_mem (fun z => ⟪z,x⟫) hq)
  have hsum : a * rimHomogeneous R u x + b * rimHomogeneous R u x = rimHomogeneous R u x := by
    rw [← add_mul,hab,one_mul]
  apply hpq
  refine (heq p hp (h₁.eq_of_not_lt ?_)).trans (heq q hq (h₂.eq_of_not_lt ?_)).symm
  · intro h
    exact (ne_of_lt (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h ha)
      (mul_le_mul_of_nonneg_left h₂ hb.le))) (hd'.trans hsum.symm)
  intro h
  exact (ne_of_lt (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h₁ ha.le)
    (mul_lt_mul_of_pos_left h hb))) (hd'.trans hsum.symm)

theorem rim_image (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) :
    horizontal '' (gradient (rimHomogeneous R u) '' sphere 0 1) =
      sheet R u ∩ ground n := by
  ext p
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    have hx' := mem_sphere_zero_iff_norm.mp hx
    have hm := rim_norm hR hx'
    refine ⟨⟨R • x,mem_disk.mpr hm.le,?_⟩,horizontal_ground _⟩
    rw [position,point,height_boundary hu.robin hm,rim_gradient hR hu hx',horizontal]
  rintro ⟨⟨y,hy,rfl⟩,hp⟩
  have hv : height u y = 0 := (position_vertical u y).symm.trans hp
  have hr := (mem_disk.mp hy).eq_or_lt.resolve_right fun h => (hu.height_pos hn h).ne' hv
  obtain ⟨a,ha,he⟩ := scaled_sphere hR hr
  refine ⟨_,⟨a,mem_sphere_zero_iff_norm.mpr ha,rfl⟩,?_⟩
  rw [horizontal,rim_gradient hR hu ha,he,position,point,hv]

theorem rim_cap_value (hθ : Acute θ) (he : EqOn (support u) (Wide.pull θ σ) (disk n (Real.tan θ)))
    (hx : ‖x‖ = 1) :
    rimHomogeneous (Real.tan θ) u x = σ (Real.sin θ • horizontal x) / Real.sin θ := by
  have hr := rim_norm hθ.tan_pos hx
  have hh : (w (Real.tan θ • x))⁻¹ = Real.cos θ := contact_angle hθ.cos_pos hr
  have ht : Real.cos θ * Real.tan θ = Real.sin θ := by
    rw [Real.tan_eq_sin_div_cos,mul_div_cancel₀ _ hθ.cos_pos.ne']
  have hz : zeta (Real.tan θ) (Real.tan θ • x) = Real.sin θ • horizontal x := by
    have h := zeta_rhs hθ (Real.tan θ • x)
    rw [translate,direction,normal,hh,smul_smul,ht] at h
    apply add_right_cancel (b:=Real.cos θ • vertical n)
    rw [h,horizontal,vertical,← map_smul,← map_smul,← map_add]
    simp
  have hs := he (mem_disk.mpr hr.le)
  rw [Wide.pull,Function.comp_apply,hz,support,div_eq_mul_inv,hh] at hs
  rw [← hs,rimHomogeneous,perspective,rim_coord hθ.tan_pos hx,hx,← ht]
  field_simp [hθ.cos_pos.ne',hθ.tan_pos.ne']

end CapillaryCM
