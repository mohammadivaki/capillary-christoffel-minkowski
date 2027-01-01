import CapillaryCM.Round.Mirror

/-! # The contribution from directions outside the two caps
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM.Round

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open CapillaryLp.Wide
open scoped Matrix.Norms.Elementwise

variable {θ : ℝ} {Γ Λ : Set (E (n+1))} {K : Solid (n+1)}
    {ν : E (n+1) → E (n+1)} {Φ σ : E (n+1) → ℝ} {φ : E n → ℝ}
    {q : E (n+1)} {z : E n}

variable {a b c d : E n} {Y Z : E n → E (n+1)} {r A B : ℝ}

open Matrix

variable {p d : E (n+1)} {t M δ : ℝ}

open Double (mirror mirror_apply unionSet reflected)

def lowerCap (n : ℕ) (θ : ℝ) := flip n '' directions n θ

def middle (n : ℕ) (θ : ℝ) :=
  sphere (0:E (n+1)) 1 \ (directions n θ ∪ lowerCap n θ)

theorem mem_lower : d ∈ lowerCap n θ ↔ flip n d ∈ directions n θ := by
  refine ⟨?_,fun h => ⟨_,h,flip_invol d⟩⟩
  rintro ⟨q,hq,rfl⟩
  rwa [flip_invol]

theorem lower_eq : lowerCap n θ = Neg.neg '' directions n θ := by
  ext d
  rw [mem_lower,show d ∈ Neg.neg '' directions n θ ↔ -d ∈ directions n θ by
    refine ⟨?_,fun h => ⟨_,h,neg_neg d⟩⟩
    rintro ⟨q,hq,rfl⟩
    rwa [neg_neg]]
  simp [directions,flip_height]

theorem mem_middle : d ∈ middle n θ ↔ ‖d‖ = 1 ∧ |⟪d,vertical n⟫| < Real.cos θ := by
  rw [middle,Set.mem_sdiff,mem_sphere_zero_iff_norm,mem_union,mem_lower]
  simp only [directions,mem_ofPred_eq,LinearIsometryEquiv.norm_map,flip_height,abs_lt]
  grind

theorem flip_middle (h : d ∈ middle n θ) : flip n d ∈ middle n θ := by
  simpa only [mem_middle,LinearIsometryEquiv.norm_map,flip_height,abs_neg] using h

theorem neg_middle (h : d ∈ middle n θ) : -d ∈ middle n θ := by
  simpa only [mem_middle,norm_neg,inner_neg_left,abs_neg] using h

theorem Supported.base_max (hs : Supported (radius θ) u K) (hn : 0 < n)
    (hθ : Nonobtuse θ) (hd : ‖d‖ = 1) (hl : ⟪d,vertical n⟫ < Real.cos θ) :
    ∃ a ∈ sectionBase K, ⟪horizontal a,d⟫ = K.innerSupportFun d := by
  obtain ⟨x,A,B,hx,ha,_,hb,hr,he⟩ := tilt_decomposition hn hθ hd
  have ht : 0 < B := by
    by_contra! hz
    rw [le_antisymm hz hb,zero_smul,sub_zero] at he
    rw [he,norm_smul,stereo_unit,Real.norm_of_nonneg ha,mul_one] at hd
    rw [he,hd,one_smul] at hl
    exact hl.not_ge ((stereo_region hθ.angle).mpr hx).2
  have hc : horizontal (foot u x) = contact u x := by
    simp [horizontal,contact,altitude,height_boundary hs.robin (hr ht)]
  refine ⟨foot u x,show horizontal (foot u x) ∈ K from hc.symm ▸ hs.mem hx,?_⟩
  rw [he,hs.tilt hx ha hb hr,inner_sub_right,real_inner_smul_right,
    real_inner_smul_right,show ⟪horizontal (foot u x),vertical n⟫ = 0 from vertical_component _,
    mul_zero,sub_zero,hc,contact_value]

theorem Supported.middle_max (hs : Supported (radius θ) u K) (hn : 0 < n)
    (hθ : Nonobtuse θ) (hd : d ∈ middle n θ) :
    ∃ a ∈ sectionBase K, ⟪horizontal a,d⟫ = (reflected K).innerSupportFun d := by
  have hk := hs.doubled hn hθ
  have hm (p : E (n+1)) (hp : p ∈ middle n θ) (hv : 0 ≤ ⟪p,vertical n⟫) :
      ∃ a ∈ sectionBase K, ⟪horizontal a,p⟫ = (reflected K).innerSupportFun p := by
    rw [hk.upper_support hs.upper hv]
    exact hs.base_max hn hθ (mem_middle.mp hp).1
      (lt_of_le_of_lt (le_abs_self _) (mem_middle.mp hp).2)
  rcases le_total 0 ⟪d,vertical n⟫ with hv|hv
  · exact hm d hd hv
  obtain ⟨a,ha,he⟩ := hm _ (flip_middle hd) (by rw [flip_height]; exact neg_nonneg.mpr hv)
  rw [← flip_pair,flip_horizontal,hk.reflect_support] at he
  exact ⟨a,ha,he⟩

theorem Supported.middle_symmetry (hs : Supported (radius θ) u K) (hn : 0 < n)
    (hθ : Nonobtuse θ) (ha : ∀ a ∈ sectionBase K, -a ∈ sectionBase K)
    (hd : d ∈ middle n θ) :
    (reflected K).innerSupportFun (-flip n d) = (reflected K).innerSupportFun d := by
  have hk := hs.doubled hn hθ
  have hm (d : E (n+1)) (hd : d ∈ middle n θ) :
      (reflected K).innerSupportFun d ≤ (reflected K).innerSupportFun (-d) := by
    obtain ⟨a,hb,he⟩ := hs.middle_max hn hθ hd
    have hh : horizontal (-a) ∈ reflected K := hk.mem.mpr (Or.inl (ha _ hb))
    rw [← he,show horizontal (-a) = -horizontal a by simp [horizontal,← map_neg]] at *
    simpa only [inner_neg_left,inner_neg_right,neg_neg] using
      ConvexBody.inner_le_innerSupportFun (-d) hh
  rw [← map_neg,hk.reflect_support]
  exact le_antisymm (by simpa only [neg_neg] using hm _ (neg_middle hd)) (hm _ hd)

end CapillaryCM.Round
