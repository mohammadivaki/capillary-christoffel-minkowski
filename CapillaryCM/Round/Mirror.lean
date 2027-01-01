import CapillaryCM.Round.Support
import CapillaryCM.Center.Reflection
import CapillaryLp.GroundReflection

/-! # The body obtained by reflection in the base plane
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

def flip (n : ℕ) := Center.reflect (vertical n)

theorem flip_formula (q : E (n+1)) :
    flip n q = q - (2 * ⟪q,vertical n⟫) • vertical n := by
  rw [flip,Center.reflect_formula,vertical_unit,one_pow,div_one,real_inner_comm]

theorem flip_invol (q : E (n+1)) : flip n (flip n q) = q :=
  Center.reflect_involutive _ _

theorem flip_pair (p q : E (n+1)) : ⟪flip n p,q⟫ = ⟪p,flip n q⟫ := by
  conv => lhs; rhs; rw [← flip_invol q]
  rw [LinearIsometryEquiv.inner_map_map]

theorem flip_height (p : E (n+1)) : ⟪flip n p,vertical n⟫ = -⟪p,vertical n⟫ := by
  rw [flip_formula,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,vertical_unit]
  ring

theorem flip_mirror (p : E (n+1)) : flip n p = mirror p := by
  obtain ⟨⟨a,t⟩,rfl⟩ := (ambient n).surjective p
  rw [mirror_apply,flip_formula,vertical_component,vertical,← map_smul,← map_sub]
  congr 1
  ext1 <;> simp
  ring

theorem flip_horizontal (x : E n) : flip n (horizontal x) = horizontal x := by
  simp [horizontal,flip_mirror]

theorem union_iff : p ∈ unionSet K ↔ p ∈ K ∨ flip n p ∈ K := by
  unfold unionSet
  refine or_congr_right ⟨?_,fun h => ⟨_,h,by rw [← flip_mirror,flip_invol]⟩⟩
  rintro ⟨q,hq,rfl⟩
  rwa [← flip_mirror,flip_invol]

def Doubled (K : Solid (n+1)) := (reflected K : Set (E (n+1))) = unionSet K

theorem Supported.union_iff (hs : Supported (radius θ) u K) (hn : 0 < n)
    (hθ : Nonobtuse θ) :
    p ∈ unionSet K ↔ ∀ x ∈ disk n (radius θ), ⟪p,stereo x⟫ ≤ rescale u x ∧
      ⟪flip n p,stereo x⟫ ≤ rescale u x := by
  have hh (q : E (n+1)) (hq : q ∈ K) (x : E n) (hx : x ∈ disk n (radius θ)) :
      ⟪flip n q,stereo x⟫ ≤ rescale u x := by
    rw [flip_formula,inner_sub_left,real_inner_smul_left,real_inner_comm (stereo x) (vertical n),stereo_height]
    exact (sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num) (hs.upper hq))
      (hθ.up hx))).trans (hs.le hx hq)
  rw [Round.union_iff]
  constructor
  · rintro (hp|hp) x hx
    · exact ⟨hs.le hx hp,hh _ hp _ hx⟩
    · exact ⟨by simpa only [flip_invol] using hh _ hp _ hx,hs.le hx hp⟩
  intro hp
  rcases le_total 0 ⟪p,vertical n⟫ with hv|hv
  · exact Or.inl ((hs.iff hn hθ).mpr ⟨hv,fun _ hx => (hp _ hx).1⟩)
  · exact Or.inr ((hs.iff hn hθ).mpr ⟨by rw [flip_height]; exact neg_nonneg.mpr hv,
      fun _ hx => (hp _ hx).2⟩)

theorem Supported.doubled (hs : Supported (radius θ) u K) (hn : 0 < n)
    (hθ : Nonobtuse θ) : Doubled K := by
  have hc : Convex ℝ (unionSet K) := by
    intro p hp q hq a b ha hb hab
    rw [hs.union_iff hn hθ]
    intro x hx
    have hu := (hs.union_iff hn hθ).mp hp x hx
    have hv := (hs.union_iff hn hθ).mp hq x hx
    simp only [map_add,map_smul,inner_add_left,real_inner_smul_left]
    have hm := congrArg (· * rescale u x) hab
    constructor
    · linarith only [mul_le_mul_of_nonneg_left hu.1 ha,mul_le_mul_of_nonneg_left hv.1 hb,hm]
    · linarith only [mul_le_mul_of_nonneg_left hu.2 ha,mul_le_mul_of_nonneg_left hv.2 hb,hm]
  rw [Doubled,reflected,dite_eq_left hc]
  rfl

theorem Doubled.mem (h : Doubled K) : p ∈ reflected K ↔ p ∈ K ∨ flip n p ∈ K := by
  change p ∈ (reflected K : Set _) ↔ _
  unfold Doubled at h
  rw [h,union_iff]

theorem Doubled.flip_mem (h : Doubled K) (hp : p ∈ reflected K) : flip n p ∈ reflected K := by
  rw [h.mem,flip_invol,or_comm]
  exact h.mem.mp hp

theorem Doubled.reflect_support (h : Doubled K) (p : E (n+1)) :
    (reflected K).innerSupportFun (flip n p) = (reflected K).innerSupportFun p := by
  have hh (q : E (n+1)) :
      (reflected K).innerSupportFun (flip n q) ≤ (reflected K).innerSupportFun q := by
    refine ConvexBody.innerSupportFun_le_iff.mpr fun _ hy => ?_
    rw [← flip_pair]
    exact ConvexBody.inner_le_innerSupportFun _ (h.flip_mem hy)
  exact le_antisymm (hh p) (by simpa only [flip_invol] using hh (flip n p))

theorem Doubled.upper_support (h : Doubled K) (hk : (K : Set (E (n+1))) ⊆ upperHalf n)
    (hd : 0 ≤ ⟪d,vertical n⟫) : (reflected K).innerSupportFun d = K.innerSupportFun d := by
  refine le_antisymm (ConvexBody.innerSupportFun_le_iff.mpr fun p hp => ?_)
    (ConvexBody.innerSupportFun_le_iff.mpr fun p hp =>
      ConvexBody.inner_le_innerSupportFun _ (h.mem.mpr (Or.inl hp)))
  rcases h.mem.mp hp with hp|hp
  · exact ConvexBody.inner_le_innerSupportFun _ hp
  refine le_trans ?_ (ConvexBody.inner_le_innerSupportFun d hp)
  rw [flip_formula,inner_sub_left,real_inner_smul_left,real_inner_comm d (vertical n)]
  have he : 0 ≤ ⟪flip n p,vertical n⟫ := hk hp
  rw [flip_height] at he
  have hl := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ 2 by norm_num) (neg_nonneg.mp he)) hd
  linarith only [hl]

/-- Every point of the relative interior of the base is an interior point
of the body obtained by reflection. -/
theorem Doubled.interior_base (h : Doubled K)
    (hi : (interior (K : Set (E (n+1)))).Nonempty) (hz : z ∈ interior (sectionBase K)) :
    horizontal z ∈ interior (reflected K : Set (E (n+1))) := by
  obtain ⟨p,hp⟩ := hi
  obtain ⟨⟨y,t⟩,rfl⟩ := (ambient n).surjective p
  have hk : (K : Set (E (n+1))) ⊆ reflected K := fun _ hq => h.mem.mpr (Or.inl hq)
  have hy : horizontal y ∈ interior (reflected K : Set (E (n+1))) := by
    have hh := (reflected K).convex.combo_interior_self_mem_interior
      (interior_mono hk hp) (h.flip_mem (hk (interior_subset hp)))
      (a:=1/2) (b:=1/2) (by norm_num) (by norm_num) (by norm_num)
    rw [flip_mirror,mirror_apply,← map_smul,← map_smul,← map_add] at hh
    convert hh using 2
    unfold horizontal
    congr 1
    ext1 <;> simp
    · module
  have hl : Tendsto (fun r : ℝ => z + r • (z-y)) (𝓝[>] 0) (𝓝 z) := by
    have hc : Continuous (fun r : ℝ => z + r • (z-y)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  obtain ⟨r,hr,hz'⟩ := (eventually_mem_nhdsWithin.and
    (hl.eventually (mem_interior_iff_mem_nhds.mp hz))).exists
  have hr' : 0 < r := hr
  have hr1 : 0 < 1+r := by linarith
  have he : z = (r/(1+r)) • y + (1/(1+r)) • (z + r • (z-y)) := by
    rw [div_eq_mul_inv,div_eq_mul_inv,one_mul,mul_comm r, mul_smul,← smul_add]
    rw [eq_inv_smul_iff₀ hr1.ne']
    module
  have hz'' : horizontal (z + r • (z-y)) ∈ K := hz'
  have ha := (reflected K).convex.combo_interior_self_mem_interior hy (hk hz'')
    (div_pos hr' hr1) (div_pos zero_lt_one hr1).le (by field_simp; ring)
  convert ha using 2
  rw [horizontal,horizontal,horizontal,← map_smul,← map_smul,← map_add]
  congr 1
  ext1
  · exact he
  · simp

theorem Supported.strict_support (hs : Supported (radius θ) u K) (hn : 0 < n)
    (hθ : Nonobtuse θ) (hi : (interior (K : Set (E (n+1)))).Nonempty)
    (hz : z ∈ interior (sectionBase K)) (hx : x ∈ disk n (radius θ)) :
    ⟪horizontal z,stereo x⟫ < rescale u x := by
  have hd := hs.doubled hn hθ
  have ha := hd.interior_base hi hz
  have hb (p : E (n+1)) (hp : p ∈ reflected K) : ⟪p,stereo x⟫ ≤ rescale u x := by
    rw [← hs.support_eq hx,← hd.upper_support hs.upper (by rw [stereo_height]; exact hθ.up hx)]
    exact ConvexBody.inner_le_innerSupportFun _ hp
  refine lt_of_le_of_ne (hb _ (interior_subset ha)) (fun he => ?_)
  exact (supporting_frontier (K:=reflected K) (stereo_unit x)
    ⟨interior_subset ha,fun p hp => (hb p hp).trans_eq he.symm⟩).2 ha

end CapillaryCM.Round
