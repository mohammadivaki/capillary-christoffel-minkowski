import CapillaryCM.RadialMaximum
import CapillaryLp.ReflectedLimit
import CapillaryLp.SolidBoundary

/-! # The maximum of the ordinary support function in Lemma 4.6 and Remark 4.7 -/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open scoped NNReal
variable {K : Solid (n+1)} {p d : E (n+1)} {M c t a b : ℝ} {D : ℝ≥0}
    {U : ℕ → E n → ℝ} {A : ℕ → Solid (n+1)}


def MaxDirection (K : Solid (n+1)) (d : E (n+1)) : Prop :=
  ‖d‖ = 1 ∧ IsMaxOn K.innerSupportFun (sphere 0 1) d

theorem max_direction_exists (K : Solid (n+1)) : ∃ d, MaxDirection K d := by
  obtain ⟨d,hd,hm⟩ := (isCompact_sphere _ _).exists_isMaxOn
    ⟨_,mem_sphere_zero_iff_norm.mpr (vertical_unit n)⟩
      K.lipschitzWith_innerSupportFun.continuous.continuousOn
  exact ⟨d,mem_sphere_zero_iff_norm.mp hd,hm⟩

theorem MaxDirection.radius (hm : MaxDirection K d) (hp : p ∈ K) :
    ‖p‖ ≤ K.innerSupportFun d := by
  by_cases he : p = 0
  · rw [he,norm_zero]
    simpa [he] using ConvexBody.inner_le_innerSupportFun d hp
  have hd := NormedSpace.norm_normalize he
  have hl := (ConvexBody.inner_le_innerSupportFun (NormedSpace.normalize p) hp).trans
    (hm.2 (mem_sphere_zero_iff_norm.mpr hd))
  convert hl using 1
  rw [NormedSpace.normalize,real_inner_smul_right,real_inner_self_eq_norm_sq,
    sq,inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr he)]

theorem MaxDirection.contact (hm : MaxDirection K d) :
    K.innerSupportFun d • d ∈ K := by
  obtain ⟨p,hp,he⟩ := K.exists_mem_inner_eq_innerSupportFun d
  have hn := hm.radius hp
  have ha := (norm_nonneg _).trans hn
  have hh : p = K.innerSupportFun d • d := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [norm_sub_sq_real,real_inner_smul_right,he,norm_smul,hm.1,mul_one,Real.norm_of_nonneg ha]
    have hl := sq_le_sq₀ (norm_nonneg p) ha |>.mpr hn
    have hg := sq_nonneg ‖p - K.innerSupportFun d • d‖
    rw [norm_sub_sq_real,real_inner_smul_right,he,norm_smul,hm.1,mul_one,Real.norm_of_nonneg ha] at hg
    linarith
  exact hh ▸ hp

theorem MaxDirection.pos (hn : 0 < n) (hR : 0 < R) (hu : Cap R u)
    (hm : MaxDirection (solid R u) d) : 0 < (solid R u).innerSupportFun d := by
  have hx := zero_mem_disk n hR.le
  have hp := hu.height_pos (x:=0) hn (by simpa)
  have hs : 0 < support u 0 := div_pos (by simpa [height] using hp) (w_pos _)
  exact (hs.trans_le (support_radius u _)).trans_le
    (hm.radius ((solid_patch hn hR hu).mem _ hx))

theorem standard_tilt (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (hx : x ∈ disk n R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < b → ‖x‖ = R) :
    (solid R u).innerSupportFun (a • direction x - b • vertical n) = a * support u x := by
  have hs := tilted_support hn hR hu hx ha hb hr
  have he : b * ⟪position u x,vertical n⟫ = 0 := by
    rcases hb.eq_or_lt with hz|hz
    · rw [← hz,zero_mul]
    rw [position_vertical,height_boundary hu.robin (hr hz),mul_zero]
  have hv : ⟪position u x,a • direction x - b • vertical n⟫ = a * support u x := by
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,he,sub_zero,
      position,inner_direction,plane_point_self,support]
  exact le_antisymm (ConvexBody.innerSupportFun_le_iff.mpr fun _ hy => (hs.2 _ hy).trans_eq hv)
    (hv.symm.le.trans (ConvexBody.inner_le_innerSupportFun _ hs.1))

/-- Outside the open cap the support equals the support in the normalized
horizontal direction times the length of the horizontal projection. -/
theorem outside_support (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (hx : ‖x‖ = R)
    (ha : 0 < a) (hb : 0 ≤ b) (hd : d = a • direction x - b • vertical n) :
    ∃ e : E n, ∃ s t : ℝ, ‖e‖ = 1 ∧ 0 < s ∧ d = s • horizontal e + t • vertical n ∧
      (solid R u).innerSupportFun d = s * (solid R u).innerSupportFun (horizontal e) := by
  let c := a / w x
  have hc : 0 < c := div_pos ha (w_pos x)
  let e := NormedSpace.normalize x
  have he : ‖e‖ = 1 := NormedSpace.norm_normalize
    (norm_ne_zero_iff.mp (hx.trans_ne hR.ne'))
  have hex : R • e = x := by rw [← hx]; exact NormedSpace.norm_smul_normalize x
  have he' : (c * R) • horizontal e = a • direction x - c • vertical n := by
    have hc' : c * w x = a := div_mul_cancel₀ _ (w_pos x).ne'
    rw [← hc',mul_smul,mul_smul,direction_smul,← smul_sub,horizontal,vertical,
      ← map_sub,← map_smul]
    simp [hex]
  refine ⟨e,c * R,c - b,he,mul_pos hc hR,?_,?_⟩
  · rw [he',hd,sub_smul]
    abel
  rw [← ConvexBody.innerSupportFun_smul_of_nonneg _ _ (mul_pos hc hR).le,he',hd,
    standard_tilt hn hR hu (mem_disk.mpr hx.le) ha.le hb (fun _ => hx),
    standard_tilt hn hR hu (mem_disk.mpr hx.le) ha.le hc.le (fun _ => hx)]

theorem MaxDirection.vertical_zero (hm : MaxDirection K d) (hM : 0 < K.innerSupportFun d)
    {e : E n} {s t : ℝ} (he : ‖e‖ = 1) (hs : 0 < s)
    (hd : d = s • horizontal e + t • vertical n)
    (hp : K.innerSupportFun d = s * K.innerSupportFun (horizontal e)) :
    d = horizontal e := by
  have hu : ‖horizontal e‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [horizontal,ambient_norm_sq]
    simp [he]
  have h₁ := hm.2 (mem_sphere_zero_iff_norm.mpr hu)
  have hl := (mul_le_mul_of_nonneg_left h₁ hs.le)
  have hm' : 1 ≤ s := (mul_le_mul_iff_left₀ hM).mp (by rw [one_mul]; exact hp.le.trans hl)
  have hh : s^2 + t^2 = 1 := by
    have h := congrArg (· ^ 2) hm.1
    rw [hd,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
      show ⟪horizontal e,vertical n⟫ = 0 from vertical_component (e,0),
      norm_smul,norm_smul,hu,vertical_unit,Real.norm_of_nonneg hs.le,
      Real.norm_eq_abs t] at h
    simpa [sq_abs] using h
  have ht : t = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg t])
  have hs' : s = 1 := by nlinarith
  rwa [hs',ht,zero_smul,one_smul,add_zero] at hd

theorem remark_4_7 (hn : 0 < n) (hR : 0 < R) (hu : Cap R u)
    (hm : MaxDirection (solid R u) d) :
    (∃ x : E n, ‖x‖ < R ∧ d = direction x) ∨ ∃ e : E n, ‖e‖ = 1 ∧ d = horizontal e := by
  let M := (solid R u).innerSupportFun d
  have hM : 0 < M := hm.pos hn hR hu
  rcases normal_cases hR d with ⟨b,hb,hd⟩|⟨x,hx,a,b,ha,hb,hr,hd⟩
  · have hh : M ≤ 0 := ConvexBody.innerSupportFun_le_iff.mpr (fun p hp => by
      rw [hd,real_inner_smul_right,inner_neg_right]
      exact mul_nonpos_of_nonneg_of_nonpos hb (neg_nonpos.mpr (solid_upper hn hR hu hp)))
    exact (hM.not_ge hh).elim
  rcases (mem_disk.mp hx).lt_or_eq with hi|hrim
  · have hz := le_antisymm (not_lt.mp fun ht => hi.ne (hr ht)) hb
    rw [hz,zero_smul,sub_zero] at hd
    have h₁ := hm.1
    rw [hd,norm_smul,direction_unit,mul_one,Real.norm_of_nonneg ha.le] at h₁
    exact Or.inl ⟨x,hi,by rwa [h₁,one_smul] at hd⟩
  obtain ⟨e,s,t,he,hs,hd',hp⟩ := outside_support hn hR hu hrim ha hb hd
  exact Or.inr ⟨e,he,hm.vertical_zero hM he hs hd' hp⟩

theorem no_rim_max (hn : 0 < n) (hR : 0 < R) (hu : Cap R u)
    (hx : ‖x‖ = R) : ¬ MaxDirection (solid R u) (direction x) := by
  intro hm
  rcases remark_4_7 hn hR hu hm with ⟨y,hy,he⟩|⟨y,_,he⟩
  · exact hy.ne ((congrArg norm (direction_inj n he)).symm.trans hx)
  have hh := direction_vertical x
  rw [he,horizontal,vertical_component] at hh
  exact (inv_pos.mpr (w_pos x)).ne hh

end CapillaryCM
