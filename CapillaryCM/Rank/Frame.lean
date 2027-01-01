import CapillaryCM.Rank.Root
import CapillaryCM.Round.RimSpace

/-! # Contractions in the principal frame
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

variable {H Y : Mat n}

namespace TangentFrame

theorem perp (B : TangentFrame x) (i : RimIndex x) : ⟪x,(B i : E n)⟫ = 0 :=
  mem_rimSpace.mp (B i).2

theorem unit (B : TangentFrame x) (i : RimIndex x) : ‖(B i : E n)‖ = 1 :=
  B.orthonormal.norm_eq_one i

/-- Adjoin the unit conormal to the tangential principal frame. -/
theorem expand (B : TangentFrame x) (hR : 0 < R) (hx : ‖x‖ = R) (a : E n) :
    (⟪x,a⟫ / R^2) • x + ∑ i, ⟪(B i : E n),a⟫ • (B i : E n) = a := by
  obtain ⟨b,t,hb,rfl⟩ := split_radial hR hx a
  let v : rimSpace x := ⟨b,mem_rimSpace.mpr hb⟩
  have hh : ∑ i, ⟪(B i : E n),b⟫ • (B i : E n) = b := by
    have hh := congrArg (rimSpace x).subtype (B.sum_repr v)
    rw [map_sum] at hh
    simp only [map_smul,B.repr_apply_apply,Submodule.coe_inner] at hh
    exact hh
  have ht (i) : ⟪(B i : E n),x⟫ = 0 := (real_inner_comm _ _).trans (B.perp i)
  simp only [inner_add_right,hb,real_inner_smul_right,real_inner_self_eq_norm_sq,
    hx,ht,mul_zero,add_zero,zero_add,mul_div_cancel_right₀ _ (pow_ne_zero 2 hR.ne'),hh,add_comm]

theorem pairing (B : TangentFrame x) (hR : 0 < R) (hx : ‖x‖ = R) (a b : E n) :
    ⟪x,a⟫ / R^2 * ⟪x,b⟫ + ∑ i, ⟪(B i : E n),a⟫ * ⟪(B i : E n),b⟫ = ⟪a,b⟫ := by
  simpa only [inner_add_left,sum_inner,real_inner_smul_left] using
    congrArg (fun v => ⟪v,b⟫) (B.expand hR hx a)

theorem form_sum {ι : Type} [Fintype ι] (A : ι → Mat n) (a b : E n) :
    form (∑ i, A i) a b = ∑ i, form (A i) a b := by
  simp only [← inner_act]
  let L := (ContinuousLinearMap.apply ℝ (E n) a).comp (action n)
  change ⟪L (∑ i, A i),b⟫ = _
  rw [map_sum,sum_inner]
  rfl

theorem resolution (B : TangentFrame x) (hR : 0 < R) (hx : ‖x‖ = R) (hy : Y.IsHermitian) :
    (R^2)⁻¹ • symOuter x (act Y x) + ∑ i, symOuter (B i) (act Y (B i)) = (2:ℝ) • Y := by
  apply form_ext
  intro a b
  rw [form_add,form_smul,form_sum,form_smul]
  have hi (b c : E n) : ⟪act Y b,c⟫ = ⟪b,act Y c⟫ := by
    rw [real_inner_comm _ b,inner_act,inner_act,form_symm hy]
  simp only [symOuter,form_add,outer_form,hi,Finset.sum_add_distrib]
  have ha := B.pairing hR hx (act Y a) b
  have hb := B.pairing hR hx a (act Y b)
  rw [inner_act] at ha
  rw [real_inner_comm _ a,inner_act,form_symm hy b a] at hb
  simp only [div_eq_mul_inv] at ha hb
  linarith only [ha,hb]

end TangentFrame

/-- In a principal direction only the corresponding diagonal entry
contributes to the contraction with the derivative of F. -/
theorem dotF_principal (hk : 1 ≤ k) (hkn : k ≤ n) (hh : H.IsHermitian) (hp : 0 < scaledSigma k 0 H)
    (hu : 0 < R) (ha : ‖a‖ = R) {t : ℝ} (he : act H a = t • a) (Y : Mat n) :
    dotF k H (symOuter a (act Y a)) = 2 * normalEntry R a Y * dotF k H (outer a a) := by
  let c := normalEntry R a Y
  let b := act Y a - c • a
  have hb : ⟪b,a⟫ = 0 := by
    rw [show b = act Y a - c • a from rfl,inner_sub_left,real_inner_smul_left,inner_act,
      real_inner_self_eq_norm_sq,ha]
    unfold c normalEntry
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hu.ne'),sub_self]
  have h₀ : act H a = t • act (Hess w 0) a := by rw [hess_w_zero,act_one,he]
  have hc := lin_cross hk hkn hh hp h₀ hb
  rw [hess_w_zero,act_one] at hc
  have hd : dotF k H (symOuter a b) = 0 := by rw [dotF_eq hp,hc,mul_zero]
  have hY : symOuter a (act Y a) = symOuter a b + (2*c) • outer a a := by
    apply form_ext
    intro v z
    unfold symOuter b
    simp only [form_add,form_smul,outer_form,inner_sub_left,real_inner_smul_left]
    ring
  rw [hY,map_add,hd,zero_add,map_smul,smul_eq_mul]

def TangentFrame.Principal (B : TangentFrame x) (H : Mat n) : Prop :=
  ∀ i, ∃ t : ℝ, act H (B i) = t • (B i : E n)

def TangentFrame.tangentF (B : TangentFrame x) (k : ℕ) (H : Mat n) (i : RimIndex x) :=
  dotF k H (outer (B i) (B i))

theorem TangentFrame.contraction (B : TangentFrame x) (hR : 0 < R) (hx : ‖x‖ = R)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hh : H.IsHermitian) (hp : 0 < scaledSigma k 0 H)
    (he : act H x = normalEntry R x H • x) (hb : B.Principal H) (hy : Y.IsHermitian) :
    dotF k H Y = normalF R k x H * normalEntry R x Y +
      ∑ i, B.tangentF k H i * form Y (B i) (B i) := by
  have hi (i) : dotF k H (symOuter (B i) (act Y (B i))) =
      2 * (B.tangentF k H i * form Y (B i) (B i)) := by
    obtain ⟨_,hl⟩ := hb i
    rw [dotF_principal hk hkn hh hp zero_lt_one (B.unit i) hl,normalEntry,
      one_pow,div_one,tangentF]
    ring
  have hr := congrArg (dotF k H) (B.resolution hR hx hy)
  rw [map_add,map_smul,smul_eq_mul,dotF_principal hk hkn hh hp hR hx he,
    map_sum,map_smul,smul_eq_mul] at hr
  simp_rw [hi] at hr
  rw [← Finset.mul_sum] at hr
  rw [normalF,map_smul,smul_eq_mul]
  linarith only [hr]

theorem TangentFrame.euler (B : TangentFrame x) (hR : 0 < R) (hx : ‖x‖ = R)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hh : H.IsHermitian) (hp : 0 < scaledSigma k 0 H)
    (he : act H x = normalEntry R x H • x) (hb : B.Principal H) :
    (∑ i, B.tangentF k H i * (form H (B i) (B i) - normalEntry R x H)) =
      Froot k H - normalEntry R x H * dotF k H 1 := by
  have hi := B.contraction hR hx hk hkn hh hp he hb isHermitian_one
  have ht := B.contraction hR hx hk hkn hh hp he hb hh
  have hc : normalEntry R x 1 = 1 := by
    rw [normalEntry,form_one,real_inner_self_eq_norm_sq,hx,div_self (pow_ne_zero _ hR.ne')]
  simp only [form_one,real_inner_self_eq_norm_sq,B.unit,one_pow,mul_one,hc] at hi
  rw [Froot_euler hk hkn hp] at ht
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,ht,hi]
  ring

/-- The conormal is principal. Complete it by diagonalizing the symmetric
endomorphism on its invariant orthogonal complement. -/
theorem TangentFrame.exists_principal (hh : H.IsHermitian) {l : ℝ} (he : act H x = l • x) :
    ∃ B : TangentFrame x, B.Principal H := by
  let L : E n →ₗ[ℝ] E n := (action n H).toLinearMap
  have hs : L.IsSymmetric := by
    intro a b
    change ⟪act H a,b⟫ = ⟪a,act H b⟫
    rw [real_inner_comm _ a,inner_act,inner_act,form_symm hh]
  have hi : ∀ a ∈ rimSpace x, L a ∈ rimSpace x := by
    intro a ha
    rw [mem_rimSpace,← hs x a,show L x = l • x from he,real_inner_smul_left,
      mem_rimSpace.mp ha,mul_zero]
  obtain ⟨B,l,hB⟩ := TangentFrame.diagonalize hs hi
  exact ⟨B,fun i => ⟨l i,hB i⟩⟩

theorem angle_of_radius (hR : 0 < R) : ∃ θ : ℝ, Angle θ ∧ R = radius θ := by
  have hθ : Angle (2 * Real.arctan R) :=
    ⟨mul_pos (by norm_num) (Real.arctan_pos.mpr hR),by linarith [Real.arctan_lt_pi_div_two R]⟩
  exact ⟨_,hθ,by rw [radius_eq_tan_half hθ,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.tan_arctan]⟩

/-- A Robin function in stereographic coordinates defines a capillary
function on the closed cap, with no positivity assumption. -/
theorem capillary_of_robin (hθ : Angle θ) (hu : C2 (radius θ) u) (hr : Robin (radius θ) u) :
    ∃ σ, Represents θ σ u ∧ CapillaryFunction θ σ := by
  let σ := rescale u ∘ (project ∘ translate θ)
  have he : Represents θ σ u := by
    intro x _
    simp only [Function.comp_apply,σ,translate_model,project_stereo]
  refine ⟨σ,he,?_,?_⟩
  · intro q hq
    have hh := project_on_cap hθ hq
    exact ((rescale_regular (hu _ hh.1)).comp q (hh.2.2.of_le (by simp))).contDiffWithinAt
  rintro q ⟨hq,hg⟩
  obtain ⟨x,hx,rfl⟩ := (model_bijective n hθ).surjOn hq
  have hh := (model_rim hθ).mp hg
  exact (he.boundary_iff hθ hu hh).mpr (hr _ hh)

/-- Lemma 2.4 in the frame used for the differentiated equation. -/
theorem mixed_entry_zero (hR : 0 < R) (hu : C2 R u) (hr : Robin R u)
    (hx : ‖x‖ = R) (ha : ⟪x,a⟫ = 0) : form (tensorMat u x) a x = 0 := by
  obtain ⟨θ,hθ,rfl⟩ := angle_of_radius hR
  obtain ⟨σ,he,hs⟩ := capillary_of_robin hθ hu hr
  have hh := lemma_2_4 hθ hs hx ha
  have ht := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  rw [hessian,translate_model,project_stereo,conormal_orthogonal hθ ha,mul_zero,
    sub_zero,he.form hθ hu (mem_disk.mpr hx.le),stereoOblique,← inner_act,
    real_inner_smul_right,inner_act] at hh
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (scale_pos x).ne'))).resolve_left
    (inv_ne_zero ht.ne')

end CapillaryCM.Round
