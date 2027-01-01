import CapillaryCM.Full.Curvature
import CapillaryCM.PolynomialRobin

/-! # Solving the corrected constant coefficient problem

Adapted from the approximation and coercivity proofs in CapillaryLp for the full
Robin space, including the horizontal translation modes.
-/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.FullDisk

open CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise
open PolynomialData MeasureTheory

variable {A : E n → DualMat n} {c : E n → ℝ} {T : Lin n R α} {k : ℕ}

theorem limit_equation (hR : 0 < R) (h : Represents T A c) (hb : β ≤ α)
    {z : Solution n R α} {v : ℕ → Solution n R α}
    (ht : Tendsto (fun j => inclusion hb (v j)) atTop (𝓝 (inclusion hb z))) (p : disk n R) :
    Tendsto (fun j => (T (v j)).val p) atTop (𝓝 ((T z).val p)) := by
  let F (d : Fields n) := A p (matOf n d.2.2) - c p * d.1
  have hc : Continuous F :=
    ((A p).continuous.comp ((matOf n).continuous.comp (continuous_snd.comp continuous_snd))).sub
      (continuous_const.mul continuous_fst)
  have he (u : Solution n R α) : (T u).val p = F (u.val p) := by
    rw [← raw_coe,h.equation _ _ p.2,jet_at hR u p]
    simp [F,matOf_Hess]
  simp_rw [he]
  have hi := eval_limit ht p
  simp only [inclusion_at] at hi
  exact (hc.tendsto _).comp hi

theorem approximate {f : E n → ℝ} {K : ℝ≥0} (hR : 0 < R) (hα : 0 < α) (ha : α ≤ 1)
    (hf : HolderOnWith K α f (disk n R)) :
    ∃ B : ℝ≥0, ∃ p : ℕ → E n → ℝ, (∀ j, p j ∈ poly n (2*j)) ∧
      (∀ j, HolderOnWith B α (p j) (disk n R)) ∧
      (∀ j, ∀ x ∈ disk n R, |p j x| ≤ B) ∧
      ∀ x ∈ disk n R, Tendsto (fun j => p j x) atTop (𝓝 (f x)) := by
  obtain ⟨B,hB,hb⟩ := extend_holder hR hα ha hf
  let g := extend R f
  let T := 2*R+1
  have hT : 0 < T := by unfold T; positivity
  have hc : Continuous g := hB.continuous hα
  let p (j : ℕ) := (normalizer n T j)⁻¹ • moment T j g
  let q (j : ℕ) := average T j g
  have heq (j : ℕ) (x : E n) (hx : x ∈ disk n R) : p j x = q j x := by
    have hz (y : E n) (hy : T-R ≤ ‖y‖) : g y = 0 :=
      extend_zero f (by unfold T at hy; linarith)
    change (normalizer n T j)⁻¹ * moment T j g x = average T j g x
    rw [average_moment hx hz j,div_eq_inv_mul]
  refine ⟨B,p,fun j => Submodule.smul_mem _ _ (moment_poly hc.continuousOn j),?_,?_,?_⟩
  · intro j
    refine HolderOnWith.of_dist_le fun x hx y hy => ?_
    rw [heq j x hx,heq j y hy]
    exact (average_holder hT hα hB j).dist_le _ _
  · intro j x hx
    rw [heq j x hx]
    exact average_bound hb hT j x
  · intro x hx
    have h := average_tendsto hc hb hT x
    rw [show g x = f x from extend_eq hR f hx] at h
    exact h.congr (fun j => (heq j _ hx).symm)

open CapillaryCM (momentForm momentForm_cont firstMoment firstMoment_add firstMoment_smul
  firstMoment_congr)

def momentMap (n : ℕ) (R : ℝ) : H n R 0 ℝ →ₗ[ℝ] Form n where
  toFun := fun v => firstMoment R (raw v)
  map_add' v w := by rw [raw_add,firstMoment_add (raw_cont _) (raw_cont _)]
  map_smul' t v := by rw [raw_smul,firstMoment_smul]; rfl

theorem momentMap_bound (n : ℕ) (R : ℝ) :
    ∃ C : ℝ, ∀ u, ‖momentMap n R u‖ ≤ C * ‖u‖ := by
  obtain ⟨B,hB⟩ := (disk_compact n R).exists_bound_of_continuousOn (momentForm_cont n R)
  refine ⟨B * volume.real (disk n R),fun v => ?_⟩
  rw [mul_comm _ ‖v‖,← mul_assoc]
  apply norm_setIntegral_le_of_norm_le_const (disk_compact n R).measure_lt_top
  intro x hx
  rw [norm_smul]
  exact mul_le_mul (raw_bound _ hx) (hB _ hx) (norm_nonneg _) (norm_nonneg _)

def momentCLM (n : ℕ) (R : ℝ) : H n R 0 ℝ →L[ℝ] Form n :=
  (momentMap n R).mkContinuous (momentMap_bound n R).choose (momentMap_bound n R).choose_spec

def correction (R : ℝ) (ha : α ≤ 1) : Solution n R 0 →L[ℝ] Target n R α :=
  let b := (pack_c1 (R:=R) (n:=n) ha (f:=id) contDiffOn_id).choose
  let L : Form n →L[ℝ] H n R α ℝ := LinearMap.toContinuousLinearMap {
    toFun := fun T => HolderSpace.compLeftL T b
    map_add' := by intros; exact HolderSpace.ext fun _ => rfl
    map_smul' := by intros; exact HolderSpace.ext fun _ => rfl }
  project ∘L L ∘L momentCLM n R ∘L value

def horizontalMoment (R : ℝ) (hα : 0 < α) (ha : α ≤ 1) : Lin n R α :=
  correction R ha ∘L inclusion hα.le

theorem horizontalMoment_apply (R : ℝ) (hα : 0 < α) (ha : α ≤ 1)
    (v : Solution n R α) (p : disk n R) :
    (horizontalMoment (n:=n) R hα ha v).val p = firstMoment R (lift v) p := by
  change firstMoment R (raw (value (inclusion hα.le v)))
      ((pack_c1 (R:=R) (n:=n) ha (f:=id) contDiffOn_id).choose p) = _
  rw [(pack_c1 (R:=R) (n:=n) ha (f:=id) contDiffOn_id).choose_spec p,
    ← firstMoment_congr (lift_in _),lift_inclusion]
  rfl

theorem horizontalMoment_compact (R : ℝ) (hα : 0 < α) (ha : α ≤ 1) :
    IsCompactOperator (horizontalMoment (n:=n) R hα ha) :=
  (inclusion_compact hα).clm_comp (correction R ha)

theorem corrected_coercive (h : Represents T A c) (hn : 0 < n) (hR : 0 < R)
    (hα : 0 < α) (ha : α < 1) (hi : Function.Injective (T + horizontalMoment (n:=n) R hα ha.le)) :
    ∃ C : ℝ, 0 < C ∧ ∀ v, ‖v‖ ≤ C * ‖(T + horizontalMoment (n:=n) R hα ha.le) v‖ := by
  obtain ⟨C,hC⟩ := h.estimate hn hR hα ha
  let L := correction (n:=n) R ha.le
  let D := T + horizontalMoment (n:=n) R hα ha.le
  have hh (v) : ‖v‖ ≤ |C| * (1 + ‖L‖) * (‖D v‖ + ‖inclusion hα.le v‖) := by
    have he : T v = D v - L (inclusion hα.le v) := by
      change T v = T v + _ - _
      exact (add_sub_cancel_right _ _).symm
    have hb := norm_sub_le (D v) (L (inclusion hα.le v))
    rw [← he] at hb
    refine (hC v).trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans ?_)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    nlinarith only [hb,L.le_opNorm (inclusion hα.le v),mul_nonneg (norm_nonneg L) (norm_nonneg (D v))]
  obtain ⟨_,_,hK,hb⟩ :=
    ContinuousLinearMap.exists_compact_estimate_of_norm_le_mul_add_norm (inclusion_compact hα) hh
  have hd : Disjoint D.ker ⊤ := by rw [LinearMap.ker_eq_bot.mpr hi]; exact disjoint_bot_left
  obtain ⟨a,ha',he⟩ := D.exists_pos_mul_norm_le_of_compact_estimate hK hb
    (M:=⊤) (by rw [Submodule.top_coe]; exact isClosed_univ) hd
  refine ⟨a⁻¹,by positivity,fun v => ?_⟩
  rw [le_inv_mul_iff₀ ha']
  exact he v Submodule.mem_top

def Base (T : Lin n R α) (k : ℕ) : Prop :=
  ∀ v : Solution n R α, ∀ p : disk n R,
    (T v).val p = (k:ℝ) * baseForm n k (Hess (lift v) p)

theorem Base.polynomial (h : Base T k) (hn : 0 < n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hR : 0 < R) (hα : 0 < α) (ha : α ≤ 1) {f : E n → ℝ} {m : ℕ} (hf : f ∈ poly n m) :
    ∃ v, ∀ p : disk n R, ((T + horizontalMoment (n:=n) R hα ha) v).val p = f p := by
  obtain ⟨u,hu,hr,he⟩ := CapillaryCM.PolynomialRobin.solve hn hk hkn hR hf
  have hc : C3 R u := fun _ _ => (hu.of_le (by simp : (3:WithTop ℕ∞) ≤ ∞)).contDiffAt
  obtain ⟨v,hv⟩ := bundle_c3 ha hc hr
  refine ⟨v,fun p => ?_⟩
  change (T v).val p + (horizontalMoment (n:=n) R hα ha v).val p = _
  rw [h v p,horizontalMoment_apply,disk_Hess_eq hR (lift_c2 hR v) hc.c2 hv p.2,
    firstMoment_congr hv,he]

theorem Base.surjective (h : Base T k) (hn : 0 < n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hR : 0 < R) (hα : 0 < α) (ha : α < 1) (hr : Represents T A c)
    (hi : Function.Injective (T + horizontalMoment (n:=n) R hα ha.le)) :
    Function.Surjective (T + horizontalMoment (n:=n) R hα ha.le) := by
  obtain ⟨C,hc,hC⟩ := corrected_coercive hr (by omega) hR hα ha hi
  intro f
  obtain ⟨B,p,hp,hb,hb',ht⟩ := approximate hR hα ha.le (raw_holder f.val)
  choose v hv using fun j => h.polynomial hn hk hkn hR hα ha.le (hp j)
  let D := T + horizontalMoment (n:=n) R hα ha.le
  have hbv (j : ℕ) : ‖v j‖ ≤ C * (B+B:ℝ) := by
    refine (hC _).trans (mul_le_mul_of_nonneg_left ?_ hc.le)
    refine HolderSpace.norm_le_of_norm_le_of_holderWith (f:=(D (v j)).val) B.coe_nonneg
      (fun x => ?_) ?_
    · change ‖((T + horizontalMoment (n:=n) R hα ha.le) (v j)).val x‖ ≤ _
      rw [hv j,Real.norm_eq_abs]
      exact hb' _ _ x.2
    · have he : ((D (v j)).val : disk n R → ℝ) = (disk n R).domRestrict (p j) := funext (hv j)
      rw [he]
      exact (hb j).holderWith
  obtain ⟨z,w,hw,hz⟩ := bounded_subsequence hα hbv
  refine ⟨z,Subtype.ext (HolderSpace.ext fun x => ?_)⟩
  have he := (ht _ x.2).comp hw.tendsto_atTop
  rw [raw_coe] at he
  have hp := (((evalT x).comp (correction (n:=n) R ha.le)).continuous.tendsto _).comp hz
  have hl := (limit_equation hR hr hα.le (v:=v ∘ w) hz x).add hp
  exact tendsto_nhds_unique hl (he.congr fun j => (hv _ _).symm)

end CapillaryLp.FullDisk
