import CapillaryCM.StrictPath
import CapillaryCM.Round.RadiusBound

/-! # The horizontal translations in Theorem 5.3
-/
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

variable {Z : unitInterval → E (n+1)} {M : ℝ}

theorem invRoot_continuous (k : ℕ) (h : RegularData θ Φ) :
    ContinuousOn (invRoot k Φ) (unitCap n θ) :=
  fun q hq => ((h.smooth q hq).rpow_const_of_ne (h.positive q hq).ne').continuousWithinAt

theorem pathSupport_continuous (k : ℕ) (h : RegularData θ Φ) (hc : Continuous Z) :
    ContinuousOn (fun p : unitInterval × E (n+1) => pathSupport θ k Φ Z p.1 p.2)
      (univ ×ˢ unitCap n θ) := by
  have hh : ContinuousOn (fun p : unitInterval × E (n+1) => invRoot k Φ p.2)
      (univ ×ˢ unitCap n θ) :=
    (invRoot_continuous k h).comp continuous_snd.continuousOn (fun _ hp => hp.2)
  have he : Continuous (fun p : unitInterval × E (n+1) => (p.1:ℝ)) :=
    continuous_subtypeVal.comp continuous_fst
  exact (((continuous_const.sub he).mul ((weight_cont n θ).comp continuous_snd)).continuousOn.add
    (he.continuousOn.mul hh)).sub (continuous_snd.inner (hc.comp continuous_fst)).continuousOn

theorem path_translation_bound (hθ : Acute θ) (hn : 0 < n) (h : GeneralData θ k Φ)
    (hM : 0 ≤ M) (hu : ∀ q ∈ unitCap n θ, invRoot k Φ q ≤ M)
    (t : unitInterval) (hz : Z t ∈ ground n) (he : Z 1 = 0)
    (hp : ∀ q ∈ unitCap n θ, 0 < pathSupport θ k Φ Z t q) :
    ‖Z t‖ ≤ (Real.sin θ ^ 2 + M) / Real.sin θ := by
  have ha : Round.Nonobtuse θ := ⟨hθ.1,hθ.2.le⟩
  rcases t.2.2.lt_or_eq with ht | ht
  · obtain ⟨Γ,K,ν,hΓ,hf⟩ :=
      (strict_path (Z:=fun _ => 0) hθ hn h ht (by simp [ground])).1
    have hs (q) (hq : q ∈ unitCap n θ) :
        capSupport θ Γ ν q = (1-t.val) * Wide.weight θ q + t.val * invRoot k Φ q := by
      simp only [hf hq,pathSupport,inner_zero_right,sub_zero]
    have hm : Z t ∈ K := by
      refine Round.mem_of_support hn ha hΓ hz (fun q hq => ?_)
      rw [hs _ hq]
      exact (sub_pos.mp (hp q hq)).le
    refine Round.radius_of_support hn ha hΓ (by positivity) (fun q hq => ?_) hm
    rw [hs _ hq]
    have hw := weight_positive (of_acute hθ) hq
    have hi : 0 < invRoot k Φ q := Real.rpow_pos_of_pos (h.positive _ hq) _
    have hl : Wide.weight θ q ≤ Real.sin θ ^ 2 :=
      sub_le_self _ (mul_nonneg hθ.cos_pos.le (mem_unitCap.mp hq).1)
    rw [abs_of_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) hw.le)
      (mul_nonneg t.2.1 hi.le))]
    exact add_le_add ((mul_le_of_le_one_left hw.le (sub_le_self 1 t.2.1)).trans hl)
      ((mul_le_of_le_one_left hi.le t.2.2).trans (hu _ hq))
  have ht' : t = 1 := Subtype.ext ht
  rw [ht',he,norm_zero]
  exact div_nonneg (by positivity) ha.sin.le

theorem path_bounds (hθ : Acute θ) (hdim : 0 < n) (h : GeneralData θ k Φ) (hc : Continuous Z)
    (he : Z 1 = 0) (hz : ∀ t, Z t ∈ ground n) (hp : ∀ t, ∀ q ∈ unitCap n θ, 0 < pathSupport θ k Φ Z t q) :
    (∃ q ∈ unitCap n θ, IsMaxOn (invRoot k Φ) (unitCap n θ) q ∧
      ∀ t, ‖Z t‖ ≤ (Real.sin θ ^ 2 + invRoot k Φ q) / Real.sin θ) ∧
    ∃ r : ℝ, 0 < r ∧ ∀ t, ∀ q ∈ unitCap n θ, r ≤ pathSupport θ k Φ Z t q := by
  have hn : (unitCap n θ).Nonempty :=
    ⟨_,(zeta_bijective n hθ).mapsTo (zero_mem_disk n hθ.tan_pos.le)⟩
  have hK := unitCap_compact n (of_acute hθ)
  obtain ⟨q,hq,hm⟩ := hK.exists_isMaxOn hn (invRoot_continuous k h.toRegularData)
  have hb := path_translation_bound (Z:=Z) hθ hdim h
    (show 0 ≤ invRoot k Φ q from (Real.rpow_pos_of_pos (h.positive q hq) _).le)
    (fun p hh => hm hh)
  refine ⟨⟨q,hq,hm,fun t => hb t (hz t) he (hp t)⟩,?_⟩
  obtain ⟨⟨t,p⟩,ht,hmin⟩ := (isCompact_univ.prod hK).exists_isMinOn
    (Set.univ_nonempty.prod hn) (pathSupport_continuous k h.toRegularData hc)
  exact ⟨_,hp t p ht.2,fun s q hq => hmin (a:=(s,q)) ⟨mem_univ _,hq⟩⟩


theorem capPath_bounds (hθ : Acute θ) (hdim : 0 < n) (h : GeneralData θ k Φ) (hc : Continuous Z)
    (he : Z 1 = 0) (hz : ∀ t, Z t ∈ ground n) (hp : ∀ t, ∀ q ∈ unitCap n θ, 0 < pathSupport θ k Φ Z t q) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, ∀ q ∈ unitCap n θ,
      1/C ≤ capPath θ k Φ Z t q ∧ capPath θ k Φ Z t q ≤ C := by
  obtain ⟨⟨p,hp',hmax,hz'⟩,r,hr,hmin⟩ := path_bounds hθ hdim h hc he hz hp
  let A := Real.sin θ ^ 2 + invRoot k Φ p
  let B := A + A / Real.sin θ
  have ha : 0 < A := add_pos_of_nonneg_of_pos (sq_nonneg _)
    (Real.rpow_pos_of_pos (h.positive p hp') _)
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 (of_acute hθ).2
  have hB : 0 < B := add_pos ha (div_pos ha hs)
  refine ⟨max (B^k) (r^k)⁻¹,(pow_pos hB _).trans_le (le_max_left _ _),fun t q hq => ?_⟩
  have he : ⟪translate θ q,Z t⟫ = ⟪q,Z t⟫ := by
    rw [translate,inner_add_left,real_inner_smul_left,real_inner_comm (Z t) (vertical n),
      show ⟪Z t,vertical n⟫ = 0 from hz t,mul_zero,add_zero]
  have hv := (abs_le.mp (abs_real_inner_le_norm (translate θ q) (Z t))).1
  rw [he,(mem_unitCap.mp hq).2,one_mul] at hv
  have hw : Wide.weight θ q ≤ Real.sin θ ^ 2 :=
    sub_le_self _ (mul_nonneg hθ.cos_pos.le (mem_unitCap.mp hq).1)
  have hupper : pathSupport θ k Φ Z t q ≤ B := by
    have hu := mul_le_of_le_one_left (weight_positive (of_acute hθ) hq).le
      (sub_le_self 1 t.2.1)
    have hq' := mul_le_of_le_one_left
      (Real.rpow_pos_of_pos (h.positive q hq) (-(1/(k:ℝ)))).le t.2.2
    change t.val * invRoot k Φ q ≤ invRoot k Φ q at hq'
    exact add_le_add (add_le_add (hu.trans hw) (hq'.trans (hmax hq)))
      ((neg_le.mp hv).trans (hz' t))
  rw [capPath,one_div]
  exact ⟨inv_anti₀ (pow_pos (hp t q hq) k)
    ((pow_le_pow_left₀ (hp t q hq).le hupper k).trans (le_max_left _ _)), (inv_anti₀ (pow_pos hr _) (pow_le_pow_left₀ hr.le (hmin t q hq) k)).trans
        (le_max_right _ _)⟩

end CapillaryCM
