import CapillaryCM.SphericalPath
import CapillaryCM.ModelDatum
import CapillaryCM.Realization

/-! # The initial solution and the strictly convex part of the homotopy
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

variable {Z : unitInterval → E (n+1)}

theorem capPath_first (θ : ℝ) (k : ℕ) (Φ : E (n+1) → ℝ) (hz : Z 0 = 0) :
    capPath θ k Φ Z 0 = modelDatum θ k := by
  ext
  simp [capPath,pathSupport,hz,modelDatum]

theorem join_chart (hθ : Acute θ) (he : EqOn φ (Wide.pull θ Φ) (disk n (Real.tan θ)))
    (t : unitInterval) (hz : Z t = horizontal z) :
    EqOn (support (Center.gap (join (Real.tan θ) (root k φ) t) z))
      (Wide.pull θ (pathSupport θ k Φ Z t)) (disk n (Real.tan θ)) := by
  intro x hx
  have hw : Wide.weight θ (zeta (Real.tan θ) x) = support (model (Real.tan θ)) x :=
    weight_pull hθ x
  have hf : φ x = Φ (zeta (Real.tan θ) x) := he hx
  simp only [Wide.pull,Function.comp_apply,pathSupport,hz,horizontal_zeta,hw,
    support,Center.gap,join,Pi.add_apply,Pi.smul_apply,smul_eq_mul,root_eq,hf,invRoot]
  field_simp [(w_pos x).ne']

theorem strict_path (hθ : Acute θ) (hn : 0 < n) (h : GeneralData θ k Φ) {t : unitInterval}
    (ht : t.val < 1) (hz : Z t ∈ ground n) :
    (∃ (Γ : Set (E (n+1))) (K : Solid (n+1)) (ν : E (n+1) → E (n+1)),
      CapillarySurface θ Γ K ν ∧
      EqOn (capSupport θ Γ ν) (pathSupport θ k Φ Z t) (unitCap n θ)) ∧
    ∀ q ∈ unitCap n θ, ∀ b : E n, b ≠ 0 → 0 < capTau θ (pathSupport θ k Φ Z t) q b b := by
  obtain ⟨φ,hφ,he⟩ := h.extend hθ
  obtain ⟨⟨z,r⟩,hr⟩ := (ambient n).surjective (Z t)
  have heq : r = 0 := (vertical_component (z,r)).symm.trans (hr.symm ▸ hz)
  subst r
  let v := Center.gap (join (Real.tan θ) (root k φ) t) z
  have hc : Cap (Real.tan θ) v :=
    (join_strict hφ.robin ⟨t.2.1,ht⟩).sub_linear (innerSL ℝ z)
  have hs : Smooth (Real.tan θ) v :=
    smooth_gap (join_smooth (root_smooth k hφ.smooth hφ.pos) t) z
  obtain ⟨hi,hg,_,_⟩ := theorem_2_5_chart hn hθ hc hs
  rw [hi] at hg
  have hp := join_chart (k:=k) hθ he t (z:=z) (Z:=Z) hr.symm
  refine ⟨⟨_,_,_,hg,?_⟩,?_⟩
  · intro q hq
    obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
    exact ((support_chart hg hθ hc rfl) hx).symm.trans (hp hx)
  intro q hq b hb
  obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
  have hd : C2 (Real.tan θ) (support v) := fun _ h => support_cd2 (hc.reg _ h)
  rw [capTau_zeta hθ hx hd hp,tau_support (hc.reg _ hx)]
  exact div_pos (hc.pos _ hx b hb) (w_pos x)

theorem capPath_invRoot (hk : 1 ≤ k) (t : unitInterval)
    (hp : 0 < pathSupport θ k Φ Z t q) :
    invRoot k (capPath θ k Φ Z t) q = pathSupport θ k Φ Z t q := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  rw [invRoot,capPath,← Real.rpow_natCast,← Real.rpow_neg hp.le,
    ← Real.rpow_mul hp.le,show -(k:ℝ) * -(1/k) = 1 by field_simp,Real.rpow_one]

theorem capPath_last (hk : 1 ≤ k) (h : RegularData θ Φ) (hz : Z 1 = 0) :
    EqOn (capPath θ k Φ Z 1) Φ (unitCap n θ) := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  intro q hq
  have he : pathSupport θ k Φ Z 1 q = invRoot k Φ q := by simp [pathSupport,hz]
  rw [capPath,he,invRoot,← Real.rpow_natCast,← Real.rpow_mul (h.positive _ hq).le,
    show -(1/(k:ℝ)) * k = -1 by field_simp,Real.rpow_neg_one,inv_inv]

theorem path_strict_root (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k < n)
    (h : GeneralData θ k Φ) {t : unitInterval} (ht : t.val < 1) (hz : Z t ∈ ground n)
    (hp : ∀ q ∈ unitCap n θ, 0 < pathSupport θ k Φ Z t q) :
    ∀ q ∈ unitCap n θ, ∀ b : E n, b ≠ 0 →
      0 < capTau θ (invRoot k (capPath θ k Φ Z t)) q b b := by
  obtain ⟨φ,hφ,he⟩ := h.extend hθ
  obtain ⟨⟨z,r⟩,hr⟩ := (ambient n).surjective (Z t)
  have heq : r = 0 := (vertical_component (z,r)).symm.trans (hr.symm ▸ hz)
  subst r
  let v := Center.gap (join (Real.tan θ) (root k φ) t) z
  have hv : Cap (Real.tan θ) v :=
    (join_strict hφ.robin ⟨t.2.1,ht⟩).sub_linear (innerSL ℝ z)
  have hc : C2 (Real.tan θ) (support v) := fun _ hx => support_cd2 (hv.reg _ hx)
  have hv' := join_chart (k:=k) hθ he t (z:=z) (Z:=Z) hr.symm
  have hd : EqOn (support v) (Wide.pull θ (invRoot k (capPath θ k Φ Z t)))
      (disk n (Real.tan θ)) := fun _ hx =>
    (hv' hx).trans (capPath_invRoot hk t (hp _ ((zeta_bijective n hθ).mapsTo hx))).symm
  intro q hq b hb
  obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
  rw [capTau_zeta hθ hx hc hd,← capTau_zeta hθ hx hc hv']
  exact (strict_path hθ (by omega) h ht hz).2 _ hq _ hb

end CapillaryCM
