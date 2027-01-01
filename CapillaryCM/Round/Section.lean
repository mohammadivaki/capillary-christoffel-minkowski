import CapillaryCM.Round.Height

/-! # The inradius and the height of the cone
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

open scoped NNReal
variable {M : ℝ≥0} {δ : ℝ} {S : ℕ → Set (E (n+1))} {N : ℕ → E (n+1) → E (n+1)}
    {C : ℕ → Solid (n+1)} {U : ℕ → E n → ℝ} {p : E (n+1)}

theorem contact_edge (hr : Robin R u) (hx : ‖x‖ = R) :
    contact u x = horizontal (gradient u x) := by
  simp [contact,foot,altitude,height_boundary hr hx,horizontal]

theorem edge_lip (hθ : Angle θ) (h : CapillarySurface θ Γ K ν)
    (he : Represents θ (capSupport θ Γ ν) u) (hc : C2 (radius θ) u)
    (hB : 0 < B) (hb : RadiusBound Γ ν B) :
    LipOnRim (radius θ) (2*B) (gradient u) := by
  have hr := (he.supported hθ h hc).robin
  have hl (x) (hx : x ∈ disk n (radius θ)) : ‖fderiv ℝ (contact u) x‖ ≤ 2*B := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a =>
      (he.deriv_bound hθ h hc hB hb hx a).trans ?_
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (scale_upper x) hB.le).trans_eq
      (mul_comm _ _)) (norm_nonneg _)
  intro x hx y hy
  have hh := (disk_convex n _).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => contact_diff (hc z hz)) hl (mem_disk.mpr hx.le) (mem_disk.mpr hy.le)
  rw [contact_edge hr hy,contact_edge hr hx,horizontal,horizontal,← map_sub] at hh
  have hn := ambient_norm_sq ((gradient u y,(0:ℝ)) - (gradient u x,0))
  simp only [Prod.fst_sub,Prod.snd_sub,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,add_zero] at hn
  rwa [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hn] at hh

/-- For a curve the boundary of the base has no tangent directions.
In that case integrate the bound for the inverse Gauss map on the disk. -/
theorem lemma_4_1_all (hn : 0 < n) (hθ : Nonobtuse θ) (h : CapillarySurface θ Γ K ν)
    (hB : 0 < B) (hb : RadiusBound Γ ν B) :
    outerRadius (sectionBase K) ^ 2 / innerRadius (sectionBase K) ≤ 128 * Real.sin θ * B := by
  by_cases hn' : 2 ≤ n
  · exact lemma_4_1 hn' hθ h hB hb
  obtain ⟨u,hu,he⟩ := Represents.extend (m:=2) hθ.angle (lemma_2_2_boundary hθ.angle h).regular
  have hc : C2 (Wide.radius θ) u := fun _ _ => hu.contDiffAt
  have hs := he.supported hθ.angle h hc
  have hi := hs.centered_support hθ hu.continuous h.interior
  obtain ⟨z,hz⟩ := hi.interior
  have hr := radius_pos hθ.angle
  have hb' : radius θ ≤ Real.sin θ := by
    let a := radius θ • e (⟨0,hn⟩ : Fin n)
    have ha : ‖a‖ = radius θ := by
      rw [show a = _ from rfl,norm_smul,Real.norm_of_nonneg hr.le,norm_e,mul_one]
    rw [← rim_sin hθ.angle ha]
    exact le_mul_of_one_le_left hr.le (sub_nonneg.mp (hθ.up (mem_disk.mpr ha.le)))
  have hh := hs.base_eq hn hθ
  refine ((hs.contact_base hn hθ).radius_bound hn hr (by positivity)
    (edge_lip hθ.angle h he hc hB hb) ?_ ?_).trans ?_
  · rw [hh]
    exact Center.base_compact hr hc.cont
  · rw [hh]
    exact ⟨_,hz.mem⟩
  nlinarith [mul_le_mul_of_nonneg_right hb' hB.le,mul_pos hr hB]

theorem lemma_4_1_sup (hn : 0 < n) (hθ : Nonobtuse θ) (h : CapillarySurface θ Γ K ν) :
    outerRadius (sectionBase K) ^ 2 / innerRadius (sectionBase K) ≤
      128 * Real.sin θ * sSup (radiiSet Γ ν) := by
  obtain ⟨B,hB,hm⟩ := maximum_radius hn hθ.angle h
  rw [hm.csSup_eq]
  exact lemma_4_1_all hn hθ h hB (fun p hp _ hr => hm.2 ⟨p,hp,hr⟩)

theorem Controlled.section (h : Controlled θ k M δ Γ K ν) (hn : 0 < n) (hθ : Nonobtuse θ) :
    IsCompact (sectionBase K) ∧ (0:E n) ∈ interior (sectionBase K) := by
  obtain ⟨u,hu,he,_⟩ := h.bound
  have hc : C2 (Wide.radius θ) u := fun _ _ => hu.contDiffAt
  have hr := radius_pos hθ.angle
  have hp := h.positive hn hθ he
  rw [(he.supported hθ.angle h.surface hc).base_eq hn hθ,
    ← Center.inside_iff hu.continuous (hp _ (zero_mem_disk n hr.le))]
  refine ⟨Center.base_compact hr hc.cont,fun x hx => ?_⟩
  simpa [Center.gap] using hp x hx

end CapillaryCM.Round
