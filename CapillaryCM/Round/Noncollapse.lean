import CapillaryCM.Round.JetRadii

/-! # The integral contradiction in Lemma 5.1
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

/-- The assumptions of Lemma 5.1 for one member of the sequence. -/
structure Controlled (θ : ℝ) (k : ℕ) (M : ℝ≥0) (δ : ℝ)
    (Γ : Set (E (n+1))) (K : Solid (n+1)) (ν : E (n+1) → E (n+1)) : Prop where
  surface : CapillarySurface θ Γ K ν
  centered : BalancedOnCap θ (capSupport θ Γ ν)
  bound : C2Bound θ M (capSupport θ Γ ν)
  lower : ∀ q ∈ unitCap n θ, δ ≤ roundSigma θ k (capSupport θ Γ ν) q

namespace Controlled

theorem positive (h : Controlled θ k M δ Γ K ν) (hn : 0 < n) (hθ : Nonobtuse θ)
    (he : Represents θ (capSupport θ Γ ν) u) : Positive (radius θ) u := by
  intro x hx
  have hp := steiner_pos hn hθ h.surface h.centered ((model_bijective n hθ.angle).mapsTo hx)
  rw [he.eq hx] at hp
  exact pos_of_mul_pos_right hp (scale_pos _).le

theorem zero_mem (h : Controlled θ k M δ Γ K ν) (hn : 0 < n) (hθ : Nonobtuse θ) :
    (0:E (n+1)) ∈ K := by
  obtain ⟨u,hu,he,_⟩ := h.bound
  have hh := he.supported hθ.angle h.surface (fun _ _ => hu.contDiffAt)
  apply (hh.iff hn hθ).mpr
  refine ⟨by rw [inner_zero_left],fun x hx => ?_⟩
  rw [inner_zero_left]
  exact (mul_pos (scale_pos x) (h.positive hn hθ he x hx)).le

theorem mixed_lower (h : Controlled θ k M δ Γ K ν) (hθ : Angle θ)
    (hkn : k ≤ n) (he : Represents θ (capSupport θ Γ ν) u)
    (hc : C2 (radius θ) u) (hx : x ∈ disk n (radius θ)) :
    δ / (n.choose k:ℝ) ≤ md k (tensorMat u x) 1 := by
  have hh := h.lower _ ((model_bijective n hθ).mapsTo hx)
  rw [he.sigma hθ hc hx hkn,scaled_zero,mul_comm] at hh
  exact (div_le_iff₀ (by exact_mod_cast Nat.choose_pos hkn : 0 < (n.choose k:ℝ))).mpr hh

end Controlled

theorem mixed_noncollapse (hθ : Nonobtuse θ) (hk : 1 ≤ k) (hkn : k ≤ n) (hδ : 0 < δ)
    (M : ℝ≥0) :
    ∃ c > (0:ℝ), ∀ {Γ : Set (E (n+1))} {K : Solid (n+1)} {ν : E (n+1) → E (n+1)},
      Controlled θ k M δ Γ K ν → ∃ q ∈ unitCap n θ, c ≤ capSupport θ Γ ν q := by
  obtain ⟨v,hv,ho,hp,hb,_⟩ := standard_model (hk.trans hkn) hθ.angle
  have hd : C2 (radius θ) v := fun _ _ => hv.contDiffAt.of_le (by simp)
  obtain ⟨m,hm,hl⟩ := compact_positive (disk_compact n _) hd.cont hp
  let B := (3 * (M:ℝ))^(k-1) + 1
  have hB : 0 < B := by unfold B; positivity
  have hnk : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkn
  let d := δ / (n.choose k:ℝ)
  have he' : 0 < d := div_pos hδ hnk
  refine ⟨m*d/B,by positivity,?_⟩
  intro Γ K ν h
  obtain ⟨u,hu,he,hj⟩ := h.bound
  have hc : C2 (radius θ) u := fun _ _ => hu.contDiffAt
  have hs := he.strict hθ.angle h.surface hc
  have hr := radius_pos hθ.angle
  have hi := minkowski_disk hr hk hkn hu (he.supported hθ.angle h.surface hc).robin hd hb
    (fun _ hx => ho.model_tensor hθ.angle hd hx)
  by_contra! hsmall
  have hlt (x) (hx : x ∈ disk n (radius θ)) :
      scale x ^ (n+1) * (u x * md (k-1) (tensorMat u x) 1) <
      scale x ^ (n+1) * (v x * md k (tensorMat u x) 1) := by
    have hu' := h.positive (hk.trans hkn) hθ he x hx
    have hh := hsmall _ ((model_bijective n hθ.angle).mapsTo hx)
    rw [he.eq hx] at hh
    have hm' := (le_mul_of_one_le_left hu'.le (sub_nonneg.mp (hθ.up hx))).trans_lt hh
    have hh' : md (k-1) (tensorMat u x) 1 ≤ B :=
      (jet_md hθ hc hs hj hx (by omega)).trans (le_add_of_nonneg_right zero_le_one)
    refine mul_lt_mul_of_pos_left ?_ (pow_pos (scale_pos _) _)
    exact (mul_le_mul_of_nonneg_left hh' hu'.le).trans_lt
      (((lt_div_iff₀ hB).mp hm').trans_le (mul_le_mul (hl _ hx)
        (h.mixed_lower hθ.angle hkn he hc hx) he'.le (hp _ hx).le))
  have hcont (z : E n → ℝ) (hz : C2 (radius θ) z) (j : ℕ) :
      ContinuousOn (fun x => scale x ^ (n+1) * (z x * md j (tensorMat u x) 1)) (disk n (radius θ)) :=
    ((scale_smooth n).continuous.continuousOn.pow _).mul
      (hz.cont.mul (md_cont (tensor_cont hc) continuousOn_const j))
  exact (Center.integral_strict hr (hcont u hc (k-1)) (hcont v hd k)
    (fun _ hx => (hlt _ hx).le) ⟨0,zero_mem_disk n hr.le,hlt 0 (zero_mem_disk n hr.le)⟩).ne hi.symm

end CapillaryCM.Round
