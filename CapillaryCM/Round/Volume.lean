import CapillaryCM.Round.Section
import CapillaryCM.Cone
import CapillaryCM.Inball

/-! # Theorem 5.2 for all nonobtuse angles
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

variable {c t : ℝ}

def sectionSupport (K : Solid (n+1)) (x : E n) :=
  sSup ((fun p => ⟪p,x⟫) '' sectionBase K)

def BaseLower (K : Solid (n+1)) (c : ℝ) :=
  ∃ x : E n, ‖x‖ = 1 ∧ c ≤ sectionSupport K x

theorem BaseLower.outer (hb : BaseLower K c) (h : Controlled θ k M δ Γ K ν)
    (hn : 0 < n) (hθ : Nonobtuse θ) : c/2 ≤ outerRadius (sectionBase K) := by
  obtain ⟨hc,hi⟩ := h.section hn hθ
  have hz := interior_subset hi
  obtain ⟨x,hx,hl⟩ := hb
  have hh : sectionSupport K x ≤ diam (sectionBase K) := by
    refine csSup_le ⟨_,mem_image_of_mem _ hz⟩ ?_
    rintro _ ⟨p,hp,rfl⟩
    refine (real_inner_le_norm p x).trans ?_
    rw [hx,mul_one,← dist_zero_right]
    exact dist_le_diam_of_mem hc.isBounded hp hz
  exact (div_le_div_of_nonneg_right (hl.trans hh) (by norm_num : (0:ℝ) ≤ 2)).trans
    (outerRadius_bounds hc ⟨_,hz⟩).1

def lowerRadius (θ c : ℝ) (M : ℝ≥0) :=
  (c/2)^2 / (128 * Real.sin θ * (3*(M:ℝ)+1))

theorem lowerRadius_pos (hθ : Nonobtuse θ) (hc : 0 < c) (M : ℝ≥0) :
    0 < lowerRadius θ c M := by
  have ht := hθ.sin
  unfold lowerRadius
  positivity

theorem BaseLower.ball (hb : BaseLower K c) (h : Controlled θ k M δ Γ K ν)
    (hn : 0 < n) (hθ : Nonobtuse θ) (hc : 0 < c) :
    lowerRadius θ c M ≤ innerRadius (sectionBase K) ∧
      ∃ z, closedBall z (innerRadius (sectionBase K)) ⊆ sectionBase K := by
  obtain ⟨hk,hi⟩ := h.section hn hθ
  obtain ⟨r,hr,hz⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  have he := hr.trans_le (le_innerRadius hn hk hr.le hz)
  have hB := h.bound.radii hθ h.surface
  have h₁ := lemma_4_1_all hn hθ h.surface (by positivity : 0 < 3*(M:ℝ)+1)
    (fun p hp b hbb => (hB p hp b hbb).trans (le_add_of_nonneg_right zero_le_one))
  have hs := hθ.sin
  have h₂ : (c/2)^2 / (128 * Real.sin θ * (3*(M:ℝ)+1)) ≤ innerRadius (sectionBase K) :=
    (div_le_iff₀' (by positivity)).mpr
      ((pow_le_pow_left₀ (by positivity) (hb.outer h hn hθ) 2).trans ((div_le_iff₀ he).mp h₁))
  exact ⟨h₂,maximal_inball hn hk ⟨_,interior_subset hi⟩ he⟩

theorem cone_bound (hr : 0 < r) (hz : closedBall z r ⊆ sectionBase K)
    (ht : 0 < t) (ha : t ≤ K.innerSupportFun (vertical n)) :
    ballVol n r * (t/(n+1:ℝ)) ≤ volume.real (K : Set (E (n+1))) := by
  obtain ⟨p,hp,he⟩ := K.exists_mem_inner_eq_innerSupportFun (vertical n)
  obtain ⟨⟨q,H⟩,rfl⟩ := (ambient n).surjective p
  rw [vertical_component] at he
  have hl : t ≤ H := ha.trans_eq he.symm
  let L := (ambient n) ⁻¹' (K : Set (E (n+1)))
  have hk : IsCompact L := (ambient n).toHomeomorph.isClosedEmbedding.isCompact_preimage K.isCompact
  have hc : Convex ℝ L := K.convex.linear_preimage (ambient n).toLinearEquiv.toLinearMap
  have hh : volume L = volume (K : Set (E (n+1))) :=
    (ambient_preserves n).measure_preimage K.isCompact.measurableSet.nullMeasurableSet
  rw [measureReal_def,← hh,← measureReal_def]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hl (by positivity : 0 ≤ (n+1:ℝ)))
    (ballVol_pos n hr).le).trans ?_
  exact cone_volume (p:=q) (z:=z) hk hc hp (fun _ hy => hz hy) hr (ht.trans_le hl)

theorem theorem_5_2 (hθ : Nonobtuse θ) (hk : 1 ≤ k) (hkn : k ≤ n) (hδ : 0 < δ)
    (M : ℝ≥0) (hc : 0 < c) :
    ∃ b > (0:ℝ), ∀ (Γ : Set (E (n+1))) (K : Solid (n+1)) (ν : E (n+1) → E (n+1)),
      Controlled θ k M δ Γ K ν → BaseLower K c → b ≤ volume.real (K : Set (E (n+1))) := by
  obtain ⟨t,ht,hl⟩ := lemma_5_1 hθ hk hkn hδ M
  have hr := lowerRadius_pos hθ hc M
  have hv := ballVol_pos n hr
  refine ⟨ballVol n (lowerRadius θ c M) * (t/(n+1:ℝ)),by positivity,?_⟩
  intro Γ K ν h hb
  obtain ⟨hR,z,hz⟩ := hb.ball h (hk.trans hkn) hθ hc
  have hm : ballVol n (lowerRadius θ c M) ≤ ballVol n (innerRadius (sectionBase K)) :=
    measureReal_mono (closedBall_subset_closedBall hR) (disk_compact n _).measure_lt_top.ne
  exact (mul_le_mul_of_nonneg_right hm (by positivity)).trans
    (cone_bound (hr.trans_le hR) hz ht (hl _ _ _ h))

end CapillaryCM.Round
