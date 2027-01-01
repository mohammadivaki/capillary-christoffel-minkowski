import CapillaryCM.Round.LocalInequality
import CapillaryCM.Round.Adjoint
import CapillaryLp.ChartVolume

/-! # Lemma 5.4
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

theorem Qk_scale {a : ℝ} {p : E (n+1)} (hθ : Angle θ)
    (hs : ContDiffOn ℝ 2 σ (unitCap n θ)) (hp : p ∈ ground n)
    (he : ∀ q ∈ unitCap n θ, Φ q = a * σ q + ⟪p,q⟫) (hq : q ∈ unitCap n θ) :
    Qk θ k σ Φ q = a * Qk θ k σ σ q := by
  obtain ⟨⟨z,t⟩,rfl⟩ := (ambient n).surjective p
  have ht : t = 0 := (vertical_component (z,t)).symm.trans hp
  subst t
  have hl : EqOn Φ (horizontalLinear z + a • σ) (unitCap n θ) := by
    intro q hq
    rw [he q hq,add_comm,real_inner_comm]
    rfl
  rw [Qk,radiiMatrix_congr hθ hl hq,radii_add hθ (horizontal_capillary hθ z).regular hs hq,
    horizontal_matrix hθ z hq,zero_add,map_smul,smul_eq_mul,mul_div_assoc,Qk]

theorem Qpair_zero (hθ : Angle θ) {Ψ : E (n+1) → ℝ}
    (hQ : ∀ q ∈ unitCap n θ, Qk θ k σ Φ q = 0) : Qpair θ k σ Ψ Φ = 0 := by
  rw [Qpair,capIntegral]
  refine Eq.trans (setIntegral_congr_fun (unitCap_compact n hθ).measurableSet
    (g:=fun _ => (0:ℝ)) (fun q hq => ?_)) (integral_zero _ _)
  rw [hQ q hq,mul_zero]

theorem lemma_5_4 (hθ : Angle θ) (_hn : 0 < n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (h : CapillarySurface θ Γ K ν) (hv : CapillaryFunction θ Φ)
    (he : EqOn (linearized θ k (capSupport θ Γ ν) Φ) 0 (unitCap n θ)) :
    ∃ a : E (n+1), a ∈ ground n ∧ ∀ q ∈ unitCap n θ, Φ q = ⟪a,q⟫ := by
  let s := capSupport θ Γ ν
  have hs : ContDiffOn ℝ 2 s (unitCap n θ) := (support_smooth h hθ).of_le (by simp)
  obtain ⟨_,_,haf⟩ := capillary_af hθ hk hkn h hv
  have hcap := lemma_2_2_boundary hθ h
  have hsym : Qpair θ k s s Φ = Qpair θ k s Φ s := Qpair_symmetric hθ hk hkn hcap hv hcap
  have hc : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have ht : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from hk)
  have hz (q : E (n+1)) (hq : q ∈ unitCap n θ) : Qk θ k s Φ q = 0 := by
    have hh : linearized θ k s Φ q = 0 := he hq
    rw [linearized_Qk hθ hkn hs hv.regular hq] at hh
    exact (mul_eq_zero.mp hh).resolve_left (mul_pos ht hc).ne'
  obtain ⟨a,p,hp,hscale⟩ := haf.mp (by
    rw [← hsym,Qpair_zero hθ hz,Qpair_zero hθ hz]
    ring)
  let q := modelPoint θ (0:E n)
  have hq : q ∈ unitCap n θ :=
    (model_bijective n hθ).mapsTo (zero_mem_disk n (radius_pos hθ).le)
  have heq := hz q hq
  rw [Qk_scale hθ hs hp hscale hq] at heq
  have hpos : 0 < Qk θ k s s q := by
    rw [Qk,slot_left hk hkn]
    exact div_pos (md_pos (radiiMatrix_pos h hθ hq) (metricMatrix_pos θ q) _)
      (metricMatrix_pos θ q).det_pos
  have ha := (mul_eq_zero.mp heq).resolve_right hpos.ne'
  exact ⟨p,hp,fun q hq => by simpa only [ha,zero_mul,zero_add] using hscale q hq⟩

theorem kernel_iff (hθ : Angle θ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (h : CapillarySurface θ Γ K ν) (hf : CapillaryFunction θ Φ) :
    EqOn (linearized θ k (capSupport θ Γ ν) Φ) 0 (unitCap n θ) ↔
      ∃ p : E (n+1), p ∈ ground n ∧ ∀ q ∈ unitCap n θ, Φ q = ⟪p,q⟫ := by
  refine ⟨lemma_5_4 hθ (hk.trans hkn) hk hkn h hf,?_⟩
  rintro ⟨p,hp,he⟩
  have hs : ContDiffOn ℝ 2 (capSupport θ Γ ν) (unitCap n θ) :=
    (support_smooth h hθ).of_le (by simp)
  intro q hq
  have hh (q) (hq : q ∈ unitCap n θ) :
      Φ q = 0 * capSupport θ Γ ν q + ⟪p,q⟫ := by simpa using he q hq
  rw [linearized_Qk hθ hkn hs hf.regular hq,Qk_scale hθ hs hp hh hq,zero_mul,mul_zero]
  rfl

end CapillaryCM.Round
