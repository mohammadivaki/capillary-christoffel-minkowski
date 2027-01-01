import CapillaryLp.PrincipalCurvatures
import CapillaryLp.CapOperators

/-! # Principal radii and the differential of the normal

The multiset of principal curvatures consists of the roots of the
characteristic polynomial of the shape operator. The radii are their
reciprocals, counted with multiplicity.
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

theorem esymm_cons (a : ℝ) (s : Multiset ℝ) (k : ℕ) :
    (a ::ₘ s).esymm (k+1) = s.esymm (k+1) + a * s.esymm k := by
  simp only [Multiset.esymm,Multiset.powersetCard_cons,Multiset.map_add,Multiset.sum_add,
    Multiset.map_map,Function.comp_def,Multiset.prod_cons,Multiset.sum_map_mul_left]

theorem esymm_top (s : Multiset ℝ) : s.esymm s.card = s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons,esymm_cons,Multiset.esymm_of_card_lt (Nat.lt_succ_self _),
      zero_add,ih,Multiset.prod_cons]

theorem esymm_inverse (s : Multiset ℝ) (hs : ∀ a ∈ s, 0 < a) (k m : ℕ)
    (h : k+m = s.card) : (s.map Inv.inv).esymm k * s.prod = s.esymm m := by
  induction s using Multiset.induction_on generalizing k m with
  | empty =>
    rw [Multiset.card_zero] at h
    obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp h
    simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self _ _)
    have ht : ∀ b ∈ s, 0 < b := fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    rw [Multiset.card_cons] at h
    cases k with
    | zero =>
      rw [zero_add] at h
      rw [Multiset.esymm_zero,one_mul,h,← Multiset.card_cons,esymm_top]
    | succ k =>
      rw [Multiset.map_cons,esymm_cons,Multiset.prod_cons]
      cases m with
      | zero =>
        have he : k = s.card := by omega
        have hn : (s.map Inv.inv).esymm (k+1) = 0 :=
          Multiset.esymm_of_card_lt (by rw [Multiset.card_map]; omega)
        rw [hn,zero_add,Multiset.esymm_zero]
        have hl := ih ht k 0 (by omega)
        rw [Multiset.esymm_zero] at hl
        calc
          _ = a⁻¹ * a * ((s.map Inv.inv).esymm k * s.prod) := by ring
          _ = 1 := by rw [inv_mul_cancel₀ ha.ne',hl,mul_one]
      | succ m =>
        rw [esymm_cons,← ih ht k (m+1) (by omega),← ih ht (k+1) m (by omega)]
        field_simp [ha.ne']
        ring

def principalRadii (Γ : Set (E (n+1))) (ν : E (n+1) → E (n+1)) (p : E (n+1)) :=
  (principalCurvatures Γ ν p).map Inv.inv

def gaussCurvature (Γ : Set (E (n+1))) (ν : E (n+1) → E (n+1)) (p : E (n+1)) :=
  (principalCurvatures Γ ν p).prod

theorem radii_top (h : CapillarySurface θ Γ K ν) (hn : 0 < n) (hθ : Acute θ)
    (hq : q ∈ Γ) :
    (principalRadii Γ ν q).esymm n = 1 / gaussCurvature Γ ν q := by
  obtain ⟨hc,hp⟩ := h.principal_positive hθ hn hq
  have he := esymm_inverse _ hp n 0 (by omega)
  rw [Multiset.esymm_zero] at he
  exact eq_div_of_mul_eq (right_ne_zero_of_mul_eq_one he) he

theorem principal_radii_position (h : CapillarySurface θ Γ K ν)
    (hn : 0 < n) (hθ : Acute θ) (hu : Cap (Real.tan θ) u)
    (hm : MapsTo (position u) (disk n (Real.tan θ)) Γ)
    (he : ∀ y ∈ disk n (Real.tan θ), ν (position u y) = direction y)
    (hx : x ∈ disk n (Real.tan θ)) (hk : k ≤ n) :
    (principalRadii Γ ν (position u x)).esymm k = sigma k u x := by
  obtain ⟨hc,hp⟩ := h.principal_positive hθ hn (hm hx)
  have ht := esymm_inverse _ hp k (n-k) (by omega)
  rw [← esymm_top,hc,principal_esymm hu hθ.tan_pos hx (h.charts _ (hm hx)) hm he le_rfl,
    principal_esymm hu hθ.tan_pos hx (h.charts _ (hm hx)) hm he (Nat.sub_le _ _)] at ht
  have hh := (hu.Hess_posDef hx).det_pos
  have hw := (Hess_w_pos x).det_pos
  rw [curvature,curvature,mixedHess,mixedHess,md_top,Nat.choose_self,Nat.cast_one,one_mul,
    Nat.choose_symm hk,← md_rev _ _ hk] at ht
  unfold principalRadii sigma area mixedHess
  field_simp at ht ⊢
  linarith only [ht]

theorem inverse_position (h : CapillarySurface θ Γ K ν) (hθ : Acute θ)
    (hm : MapsTo (position u) (disk n (Real.tan θ)) Γ)
    (he : ∀ y ∈ disk n (Real.tan θ), ν (position u y) = direction y)
    (hx : x ∈ disk n (Real.tan θ)) :
    inverseNormal θ Γ ν (zeta (Real.tan θ) x) = position u x := by
  have hh : translatedNormal θ ν (position u x) = zeta (Real.tan θ) x := by
    rw [translatedNormal,he _ hx,← zeta_rhs hθ,translate,add_sub_cancel_right]
  rw [← hh]
  exact inverse_left h (of_acute hθ) (hm hx)

end CapillaryCM
