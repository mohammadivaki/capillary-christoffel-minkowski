import CapillaryCM.Minkowski.Radial

/-! # The conormal derivative in the determinant case
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM.Minkowski

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open CapillaryLp.Wide CapillaryCM.Round
open scoped Matrix.Norms.Elementwise NNReal

variable {θ : ℝ} {Γ Λ : Set (E (n+1))} {K : Solid (n+1)}
    {ν : E (n+1) → E (n+1)} {Φ σ : E (n+1) → ℝ} {φ : E n → ℝ}
    {q : E (n+1)} {z : E n}

variable {a b c d : E n} {Y Z : E n → E (n+1)} {r A B : ℝ}

variable {U V : ℕ → E n → ℝ} {M D : ℝ≥0}

open Matrix CapillaryLp.TraceEstimate

variable {H P Q : Mat n} {F : E n → ℝ}


private theorem combine {dS dm A C N L P Q Z B t r : ℝ} (hN : 0 ≤ N)
    (ht : 0 ≤ t) (hL : 0 < L)
    (h₁ : dS * L = N * (B * P + t * (r * L - C)))
    (h₂ : dm * L = N * (B * Q + t * (r * Z - A)))
    (hP : N * P = L) (hQ : N * r * Q = A)
    (h : 2*r*A ≤ C / L * A + r^2 * Z) :
    dS * (A / L) ≤ r * dm := by
  rw [div_mul_eq_mul_div,← sub_le_iff_le_add,le_div_iff₀ hL] at h
  rw [← mul_div_assoc,div_le_iff₀ hL]
  apply le_of_mul_le_mul_right _ hL
  linarith only [congrArg (· * A) h₁,congrArg (· * (r*L)) h₂,congrArg (· * (B*A)) hP,
    congrArg (· * (B*L)) hQ,mul_le_mul_of_nonneg_left h (mul_nonneg hN ht)]

theorem boundary_log (hn : 1 ≤ n) (hR : 0 < R) (hu : Cap R u) (hc : C3 R u)
    (hx : ‖x‖ = R) (he : D2 u x x x = r * D2 w x x x) :
    fderiv ℝ (sigma 1 u) x x * sigma n u x ≤ r * fderiv ℝ (sigma n u) x x := by
  have hx' : x ≠ 0 := norm_pos_iff.mp (by rwa [hx])
  have hm := mem_disk.mpr hx.le
  have hh := hu.Hess_posDef hm
  have hp := Hess_w_pos x
  obtain ⟨B,hB⟩ := area_derivative hR hu hc hx he
  have h₁ := (sigma_deriv (hc _ hm) 1).2
  have h₂ := (sigma_deriv (hc _ hm) n).2
  rw [hB 1 le_rfl hn,Nat.choose_one_right,Nat.cast_one,one_mul,
    slot_right le_rfl hn,Nat.sub_self,md_zero] at h₁
  rw [hB n hn le_rfl,Nat.choose_self,Nat.cast_one,one_mul] at h₂
  have hQ := normal_expansion (principal hR hu hx he) hh.isHermitian hx' le_rfl
  rw [Nat.sub_self,Nat.cast_zero,zero_mul,add_zero] at hQ
  have hσ : sigma n u x = area n u x / (Hess w x).det := by simp [sigma]
  rw [hσ]
  exact combine (Nat.cast_nonneg n) (by positivity) hp.det_pos h₁ h₂
    (normal_first hn _ hx') hQ (radius_inequality hn hh hp r)

theorem radial_radius (hR : 0 < R) (hu : Cap R u) (hx : ‖x‖ = R) :
    ∃ r : ℝ, 0 < r ∧ D2 u x x x = r * D2 w x x x := by
  have hx' : x ≠ 0 := norm_pos_iff.mp (by rwa [hx])
  have h₁ := hu.pos x (mem_disk.mpr hx.le) x hx'
  have h₂ : 0 < D2 w x x x := by rw [w_radial]; have := w_pos x; positivity
  exact ⟨_,div_pos h₁ h₂,(div_mul_cancel₀ _ h₂.ne').symm⟩

end CapillaryCM.Minkowski
