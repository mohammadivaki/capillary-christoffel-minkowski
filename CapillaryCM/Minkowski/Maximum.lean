import CapillaryCM.Minkowski.Contraction

/-! # The interior estimate for the modified trace

We use the same concavity and commutation calculation as in Lemma 4.9.
The maximum argument follows CapillaryLp.TraceLaplacian.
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


theorem at_max (hx : ‖x‖ < R) (hs : ContDiffAt ℝ 2 f x) (hm : IsMaxOn f (disk n R) x) :
    (-covMatrix f x).PosSemidef := by
  have hfg := centered_cd hs
  have hmax : ∀ᶠ z in 𝓝 0, (f ∘ recenter x) z ≤ f x := by
    filter_upwards [recenter_mem hx] with z hz
    exact hm hz
  have he₀ : (f ∘ recenter x) 0 = f x := by simp
  rw [centered_matrix hs]
  refine psd_form (isHermitian_hessianMatrix hfg).neg fun b => ?_
  have hb := local_second hfg contDiffAt_const he₀ hmax b
  have hz : D2 (fun _ : E n => f x) 0 = 0 := by simp [D2]
  rw [hz] at hb
  have hform (A : Mat n) : form (-A) b b = -form A b b := by
    rw [← neg_one_smul ℝ A,form_smul,neg_one_mul]
  rw [hform,form_Hess hfg,neg_nonneg]
  exact hb

theorem linearized_max (hn : 1 ≤ n) (hu : Cap R u) (hx : ‖x‖ < R)
    (hs : ContDiffAt ℝ 2 f x) (hm : IsMaxOn f (disk n R) x) :
    linearizedRoot n u x (covMatrix f x) ≤ 0 := by
  have hh := hu.Hess_posDef (mem_disk.mpr hx.le)
  have hp := Hess_w_pos x
  have h := slot_nn hh.posSemidef hp.posSemidef (at_max hx hs hm) n
  rw [map_neg,neg_nonneg] at h
  rw [linearizedRoot,rootDirection_eq hn le_rfl hh hp,map_smul,smul_eq_mul]
  have := hp.det_pos
  have := md_pos hh hp n
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
    (by positivity) (mul_nonpos_of_nonneg_of_nonpos (w_pos x).le h)) (by positivity)

theorem contract_sum (hn : 1 ≤ n) (hu : Cap R u) (hx : x ∈ disk n R)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (B : ℝ) :
    linearizedRoot n u x (covMatrix (f + B • g) x) =
    linearizedRoot n u x (covMatrix f x) + B * linearizedRoot n u x (covMatrix g x) := by
  have hc : ContDiffAt ℝ 2 (B • g) x := hg.const_smul B
  have hs : ContDiffAt ℝ 2 (B • (g ∘ recenter x)) 0 := (centered_cd hg).const_smul B
  have he : (f + B • g) ∘ recenter x = f ∘ recenter x + B • (g ∘ recenter x) := rfl
  have hfg : ContDiffAt ℝ 2 (f + B • g) x := hf.add hc
  rw [centered_matrix hfg,he,Hess_add (centered_cd hf) hs,Hess_smul (centered_cd hg),
    centered_matrix hf,centered_matrix hg]
  simp only [linearizedRoot,rootDirection_eq hn le_rfl (hu.Hess_posDef hx) (Hess_w_pos x),
    smul_add,map_add,map_smul,smul_eq_mul]
  ring

theorem interior_max (hn : 1 ≤ n) (hR : 0 < R) (hu : Cap R u)
    (hc : ContDiffAt ℝ 4 u x) (hx : ‖x‖ < R)
    (hF : ContDiffAt ℝ 2 F x) (hf : Positive R F)
    (he : ∀ y ∈ disk n R, F y ^ n = sigma n u y)
    (hm : IsMaxOn (test B u) (disk n R) x) :
    sigma 1 u x ≤ B * (F x / w x + w x * fderiv ℝ F x x) + n * F x - laplace F x := by
  have hy := mem_disk.mpr hx.le
  have hp := Hess_w_pos x
  have hh := hu.Hess_posDef hy
  have hw := w_pos x
  have hσ : 0 ≤ sigma 1 u x := by
    have := area_pos hu 1 hy
    have := hp.det_pos
    rw [sigma,Nat.choose_one_right]
    positivity
  have ht : 1 ≤ linearizedRoot n u x (gMat x) := by
    rw [linearizedRoot,gMat_eq,smul_inv_smul₀ hw.ne',rootDirection_eq hn le_rfl hh hp]
    exact (by simp : (1:ℝ) = (n.choose n:ℝ) ^ (1 / (n:ℝ))).trans_le
      (root_trace hn le_rfl hh hp)
  have h₃ : ContDiffAt ℝ 3 u x := hc.of_le (by norm_num)
  have hs := sigma_one_cd hn hc
  have hb := height_reg h₃
  have hl := linearized_max (f:=sigma 1 u + B • height u) hn hu hx (hs.add (hb.const_smul B)) hm
  rw [contract_sum hn hu hy hs hb,height_contraction hn hR hu h₃ hy (cd2_diff hF)
    (hf x hy) he] at hl
  have hi := trace_inequality hu hx hc hn le_rfl hF hf he
  rw [neg_div] at hl
  linarith only [mul_le_mul_of_nonneg_right ht hσ,hi,hl]

end CapillaryCM.Minkowski
