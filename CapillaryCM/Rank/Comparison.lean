import CapillaryCM.Rank.Choice

/-! # Comparison in Step 3

At a negative minimum of the smallest eigenvalue plus εw, the
function −εw shifted by this minimum is a lower test. This is the
comparison in CapillaryLp.RankCompare with the geodesic barrier.
-/
noncomputable section

open Set Metric Filter Topology Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.FRT

open CapillaryLp CapillaryLp.RankEquation

variable {n k : ℕ} {R A C r : ℝ} {a b c x y : E n} {u v f ψ : E n → ℝ}

theorem StrictTest.no_test {t m : ℝ} (hb : StrictTest k u C A R)
    (hC : 0 ≤ C) (ht : 0 < t) (hm : m ≤ 0) (hx : ‖x‖ < R)
    (h₁ : R/2 ≤ ‖x‖) (h : SphericalViscosity R k u C)
    (hd : offset t m (test A R) x = leastRadius u x ∧
      ∀ᶠ y in 𝓝 x, offset t m (test A R) y ≤ leastRadius u y) : False := by
  have hn : x ≠ 0 := norm_pos_iff.mp ((half_pos ((norm_nonneg _).trans_lt hx)).trans_le h₁)
  have hc := test_cd hn A R
  have he : offset t m (test A R) x + gradientLength (offset t m (test A R)) x ≤
      t * (test A R x + gradientLength (test A R) x) := by
    rw [gradientLength,gradient_norm,offset_grad (cd2_diff hc),rootNorm_scale,abs_of_pos ht,
      gradientLength,gradient_norm]
    change t * test A R x + m + _ ≤ _
    linarith only [hm]
  have hl := (h x hx _ (offset_cd hc _ _) hd.1 hd.2).trans (mul_le_mul_of_nonneg_left he hC)
  rw [sphericalHessian_eq,offset_Hess hc,offset_grad (cd2_diff hc),symOuter_smul_right,
    ← smul_add,← sphericalHessian_eq,map_smul,smul_eq_mul] at hl
  linarith only [hl,mul_lt_mul_of_pos_left (hb _ h₁ hx.le) ht]

theorem BallEq.compare_geodesic (h : BallEq R k f u)
    (hp : ∀ x : E n, ‖x‖ < R → PosAt u x) :
    ∃ A t : ℝ, 0 < A ∧ 0 < t ∧ ∀ x ∈ disk n R, ∀ b : E n,
      t * test A R x * D2 w x b b ≤ D2 u x b b := by
  obtain ⟨C,hC,hb⟩ := h.spherical_viscosity
  obtain ⟨A,hA,hB⟩ := h.choose_test hC
  have hsub : disk n (R/2) ⊆ disk n R := closedBall_subset_closedBall (half_le_self h.radius.le)
  obtain ⟨t,ht,hi⟩ := compact_posAt h.reg.c2 (disk_compact n (R/2)) hsub
    (fun _ hx => hp _ ((mem_disk.mp hx).trans_lt (half_lt_self h.radius)))
  refine ⟨A,t,hA,ht,?_⟩
  intro y hy
  apply quotient_lower
  intro b hb'
  let S := disk n R ×ˢ sphere (0:E n) 1
  let v := test (n:=n) A R
  have hS : IsCompact S := (disk_compact n R).prod (isCompact_sphere _ _)
  have hc : ContinuousOn (gap t u v) S :=
    (h.reg.c2.quotient_cont (Subset.refl _)).sub
      (continuousOn_const.mul ((test_cont A R n).comp continuous_fst).continuousOn)
  have hyb : (y,b) ∈ S := ⟨hy,mem_sphere_zero_iff_norm.mpr hb'⟩
  obtain ⟨⟨x,a⟩,hx,hm⟩ := hS.exists_isMinOn ⟨_,hyb⟩ hc
  apply sub_nonneg.mp
  refine le_trans ?_ (hm hyb)
  apply sub_nonneg.mpr
  have ha := mem_sphere_zero_iff_norm.mp hx.2
  rcases (mem_disk.mp hx.1).eq_or_lt with he|hl
  · change t * test A R x ≤ D2 u x a a / D2 w x a a
    rw [test_zero he,mul_zero]
    exact div_nonneg (h.nn _ hx.1 _) (D2_w_pos _ (unit_ne ha)).le
  rcases le_total ‖x‖ (R/2) with h₁|h₁
  · exact (mul_le_of_le_one_right ht.le (test_le hA R x)).trans (hi _ (mem_disk.mpr h₁) a ha)
  have hd := h.contact_of_min (r:=R) (c:=0) (by simp) (by simpa using hl) ha hm
  by_contra! hneg
  exact hB.no_test hC ht (sub_nonpos.mpr hneg.le) hl h₁ hb hd

end CapillaryCM.FRT
