import CapillaryCM.OpenRegularity
import CapillaryCM.Kernel
import CapillaryLp.PathOpen

/-! # The inverse on the even subspace in Theorem 1.2

In the affine chart the equation is multiplied by the fixed positive
weight det D²w / (n choose k). By Lemma 5.4 every element of the kernel
is linear. Evenness then implies that the kernel is trivial.
-/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace

variable {n k : ℕ} {R t : ℝ} {α : ℝ≥0} {φ : E n → ℝ} {Φ : ℝ → E n → ℝ}
    {u v w₀ : Solution n R α}


/-- The differential is injective on the even Robin space. -/
theorem even_injective (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hu : Strict u) (hker : CapillaryCM.HorizontalKernel R k (lift u) (lift w₀)) :
    Function.Injective (derivative k ((0,w₀),u)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  apply solution_ext hR
  rw [map_zero]
  have hl := hker (lift v)
    (lift_c2 hR v) (lift_robin hR v) (by
      intro x hx
      have he := (derivative_raw (z:=((0,w₀),u)) hR hkn hu.pos v hx).symm
      rw [hv,Submodule.coe_zero,raw_zero,Pi.zero_apply,variation] at he
      simp only [neg_zero,Real.rpow_zero,zero_mul,sub_zero,one_mul] at he
      exact (mul_eq_zero.mp he).resolve_left (by positivity))
  intro x hx
  have hh := hl (show -x ∈ disk n R by simpa using hx)
  rw [map_neg,lift_even v x hx,← hl hx] at hh
  exact eq_zero_of_neg_eq hh.symm

/-- The inverse on the even subspace in §5. -/
theorem even_local_inverse_of_kernel (hR : 0 < R) (hα : 0 < α) (ha : α < 1)
    (hk : 1 ≤ k) (hkn : k < n) (hu : Strict u) (hw : Strict w₀)
    (hker : CapillaryCM.HorizontalKernel R k (lift u) (lift w₀)) :
    let F : Solution n R α → Target n R α := fun v => curvature k ((0,w₀),v)
    ∃ G : Target n R α → Solution n R α, ContDiffAt ℝ ∞ G (F u) ∧ G (F u) = u ∧
      (∀ᶠ f in 𝓝 (F u), Strict (G f) ∧ F (G f) = f) ∧
      ∀ᶠ v in 𝓝 u, G (F v) = v := by
  let z : Argument n R α := ((0,w₀),u)
  have hi : RegularInput k z := ⟨hu,hw,le_rfl,by change (0:ℝ) < k; positivity⟩
  have hb : Function.Bijective (derivative k z) :=
    ⟨even_injective hR hk hkn.le hu hker,derivative_surjective hR hα ha hk hkn hi⟩
  obtain ⟨G,hG,he,hr,hl⟩ := local_branch (curvature_cd (z:=z) k hu.pos) hb
  have ht := hG.continuousAt.tendsto
  rw [he] at ht
  have hv := (ht.eventually (strict_near hR hα hu)).and hr
  have hc : Tendsto (fun g => (z.1,g)) (𝓝 (curvature k z)) (𝓝 (z.1,curvature k z)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hm : Tendsto (fun v => (z.1,v)) (𝓝 u) (𝓝 z) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact ⟨fun f => G (z.1,f),hG.comp _ (contDiffAt_const.prodMk contDiffAt_id),he,
    hc.eventually hv,hm.eventually hl⟩

/-- The same inverse for two arbitrary strictly convex arguments. -/
theorem even_local_inverse (hR : 0 < R) (hα : 0 < α) (ha : α < 1)
    (hk : 1 ≤ k) (hkn : k < n) (hu : Strict u) (hw : Strict w₀) :
    let F : Solution n R α → Target n R α := fun v => curvature k ((0,w₀),v)
    ∃ G : Target n R α → Solution n R α, ContDiffAt ℝ ∞ G (F u) ∧ G (F u) = u ∧
      (∀ᶠ f in 𝓝 (F u), Strict (G f) ∧ F (G f) = f) ∧
      ∀ᶠ v in 𝓝 u, G (F v) = v :=
  even_local_inverse_of_kernel hR hα ha hk hkn hu hw
    (fun _ => CapillaryCM.lemma_5_4 hR (hk.trans hkn.le) hk hkn.le hu.cap hw.cap)

theorem even_inverse (hR : 0 < R) (hα : 0 < α) (ha : α < 1)
    (hk : 1 ≤ k) (hkn : k < n) (hu : Strict u) (hw : Strict w₀)
    (hker : CapillaryCM.HorizontalKernel R k (lift u) (lift w₀)) :
    ∀ᶠ g in 𝓝 (curvature k ((0,w₀),u)), ∃ v, Strict v ∧ curvature k ((0,w₀),v) = g := by
  obtain ⟨G,_,_,hr,_⟩ := even_local_inverse_of_kernel hR hα ha hk hkn hu hw hker
  exact hr.mono fun f h => ⟨G f,h⟩

theorem attained_even_strict (hR : 0 < R) (hk : 1 ≤ k) (hkn : k < n)
    (hα : 0 < α) (ha : α ≤ 1) (hs : Smooth R φ)
    (hv : Strict v) (he : Level k 0 (weight k 0 φ) v) : Attained R k 1 φ := by
  have hc := he.smooth hR hk hkn hα ha le_rfl (smooth_weight hkn.le hs _)
  have hd : EqOn (area k (lift v)) (weight k 0 φ) (disk n R) :=
    fun x hx => by rw [he.eq x hx,Real.rpow_zero,mul_one]
  obtain ⟨u,hu,hu',hh⟩ := CapillaryCM.strict_solution hR hkn.le hv.cap hc hd
  have hsym : EvenOn R u := fun x hx => by
    rw [hh (show -x ∈ disk n R by simpa using hx),hh hx,lift_even v _ hx]
  exact ⟨u,hu,hsym,(show CapillaryCM.Normalized R k φ u from
    ⟨hu',CapillaryCM.steiner_even hsym⟩).solves (by omega) hR⟩

end CapillaryLp.DiskSpace
