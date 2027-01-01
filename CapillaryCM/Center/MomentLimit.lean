import CapillaryCM.Center.Inward

/-! # The limiting first variation at the boundary

The reflected pair is monotone as the point moves to the boundary. Its
integral has a strictly negative limit, possibly equal to minus infinity.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM.Center

open CapillaryLp

variable {n : ℕ} {R δ ε : ℝ} {h f a J : E n → ℝ} {x y z b : E n} {j : ℝ → ℝ}


open scoped ENNReal

theorem moment_limit (ha : Weight a) (hJ : Weight J) (hj : Increasing j)
    (hc : Continuous h) {r : ℝ} (hr : 0 < r)
    (hi : ∀ t ∈ Ioo (0:ℝ) r, Inside R h (y - t • b))
    {T : ℕ → ℝ} (hT : ∀ i, T i ∈ Ioo (0:ℝ) r) (ht : Antitone T)
    (hl : Tendsto T atTop (𝓝[>] 0)) :
    Tendsto (fun t : ℝ => (moment R a J j h (y - t • b) b : EReal)) (𝓝[>] 0)
      (𝓝 (lowerIntegral (disk n R) (fun i => density a J j h (y - T i • b) b))) := by
  let F (t : ℝ) := density a J j h (y - t • b) b
  let m (t : ℝ) := (moment R a J j h (y - t • b) b : EReal)
  have hI (t) (ht : t ∈ Ioo (0:ℝ) r) : IntegrableOn (F t) (disk n R) volume :=
    ((hi t ht).cont_density ha hJ hj hc b).integrableOn_compact (disk_compact n R)
  have h₁ : MonotoneOn m (Ioo (0:ℝ) r) := by
    intro s hs t ht he
    exact EReal.coe_le_coe (setIntegral_mono_on (hI s hs) (hI t ht)
      (disk_compact n R).measurableSet fun _ hx =>
        density_mono ha hJ hj he (hi s hs) (hi t ht) hx)
  have h₂ := MonotoneOn.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.mpr hr) h₁
    (OrderBot.bddBelow _)
  have h₃ : Tendsto (m ∘ T) atTop (𝓝 (lowerIntegral (disk n R) (F ∘ T))) :=
    decreasing_integral (disk_compact n R).measurableSet (fun i => hI _ (hT i))
      (fun x hx i l hil => density_mono ha hJ hj (ht hil) (hi _ (hT l)) (hi _ (hT i)) hx)
  exact (tendsto_nhds_unique (h₂.comp hl) h₃) ▸ h₂

theorem limit_le_reflected (ha : Weight a) (hJ : Weight J) (hj : Increasing j)
    (hc : Continuous h) (hδ : 0 < δ)
    {T : ℕ → ℝ} (hi : ∀ i, Inside R h (y - T i • b))
    (hs : ∀ i, Safe R δ a h b (y - T i • b)) (hl : Tendsto T atTop (𝓝[>] 0)) :
    lowerIntegral (disk n R) (fun i => density a J j h (y - T i • b) b) ≤
      (moment R a J (trunc j δ) h y b : EReal) := by
  let F (i : ℕ) := density a J j h (y - T i • b) b
  let G (z : E n) := density a J (trunc j δ) h z b
  have hh : IntegrableOn (F 0) (disk n R) volume :=
    ((hi 0).cont_density ha hJ hj hc b).integrableOn_compact (disk_compact n R)
  have hg := (cont_density ha hJ (hj.cont_trunc hδ) hc y b).continuousOn.integrableOn_compact
    (μ:=volume) (disk_compact n R)
  refine lowerIntegral_le (disk_compact n R).measurableSet hh hg ?_
  intro x hx
  have h₁ : Continuous (fun z => G z x) := by
    have hu := hj.cont_trunc hδ
    unfold G density value gap
    fun_prop
  have h₂ := (h₁.tendsto y).comp
    ((line_tendsto y b).comp (hl.mono_right nhdsWithin_le_nhds))
  apply le_of_tendsto (ENNReal.tendsto_ofReal
    ((tendsto_const_nhds (x:=F 0 x)).sub h₂))
  exact Eventually.of_forall fun i => le_iSup_of_le i (ENNReal.ofReal_le_ofReal
    (sub_le_sub_left (density_le_trunc ha hJ hj (hi i) (hs i) hx) (F 0 x)))

theorem derivative_limit (hR : 0 < R) (ha : Weight a) (hJ : Weight J)
    (hj : Increasing j) (hh : Support R h) (hy : y ∈ base R h) (hne : ¬ Inside R h y) :
    ∃ b : E n, ∃ l : EReal, l < 0 ∧ (∀ᶠ t : ℝ in 𝓝[>] 0, Inside R h (y - t • b)) ∧
      Tendsto (fun t : ℝ => (moment R a J j h (y - t • b) b : EReal)) (𝓝[>] 0) (𝓝 l) := by
  obtain ⟨b,δ,hδ,hs,hm⟩ := boundary_sign hR ha hJ hj hh hy hne
  have hi := approach ha hh.cont hy hδ (b:=b) hs
  obtain ⟨r,hr,hε⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hi
  obtain ⟨T,ht,hp,hl⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0:ℝ)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hl.eventually (Ioo_mem_nhdsGT hr))
  have hs' (i : ℕ) := hN (i+N) (Nat.le_add_left _ _)
  have hl' := hl.comp (tendsto_add_atTop_nat N)
  have hv := moment_limit ha hJ hj hh.cont hr (fun _ hx => (hε hx).1) hs'
    (fun _ _ h => ht.antitone (Nat.add_le_add_right h _)) hl'
  refine ⟨b,_,?_,hi.mono (fun _ h => h.1),hv⟩
  have hu := limit_le_reflected ha hJ hj hh.cont hδ
    (fun i => (hε (hs' i)).1) (fun i => (hε (hs' i)).2) hl'
  exact hu.trans_lt (by exact_mod_cast hm)

end CapillaryCM.Center
