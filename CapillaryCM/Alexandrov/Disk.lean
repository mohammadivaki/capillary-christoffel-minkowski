import CapillaryCM.Alexandrov.IntervalIndex

/-! # The local Aleksandrov–Fenchel inequality on the parameter disk
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.Alexandrov

open CapillaryLp CapillaryLp.DiskSpace

variable {n k m j : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {u v w₀ f : E n → ℝ} {b d g w : E n → ℝ} {A B : E n → DualMat n} {t : ℝ}

open Matrix CapillaryCM.Round CapillaryLp.Wide

variable {θ : ℝ} {Γ : Set (E (n+1))} {K : Solid (n+1)} {ν : E (n+1) → E (n+1)}
    {Φ σ : E (n+1) → ℝ} {q : E (n+1)} {z : E n}

theorem disk_index (hθ : Angle θ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hg : Test (radius θ) g) (hc : C3 (radius θ) g) (hp : Definite (radius θ) g)
    (hz : Positive (radius θ) (g + ⇑(innerSL ℝ z))) :
    OnePositiveDirection (radius θ) (principal k g) (lower k g) g ∧
    ∀ {u}, Test (radius θ) u →
      (EqOn (Qop k g u) 0 (disk n (radius θ)) ↔ ∃ a : E n, EqOn u (innerSL ℝ a) (disk n (radius θ))) := by
  have hR := radius_pos hθ
  have hn := hk.trans hkn
  by_cases hn' : 2 ≤ n
  · obtain ⟨b,m,hr⟩ := Reference.exists hθ hn' hk hkn hg hc hp hz
    have hl := hg.elliptic hc hp hR hk hkn
    have ht := hg.form_pos hr.test hg hR hn hp hr.positive hp k
    exact ⟨hl.one_direction hn hR hr.good hr.test.robin hr.positive (hr.bound hR hg hp) hg ht,
      fun hu => hr.horizontal hR hg hp hu⟩
  have he : n = 1 := by omega
  subst n
  have he : k = 1 := by omega
  subst k
  have hs : 0 < g 0 := by
    simpa only [Pi.add_apply,map_zero,add_zero] using hz 0 (zero_mem_disk 1 hR.le)
  exact ⟨Interval.one_direction hR hg hs,fun hu => ⟨Interval.op_kernel hR hu,
    fun he => op_zero_of_tensor (hu.tensor_of_horizontal hR he) _ _⟩⟩

theorem disk_inequality (hθ : Angle θ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (h : CapillarySurface θ Γ K ν) (he : Represents θ (capSupport θ Γ ν) g)
    (hg : Test (radius θ) g) (hc : C3 (radius θ) g) (hv : Test (radius θ) v) :
    let J := Qform (radius θ) k g
    J g v = J v g ∧ J g g * J v v ≤ J v g ^ 2 ∧
    (J g g * J v v = J v g ^ 2 ↔ ∃ (a : ℝ) (z : E n),
      EqOn (v + a • g) (innerSL ℝ z) (disk n (radius θ))) := by
  obtain ⟨z,hz⟩ := positive_translate hθ (hk.trans hkn) h he hg
  have hp := support_definite hθ h he hg
  have hR := radius_pos hθ
  have hl := hg.elliptic hc hp hR hk hkn
  have hs := hg.positive_self hR hk hkn hp hz
  obtain ⟨hi,hh⟩ := disk_index hθ hk hkn hg hc hp hz
  obtain ⟨hb,heq⟩ := hl.inequality hg hs hi hv
  exact ⟨hl.green hg hv,hb,heq.trans (exists_congr fun a => hh (hv.add (hg.smul a)))⟩

end CapillaryCM.Alexandrov
