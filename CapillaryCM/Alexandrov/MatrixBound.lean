import CapillaryCM.Alexandrov.Mixed

/-! # The pointwise inequality and its equality case
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.Alexandrov

open CapillaryLp CapillaryLp.DiskSpace

variable {n k m j : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {u v w₀ f : E n → ℝ} {b d g w : E n → ℝ} {A B : E n → DualMat n} {t : ℝ}

open Matrix Function CapillaryCM.Round

variable {H G D Y : Mat n}

theorem matrix_comparison (hn : 2 ≤ n) (hh : H.PosDef) (hg : G.PosDef)
    (hd : D.IsHermitian) (m : ℕ) {r s : ℝ} (hr : 0 < r)
    (hp : 0 < two m H G G) (he : r * two m H D G = s * two m H G G) :
    r * two m H D D ≤ s * two m H D G ∧
    (r * two m H D D = s * two m H D G → s = 0 → D = 0) := by
  obtain ⟨hl,heq⟩ := two_bound hn hh hg hd m
  have hx : r * (two m H D D * two m H G G - two m H D G ^ 2) =
      (r * two m H D D - s * two m H D G) * two m H G G := by
    linarith only [congrArg (fun z => z * two m H D G) he]
  constructor
  · have hb := mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.mpr hl)
    rw [hx] at hb
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hb hp)
  intro hc hs
  rw [hc,sub_self,zero_mul] at hx
  obtain ⟨c,rfl⟩ := heq (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hr.ne'))
  rw [hs,zero_mul] at he
  have hz := (mul_eq_zero.mp he).resolve_left hr.ne'
  rw [two,mixedDiscriminant_mdTuple_smul_left hn] at hz
  rw [(mul_eq_zero.mp hz).resolve_right hp.ne',zero_smul]

end CapillaryCM.Alexandrov
