module

public import Halo.Peak
public import Halo.Query

/-! Sharp worst-case mass with known exterior and equal-mass hidden competitors. -/

@[expose] public section

noncomputable section
namespace Halo

variable {L a b x y z u v M Q w t d : ℝ} {f h g W : ℝ → ℝ}

theorem risk_mono (u0 : 0 < u) (v0 : u ≤ v) (x0 : 0 < x) (y0 : x ≤ y)
    (e : v/u ≤ y/x) : risk u v ≤ risk x y := by
  rw [div_le_div_iff₀ u0 x0] at e
  rw [risk,risk,div_le_div_iff₀ (add_pos u0 (u0.trans_le v0))
    (add_pos x0 (x0.trans_le y0))]
  linarith

theorem worst_valid (l : 1 ≤ L) (z : 0 ≤ d) : Allowed L (1+worst L d) := by
  obtain ⟨a,b⟩ := worst_domain l z
  unfold width at b
  exact ⟨l,by linarith only [a],by linarith only [b]⟩

theorem risk_max (q : Allowed L M) (z : 0 ≤ d) :
    risk (d+minLight M) (d+maxLight L M) ≤
    risk (d+minLight (1+worst L d)) (d+maxLight L (1+worst L d)) := by
  have u := worst_valid q.1 z
  apply risk_mono (add_pos_of_nonneg_of_pos z (min_positive q))
    (add_le_add_right (min_le_max q) d) (add_pos_of_nonneg_of_pos z (min_positive u))
    (add_le_add_right (min_le_max u) d)
  have v : M-1 ∈ Set.Icc (0:ℝ) (width L) :=
    ⟨sub_nonneg.mpr q.2.1,sub_le_sub_right q.2.2 _⟩
  have k : contrast L d (M-1) ≤ contrast L d (worst L d) := by
    apply sub_nonneg.mp
    rw [gap_formula q.1 z v]
    have p := cap_positive q.1
    have y := line_pos z v.1 (v.2.trans_lt (width_range q.1).2)
    positivity
  unfold contrast at k
  rwa [show 1+(M-1) = M by ring] at k

theorem peak_witness (l : 1 ≤ L) (z : 0 ≤ d) {E : ℝ → ℝ} {T : Study}
    (h : Study.blind E f T) :
    ∃ g, Profile L g ∧ mass g = 1+worst L d ∧ Study.blind E g T ∧
      risk (d+minLight (1+worst L d)) (d+maxLight L (1+worst L d)) ≤
        loss (Study.run E g T) (d+light g) :=
  hidden_risk (worst_valid l z) h z

end Halo
