module

public import Probe.Pieces
public import Probe.Roots

/-! Factoring the signed margin and eliminating spurious roots. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

theorem outer_factor (r : ℝ) : outer r = (224851/4000000)*((r-x1)*(x6-r)) := by
  unfold outer x1 x6
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 919381)]
  ring

theorem outer_positive (r : ℝ) : 0 < outer r ↔ x1 < r ∧ r < x6 := by
  rw [outer_factor,mul_pos_iff_of_pos_left (by norm_num : (0:ℝ) < 224851/4000000),mul_pos_iff]
  have k : x1 < x6 := by linarith only [x1_range.2,x6_range.1]
  constructor
  · rintro (⟨a,b⟩|⟨a,b⟩)
    · constructor <;> linarith
    · exfalso;linarith
  · rintro ⟨a,b⟩
    left;constructor <;> linarith

theorem bendL_factor (r : ℝ) : bendL r = (28015/200000)*((r-x2)*(r-x3)) := by
  unfold bendL x2 x3
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 813049)]
  ring

theorem bendL_positive (r : ℝ) : 0 < bendL r ↔ r < x2 ∨ x3 < r := by
  rw [bendL_factor,mul_pos_iff_of_pos_left (by norm_num : (0:ℝ) < 28015/200000),mul_pos_iff]
  have k : x2 < x3 := by linarith only [x2_range.2,x3_range.1]
  constructor
  · rintro (⟨a,b⟩|⟨a,b⟩)
    · right;linarith
    · left;linarith
  · rintro (u|u)
    · right;constructor <;> linarith
    · left;constructor <;> linarith

theorem bendR_factor (r : ℝ) : bendR r = (127485/200000)*((r-x4)*(r-x5)) := by
  unfold bendR x4 x5
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1153729)]
  ring

theorem bendR_positive (r : ℝ) : 0 < bendR r ↔ r < x4 ∨ x5 < r := by
  rw [bendR_factor,mul_pos_iff_of_pos_left (by norm_num : (0:ℝ) < 127485/200000),mul_pos_iff]
  have k : x4 < x5 := by linarith only [x4_range.2,x5_range.1]
  constructor
  · rintro (⟨a,b⟩|⟨a,b⟩)
    · right;linarith
    · left;linarith
  · rintro (u|u)
    · right;constructor <;> linarith
    · left;constructor <;> linarith

end Probe
