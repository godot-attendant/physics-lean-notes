module

public import Probe.Factor

/-! Complete prior diagram for a strictly thermal pair. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

def Bands (r : ℝ) := (x1 < r ∧ r < x2) ∨ (x3 < r ∧ r < x4) ∨ (x5 < r ∧ r < x6)

theorem band0 (v : r ≤ 4/23) :
    0 < outer r ↔ Bands r := by
  rw [outer_positive,Bands]
  have h := x1_range
  have j := x2_range
  have k := x3_range
  have l := x4_range
  have m := x5_range
  have n := x6_range
  constructor
  · rintro ⟨a,b⟩;left;constructor <;> linarith
  · rintro (⟨a,b⟩|⟨a,b⟩|⟨a,b⟩)
    all_goals constructor <;> linarith

theorem band1 (u : 4/23 ≤ r) (v : r ≤ 64/145) :
    0 < bendL r ↔ Bands r := by
  rw [bendL_positive,Bands]
  have h := x1_range
  have j := x2_range
  have k := x3_range
  have l := x4_range
  have m := x5_range
  have n := x6_range
  constructor
  · rintro (a|a)
    · left;constructor <;> linarith
    · right;left;constructor <;> linarith
  · rintro (⟨a,b⟩|⟨a,b⟩|⟨a,b⟩)
    · left;linarith
    · right;linarith
    · right;linarith

theorem band2 (u : 64/145 ≤ r) (v : r ≤ 36/47) :
    0 < bendR r ↔ Bands r := by
  rw [bendR_positive,Bands]
  have h := x1_range
  have j := x2_range
  have k := x3_range
  have l := x4_range
  have m := x5_range
  have n := x6_range
  constructor
  · rintro (a|a)
    · right;left;constructor <;> linarith
    · right;right;constructor <;> linarith
  · rintro (⟨a,b⟩|⟨a,b⟩|⟨a,b⟩)
    · left;linarith
    · left;linarith
    · right;linarith

theorem band3 (u : 36/47 ≤ r) :
    0 < outer r ↔ Bands r := by
  rw [outer_positive,Bands]
  have h := x1_range
  have j := x2_range
  have k := x3_range
  have l := x4_range
  have m := x5_range
  have n := x6_range
  constructor
  · rintro ⟨a,b⟩;right;right;constructor <;> linarith
  · rintro (⟨a,b⟩|⟨a,b⟩|⟨a,b⟩)
    all_goals constructor <;> linarith

theorem exact_bands (r : ℝ) : Win hot cold r ↔ Bands r := by
  rw [win_test,and_iff_left (never_quiet r)]
  rcases le_total r (4/23) with h|h
  · rw [part0 h,band0 h]
  rcases le_total r (64/145) with k|k
  · rcases le_total r (1316/3107) with j|j
    · rw [part1 h j,band1 h k]
    · rw [part2 j k,band1 h k]
  rcases le_total r (36/47) with m|m
  · rcases le_total r (1964/3793) with j|j
    · rw [part3 k j,band2 k m]
    · rw [part4 j m,band2 k m]
  rw [part5 m,band3 m]

end Probe
