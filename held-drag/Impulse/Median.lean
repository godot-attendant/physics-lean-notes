module

public import Impulse.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Order.Interval.Finset.Nat

/-! The pivot for an optimal within-block correction has weights 1 to N-1. -/

@[expose] public section

noncomputable section
namespace Impulse.Median

open Finset

def tri (N : ℕ) : ℝ := (N:ℝ)*(N-1)/2
def sgn (j i : ℕ) : ℝ := if i < j then -1 else if i = j then 0 else 1
def offset (N j : ℕ) : ℝ := tri N - (j:ℝ)^2
def width (N j : ℕ) : ℝ := ∑ i ∈ Ico 1 N, |(i:ℝ)-j|

theorem triangular (N : ℕ) (h : 1 ≤ N) :
    ∑ i ∈ Ico 1 N, (i:ℝ) = tri N := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      norm_num [tri]
    rw [sum_Ico_succ_top (by omega : 1 ≤ n), ih (by omega)]
    unfold tri
    push_cast
    ring

theorem skew {N j : ℕ} (hj : j ∈ Ico 1 N) :
    ∑ i ∈ Ico 1 N, (i:ℝ)*sgn j i = offset N j := by
  obtain ⟨h1,h2⟩ := mem_Ico.mp hj
  have hl : ∑ i ∈ Ico 1 j, (i:ℝ)*sgn j i = -tri j := by
    rw [← triangular j h1,← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    simp [sgn,(mem_Ico.mp hi).2]
  have hu : ∑ i ∈ Ico (j+1) N, (i:ℝ)*sgn j i =
      ∑ i ∈ Ico (j+1) N, (i:ℝ) := by
    apply sum_congr rfl
    intro i hi
    have hh := (mem_Ico.mp hi).1
    simp [sgn,show ¬ i < j by omega,show i ≠ j by omega]
  have H : 1 ≤ j+1 := by omega
  have hh : j+1 ≤ N := h2
  have hs := sum_Ico_consecutive (fun i => (i:ℝ)) H hh
  rw [triangular _ H, triangular N (by omega)] at hs
  rw [← sum_Ico_consecutive _ H hh, sum_Ico_succ_top h1,hl,hu,
    show sgn j j = 0 by simp [sgn]]
  unfold offset
  unfold tri at hs ⊢
  push_cast at hs
  linarith only [hs]

def Chosen (N j : ℕ) := j ∈ Ico 1 N ∧ |offset N j| ≤ (j:ℝ)

theorem exists_pivot {N : ℕ} (h : 3 ≤ N) : ∃ j, Chosen N j := by
  let P := fun k : ℕ => tri N ≤ (k:ℝ)*(k+1)
  have h3 : (3:ℝ) ≤ N := by exact_mod_cast h
  have hm : P (N-1) := by
    unfold P tri
    rw [Nat.cast_sub (by omega : 1 ≤ N)]
    push_cast
    nlinarith
  have he : ∃ j, P j := ⟨N-1,hm⟩
  have hs := Nat.find_spec he
  have hj := Nat.find_min' he hm
  have hl : 1 ≤ Nat.find he := by
    by_contra! hn
    have h0 : Nat.find he = 0 := by omega
    rw [h0] at hs
    unfold P tri at hs
    push_cast at hs
    nlinarith
  have hd : ¬ P (Nat.find he-1) := Nat.find_min he (by omega)
  unfold P at hd hs
  rw [Nat.cast_sub hl] at hd
  push_cast at hd
  refine ⟨Nat.find he,mem_Ico.mpr ⟨hl,by omega⟩,abs_le.mpr ?_⟩
  unfold offset
  constructor <;> linarith

theorem positive_width {N : ℕ} (h : 3 ≤ N) (j : ℕ) : 0 < width N j := by
  unfold width
  apply sum_pos' (fun _ _ => abs_nonneg _)
  by_cases hj : j = 1
  · subst j
    exact ⟨2,mem_Ico.mpr ⟨by omega,by omega⟩,by norm_num⟩
  exact ⟨1,mem_Ico.mpr ⟨le_rfl,by omega⟩,abs_pos.mpr
    (sub_ne_zero.mpr (by exact_mod_cast Ne.symm hj))⟩

end Impulse.Median
