module

public import Impulse.Median

/-! A schedule with minimum peak correction. Scalar normalization. -/

@[expose] public section

noncomputable section
namespace Impulse.Median

open Finset

def raw (N j i : ℕ) := (j:ℝ)*sgn j i - if i = j then offset N j else 0
def profile (N j i : ℕ) := raw N j i / (2*width N j)
def peak (N j : ℕ) := (j:ℝ)/(2*width N j)
def feasible (N : ℕ) (f : ℕ → ℝ) :=
  (∑ i ∈ Ico 1 N, f i) = -1/2 ∧ (∑ i ∈ Ico 1 N, (i:ℝ)*f i) = 0

theorem raw_moment {N j : ℕ} (h : Chosen N j) :
    ∑ i ∈ Ico 1 N, (i:ℝ)*raw N j i = 0 := by
  have hs (i : ℕ) : (i:ℝ)*raw N j i =
      (j:ℝ)*((i:ℝ)*sgn j i) - if i=j then (j:ℝ)*offset N j else 0 := by
    unfold raw
    split
    · subst i; ring
    ring
  simp only [hs, sum_sub_distrib,← mul_sum,skew h.1]
  simp [h.1]

theorem weight (N j i : ℕ) :
    ((i:ℝ)-j)*raw N j i = (j:ℝ)*|(i:ℝ)-j| := by
  rcases lt_trichotomy i j with h|h|h
  · have ht : (i:ℝ) < j := by exact_mod_cast h
    rw [abs_of_neg (sub_neg.mpr ht)]
    simp only [raw,sgn,ite_eq_left h,ite_eq_right h.ne]
    ring
  · subst j
    simp
  have ht : (j:ℝ) < i := by exact_mod_cast h
  rw [abs_of_pos (sub_pos.mpr ht)]
  simp only [raw,sgn,ite_eq_right h.not_gt,ite_eq_right h.ne']
  ring

theorem raw_sum {N j : ℕ} (h : Chosen N j) :
    ∑ i ∈ Ico 1 N, raw N j i = -width N j := by
  have he := sum_congr (show Ico 1 N = Ico 1 N from rfl) (fun i _ => weight N j i)
  simp only [sub_mul, sum_sub_distrib,←mul_sum,raw_moment h] at he
  have hj : 0 < (j:ℝ) := by exact_mod_cast (mem_Ico.mp h.1).1
  apply mul_left_cancel₀ hj.ne'
  unfold width
  linarith only [he]

theorem correct {N j : ℕ} (hn : 3 ≤ N) (h : Chosen N j) :
    feasible N (profile N j) := by
  have hw := positive_width hn j
  constructor
  · simp only [profile,div_eq_mul_inv,← sum_mul,raw_sum h]
    field_simp
  simp only [profile,div_eq_mul_inv,←mul_assoc,← sum_mul,raw_moment h,zero_mul]

theorem capped {N j : ℕ} (hn : 3 ≤ N) (h : Chosen N j) (i : ℕ) :
    |profile N j i| ≤ peak N j := by
  have hw := positive_width hn j
  unfold profile peak
  rw [abs_div, abs_of_pos (show (0:ℝ)<2*width N j by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rcases lt_trichotomy i j with ht|ht|ht
  · simp [raw,sgn,ht,ht.ne]
  · subst i
    simpa [raw,sgn] using h.2
  simp [raw,sgn,ht.not_gt,ht.ne']

theorem lower {N : ℕ} (hn : 3 ≤ N) (j : ℕ) (f : ℕ → ℝ) (hf : feasible N f)
    (L : ℝ) (hl : ∀ i ∈ Ico 1 N, |f i| ≤ L) : peak N j ≤ L := by
  have hw := positive_width hn j
  have ha : ∑ i ∈ Ico 1 N, ((i:ℝ)-j)*f i ≤
      ∑ i ∈ Ico 1 N, |(i:ℝ)-j| * L := by
    apply sum_le_sum
    intro i hi
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hl i hi) (abs_nonneg _)
  simp only [sub_mul,sum_sub_distrib,← mul_sum,← sum_mul,hf.1,hf.2] at ha
  unfold peak
  apply (div_le_iff₀ (by positivity)).mpr
  unfold width
  linarith only [ha]

theorem optimal {N : ℕ} (hn : 3 ≤ N) :
    ∃ j, Chosen N j ∧ feasible N (profile N j) ∧
      (∀ i, |profile N j i| ≤ peak N j) ∧
      ∀ f, feasible N f → ∀ L, (∀ i ∈ Ico 1 N, |f i| ≤ L) → peak N j ≤ L := by
  obtain ⟨j,h⟩ := exists_pivot hn
  exact ⟨j,h,correct hn h,capped hn h,lower hn j⟩

end Impulse.Median
