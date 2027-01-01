module

public import Sky.Legendre
public import Sky.Jump

/-! Positive-degree angular covariances with a common or direction-dependent multipole cap. -/

@[expose] public section

noncomputable section
namespace Sky

variable {a b c d x y z u v h r s t J : ℝ} {A B K : ℝ → ℝ} {m n i j : ℕ}

def angular (w : ℕ → ℝ) (n : ℕ) (t : ℝ) :=
  ∑ i ∈ Finset.range n, w (i+1)*P (i+1) t

def modeResponse (n : ℕ) (c h : ℝ) (i : ℕ) :=
  1-P i (closeDot h)-P i (sameDot c h)+if i ≤ n then P i (crossDot c h) else 0

theorem angular_cont (w : ℕ → ℝ) (n : ℕ) : Continuous (angular w n) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (leg_cont _)

theorem restrict_terms (f : ℕ → ℝ) (s : m ≤ n) :
    (∑ i ∈ Finset.range n, if i+1 ≤ m then f i else 0) =
      ∑ i ∈ Finset.range m, f i := by
  induction n, s using Nat.le_induction with
  | base =>
    refine Finset.sum_congr rfl fun i hi => ?_
    exact ite_eq_left (Nat.succ_le_iff.mpr (Finset.mem_range.mp hi))
  | succ i hi ih =>
    rw [Finset.sum_range_succ,ite_eq_right (by omega : ¬ i+1 ≤ m),add_zero,ih]

theorem split_sum (w : ℕ → ℝ) (s : m ≤ n) (c h : ℝ) :
    signal (angular w n) (angular w m) c h 1 =
      ∑ i ∈ Finset.range n, w (i+1)*modeResponse m c h (i+1) := by
  unfold signal angular
  rw [one_mul,← restrict_terms (fun i => w (i+1)*P (i+1) (crossDot c h)) s,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [leg_one,modeResponse]
  split <;> ring

def boundary : ℝ := 19/20
def squaredHeight : ℝ := 1/100000

theorem chosen_offset : Offset boundary squaredHeight := by
  exact ⟨⟨by norm_num [boundary],by norm_num [boundary]⟩,by norm_num [squaredHeight],
    by norm_num [boundary,squaredHeight]⟩

theorem exact_dots :
    closeDot squaredHeight = (1999960:ℕ)/(base:ℝ) ∧
    sameDot boundary squaredHeight = (1900001:ℕ)/(base:ℝ) ∧
    crossDot boundary squaredHeight = (1899961:ℕ)/(base:ℝ) := by
  norm_num [closeDot,sameDot,crossDot,base,boundary,squaredHeight]

end Sky
