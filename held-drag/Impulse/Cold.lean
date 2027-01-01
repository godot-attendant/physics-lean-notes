module

public import Impulse.Turn
public import Impulse.Decay
public import Impulse.Limit

/-! Exponential lower bound from zero stored force, using a left eigenvector. -/

@[expose] public section

noncomputable section
namespace Impulse.Example

open Resistance Orbit

abbrev Pair := Plane × Plane

def next (z : Pair) : Pair :=
  let d := G (sample r z.1 z.2)
  (back (z.1-d), back d)

def frame (z : Pair) : ℕ → Pair
  | 0 => z
  | k+1 => next (frame z k)

def X (z : Pair) (k : ℕ) := lab k (frame z k).1
def Y (z : Pair) (k : ℕ) := lab k (frame z k).2

theorem recurrence (z : Pair) (k : ℕ) :
    Y z (k+1) = K k (sample r (X z k) (Y z k)) := by
  simp only [X,Y,frame,next,sample,lab_back,← lab_linear,common_frame]

theorem motion (z : Pair) : Moves (fun _ => 1) (X z) (Y z) := by
  intro k
  simp only [X,Y,frame,next,lab_back,advance,one_smul]
  have hs := lab_linear (frame z k).1 (G (sample r (frame z k).1 (frame z k).2)) (-1) k
  simpa [sub_eq_add_neg] using hs

def warm : Pair := (![1/2,1],![1/2,-1])
def cold : Pair := (![1/2,1],0)

theorem warm_fixed : next warm = warm := by
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    norm_num [next, warm, back, G, sample, spin, r]

theorem warm_growth (k : ℕ) : Q (X warm k) = (5/4)^(k+1) := by
  have he : frame warm k = warm := by
    induction k with
    | zero => rfl
    | succ j ih => rw [frame,ih,warm_fixed]
  rw [X,he,lab_norm,pow_succ]
  norm_num [q2,warm]

theorem empty_cache : Y cold 0 = 0 := rfl

def probe (z : Pair) :=
  1683*z.1 0 + 1144*z.1 1 + 875*z.2 0 - 300*z.2 1

theorem invariant (z : Pair) : probe (next z) = probe z := by
  simp [probe,next,G,sample,r,back,spin]
  ring

theorem cold_value (k : ℕ) : probe (frame cold k) = 3971/2 := by
  induction k with
  | zero => norm_num [frame, cold, probe]
  | succ j ih => rw [frame,invariant,ih]

theorem detected {z : Pair} (h : probe z = 3971/2) :
    3/4 ≤ Q z.1 + Q z.2 := by
  unfold probe at h
  rw [q2,q2]
  linarith only [h,sq_nonneg (z.1 0 - 1683/2500),
    sq_nonneg (z.1 1 - 1144/2500), sq_nonneg (z.2 0 - 875/2500),
    sq_nonneg (z.2 1 + 300/2500)]

theorem cold_growth (k : ℕ) :
    (3/4)*(5/4)^k ≤ Q (X cold k)+Q (Y cold k) := by
  rw [X,Y,lab_norm,lab_norm,←mul_add,mul_comm (3/4)]
  exact mul_le_mul_of_nonneg_left (detected (cold_value k)) (by positivity)

theorem pair_growth (k : ℕ) :
    (3/4)*(5/4)^(k+1) ≤ 2*Q (X cold k)+3*Q (X cold (k+1)) := by
  have hs : Y cold (k+1) = X cold k - X cold (k+1) := by
    rw [motion cold k,advance,one_smul,sub_sub_cancel]
  have ht := norm_nonneg (X cold k + X cold (k+1))
  rw [norm_add] at ht
  have hu := cold_growth (k+1)
  rw [hs,norm_sub] at hu
  linarith only [ht,hu]

theorem unbounded (L : ℝ) : ∃ k, L < Q (X cold k) := by
  by_contra! he
  obtain ⟨j,hj⟩ := divergence (show (1:ℝ) < 5/4 by norm_num)
    (show (0:ℝ) < (3/4)*(5/4) by norm_num) (5*L)
  have hi := pair_growth j
  rw [pow_succ] at hi
  linarith only [he j,he (j+1),hi,hj]

end Impulse.Example
