module

public import Impulse.Stages
public import Impulse.Median

/-! The response to a scalar force profile times the initial cache difference. -/

@[expose] public section

noncomputable section
namespace Impulse.Repair

open Finset Stages
variable {m : ℕ}

def drift (e : ℕ → ℝ) (k : ℕ) := 1/2 + ∑ i ∈ Ico 1 (k+1), e i
def moment (e : ℕ → ℝ) (k : ℕ) := ∑ i ∈ Ico 1 (k+1), (i:ℝ)*e i
def shift (e : ℕ → ℝ) (k : ℕ) := k*drift e k - moment e k

theorem drift_step (e : ℕ → ℝ) (k : ℕ) : drift e (k+1) = drift e k + e (k+1) := by
  unfold drift
  rw [sum_Ico_succ_top (by omega : 1 ≤ k+1)]
  ring

theorem shift_step (e : ℕ → ℝ) (k : ℕ) : shift e (k+1) = shift e k + drift e k := by
  unfold shift moment
  rw [drift_step,sum_Ico_succ_top (by omega : 1 ≤ k+1)]
  push_cast
  ring

def path (h : ℝ) (b : Body m) (d : V m) (e : ℕ → ℝ) : ℕ → Body m
  | 0 => b
  | k+1 => tick h (path h b d e k) (d + e (k+1) • (b.cache-d))

def fresh (b : Body m) (d : V m) : Body m := ⟨b.pos,b.vel,d⟩

theorem velocity (h : ℝ) (b : Body m) (d : V m) (e : ℕ → ℝ) (k : ℕ) :
    mid (path h b d e k) = mid (run h (fresh b d) d k) + drift e k • (b.cache-d) := by
  induction k with
  | zero =>
    funext i
    simp [path,run,mid,fresh,drift]
    ring
  | succ k ih =>
    rw [path,run,mid_tick,mid_tick,ih,drift_step]
    funext i
    simp
    ring

theorem position (h : ℝ) (b : Body m) (d : V m) (e : ℕ → ℝ) (k : ℕ) :
    (path h b d e k).pos = (run h (fresh b d) d k).pos +
      (h*shift e k) • (b.cache-d) := by
  induction k with
  | zero => simp [path,run,shift,moment,fresh]
  | succ k ih =>
    change (path h b d e k).pos + h • mid (path h b d e k) =
      ((run h (fresh b d) d k).pos + h • mid (run h (fresh b d) d k)) + _
    rw [ih,velocity,shift_step]
    funext i
    simp
    ring

theorem moments {N : ℕ} (hn : 1 ≤ N) {e : ℕ → ℝ} (he : e N = 0) :
    drift e N = 0 ∧ shift e N = 0 ↔
      (∑ i ∈ Ico 1 N, e i) = -1/2 ∧ (∑ i ∈ Ico 1 N, (i:ℝ)*e i) = 0 := by
  unfold shift moment drift
  rw [sum_Ico_succ_top hn, sum_Ico_succ_top hn (fun i => (i:ℝ)*e i),he]
  constructor
  · rintro ⟨ha,hb⟩
    rw [ha] at hb
    constructor <;> linarith
  rintro ⟨ha,hb⟩
  rw [ha,hb]
  constructor <;> ring

theorem body_eq {b c : Body m} (hp : b.pos = c.pos) (hc : b.cache = c.cache)
    (hm : mid b = mid c) : b = c := by
  unfold mid at hm
  rw [hc] at hm
  have hv := add_right_cancel hm
  cases b
  cases c
  simp_all only

theorem endpoint {N : ℕ} (hn : 1 ≤ N) (h : ℝ) (b : Body m) (d : V m) (e : ℕ → ℝ)
    (he : e N = 0) (hv : drift e N = 0) (hp : shift e N = 0) :
    path h b d e N = run h (fresh b d) d N := by
  apply body_eq
  · rw [position,hp]
    simp
  · cases N with
    | zero => omega
    | succ k =>
      change d + e (k+1) • (b.cache-d) = d
      rw [he, zero_smul,add_zero]
  rw [velocity,hv,zero_smul,add_zero]

theorem first_drift (e : ℕ → ℝ) : shift e 1 = 1/2 := by
  rw [shift_step]
  simp [shift,moment,drift]

theorem too_short {N : ℕ} (hn : N = 1 ∨ N = 2) (e : ℕ → ℝ) (he : e N = 0) :
    ¬(drift e N = 0 ∧ shift e N = 0) := by
  rcases hn with rfl|rfl
  · rw [first_drift]
    norm_num
  rw [drift_step,shift_step,first_drift,he]
  rintro ⟨ha,hb⟩
  linarith

end Impulse.Repair
