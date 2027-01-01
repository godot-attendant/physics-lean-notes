module

public import Impulse.Moments
public import Impulse.Minimax

/-! End-to-end optimality for the normalized force schedule. -/

@[expose] public section

noncomputable section
namespace Impulse.Repair

open Median Finset Stages

variable {m : ℕ}

def plan (N j i : ℕ) := if i=N then 0 else profile N j i

theorem use_plan {N j : ℕ} (hn : 3 ≤ N) (hj : Chosen N j) :
    feasible N (plan N j) := by
  have h (i : ℕ) (hi : i ∈ Ico 1 N) : plan N j i = profile N j i :=
    ite_eq_right (mem_Ico.mp hi).2.ne
  have he : ∑ i ∈ Ico 1 N, (i:ℝ)*plan N j i =
      ∑ i ∈ Ico 1 N, (i:ℝ)*profile N j i :=
    sum_congr rfl (fun i hi => by rw [h i hi])
  unfold feasible
  rw [he, sum_congr (show Ico 1 N = Ico 1 N from rfl) h]
  exact correct hn hj

theorem applies {N j : ℕ} (hn : 3 ≤ N) (hj : Chosen N j)
    (h : ℝ) (b : Body m) (d : V m) :
    path h b d (plan N j) N = run h (fresh b d) d N := by
  have hN : plan N j N = 0 := by simp [plan]
  have hl : 1 ≤ N := by omega
  have he := (moments hl hN).mpr (use_plan hn hj)
  exact endpoint hl h b d _ hN he.1 he.2

theorem scalar_zero {x : V m} (hx : x ≠ 0) {c : ℝ} (he : c • x = 0) : c = 0 := by
  by_contra hn
  apply hx
  funext i
  have h := congrFun he i
  simpa [hn] using h

theorem necessary {N : ℕ} (hN : 1 ≤ N) {h : ℝ} (hh : h ≠ 0)
    {b : Body m} {d : V m} (hc : b.cache ≠ d) {e : ℕ → ℝ}
    (ha : path h b d e N = run h (fresh b d) d N) :
    feasible N e := by
  have hx := sub_ne_zero.mpr hc
  have he : e N = 0 := by
    cases N with
    | zero => omega
    | succ k =>
      have hp := congrArg Body.cache ha
      change d + e (k+1) • (b.cache-d) = d at hp
      exact scalar_zero hx (add_eq_left.mp hp)
  have hv := velocity h b d e N
  have hp := position h b d e N
  rw [ha] at hv hp
  exact (moments hN he).mp ⟨scalar_zero hx (add_eq_left.mp hv.symm),
    (mul_eq_zero.mp (scalar_zero hx (add_eq_left.mp hp.symm))).resolve_left hh⟩

theorem optimum {N : ℕ} (hn : 3 ≤ N) {h : ℝ} (hh : h ≠ 0)
    {b : Body m} {d : V m} (hc : b.cache ≠ d) :
    ∃ j, Chosen N j ∧
      path h b d (plan N j) N = run h (fresh b d) d N ∧
      (∀ i ∈ Ico 1 N, |plan N j i| ≤ peak N j) ∧
      ∀ e, path h b d e N = run h (fresh b d) d N →
        ∀ L, (∀ i ∈ Ico 1 N, |e i| ≤ L) → peak N j ≤ L := by
  obtain ⟨j,hj⟩ := exists_pivot hn
  refine ⟨j,hj,applies hn hj h b d,?_,fun e he => ?_⟩
  · intro i hi
    simpa [plan,(mem_Ico.mp hi).2.ne] using capped hn hj i
  exact lower hn j e (necessary (by omega) hh hc he)

end Impulse.Repair
