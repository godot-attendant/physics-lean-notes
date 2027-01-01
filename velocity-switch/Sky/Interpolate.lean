module

public import Sky.March
public import Sky.Rational

/-! A local prediction formula from exactly twice the angular degree plus one nodes. -/

@[expose] public section

noncomputable section
namespace Sky

variable {a b c d x y z u v h r s t J : ℝ} {A B K : ℝ → ℝ} {m n i j : ℕ}

open Polynomial

theorem prediction {f : ℝ[X]} (h : f.natDegree ≤ n) (w : ∀ x, A x = eval x f) :
    Predicts (2*n+1) A := by
  intro t p x
  let B := fun i => (Lagrange.basis Finset.univ t i).eval x
  refine ⟨fun i => (normD (t i)^n * B i)/normD x^n,?_⟩
  intro q
  have d : (liftPoly n f q).degree < ↑(Finset.univ : Finset (Fin (2*n+1))).card := by
    apply degree_le_natDegree.trans_lt
    rw [Nat.cast_lt,Finset.card_fin]
    exact Nat.lt_succ_of_le (lift_bound n f q)
  have e := congrArg (eval x) (Lagrange.eq_interpolate p.injOn d)
  rw [Lagrange.interpolate_apply,eval_finsetSum] at e
  simp only [eval_mul,eval_C,lift_eval h,← w] at e
  apply sub_eq_zero.mpr
  apply mul_right_cancel₀ (pow_ne_zero n (normD_pos x).ne')
  rw [e,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have a := normD_pos x
  unfold B
  field_simp

end Sky
