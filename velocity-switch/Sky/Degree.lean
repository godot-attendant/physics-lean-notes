module

public import Sky.Harmonic
public import Mathlib.LinearAlgebra.Lagrange

/-! Degree bounds for the recurrent Legendre basis and its positive-degree expansion. -/

@[expose] public section

noncomputable section
namespace Sky

variable {a b c d x y z u v h r s t J : ℝ} {A B K : ℝ → ℝ} {m n i j : ℕ}

open Polynomial

theorem leg_pair (n : ℕ) : ∃ f g : ℝ[X], f.natDegree ≤ n ∧ g.natDegree ≤ n ∧
    ∀ x, legState x n = (eval x f,eval x g) := by
  induction n with
  | zero => exact ⟨0,1,by simp,by simp,by simp [legState]⟩
  | succ n ih =>
    obtain ⟨f,g,d,e,k⟩ := ih
    let z := C (2*n+1:ℝ)*X*g - C (n:ℝ)*f
    have v : z.natDegree ≤ n+1 := by
      apply (natDegree_sub_le _ _).trans
      apply max_le
      · have w := (natDegree_C_mul_le (2*n+1:ℝ) X).trans (le_of_eq natDegree_X)
        exact natDegree_mul_le.trans ((Nat.add_le_add w e).trans (by omega))
      · exact (natDegree_C_mul_le _ _).trans (by omega)
    refine ⟨g,C ((n:ℝ)+1)⁻¹*z,by omega,(natDegree_C_mul_le _ _).trans v,?_⟩
    intro x
    rw [legState,k]
    simp only [eval_mul,eval_C,eval_sub,eval_X,z,div_eq_mul_inv]
    rw [mul_comm (((n:ℝ)+1)⁻¹)]

theorem angular_poly (w : ℕ → ℝ) (n : ℕ) :
    ∃ f : ℝ[X], f.natDegree ≤ n ∧ ∀ x, angular w n x = eval x f := by
  induction n with
  | zero => exact ⟨0, by simp, by simp [angular]⟩
  | succ n ih =>
    obtain ⟨f,d,e⟩ := ih
    obtain ⟨_,g,_,r,t⟩ := leg_pair (n+1)
    refine ⟨f+C (w (n+1))*g,natDegree_add_le_of_degree_le (by omega)
      ((natDegree_C_mul_le _ _).trans r),?_⟩
    intro x
    rw [angular,Finset.sum_range_succ,eval_add,eval_mul,eval_C,← e,P,t]
    rfl

end Sky
