module

public import Sky.Arc
public import Mathlib.LinearAlgebra.Lagrange

/-! Homogenizing a zonal polynomial on the rational great circle. -/

@[expose] public section

noncomputable section
namespace Sky

variable {a b c d x y z u v h r s t J : ℝ} {A B K : ℝ → ℝ} {m n i j : ℕ}

open Polynomial

def Dpoly : ℝ[X] := 1+X^2
def Npoly (q : Dir) : ℝ[X] := C q.x*(1-X^2)+C (2*q.y)*X

theorem deval (x : ℝ) : eval x Dpoly = normD x := by simp [Dpoly,normD]

theorem neval (x : ℝ) (q : Dir) :
    eval x (Npoly q) = ip (arc x) q * normD x := by
  have p := normD_pos x
  simp [Npoly,ip,arc]
  field_simp

theorem dd : Dpoly.natDegree ≤ 2 := by
  apply natDegree_add_le_of_degree_le <;> simp

theorem nd (q : Dir) : (Npoly q).natDegree ≤ 2 := by
  apply natDegree_add_le_of_degree_le
  · exact (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (by simp))
  · exact (natDegree_C_mul_le _ _).trans (by simp)

def liftPoly (n : ℕ) (f : ℝ[X]) (q : Dir) :=
  ∑ i ∈ Finset.range (n+1), C (f.coeff i) * (Npoly q)^i * Dpoly^(n-i)

theorem lift_bound (n : ℕ) (f : ℝ[X]) (q : Dir) : (liftPoly n f q).natDegree ≤ 2*n := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have e := Finset.mem_range.mp hi
  have a : ((Npoly q)^i).natDegree ≤ i*2 :=
    natDegree_pow_le.trans (Nat.mul_le_mul_left _ (nd q))
  have b : (Dpoly^(n-i)).natDegree ≤ (n-i)*2 :=
    natDegree_pow_le.trans (Nat.mul_le_mul_left _ dd)
  exact natDegree_mul_le.trans ((Nat.add_le_add ((natDegree_C_mul_le _ _).trans a) b).trans
    (by omega))

theorem lift_eval {f : ℝ[X]} (h : f.natDegree ≤ n) (q : Dir) (x : ℝ) :
    eval x (liftPoly n f q) = eval (ip (arc x) q) f * normD x^n := by
  have e := congrArg (eval (ip (arc x) q))
    (f.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le h))
  rw [liftPoly,eval_finsetSum,e,eval_finsetSum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have v : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  simp only [eval_mul,eval_pow,neval,deval,eval_C,eval_X,mul_pow]
  rw [← mul_assoc, mul_assoc (f.coeff i * ip (arc x) q ^ i),← pow_add,Nat.add_sub_of_le v]

end Sky
