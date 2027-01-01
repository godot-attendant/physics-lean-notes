module

public import Sky.Basic

/-! Absolutely convergent spherical Bessel derivative series at k times radius equal to 28. -/

@[expose] public section

noncomputable section
namespace Sky

variable {a b c d x y z u v h r s t J : ℝ} {A B K : ℝ → ℝ} {m n i j : ℕ}

def oddProd : ℕ → ℕ
  | 0 => 1
  | n+1 => oddProd n * (2*n+3)

def factor (m n : ℕ) := 2*(n+1)*(2*m+2*n+3)

def rise (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => rise m n * factor m n

theorem odd_pos (m : ℕ) : 0 < oddProd m := by
  induction m with
  | zero => exact Nat.zero_lt_one
  | succ m h => rw [oddProd]; positivity

theorem factor_pos (m n : ℕ) : 0 < factor m n := by unfold factor; positivity

theorem rise_pos (m n : ℕ) : 0 < rise m n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n h => exact Nat.mul_pos h (factor_pos _ _)

def atom (m n : ℕ) : ℝ := (-784)^n*(m+2*(n:ℝ))/(rise m n : ℝ)

/-- Derivative series for positive degree m, with the leading power factored out. -/
def amplitude (m : ℕ) : ℝ := (28:ℝ)^(m-1) / oddProd m * ∑' n, atom m n

theorem atom_norm (m n : ℕ) :
    ‖atom m n‖ = 784^n*(m+2*(n:ℝ))/(rise m n : ℝ) := by
  rw [Real.norm_eq_abs,atom,abs_div,abs_mul,abs_pow,abs_neg,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 784), abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)+2*n),
    abs_of_nonneg (Nat.cast_nonneg _)]

theorem term_ratio (m : ℕ) (v : 64 ≤ n) : ‖atom m (n+1)‖ ≤ (1/2:ℝ)*‖atom m n‖ := by
  rw [atom_norm,atom_norm,rise]
  have p : 0 < (rise m n : ℝ) := by exact_mod_cast rise_pos m n
  have k : 0 < (factor m n : ℝ) := by exact_mod_cast factor_pos m n
  have a : (64:ℝ) ≤ n := by exact_mod_cast v
  have t : (3136:ℝ) ≤ factor m n := by
    unfold factor
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have z : 0 ≤ (m:ℝ)+2*n := by positivity
  rw [pow_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp
  linarith only [a,mul_le_mul_of_nonneg_right t z,Nat.cast_nonneg (α := ℝ) m]

theorem converges (m : ℕ) : Summable (atom m) :=
  summable_of_ratio_norm_eventually_le (by norm_num : (1/2:ℝ)<1)
    (Filter.eventually_atTop.2 ⟨64,fun _ h => term_ratio m h⟩)

theorem remainder_norm (m : ℕ) (w : 64 ≤ n) :
    |∑' i, atom m (i+(n+1))| ≤ 784^n*(m+2*(n:ℝ))/(rise m n : ℝ) := by
  have c : Summable (fun j => ‖atom m j‖) :=
    summable_of_ratio_norm_eventually_le (by norm_num : (1/2:ℝ)<1)
      (Filter.eventually_atTop.2 ⟨64,fun i hi => by
        simpa only [norm_norm] using term_ratio m hi⟩)
  have a := (summable_nat_add_iff n).mpr c
  have b := (summable_nat_add_iff (n+1)).mpr c
  have t := b.tsum_le_tsum (g := fun i => (1/2:ℝ)*‖atom m (i+n)‖)
    (fun i => by
      rw [← Nat.add_assoc]
      exact term_ratio m (w.trans (Nat.le_add_left n i))) (a.mul_left (1/2))
  rw [tsum_mul_left] at t
  have e : (∑' i, ‖atom m (i+n)‖) = ‖atom m n‖ + ∑' i, ‖atom m (i+(n+1))‖ := by
    rw [a.tsum_eq_zero_add]
    simp only [Nat.zero_add,Nat.add_assoc,Nat.add_comm 1 n]
  rw [e,atom_norm m n] at t
  rw [← Real.norm_eq_abs]
  apply le_trans (norm_tsum_le_tsum_norm b)
  linarith only [t]

end Sky
