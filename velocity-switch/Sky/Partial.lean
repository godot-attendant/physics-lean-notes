module

public import Sky.Series

/-! Separated integer numerators for the partial series and a verified remainder interval. -/

@[expose] public section

noncomputable section
namespace Sky

variable {a b c d x y z u v h r s t J : ℝ} {A B K : ℝ → ℝ} {m n i j : ℕ}

def dstep (l n : ℕ) : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | (a,b,z) =>
    let d := factor l n
    (784^(n+1)*(l+2*n+2)+b*d,a*d,z*d)
def frac (l : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (l,0,1)
  | n+1 => dstep l n (frac l n)


theorem frac_den (m n : ℕ) : (frac m n).2.2 = rise m n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [frac,rise,← ih]
    generalize frac m n = p
    rcases p with ⟨a,b,d⟩
    rfl

def diff (p : ℕ × ℕ × ℕ) : ℤ := (p.1:ℤ)-p.2.1

theorem frac_step (m n : ℕ) :
    (diff (frac m (n+1)) : ℝ) = 784^(n+1)*((m:ℝ)+2*n+2) -
      (diff (frac m n) : ℝ)*factor m n := by
  rw [frac]
  generalize frac m n = p
  rcases p with ⟨a,b,d⟩
  simp only [dstep,diff]
  push_cast
  ring

theorem frac_sum (m n : ℕ) :
    (∑ i ∈ Finset.range (n+1), atom m i) =
    (-1:ℝ)^n * diff (frac m n) / rise m n := by
  induction n with
  | zero => simp [atom,frac,rise,diff]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,frac_step]
    have a : 0 < (rise m n:ℝ) := by exact_mod_cast rise_pos m n
    have b : 0 < (factor m n:ℝ) := by exact_mod_cast factor_pos m n
    rw [atom,rise,Nat.cast_mul,Nat.cast_succ,show (-784:ℝ) = -1*784 by norm_num,mul_pow]
    field_simp
    ring

def amplitudeNum (m : ℕ) : ℤ := (28:ℤ)^(m-1) * diff (frac m 64)
def amplitudeErr (m : ℕ) : ℕ := 28^(m-1)*784^64*(m+128)
def amplitudeDen (m : ℕ) : ℕ := oddProd m*rise m 64

theorem amplitudeDen_pos (m : ℕ) : 0 < (amplitudeDen m : ℝ) := by
  exact_mod_cast Nat.mul_pos (odd_pos m) (rise_pos m 64)

theorem truncation (m n : ℕ) (w : 64 ≤ n) (v : (-1:ℝ)^n = 1) :
    |(oddProd m:ℝ)*rise m n*amplitude m - (28:ℝ)^(m-1)*diff (frac m n)| ≤
      (28:ℝ)^(m-1)*784^n*(m+2*(n:ℝ)) := by
  have e := (converges m).sum_add_tsum_nat_add (n+1)
  rw [frac_sum,v] at e
  have k := remainder_norm m w
  have p : 0 < (rise m n:ℝ) := by exact_mod_cast rise_pos m n
  have o : 0 < (oddProd m:ℝ) := by exact_mod_cast odd_pos m
  have q : (oddProd m:ℝ)*rise m n*amplitude m - (28:ℝ)^(m-1)*diff (frac m n) =
      (28:ℝ)^(m-1)*rise m n * ∑' i, atom m (i+(n+1)) := by
    unfold amplitude
    rw [← e]
    field_simp
    ring
  rw [q,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (28:ℝ)^(m-1)*rise m n)]
  have t := (le_div_iff₀ p).mp k
  linarith only [mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ (28:ℝ)^(m-1))]

theorem series_error (m : ℕ) :
    |(amplitudeDen m:ℝ)*amplitude m - amplitudeNum m| ≤ amplitudeErr m := by
  have p : (-1:ℝ)^64 = 1 := by norm_num
  unfold amplitudeDen amplitudeNum amplitudeErr
  rw [show m+128 = m+2*64 by omega]
  generalize h : 64 = n at *
  have w : 64 ≤ n := h.le
  simp only [Nat.cast_mul,Int.cast_mul,Int.cast_pow,Nat.cast_pow,Nat.cast_add,
    Nat.cast_ofNat,Int.cast_ofNat]
  exact truncation m n w p

end Sky
