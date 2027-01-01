module

public import Sky.Partial
public import Sky.Harmonic

/-! Kernel evaluation of a conservative upper bound using only integer arithmetic. -/

@[expose] public section

noncomputable section
namespace Sky

variable {a b c d x y z u v h r s t J : ℝ} {A B K : ℝ → ℝ} {m n i j : ℕ}

def angularNum (n : ℕ) : ℤ :=
  (legDen n:ℤ) - legNum 1999960 n - legNum 1900001 n +
    if n ≤ 20 then legNum 1899961 n else 0

def raised (C N E : ℤ) := C*N^2 + |C| *E*(2*|N|+E)

def denominator (n : ℕ) : ℕ := legDen n * (amplitudeDen n)^2
def numerator (n : ℕ) : ℤ :=
  (2*n+1:ℤ) * raised (angularNum n) (amplitudeNum n) (amplitudeErr n)

def scale : ℤ := 1000000000
def charge (n : ℕ) : ℤ := -((-scale*numerator n) / (denominator n:ℤ))
def total : ℕ → ℤ
  | 0 => 0
  | n+1 => total n + charge (n+1)

theorem denominator_pos (n : ℕ) : 0 < (denominator n:ℝ) := by
  rw [denominator,Nat.cast_mul,Nat.cast_pow]
  exact mul_pos (legDen_pos n) (pow_pos (amplitudeDen_pos n) 2)

theorem angular_exact (n : ℕ) :
    (angularNum n:ℝ) = legDen n * modeResponse 20 boundary squaredHeight n := by
  rw [modeResponse,exact_dots.1,exact_dots.2.1,exact_dots.2.2,angularNum]
  split <;> push_cast <;> rw [leg_exact,leg_exact] <;> try rw [leg_exact]
  all_goals ring_nf

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem total_negative : total 200 < -21900000 := by decide +kernel

end Sky
