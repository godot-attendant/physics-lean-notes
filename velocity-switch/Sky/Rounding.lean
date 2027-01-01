module

public import Sky.Basic

/-! One-sided error propagation through a signed angular weight and an integer ceiling. -/

@[expose] public section

noncomputable section
namespace Sky

variable {a b c d x y z u v h r s t J : ℝ} {A B K : ℝ → ℝ} {m n i j : ℕ}

theorem signed_square (s : ℝ) (e : |x-a| ≤ b) :
    s*x^2 ≤ s*a^2 + |s| * b * (2*|a|+b) := by
  have b0 := (abs_nonneg _).trans e
  have g : |x+a| ≤ 2*|a|+b := by
    have y := abs_add_le (x-a) (a+a)
    rw [show x-a+(a+a) = x+a by ring] at y
    linarith only [y,e,abs_add_le a a]
  have v := mul_le_mul e g (abs_nonneg _) b0
  have w := mul_le_mul_of_nonneg_left v (abs_nonneg s)
  rw [← abs_mul,← abs_mul] at w
  linarith only [(le_abs_self _).trans w]

theorem round_up (a : ℤ) (n : ℕ) (h : 0 < (n:ℝ)) :
    (a:ℝ) ≤ (↑(-((-a)/(n:ℤ))):ℝ) * n := by
  have z : 0 < (n:ℤ) := by exact_mod_cast h
  have e : a ≤ -((-a)/(n:ℤ)) * n := by
    rw [neg_mul]
    exact le_neg.mpr (Int.ediv_mul_le _ z.ne')
  exact_mod_cast e

theorem round_real (N C : ℤ) (E A D : ℕ) (k : ℕ)
    (w : |(D:ℝ)*x-N| ≤ E) (q : (C:ℝ) = A*y) :
    (A:ℝ)*D^2*((2*k+1:ℝ)*x^2*y) ≤
      ((2*k+1:ℤ)*(C*N^2+|C| * E*(2*|N|+E)):ℤ) := by
  have e := signed_square (C:ℝ) w
  push_cast
  have v : 0 ≤ 2*(k:ℝ)+1 := by positivity
  have t := mul_le_mul_of_nonneg_left e v
  rw [q] at t ⊢
  linarith only [t]

end Sky
