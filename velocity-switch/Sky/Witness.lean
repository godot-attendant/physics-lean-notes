module

public import Sky.Certificate
public import Sky.Rounding

/-! A certified four-sightline negative contrast for the degree-20/200 rule. -/

@[expose] public section

noncomputable section
namespace Sky

variable {a b c d x y z u v h r s t J : ℝ} {A B K : ℝ → ℝ} {m n i j : ℕ}

def shellWeight (m : ℕ) := (2*m+1:ℝ)*(amplitude m)^2

def short := angular shellWeight 20
def long := angular shellWeight 200
def proposed := switch boundary long short

def contribution (m : ℕ) := shellWeight m * modeResponse 20 boundary squaredHeight m

theorem charge_valid (m : ℕ) : (scale:ℝ)*contribution m ≤ (charge m:ℝ) := by
  have v := denominator_pos m
  have p : (denominator m:ℝ)*contribution m ≤ ↑(numerator m) := by
    rw [denominator,Nat.cast_mul,Nat.cast_pow]
    exact round_real (amplitudeNum m) (angularNum m) (amplitudeErr m)
      (legDen m) (amplitudeDen m) m (series_error m) (angular_exact m)
  have k : (scale:ℝ)*(numerator m:ℝ) ≤ (charge m:ℝ)*denominator m := by
    have r := round_up (scale*numerator m) (denominator m) v
    rw [Int.cast_mul,← neg_mul] at r
    exact r
  have h : 0 ≤ (scale:ℝ) := by norm_num [scale]
  apply le_of_mul_le_mul_right _ v
  rw [mul_assoc,mul_comm (contribution m)]
  exact (mul_le_mul_of_nonneg_left p h).trans k

theorem total_valid (n : ℕ) :
    (scale:ℝ)*(∑ i ∈ Finset.range n, contribution (i+1)) ≤ (total n:ℝ) := by
  induction n with
  | zero => simp [total]
  | succ n h =>
    rw [Finset.sum_range_succ,mul_add,total,Int.cast_add]
    exact add_le_add h (charge_valid _)

theorem analytic_signal :
    signal long short boundary squaredHeight 1 =
      ∑ i ∈ Finset.range 200, contribution (i+1) :=
  split_sum shellWeight (by decide : (20:ℕ) ≤ 200) _ _

theorem normalized_negative (x : ℝ) (v : (scale:ℝ)*x ≤ (total n:ℝ))
    (e : total n < -21900000) : x < -219/10000 := by
  have h : (total n:ℝ) < -21900000 := by exact_mod_cast e
  have p : (scale:ℝ) = 1000000000 := by norm_num [scale]
  rw [p] at v
  linarith only [h,v]

theorem verified_signal : signal long short boundary squaredHeight 1 < -219/10000 := by
  rw [analytic_signal]
  exact normalized_negative _ (total_valid 200) total_negative

theorem witness :
    ∃ X, Shape boundary squaredHeight X ∧ Balanced X ∧ cost proposed X 1 < -219/10000 := by
  obtain ⟨X,p,h⟩ := transverse chosen_offset
  exact ⟨X,p,h,by rw [proposed,cost_formula p chosen_offset (one_pow _)]; exact verified_signal⟩

theorem invalid : ¬ ValidContrasts proposed := by
  obtain ⟨X,_,_,h⟩ := witness
  intro p
  linarith only [h,p X 1]

theorem perturbed (x : ℝ) (e : |x-signal long short boundary squaredHeight 1| ≤ 1/1000) :
    x < -209/10000 := by
  linarith only [(abs_le.mp e).2,verified_signal]

end Sky
