module

public import Sky.Cloud

/-! A sharper stability condition for heterogeneous measurement errors and unequal clouds. -/

@[expose] public section

noncomputable section
namespace Sky

variable {a b c d x y z u v h r s t J : ℝ} {A B K : ℝ → ℝ} {m n i j : ℕ}

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {L : ι → ι → ℝ} {R : κ → κ → ℝ} {M : ι → κ → ℝ}
variable {ε : ℝ}

theorem pair_squares (x0 : 0 ≤ x) (y0 : 0 ≤ y)
    (ha : u^2 ≤ a*x) (hb : v^2 ≤ b*y) (a0 : 0 ≤ a)
    (p : 0 ≤ 1-ε*a) (q : 0 ≤ 1-ε*b) (r : (2*ε+|J|)^2*a*b ≤ 4*(1-ε*a)*(1-ε*b)) :
    (2*ε+|J|)*u*v ≤ (1-ε*a)*x + (1-ε*b)*y := by
  apply le_of_abs_le
  rw [← sq_le_sq₀ (abs_nonneg _) (add_nonneg (mul_nonneg p x0) (mul_nonneg q y0)),sq_abs]
  have h := mul_le_mul ha hb (sq_nonneg _) (mul_nonneg a0 x0)
  have k := mul_le_mul_of_nonneg_left h (sq_nonneg (2*ε+|J|))
  have f := mul_le_mul_of_nonneg_right r (mul_nonneg x0 y0)
  linarith only [k,f,sq_nonneg ((1-ε*a)*x-(1-ε*b)*y)]

theorem Cloud.product_safe (h : Cloud L R M d c J ε)
    {σ : ι → ℝ} {τ : κ → ℝ} (p : ∀ i, 0 < σ i) (q : ∀ i, 0 < τ i)
    (f : 0 ≤ 1-ε*budget σ) (g : 0 ≤ 1-ε*budget τ)
    (r : (2*ε+|J|)^2*budget σ*budget τ ≤ 4*(1-ε*budget σ)*(1-ε*budget τ))
    (u : ι → ℝ) (v : κ → ℝ) :
    0 ≤ fieldQ L R M u v + noise σ u + noise τ v := by
  have z := pair_squares (noise_nonneg σ u) (noise_nonneg τ v) (weighted p u) (weighted q v) (budget_nonneg σ) f g r
  linarith only [z,h.lower u v,mul_le_mul_of_nonneg_left (weighted p u) h.radius,
    mul_le_mul_of_nonneg_left (weighted q v) h.radius]

end Sky
