module

public import Sky.Mass

/-! A uniform negative-eigenvalue bound for two collapsing clouds, without a centering restriction. -/

@[expose] public section

noncomputable section
namespace Sky

variable {a b c d x y z u v h r s t J : ℝ} {A B K : ℝ → ℝ} {m n i j : ℕ}

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {L : ι → ι → ℝ} {R : κ → κ → ℝ} {M : ι → κ → ℝ}
variable {ε : ℝ}

def fieldQ (L : ι → ι → ℝ) (R : κ → κ → ℝ) (M : ι → κ → ℝ)
    (u : ι → ℝ) (v : κ → ℝ) := bil L u u + bil R v v + 2*bil M u v

structure Cloud (L : ι → ι → ℝ) (R : κ → κ → ℝ) (M : ι → κ → ℝ)
    (d c J ε : ℝ) : Prop where
  center : |c| ≤ d
  radius : 0 ≤ ε
  lhs : ∀ i j, |L i j - d| ≤ ε
  rhs : ∀ i j, |R i j - d| ≤ ε
  mid : ∀ i j, |M i j - c| ≤ ε+|J|/2

theorem centroid (p : |c| ≤ d) (x y : ℝ) :
    0 ≤ x*x*d+y*y*d+2*(x*y*c) := by
  obtain ⟨r,t⟩ := abs_le.mp p
  linarith only [mul_nonneg (show 0 ≤ d+c by linarith only [r]) (sq_nonneg (x+y)),
    mul_nonneg (sub_nonneg.mpr t) (sq_nonneg (x-y))]

theorem Cloud.lower (h : Cloud L R M d c J ε) (u : ι → ℝ) (v : κ → ℝ) :
    -(ε*(mass u + mass v)^2 + |J| * mass u * mass v) ≤ fieldQ L R M u v := by
  unfold fieldQ
  linarith only [centroid h.center (∑ i, u i) (∑ j, v j),
    (abs_le.mp (bil_variation u u h.lhs)).1,(abs_le.mp (bil_variation v v h.rhs)).1,
    (abs_le.mp (bil_variation u v h.mid)).1]

theorem Cloud.factor (h : Cloud L R M d c J ε) (u : ι → ℝ) (v : κ → ℝ) :
    -((ε+|J|/4)*(mass u + mass v)^2) ≤ fieldQ L R M u v := by
  exact le_trans (by linarith only [mul_nonneg (abs_nonneg J) (sq_nonneg (mass u - mass v))])
    (h.lower u v)

theorem Cloud.universal (h : Cloud L R M d c J ε) (u : ι → ℝ) (v : κ → ℝ) :
    -((ε+|J|/4)*((Fintype.card ι:ℝ) + Fintype.card κ)*(energy u + energy v)) ≤
      fieldQ L R M u v := by
  rw [mul_assoc]
  exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_left (basic_total u v)
    (add_nonneg h.radius (by positivity)))) (h.factor u v)

theorem Cloud.weighted_safe (h : Cloud L R M d c J ε)
    {σ : ι → ℝ} {τ : κ → ℝ} (p : ∀ i, 0 < σ i) (q : ∀ i, 0 < τ i)
    (w : (ε+|J|/4)*(budget σ+budget τ) ≤ 1) (u : ι → ℝ) (v : κ → ℝ) :
    0 ≤ fieldQ L R M u v + noise σ u + noise τ v := by
  have a := mul_le_mul_of_nonneg_left (weighted_total p q u v)
    (show 0 ≤ ε+|J|/4 from add_nonneg h.radius (by positivity))
  have b := mul_le_mul_of_nonneg_right w (add_nonneg (noise_nonneg σ u) (noise_nonneg τ v))
  linarith only [h.factor u v,a,b]

end Sky
