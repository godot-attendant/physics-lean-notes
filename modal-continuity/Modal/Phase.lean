module

public import Modal.Base

/-! Half-angle recurrence and the dimensional angular source. -/

@[expose] public section

noncomputable section
namespace Modal

/-- The half-step factor and its complex conjugate. Only their algebraic
relations are needed. The branch need not be selected in the proof. -/
structure HalfStep where
  u : ℂ
  v : ℂ
  h : ℂ
  k : ℂ
  unit : h * k = 1
  square : u * h^2 = v

def HalfStep.phase (a : HalfStep) (m : ℕ) : Phase :=
  ⟨a.u^m, a.v^m, (a.u * a.h)^m⟩

def HalfStep.raw (a : HalfStep) (m : ℕ) (w : Shape) :=
  (a.u * a.h)^m * (w.b * (a.h^m - 1) - w.a * (a.k^m - 1))

theorem endpoints (a : HalfStep) (m : ℕ) :
    (a.phase m).mid * a.h^m = (a.phase m).new ∧
    (a.phase m).mid * a.k^m = (a.phase m).old := by
  change (a.u * a.h)^m * a.h^m = a.v^m ∧ (a.u * a.h)^m * a.k^m = a.u^m
  rw [← mul_pow, ← mul_pow, mul_assoc, ← pow_two, a.square, mul_assoc, a.unit, mul_one]
  exact ⟨rfl, rfl⟩

theorem raw_eq_turn (a : HalfStep) (m : ℕ) (w : Shape) :
    a.raw m w = turn w (a.phase m) := by
  obtain ⟨h₁,h₀⟩ := endpoints a m
  unfold turn
  rw [← h₁, ← h₀]
  unfold HalfStep.phase HalfStep.raw
  ring

/-- The actual complex amplitude before the angular divergence is applied.
The amplitude q includes the inverse reference cell volume and the factor 2.
Here r is a positive node radius and p the mean particle radius. -/
def angular (q μ p r B : ℂ) := -(Complex.I * q * p) / μ * (B / r)

def angularDiv (q μ J : ℂ) := Complex.I * μ * J / q

theorem angular_normalization (q μ p r B : ℂ) (hq : q ≠ 0) (hμ : μ ≠ 0) :
    angularDiv q μ (angular q μ p r B) = (p / r) * B := by
  unfold angular angularDiv
  rw [show Complex.I * μ * (-(Complex.I * q * p) / μ * (B / r)) / q =
    -(Complex.I ^ 2) * ((μ / μ) * (q / q)) * (p / r * B) by ring]
  rw [Complex.I_sq, neg_neg, div_self hμ, div_self hq, one_mul, one_mul, one_mul]

theorem projected_source (a : HalfStep) (m : ℕ) (w : Shape) (q μ p r : ℂ)
    (hq : q ≠ 0) (hμ : μ ≠ 0) :
    angularDiv q μ (angular q μ p r (a.raw m w)) =
      (p / r) * turn w (a.phase m) := by
  rw [angular_normalization _ _ _ _ _ hq hμ, raw_eq_turn]

end Modal
