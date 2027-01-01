module

public import Sky.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Weighted bilinear bounds and the effective precision budget of a cloud. -/

@[expose] public section

noncomputable section
namespace Sky

variable {a b c d x y z u v h r s t J : ℝ} {A B K : ℝ → ℝ} {m n i j : ℕ}

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {R : ι → κ → ℝ}

def bil (R : ι → κ → ℝ) (u : ι → ℝ) (v : κ → ℝ) :=
  ∑ i, ∑ j, u i * v j * R i j

def mass (u : ι → ℝ) := ∑ i, |u i|
def energy (u : ι → ℝ) := ∑ i, (u i)^2
def budget (σ : ι → ℝ) := ∑ i, ((σ i)⁻¹)^2
def noise (σ u : ι → ℝ) := ∑ i, (σ i * u i)^2

theorem noise_nonneg (σ u : ι → ℝ) : 0 ≤ noise σ u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem budget_nonneg (σ : ι → ℝ) : 0 ≤ budget σ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem mass_nonneg (u : ι → ℝ) : 0 ≤ mass u := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem weighted {σ : ι → ℝ} (p : ∀ i, 0 < σ i) (u : ι → ℝ) :
    mass u ^ 2 ≤ budget σ * noise σ u := by
  have e (i : ι) : (σ i)⁻¹*|σ i*u i| = |u i| := by
    rw [abs_mul,abs_of_pos (p i),← mul_assoc,inv_mul_cancel₀ (p i).ne',one_mul]
  simpa only [e,sq_abs,mass,budget,noise] using Finset.sum_mul_sq_le_sq_mul_sq
    Finset.univ (fun i => (σ i)⁻¹) (fun i => |σ i*u i|)

theorem weighted_total {σ : ι → ℝ} {τ : κ → ℝ} (p : ∀ i, 0 < σ i) (q : ∀ i, 0 < τ i)
    (u : ι → ℝ) (v : κ → ℝ) :
    (mass u + mass v)^2 ≤ (budget σ + budget τ) * (noise σ u + noise τ v) := by
  have e : ∀ i, 0 < Sum.elim σ τ i := by
    rintro (i|i)
    · exact p i
    · exact q i
  simpa only [mass,budget,noise,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
    using weighted e (Sum.elim u v)

theorem basic_total (u : ι → ℝ) (v : κ → ℝ) :
    (mass u + mass v)^2 ≤ ((Fintype.card ι:ℝ) + Fintype.card κ) * (energy u + energy v) := by
  simpa [budget,energy,noise] using weighted_total (fun _ : ι => zero_lt_one)
    (fun _ : κ => zero_lt_one) u v

theorem bil_variation (u : ι → ℝ) (v : κ → ℝ) (p : ∀ i j, |R i j-a| ≤ h) :
    |bil R u v - (∑ i, u i)*(∑ j, v j)*a| ≤ (mass u * mass v)*h := by
  unfold bil mass
  rw [Finset.sum_mul_sum,Finset.sum_mul_sum,Finset.sum_mul,Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← mul_sub,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (p i j) (by positivity)

end Sky
