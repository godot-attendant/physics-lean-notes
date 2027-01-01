module

public import Sky.Mass

/-! Preserving quadratic positivity by tapering only the additional Gram contribution. -/

@[expose] public section

noncomputable section
namespace Sky

variable {a b c d x y z u v h r s t J : ℝ} {A B K : ℝ → ℝ} {m n i j : ℕ}

variable {ι κ γ : Type} [Fintype ι] [Fintype κ] [Fintype γ]
variable {D T : ι → ι → ℝ}

def gram (F : ι → κ → ℝ) (i j : ι) := ∑ k, F i k*F j k
def positive (D : ι → ι → ℝ) := ∀ x, 0 ≤ bil D x x

theorem gram_expand (F : ι → κ → ℝ) (x : ι → ℝ) :
    bil (gram F) x x = ∑ k, (∑ i, x i * F i k)^2 := by
  unfold bil gram
  simp only [pow_two,Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun k i => ∑ j, x i * F i k * (x j * F j k))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem gram_positive (F : ι → κ → ℝ) : positive (gram F) := by
  intro x
  rw [gram_expand]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype ι] in
theorem product_features (F : ι → κ → ℝ) (G : ι → γ → ℝ) (i j : ι) :
    gram F i j * gram G i j = gram (fun i (p : κ × γ) => F i p.1 * G i p.2) i j := by
  unfold gram
  rw [Finset.sum_mul_sum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem positive_add (d : positive D) (e : positive T) :
    positive (fun i j => D i j + T i j) := by
  intro x
  simp only [bil,mul_add,Finset.sum_add_distrib]
  exact add_nonneg (d x) (e x)

theorem taper_positive (d : positive D) (F : ι → κ → ℝ) (G : ι → γ → ℝ) :
    positive (fun i j => D i j + gram F i j * gram G i j) := by
  simp only [product_features]
  exact positive_add d (gram_positive _)

end Sky
