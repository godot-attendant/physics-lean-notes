module

public import Thermal.Basic

/-! Active conjugate sidebands, with the numerical normalization exposed. -/

@[expose] public section

noncomputable section
namespace Thermal

open scoped ComplexConjugate

/-- A pair of coefficients in the sampled rate tensor before occupation terms.
P denotes π. The argument values f and g are sampled at opposite frequencies. -/
def transition (P n f g : ℝ) (x y : ℂ) :=
  pair n (2*P*f*Complex.normSq x) (2*P*g*Complex.normSq y)

theorem transition_iff (P n f g J : ℝ) (x : ℂ)
    (hn : 0 ≤ n) (hP : P ≠ 0) (hx : Complex.normSq x ≠ 0) :
    transition P n f g x (conj x) = target n (2*J*Complex.normSq x) ↔
      f = J/P ∧ g = 0 := by
  rw [transition,Complex.normSq_conj,unique_pair _ _ _ _ hn]
  constructor
  · rintro ⟨h,k⟩
    have h₁ : 2*P*f = 2*J := mul_right_cancel₀ hx h
    have h₂ : 2*P*g = 0 := (mul_eq_zero.mp k).resolve_right hx
    exact ⟨(eq_div_iff hP).mpr (by linarith),
      (mul_eq_zero.mp h₂).resolve_left (mul_ne_zero (by norm_num) hP)⟩
  · rintro ⟨rfl,rfl⟩
    constructor <;> field_simp
    ring

theorem direct_power (P n J : ℝ) (x : ℂ) (hP : P ≠ 0) :
    transition P 0 (2*(1+n)*J/(2*P)) (2*n*J/(2*P)) x (conj x) =
      target n (2*J*Complex.normSq x) := by
  rw [transition,Complex.normSq_conj]
  unfold pair target
  apply Prod.ext <;> dsimp only <;> field_simp <;> ring

theorem inactive_transition (P n f g : ℝ) :
    transition P n f g 0 0 = (0,0) := by
  simp [transition,pair]

theorem opposite_delta (a b k omega : ℝ) :
    b-a+(-k)*omega = -(a-b+k*omega) := by ring

/-- Reversing signed frequency and transposing the matrix element in the
finite Fourier quadrature. Each quadrature term is conjugated. -/
theorem hermitian_samples {ι : Type*} (S : Finset ι) (phase entry : ι → ℂ) :
    (∑ k ∈ S, conj (phase k) * conj (entry k)) =
      conj (∑ k ∈ S, phase k * entry k) := by
  simp only [map_sum,map_mul]

/-- expRatio is exp(ω/T) at ω,T positive. -/
theorem detailed_balance (expRatio b : ℝ) (h : 1 < expRatio) :
    let n := 1/(expRatio-1)
    (target n b).1 = expRatio*(target n b).2 := by
  have hz : expRatio-1 ≠ 0 := by linarith
  dsimp only [target]
  field_simp
  ring

theorem sum_pairs {ι : Type*} (S : Finset ι)
    (x y b n : ι → ℝ) (hn : ∀ i ∈ S, 0 ≤ n i)
    (h : ∀ i ∈ S, x i = b i ∧ y i = 0) :
    (∑ i ∈ S, (pair (n i) (x i) (y i)).1) = ∑ i ∈ S, (1+n i)*b i ∧
    (∑ i ∈ S, (pair (n i) (x i) (y i)).2) = ∑ i ∈ S, n i*b i := by
  constructor
  · apply Finset.sum_congr rfl
    intro i hi
    exact congrArg Prod.fst ((unique_pair _ _ _ _ (hn _ hi)).mpr (h _ hi))
  · apply Finset.sum_congr rfl
    intro i hi
    exact congrArg Prod.snd ((unique_pair _ _ _ _ (hn _ hi)).mpr (h _ hi))

end Thermal
