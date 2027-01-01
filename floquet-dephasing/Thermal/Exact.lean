module

public import Thermal.Scalar

/-! Exact agreement of a fixed scalar zero-frequency response with a
shared diagonal jump. Distinct indices may have repeated values. -/

@[expose] public section

noncomputable section
namespace Thermal

def grouped (s x y : ℝ) := s*(x-y)^2
def independent (c x y : ℝ) := c*(x^2+y^2)

theorem grouped_shift (s x y t : ℝ) : grouped s (x+t) (y+t) = grouped s x y := by
  unfold grouped
  ring

theorem independent_shift (c x y t : ℝ) :
    independent c (x+t) (y+t) - independent c x y = 2*c*t*(x+y+t) := by
  unfold independent
  ring

theorem pair_product (s x y z p q r : ℝ) (hs : 0 ≤ s)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hxy : p+q = grouped s x y) (hxz : p+r = grouped s x z)
    (hyz : q+r = grouped s y z) : p*q = 0 := by
  unfold grouped at hxy hxz hyz
  have ep : p = s*(x-y)*(x-z) := by linarith
  have eq : q = s*(y-x)*(y-z) := by linarith
  have er : r = s*(z-x)*(z-y) := by linarith
  have h : p*q + s*(x-y)^2*r = 0 := by rw [ep,eq,er]; ring
  exact le_antisymm (by linarith only [h,mul_nonneg (mul_nonneg hs (sq_nonneg (x-y))) hr])
    (mul_nonneg hp hq)

variable {ι : Type*}

def agrees (s c : ℝ) (d : ι → ℝ) : Prop :=
  ∀ i j, i ≠ j → independent c (d i) (d j) = grouped s (d i) (d j)

def Third (ι : Type*) : Prop := ∀ i j : ι, i ≠ j → ∃ k : ι, i ≠ k ∧ j ≠ k

theorem sparse (s c : ℝ) (d : ι → ℝ) (hn : Third ι)
    (hs : 0 ≤ s) (hc : 0 < c) (h : agrees s c d) :
    ∀ i j, i ≠ j → d i*d j = 0 := by
  intro i j hij
  obtain ⟨k,hik,hjk⟩ := hn i j hij
  have hm (a b : ι) (hab : a ≠ b) :
      c*(d a)^2 + c*(d b)^2 = grouped s (d a) (d b) := by
    rw [← mul_add]
    exact h _ _ hab
  have pos (a : ι) : 0 ≤ c*(d a)^2 := mul_nonneg hc.le (sq_nonneg _)
  have h₀ := pair_product _ _ _ _ _ _ _ hs (pos i) (pos j) (pos k)
    (hm i j hij) (hm i k hik) (hm j k hjk)
  have h₁ : c^2*(d i*d j)^2 = 0 := by
    rw [show c^2*(d i*d j)^2 = c*(d i)^2*(c*(d j)^2) by ring,h₀]
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h₁).resolve_left (pow_ne_zero _ hc.ne'))

theorem scalar_exact_iff (s : ℝ) (d : ι → ℝ) (hn : Third ι) (hs : 0 < s) :
    (∃ c, 0 ≤ c ∧ agrees s c d) ↔
      (∀ i j, d i = d j) ∨ (∀ i j, i ≠ j → d i*d j = 0) := by
  constructor
  · rintro ⟨c,hc,h⟩
    rcases hc.eq_or_lt with h₀ | h₀
    · left
      intro i j
      by_cases hij : i = j
      · rw [hij]
      have ht := h i j hij
      rw [independent, ← h₀, zero_mul,grouped] at ht
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp ht.symm).resolve_left hs.ne'))
    · exact Or.inr (sparse s c d hn hs.le h₀ h)
  · rintro (h | h)
    · refine ⟨0,le_rfl,?_⟩
      intro i j _
      simp [independent,grouped,h i j]
    · refine ⟨s,hs.le,?_⟩
      intro i j hij
      unfold independent grouped
      rw [show (d i - d j)^2 = (d i)^2+(d j)^2 - 2*(d i*d j) by ring,h _ _ hij]
      ring

theorem two_levels (s x y : ℝ) (hs : 0 ≤ s) :
    ∃ c, 0 ≤ c ∧ independent c x y = grouped s x y := by
  by_cases h : x^2+y^2 = 0
  · obtain ⟨rfl,rfl⟩ := Scalar.inactive _ _ h
    exact ⟨0,le_rfl,by simp [independent,grouped]⟩
  · have h₀ := add_nonneg (sq_nonneg x) (sq_nonneg y)
    exact ⟨s*(x-y)^2/(x^2+y^2),div_nonneg (mul_nonneg hs (sq_nonneg _)) h₀,
      div_mul_cancel₀ _ h⟩

end Thermal
