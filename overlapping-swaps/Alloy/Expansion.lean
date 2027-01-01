module

public import Alloy.Batch

/-! Heating for arbitrary pairwise independent coin families with a quadratic energy expansion. -/

@[expose] public section

noncomputable section
namespace Alloy

variable {a b c d x y z w u v h r s t f g p q l j k m n A B C D L H U V W : ℝ}

open Finset
variable {Ω I A : Type*} [Fintype Ω] [Fintype I] [Fintype A]

theorem expectation {K : Type*} (S : Finset K) (π : A → ℝ) (m : K → A → ℝ)
    (h : K → ℝ) (C : K → ℝ) (mom : ∀ i ∈ S, ∑ x, π x * m i x = h i) :
    ∑ x, π x * ∑ i ∈ S, m i x * C i = ∑ i ∈ S, h i * C i := by
  simp only [mul_sum,←mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl (fun i hi => by rw [← sum_mul,mom i hi])

/-- The coefficients may be indicators of accepted moves. Only the first and
    pair moments shown here enter the result. -/
structure Expansion (E : Ω → ℝ) (s : ℝ) (B : Batch Ω I)
    (P : Ω → A → ℝ) (Y : Ω → A → Ω) (u : Ω → I → A → ℝ) : Prop where
  single : ∀ a i, ∑ x, P a x * u a i x = alpha E s (B.p i) (B.X i) a
  pair : ∀ a, ∀ e ∈ B.edges, ∑ x, P a x * (u a e.1 x * u a e.2 x) =
    alpha E s (B.p e.1) (B.X e.1) a * alpha E s (B.p e.2) (B.X e.2) a
  change : ∀ a x, E (Y a x)-E a =
    (∑ i, u a i x * (E (B.X i a)-E a)) +
    ∑ e ∈ B.edges, (u a e.1 x * u a e.2 x) * (face E (B.X e.1) (B.X e.2) a).parity

variable {E : Ω → ℝ} {B : Batch Ω I} {P : Ω → A → ℝ} {Y : Ω → A → Ω} {u : Ω → I → A → ℝ}

omit [Fintype Ω] in
theorem expectation_at (h : Expansion E s B P Y u) (a : Ω) :
    weight E s a * (∑ x, P a x * (E (Y a x)-E a)) = predicted E s B a := by
  have one := expectation univ (P a) (u a) (fun i => alpha E s (B.p i) (B.X i) a)
    (fun i => E (B.X i a)-E a) (fun i _ => h.single a i)
  have two := expectation B.edges (P a) (fun e x => u a e.1 x * u a e.2 x)
    (fun e => alpha E s (B.p e.1) (B.X e.1) a * alpha E s (B.p e.2) (B.X e.2) a)
    (fun e => (face E (B.X e.1) (B.X e.2) a).parity) (h.pair a)
  simp only [h.change,mul_add,sum_add_distrib]
  rw [one,two,mul_sum,mul_sum]
  simp only [weighted_solo,weighted_pair,predicted]

theorem heating_batch (h : Expansion E s B P Y u) (hs : 0 < s)
    (witness : ∃ e ∈ B.edges, ∃ a, (face E (B.X e.1) (B.X e.2) a).parity ≠ 0) :
    0 < ∑ a, weight E s a * (∑ x, P a x * (E (Y a x)-E a)) := by
  simp only [expectation_at h]
  exact batch_heat E hs B witness

end Alloy
