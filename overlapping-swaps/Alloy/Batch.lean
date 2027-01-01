module

public import Alloy.Orbit

/-! Pairwise heat for a general finite family of commuting involutions. -/

@[expose] public section

noncomputable section
namespace Alloy

variable {a b c d x y z w u v h r s t f g p q l j k m n A B C D L H U V W : ℝ}

open Finset

structure Batch (Ω I : Type*) where
  X : I → Equiv.Perm Ω
  p : I → ℝ
  edges : Finset (I × I)
  pos : ∀ i, 0 < p i
  twice : ∀ i a, X i (X i a)=a
  commute : ∀ i j a, X j (X i a)=X i (X j a)

variable {Ω I A : Type*} [Fintype Ω] [Fintype I] [Fintype A]

def alpha (E : Ω → ℝ) (s p : ℝ) (X : Equiv.Perm Ω) (a : Ω) :=
  p * min (weight E s a) (weight E s (X a)) / weight E s a

def predicted (E : Ω → ℝ) (s : ℝ) (B : Batch Ω I) (a : Ω) :=
  (∑ i, solo E s (B.p i) (B.X i) a) +
  ∑ e ∈ B.edges, crossHeat E s (B.p e.1) (B.p e.2) (B.X e.1) (B.X e.2) a

theorem batch_heat (E : Ω → ℝ) (hs : 0 < s) (B : Batch Ω I)
    (witness : ∃ e ∈ B.edges, ∃ a, (face E (B.X e.1) (B.X e.2) a).parity ≠ 0) :
    0 < ∑ a, predicted E s B a := by
  unfold predicted
  rw [sum_add_distrib,sum_comm]
  have z : ∑ i, ∑ a, solo E s (B.p i) (B.X i) a = 0 :=
    sum_eq_zero (fun i _ => solo_cancel E s (B.p i) (B.X i) (B.twice i))
  rw [z,zero_add,sum_comm]
  have k (e : I × I) := aggregate_sign E hs (B.pos e.1) (B.pos e.2)
    (B.X e.1) (B.X e.2) (B.twice e.1) (B.twice e.2) (B.commute e.1 e.2)
  obtain ⟨e,h,m⟩ := witness
  exact sum_pos' (fun u _ => (k u).1) ⟨e,h,(k e).2 m⟩

omit [Fintype Ω] in
theorem weighted_solo (E : Ω → ℝ) (s p : ℝ) (X : Equiv.Perm Ω) (a : Ω) :
    weight E s a * (alpha E s p X a * (E (X a)-E a)) = solo E s p X a := by
  have hn : 0 < weight E s a := Real.exp_pos _
  rw [←mul_assoc,alpha,mul_div_cancel₀ _ hn.ne']
  rfl

omit [Fintype Ω] in
theorem weighted_pair (E : Ω → ℝ) (s p q : ℝ) (X Y : Equiv.Perm Ω) (a : Ω) :
    weight E s a * (alpha E s p X a * alpha E s q Y a * (face E X Y a).parity) =
    crossHeat E s p q X Y a := by
  have hn : 0 < weight E s a := Real.exp_pos _
  rw [alpha,alpha,← coin_prob hn,←mul_assoc,mul_div_cancel₀ _ hn.ne']
  rfl

end Alloy
