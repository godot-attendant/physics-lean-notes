module

public import Thermal.Operators
public import Thermal.Exact
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Reconstruct the tensor convention from matrix-unit dissipators.
Rows index the initial state and columns the final state.
-/

@[expose] public section

noncomputable section
namespace Thermal.Op

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def row (A : Op ι) (i : ι) := ∑ t, A i t

def assembled (A ρ : Op ι) : Op ι := fun i j =>
  ∑ s, ∑ t, A s t * dissipator (unitOp t s) ρ i j

def tensor (A ρ : Op ι) : Op ι := fun i j =>
  (if i=j then ∑ s, A s i * ρ s s else 0) - (row A i + row A j)*ρ i j/2

theorem loss_sum (A : Op ι) (x : ℂ) (i : ι) :
    (∑ s, ∑ t, if i=s then A s t * (x/2) else 0) = row A i * (x/2) := by
  have h (s : ι) : (∑ t, if i=s then A s t * (x/2) else 0) =
      if i=s then row A s * (x/2) else 0 := by
    by_cases he : i=s <;> simp [he,row,Finset.sum_mul]
  simp_rw [h]
  simp

theorem assembled_eq (A ρ : Op ι) : assembled A ρ = tensor A ρ := by
  funext i j
  have h (s t : ι) : A s t * dissipator (unitOp t s) ρ i j =
      (if i=j then if i=t then A s t * ρ s s else 0 else 0) -
        (if i=s then A s t * (ρ i j/2) else 0) -
        (if j=s then A s t * (ρ i j/2) else 0) := by
    simp only [unit_entry,show (i=t ∧ j=t) = (i=j ∧ i=t) by
      apply propext
      exact ⟨fun h => ⟨h.1.trans h.2.symm,h.1⟩,fun h => ⟨h.2,h.1.symm.trans h.2⟩⟩]
    simp only [ite_and]
    split_ifs <;> ring
  have gain : (∑ s, ∑ t, if i=j then if i=t then A s t * ρ s s else 0 else 0) =
      if i=j then ∑ s, A s i * ρ s s else 0 := by
    by_cases he : i=j <;> simp [he]
  unfold assembled tensor
  simp_rw [h,Finset.sum_sub_distrib]
  rw [gain,loss_sum,loss_sum]
  ring

theorem population (A ρ : Op ι) (i : ι) :
    assembled A ρ i i = (∑ s, A s i * ρ s s) - row A i * ρ i i := by
  rw [assembled_eq,tensor,ite_eq_left (rfl : i=i)]
  ring

theorem coherence (A ρ : Op ι) (i j : ι) (h : i ≠ j) :
    assembled A ρ i j = -(row A i + row A j)*ρ i j/2 := by
  rw [assembled_eq,tensor,ite_eq_right h]
  ring

def codeZero (c : ℝ) (d : ι → ℝ) (ρ : Op ι) :=
  tensor (diagonal (fun i => c*(d i)^2)) ρ

def groupedZero (s : ℝ) (d : ι → ℝ) (ρ : Op ι) : Op ι :=
  fun i j => (s:ℂ)*dissipator (diagonal d) ρ i j

theorem code_population (c : ℝ) (d : ι → ℝ) (ρ : Op ι) (i : ι) :
    codeZero c d ρ i i = 0 := by
  simp [codeZero, tensor, diagonal, row, ite_mul]
  ring

theorem code_decay (c : ℝ) (d : ι → ℝ) (ρ : Op ι) (i j : ι) (h : i ≠ j) :
    codeZero c d ρ i j = -((independent c (d i) (d j) : ℝ) : ℂ) * ρ i j / 2 := by
  simp [codeZero,tensor,diagonal,row,h,independent]
  ring

theorem grouped_decay (s : ℝ) (d : ι → ℝ) (ρ : Op ι) (i j : ι) :
    groupedZero s d ρ i j = -((grouped s (d i) (d j) : ℝ) : ℂ) * ρ i j / 2 := by
  rw [groupedZero,shared_entry,grouped]
  push_cast
  ring

theorem generator_iff (s c : ℝ) (d : ι → ℝ) :
    codeZero c d = groupedZero s d ↔ agrees s c d := by
  constructor
  · intro h i j hij
    have k := congrFun (congrFun (congrFun h (unitOp i j)) i) j
    rw [code_decay _ _ _ _ _ hij,grouped_decay,show unitOp i j i j = 1 by simp [unitOp]] at k
    have he : ((independent c (d i) (d j) : ℝ) : ℂ) =
        ((grouped s (d i) (d j) : ℝ) : ℂ) := by linear_combination -2*k
    exact Complex.ofReal_injective he
  · intro h
    funext ρ i j
    by_cases hij : i=j
    · subst j
      rw [code_population,grouped_decay]
      simp [grouped]
    · rw [code_decay _ _ _ _ _ hij,grouped_decay,h _ _ hij]

theorem generator_exact_iff (s : ℝ) (d : ι → ℝ) (hn : Third ι) (hs : 0 < s) :
    (∃ c, 0 ≤ c ∧ codeZero c d = groupedZero s d) ↔
    (∀ i j, d i = d j) ∨ (∀ i j, i ≠ j → d i*d j = 0) := by
  simp only [generator_iff]
  exact scalar_exact_iff _ _ hn hs

end Thermal.Op
