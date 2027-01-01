module

public import CellGrid.Axis

/-! Lower bounds on the number of supplemental tests and a bubble missed by all corners. -/

@[expose] public section

noncomputable section
namespace CellGrid

variable {a b c d x y z w u v h r s t f g p q l j k m n A B C D L H U V W : ℝ}

/-- A distinct near-corner sample is necessary for each corner mode. -/
theorem guard_count {I S : Type*} [Fintype I] [Fintype S]
    (peak : I → S → ℝ) (sep : ∀ i j, i ≠ j → ∀ x, peak i x + peak j x ≤ 1)
    (needed : ∀ i, ∃ x, 1/2 < peak i x) : Fintype.card I ≤ Fintype.card S := by
  let f := fun i => Classical.choose (needed i)
  refine Fintype.card_le_of_injective f ?_
  intro i j h
  by_contra ij
  have a : 1/2 < peak i (f i) := Classical.choose_spec (needed i)
  have b : 1/2 < peak j (f j) := Classical.choose_spec (needed j)
  rw [h] at a
  linarith only [a,b,sep i j ij (f j)]

theorem disjoint_modes (ht : 0 ≤ t)
    (hu1 : u ≤ 1) (hv1 : v ≤ 1) (ht1 : t ≤ 1) :
    t*u + (1-t)*v ≤ 1 := by
  nlinarith only [mul_le_mul_of_nonneg_left hu1 ht,
    mul_le_mul_of_nonneg_left hv1 (sub_nonneg.mpr ht1)]

theorem mixed_peak_cap (hx : |x| ≤ 4/5) (hu1 : u ≤ 1) :
    10/9*((1+x)/2*u) ≤ 1 := by
  have h := abs_le.mp hx
  nlinarith only [h.2,mul_le_mul_of_nonneg_left hu1 (show 0 ≤ 1+x by linarith)]

theorem individual_guard (h : 1 < 10/9*x) : 1/2 < x := by linarith

def bubble (s x : ℝ) := 1 + 2*x*(s-x)/(1+s)

theorem bubble_nodes (hs : 0 < s) (hr : s ≤ 1) (hx : Nodes s x ∨ Nodes 1 x) :
    |bubble s x| ≤ 1 := by
  have p : 0 < 1+s := by linarith
  have q : s^2 ≤ s := by nlinarith
  rcases hx with (h|h|h)|(h|h|h) <;> rw [h,bubble,abs_le] <;>
    constructor <;> field_simp <;> nlinarith

theorem bubble_peak (hs : 0 < s) (hq : s^2=3/5) :
    6/5 < bubble s (s/2)^2 := by
  have a : s ≤ 1 := by nlinarith
  have k : 23/20 ≤ bubble s (s/2) := by
    rw [bubble]
    field_simp
    nlinarith
  nlinarith

end CellGrid
