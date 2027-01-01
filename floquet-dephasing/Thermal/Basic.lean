module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max

/-! The algebraic rate map for opposite nonzero sidebands. -/

@[expose] public section

noncomputable section
namespace Thermal

/-- Both x and y already contain the factor 2π. The matrix-element
weight is common to the two channels and is handled separately. -/
def pair (n x y : ℝ) : ℝ × ℝ := (x + n*(x+y), y + n*(x+y))

def target (n b : ℝ) : ℝ × ℝ := ((1+n)*b,n*b)

theorem pair_diff (n x y : ℝ) : (pair n x y).1 - (pair n x y).2 = x-y := by
  unfold pair
  ring

theorem pair_sum (n x y : ℝ) : (pair n x y).1 + (pair n x y).2 = (1+2*n)*(x+y) := by
  unfold pair
  ring

theorem unique_pair (n x y b : ℝ) (hn : 0 ≤ n) :
    pair n x y = target n b ↔ x = b ∧ y = 0 := by
  constructor
  · intro h
    have h₁ : x + n*(x+y) = (1+n)*b := congrArg Prod.fst h
    have h₂ : y + n*(x+y) = n*b := congrArg Prod.snd h
    have hxy : x = b + y := by linarith
    have z : (1+2*n)*y = 0 := by rw [hxy] at h₂; linarith
    have hp : 1 + 2*n ≠ 0 := by linarith
    have hy := (mul_eq_zero.mp z).resolve_left hp
    exact ⟨by linarith,hy⟩
  · rintro ⟨rfl,rfl⟩
    apply Prod.ext
    · change x + n*(x+0) = (1+n)*x
      ring
    · change 0 + n*(x+0) = n*x
      ring

/-- The surplus from applying a second thermal factor m to an
already heated pair at occupation n is the same in both directions. -/
theorem two_temperatures (m n b : ℝ) :
    pair m ((target n b).1) ((target n b).2) =
      ((target n b).1 + m*(1+2*n)*b, (target n b).2 + m*(1+2*n)*b) := by
  unfold target pair
  apply Prod.ext <;> dsimp only <;> ring

theorem thermal_off (n b : ℝ) :
    pair 0 ((target n b).1) ((target n b).2) = target n b := by
  simp [pair, target]

theorem thermal_twice (n b : ℝ) (hn : 0 < n) (hb : 0 < b) :
    (target n b).2 < (pair n ((target n b).1) ((target n b).2)).2 := by
  rw [two_temperatures]
  exact lt_add_of_pos_right _ (mul_pos (mul_pos hn (by linarith)) hb)

/-- With m as the solver occupation and n as the bath occupation,
the two callback values for the target are uniquely determined. -/
theorem inverse_pair (m n b x y : ℝ) (hm : 0 ≤ m) :
    pair m x y = target n b ↔
      x = b + (n-m)*b/(1+2*m) ∧ y = (n-m)*b/(1+2*m) := by
  have ht : 0 < 1+2*m := by linarith
  constructor
  · intro h
    have h₁ : x + m*(x+y) = (1+n)*b := congrArg Prod.fst h
    have h₂ : y + m*(x+y) = n*b := congrArg Prod.snd h
    have hxy : x = b + y := by linarith
    have hy : y = (n-m)*b/(1+2*m) := by
      rw [eq_div_iff ht.ne']
      rw [hxy] at h₂
      linarith
    exact ⟨hxy.trans (congrArg (b + ·) hy),hy⟩
  · rintro ⟨rfl,rfl⟩
    have hd : 1+2*m ≠ 0 := ht.ne'
    unfold pair target
    apply Prod.ext <;> dsimp only <;> field_simp <;> ring

theorem nonnegative_inverse (m n b : ℝ) (hm : 0 ≤ m) (hb : 0 < b) :
    (∃ x y, 0 ≤ x ∧ 0 ≤ y ∧ pair m x y = target n b) ↔ m ≤ n := by
  have hd : 0 < 1+2*m := by linarith
  constructor
  · rintro ⟨x,y,_,hy,h⟩
    rw [(inverse_pair _ _ _ _ _ hm).mp h |>.2] at hy
    have aux : 0 ≤ (n-m)*b := by simpa only [zero_mul] using (le_div_iff₀ hd).mp hy
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_right hb).mp aux)
  · intro h
    have h₀ := div_nonneg (mul_nonneg (sub_nonneg.mpr h) hb.le) hd.le
    exact ⟨_,_,add_nonneg hb.le h₀,h₀,(inverse_pair _ _ _ _ _ hm).mpr ⟨rfl,rfl⟩⟩

end Thermal
