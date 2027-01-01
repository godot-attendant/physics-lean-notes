module

public import Thermal.Basic
public import Mathlib.Data.Finset.Prod

/-! Best nonnegative scalar for a finite list of active coherences. -/

@[expose] public section

noncomputable section
namespace Thermal.Scalar

variable {ι : Type*} (A B : ι → ℝ) (S : Finset ι)

def errorBound (c e : ℝ) : Prop := ∀ i ∈ S, |A i*c - B i| ≤ e

def gap (i j : ι) := (A j*B i - A i*B j) / (A i+A j)
def center (i j : ι) := (B i+B j) / (A i+A j)

theorem overlap (i j : ι) (ha : 0 < A i) (hb : 0 < A j) (e : ℝ) :
    gap A B i j ≤ e ↔ (B i-e)/A i ≤ (B j+e)/A j := by
  rw [gap, div_le_iff₀ (add_pos ha hb), div_le_div_iff₀ ha hb]
  constructor <;> intro h <;> linarith

theorem at_point (i : ι) (ha : 0 < A i) (c e : ℝ) :
    |A i*c-B i| ≤ e ↔ (B i-e)/A i ≤ c ∧ c ≤ (B i+e)/A i := by
  rw [abs_le, div_le_iff₀ ha, le_div_iff₀ ha]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem touch (i j : ι) (ha : 0 < A i) (hb : 0 < A j) :
    (B i-gap A B i j)/A i = center A B i j ∧
    (B j+gap A B i j)/A j = center A B i j := by
  have hp := add_pos ha hb
  unfold gap center
  constructor <;> field_simp <;> ring

theorem lower (ha : ∀ i ∈ S, 0 < A i) (c e : ℝ) (h : errorBound A B S c e)
    (i j : ι) (hi : i ∈ S) (hj : j ∈ S) : gap A B i j ≤ e := by
  rw [overlap _ _ _ _ (ha i hi) (ha j hj)]
  exact le_trans ((at_point _ _ i (ha i hi) _ _).mp (h i hi)).1
    ((at_point _ _ j (ha j hj) _ _).mp (h j hj)).2

theorem attained (ha : ∀ i ∈ S, 0 < A i) (i j : ι) (hi : i ∈ S) (hj : j ∈ S)
    (hmax : ∀ a ∈ S, ∀ b ∈ S, gap A B a b ≤ gap A B i j) :
    errorBound A B S (center A B i j) (gap A B i j) := by
  obtain ⟨hl,hr⟩ := touch A B i j (ha i hi) (ha j hj)
  intro k hk
  rw [at_point _ _ _ (ha _ hk)]
  constructor
  · rw [← hr]
    exact (overlap _ _ _ _ (ha _ hk) (ha _ hj) _).mp (hmax _ hk _ hj)
  · rw [← hl]
    exact (overlap _ _ _ _ (ha _ hi) (ha _ hk) _).mp (hmax _ hi _ hk)

theorem unique_at_gap (ha : ∀ i ∈ S, 0 < A i) (i j : ι) (hi : i ∈ S) (hj : j ∈ S)
    (c : ℝ) (h : errorBound A B S c (gap A B i j)) :
    c = center A B i j := by
  obtain ⟨hl,hr⟩ := touch A B i j (ha _ hi) (ha _ hj)
  have h₁ := ((at_point _ _ _ (ha _ hi) _ _).mp (h i hi)).1
  have h₂ := ((at_point _ _ _ (ha _ hj) _ _).mp (h j hj)).2
  exact le_antisymm (h₂.trans_eq hr) (hl.symm.trans_le h₁)

/-- The maximal ordered gap supplies a certificate with at most two
active pairs. The optimizer is unique even when the maximum is zero. -/
theorem finite_minimax (hne : S.Nonempty) (ha : ∀ i ∈ S, 0 < A i)
    (hb : ∀ i ∈ S, 0 ≤ B i) :
    ∃ i ∈ S, ∃ j ∈ S,
      (∀ k ∈ S, ∀ l ∈ S, gap A B k l ≤ gap A B i j) ∧
      0 ≤ center A B i j ∧
      errorBound A B S (center A B i j) (gap A B i j) ∧
      (∀ c e, errorBound A B S c e → gap A B i j ≤ e) ∧
      (∀ c, errorBound A B S c (gap A B i j) → c = center A B i j) := by
  obtain ⟨⟨i,j⟩,hij,hm⟩ :=
    Finset.exists_max_image (S ×ˢ S) (fun p => gap A B p.1 p.2) (hne.product hne)
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
  have maxij : ∀ k ∈ S, ∀ l ∈ S, gap A B k l ≤ gap A B i j :=
    fun k hk l hl => hm (k,l) (Finset.mem_product.mpr ⟨hk,hl⟩)
  exact ⟨i,hi,j,hj,maxij,
    div_nonneg (add_nonneg (hb _ hi) (hb _ hj)) (add_pos (ha _ hi) (ha _ hj)).le,
    attained _ _ _ ha i j hi hj maxij,fun c e h => lower _ _ _ ha c e h _ _ hi hj,
    unique_at_gap _ _ _ ha _ _ hi hj⟩

theorem inactive (x y : ℝ) (h : x^2 + y^2 = 0) :
    x = 0 ∧ y = 0 := by
  constructor <;> nlinarith [sq_nonneg x,sq_nonneg y]

theorem spectral_ratio (x y s : ℝ) (hs : 0 ≤ s) :
    0 ≤ s*(x-y)^2 ∧ s*(x-y)^2 ≤ 2*s*(x^2+y^2) := by
  exact ⟨mul_nonneg hs (sq_nonneg _), by linarith only [mul_nonneg hs (sq_nonneg (x+y))]⟩

end Thermal.Scalar
