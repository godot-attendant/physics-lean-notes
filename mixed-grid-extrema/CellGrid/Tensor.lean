module

public import CellGrid.Transfer

/-! Sharp upper bounds on the rectangle and the brick. -/

@[expose] public section

noncomputable section
namespace CellGrid

variable {a b c d x y z w u v h r s t f g p q l j k m n A B C D L H U V W : ℝ}

variable {P : (ℝ → ℝ) → Prop} {G L : ℝ → Prop} {K : ℝ}

def Tensor2 (P : (ℝ → ℝ) → Prop) (F : ℝ → ℝ → ℝ) :=
  (∀ y, P (fun x => F x y)) ∧ ∀ x, P (F x)

def Tensor3 (P : (ℝ → ℝ) → Prop) (F : ℝ → ℝ → ℝ → ℝ) :=
  (∀ z, Tensor2 P (fun x y => F x y z)) ∧ ∀ x y, P (F x y)

def mixed2 (G L : ℝ → Prop) (x y : ℝ) := (G x ∧ L y) ∨ (L x ∧ G y)
def mixed3 (G L : ℝ → Prop) (x y z : ℝ) :=
  (mixed2 G L x y ∧ G z) ∨ (G x ∧ G y ∧ L z)

theorem grid2 (D : Grid P G L K) {F : ℝ → ℝ → ℝ} (p : Tensor2 P F)
    (h : ∀ u v, mixed2 G L u v → |F u v| ≤ 1)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |F x y| ≤ K := by
  rcases le_total (D.g x) (D.g y) with t|t
  · have m (u : ℝ) (hu : G u) : |F u y| ≤ D.l y := by
      simpa using D.lobatto _ (p.2 u) 1 zero_le_one (fun v hv => h u v (.inl ⟨hu,hv⟩)) y hy
    exact (D.gauss _ (p.1 y) _ (D.l0 y) m x hx).trans
      ((mul_le_mul_of_nonneg_right t (D.l0 y)).trans (D.paired _ hy))
  · have m (v : ℝ) (hv : G v) : |F x v| ≤ D.l x := by
      simpa using D.lobatto _ (p.1 v) 1 zero_le_one (fun u hu => h u v (.inr ⟨hu,hv⟩)) x hx
    exact (D.gauss _ (p.2 x) _ (D.l0 x) m y hy).trans
      ((mul_le_mul_of_nonneg_right t (D.l0 x)).trans (D.paired _ hx))

theorem grid3 (D : Grid P G L K) {F : ℝ → ℝ → ℝ → ℝ} (p : Tensor3 P F)
    (h : ∀ u v w, mixed3 G L u v w → |F u v w| ≤ 1)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) : |F x y z| ≤ K^2 := by
  have m (u : ℝ) (hu : G u) : |F x y u| ≤ K :=
    grid2 D (F := fun i j => F i j u) (p.1 u) (fun i j t => h i j u (.inl ⟨t,hu⟩)) hx hy
  have hk := (D.g0 z).trans (D.bound z hz)
  rw [sq]
  exact (D.gauss _ (p.2 x y) _ hk m z hz).trans (mul_le_mul_of_nonneg_right (D.bound _ hz) hk)

theorem translate : |2*x-1| ≤ y ↔ (1-y)/2 ≤ x ∧ x ≤ (1+y)/2 := by
  rw [abs_le]
  constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

theorem tighten (h : 1 ≤ x) : (1-1/x)/2 ≥ 0 ∧ (1+1/x)/2 ≤ 1 := by
  have k := (div_le_iff₀ (by linarith : 0 < x)).mpr
    (by linarith : (1:ℝ) ≤ 1*x)
  constructor <;> linarith

end CellGrid
