module

public import CellGrid.Witness

/-! Optimal norm constants for the two degrees in two and three dimensions. -/

@[expose] public section

noncomputable section
namespace CellGrid

variable {a b c d x y z w u v h r s t f g p q l j k m n A B C D L H U V W : ℝ}

variable {P : (ℝ → ℝ) → Prop} {G L : ℝ → Prop} {K : ℝ}

def Exact2 (P : (ℝ → ℝ) → Prop) (G L : ℝ → Prop) (K : ℝ) :=
  (∀ F : ℝ → ℝ → ℝ, Tensor2 P F → (∀ x y, mixed2 G L x y → |F x y| ≤ 1) →
    ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 → |F x y| ≤ K) ∧
    ∃ F, Tensor2 P F ∧ (∀ x y, mixed2 G L x y → |F x y| ≤ 1) ∧ F 1 1 = K

def Exact3 (P : (ℝ → ℝ) → Prop) (G L : ℝ → Prop) (K : ℝ) :=
  (∀ F : ℝ → ℝ → ℝ → ℝ, Tensor3 P F → (∀ x y z, mixed3 G L x y z → |F x y z| ≤ 1) →
    ∀ x y z : ℝ, |x| ≤ 1 → |y| ≤ 1 → |z| ≤ 1 → |F x y z| ≤ K) ∧
    ∃ F, Tensor3 P F ∧ (∀ x y z, mixed3 G L x y z → |F x y z| ≤ 1) ∧ F 1 1 1 = K

theorem sharp (D : Grid P G L K) (E : Peak P G L K) : Exact2 P G L K ∧ Exact3 P G L (K^2) :=
  ⟨⟨fun _ t h _ _ => grid2 D t h,face E,face_member E,fun _ _ => face_bound E,face_end E⟩,
   ⟨fun _ t h _ _ _ => grid3 D t h,cube E,cube_member E,fun _ _ _ => cube_bound E,cube_end E⟩⟩

theorem degree_one (hs : 0 < s) (hq : s^2=1/3) :
    Exact2 Linear (Ends s) (Ends 1) (1/s) ∧ Exact3 Linear (Ends s) (Ends 1) 3 := by
  have h := sharp (firstGrid hs (by nlinarith)) (firstPeak hs)
  rw [div_pow,hq] at h
  rw [show (1:ℝ)^2/(1/3)=3 by norm_num] at h
  exact h

theorem degree_two (hs : 0 < s) (hq : s^2=3/5) :
    Exact2 Quad (Nodes s) (Nodes 1) (7/3) ∧ Exact3 Quad (Nodes s) (Nodes 1) (49/9) := by
  have h := sharp (secondGrid hs hq) (secondPeak hq)
  rw [show ((7:ℝ)/3)^2=49/9 by norm_num] at h
  exact h

theorem minimum_margin (hk : 1 ≤ K) :
    K*(1-2*h) ≤ 1 ↔ (1-1/K)/2 ≤ h := by
  have hp : 0 < K := by linarith
  constructor <;> intro a
  · field_simp
    linarith only [a]
  · field_simp at a
    linarith only [a]

end CellGrid
