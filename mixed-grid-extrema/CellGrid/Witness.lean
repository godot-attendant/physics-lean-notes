module

public import CellGrid.Tensor
public import CellGrid.Peak

/-! Pointwise tightness of the interpolation bounds. -/

@[expose] public section

noncomputable section
namespace CellGrid

variable {a b c d x y z w u v h r s t f g p q l j k m n A B C D L H U V W : ℝ}

variable {P : (ℝ → ℝ) → Prop} {G L : ℝ → Prop} {K : ℝ}

def face (D : Peak P G L K) (x y : ℝ) := D.f x * D.f y / K
def cube (D : Peak P G L K) (x y z : ℝ) := face D x y * D.f z

theorem face_member (D : Peak P G L K) : Tensor2 P (face D) := by
  constructor
  · intro y
    convert D.scales (D.f y / K) using 1
    ext x
    unfold face
    ring
  intro x
  convert D.scales (D.f x / K) using 1
  ext y
  unfold face
  ring

theorem cube_member (D : Peak P G L K) : Tensor3 P (cube D) := by
  constructor
  · intro z
    constructor
    · intro y
      convert D.scales (D.f y * D.f z / K) using 1
      ext x
      unfold cube face
      ring
    intro x
    convert D.scales (D.f x * D.f z / K) using 1
    ext y
    unfold cube face
    ring
  exact fun x y => D.scales (face D x y)

theorem face_bound (D : Peak P G L K) (hx : mixed2 G L x y) : |face D x y| ≤ 1 := by
  rw [face,abs_div,abs_mul,abs_of_pos D.kp,div_le_iff₀ D.kp,one_mul]
  rcases hx with h|h
  · exact (mul_le_mul (D.gp x h.1) (D.lp y h.2) (abs_nonneg _) zero_le_one).trans (by simp)
  exact (mul_le_mul (D.lp x h.1) (D.gp y h.2) (abs_nonneg _) D.kp.le).trans (by simp)

theorem cube_bound (D : Peak P G L K) (hx : mixed3 G L x y z) : |cube D x y z| ≤ 1 := by
  rw [cube,abs_mul]
  rcases hx with ⟨h,t⟩|⟨i,j,k⟩
  · exact (mul_le_mul (face_bound D h) (D.gp z t) (abs_nonneg _) zero_le_one).trans (by simp)
  rw [face,abs_div,abs_mul,abs_of_pos D.kp,div_mul_eq_mul_div,div_le_iff₀ D.kp,one_mul]
  have e := mul_le_mul (D.gp x i) (D.gp y j) (abs_nonneg _) zero_le_one
  rw [one_mul] at e
  exact (mul_le_mul e (D.lp z k) (abs_nonneg _) zero_le_one).trans (by simp)

theorem face_end (D : Peak P G L K) : face D 1 1 = K := by
  rw [face,D.endpt,mul_div_cancel_right₀ _ D.kp.ne']

theorem cube_end (D : Peak P G L K) : cube D 1 1 1 = K^2 := by
  rw [cube,face_end,D.endpt,sq]

end CellGrid
