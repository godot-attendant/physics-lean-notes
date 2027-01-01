module

public import Sky.Blocks

/-! The optimal worst retained edge of the positive tail mask on a transverse quartet. -/

@[expose] public section

noncomputable section
namespace Sky

variable {a b c d x y z u v h r s t J : ℝ} {A B K : ℝ → ℝ} {m n i j : ℕ}

variable {p q : ℝ}

/-- Zeros on the two far pairs, four potentially different close-pair entries. -/
def Mask (p q u v : ℝ) :=
  ∀ x y z t : ℝ, 0 ≤ (x^2+y^2+z^2+t^2)+2*(p*x*y+q*z*t+u*x*z+v*y*t)

def Retain (h : ℝ) :=
  ∃ p q u v, Mask p q u v ∧ h ≤ p ∧ h ≤ q ∧ h ≤ u ∧ h ≤ v

theorem mask_total (e : Mask p q u v) : p+q+u+v ≤ 2 := by
  linarith only [e 1 (-1) (-1) 1]

theorem mask_half : Mask (1/2) (1/2) (1/2) (1/2) := by
  intro x y z t
  linarith only [sq_nonneg (x+y),sq_nonneg (z+t),sq_nonneg (x+z),sq_nonneg (y+t)]

theorem retain_iff : Retain h ↔ h ≤ 1/2 := by
  constructor
  · rintro ⟨_,_,_,_,g,h1,h2,h3,h4⟩
    linarith only [mask_total g,h1,h2,h3,h4]
  · intro k
    exact ⟨_,_,_,_,mask_half,k,k,k,k⟩

theorem mask_unique (e : Mask p q u v) (a1 : 1/2 ≤ p) (a2 : 1/2 ≤ q)
    (a3 : 1/2 ≤ u) (a4 : 1/2 ≤ v) : p=1/2 ∧ q=1/2 ∧ u=1/2 ∧ v=1/2 := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [mask_total e,a1,a2,a3,a4]

end Sky
