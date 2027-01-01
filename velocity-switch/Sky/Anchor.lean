module

public import Sky.Cloud
public import Sky.Jump

/-! A cloud from the switched sky kernel, with the mid-jump chosen as baseline. -/

@[expose] public section

noncomputable section
namespace Sky

variable {a b c d x y z u v h r s t J : ℝ} {A B K : ℝ → ℝ} {m n i j : ℕ}

variable {ι κ : Type} {ε : ℝ}

theorem midpoint_abs (h1 : |a| ≤ d) (h2 : |b| ≤ d) : |(a+b)/2| ≤ d := by
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [abs_add_le a b,h1,h2]

theorem to_midpoint (e : |x-a| ≤ ε ∨ |x-b| ≤ ε) :
    |x-(a+b)/2| ≤ ε + |a-b|/2 := by
  obtain ⟨f,g⟩ := abs_le.mp (le_refl |a-b|)
  rcases e with p|p <;> obtain ⟨z,w⟩ := abs_le.mp p <;> rw [abs_le] <;>
    constructor <;> linarith only [z,w,f,g]

def sky (K : ℝ → ℝ) (U : ι → Dir) (V : κ → Dir) (i : ι) (j : κ) := K (ip (U i) (V j))

theorem anchor {U : ι → Dir} {V : κ → Dir}
    (p : |A c| ≤ A 1) (q : |B c| ≤ A 1) (e : 0 ≤ ε)
    (l : ∀ i j, c ≤ ip (U i) (U j) ∧ |A (ip (U i) (U j)) - A 1| ≤ ε)
    (r : ∀ i j, c ≤ ip (V i) (V j) ∧ |A (ip (V i) (V j)) - A 1| ≤ ε)
    (m : ∀ i j, |A (ip (U i) (V j)) - A c| ≤ ε ∧ |B (ip (U i) (V j)) - B c| ≤ ε) :
    Cloud (sky (switch c A B) U U) (sky (switch c A B) V V) (sky (switch c A B) U V)
      (A 1) ((A c + B c)/2) (A c-B c) ε := by
  refine ⟨midpoint_abs p q,e,?_,?_,?_⟩
  · intro i j
    rw [sky,switch,ite_eq_left (l i j).1]
    exact (l i j).2
  · intro i j
    rw [sky,switch,ite_eq_left (r i j).1]
    exact (r i j).2
  · intro i j
    apply to_midpoint
    rw [sky,switch]
    split
    · exact Or.inl (m i j).1
    · exact Or.inr (m i j).2

end Sky
