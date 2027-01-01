module

public import Sky.Interpolate
public import Sky.Degree

/-! A finite upper bound for the size of a witness, including smooth plateau rules. -/

@[expose] public section

noncomputable section
namespace Sky

variable {a b c d x y z u v h r s t J : ℝ} {A B K : ℝ → ℝ} {m n i j : ℕ}

theorem finite_rigidity (w : ℕ → ℝ) (o : Boundary c) (e : Panels (2*n+1) K)
    (h : ∀ t, c < t → K t = angular w n t) (z : t ∈ Set.Icc (-1:ℝ) 1) :
    K t = angular w n t := by
  obtain ⟨f,d,v⟩ := angular_poly w n
  exact rigidity (prediction d v) e o h z

theorem finite_witness (w : ℕ → ℝ) (o : Boundary c)
    (h : ∀ t, c < t → K t = angular w n t) (z : t ∈ Set.Icc (-1:ℝ) 1)
    (change : K t ≠ angular w n t) :
    ∃ U : Fin (2*n+1) → Dir, ∃ v p q r, panel K U v p q r < 0 := by
  by_contra! ok
  exact change (finite_rigidity w o ok h z)

theorem switch_witness (w : ℕ → ℝ) (o : Boundary c)
    (z : t ∈ Set.Ico (-1:ℝ) c) (e : B t ≠ angular w n t) :
    ∃ U : Fin (2*n+1) → Dir, ∃ v p q r, panel (switch c (angular w n) B) U v p q r < 0 :=
  finite_witness w o (fun _ h => ite_eq_left h.le)
    ⟨z.1,(z.2.trans o.right).le⟩ (by rwa [switch,ite_eq_right z.2.not_ge])

theorem plateau_witness (w : ℕ → ℝ) (o : Boundary c) (R : ℝ → ℝ)
    (k : ∀ x, c < x → R x = 1) (z : t ∈ Set.Icc (-1:ℝ) 1)
    (diff : B t ≠ angular w n t) (f : R t ≠ 1) :
    ∃ U : Fin (2*n+1) → Dir, ∃ v p q r,
      panel (fun x => B x+R x*(angular w n x-B x)) U v p q r < 0 := by
  refine finite_witness w o (fun x hx => by rw [k x hx];ring) z ?_
  intro eq
  have u := mul_ne_zero (sub_ne_zero.mpr f) (sub_ne_zero.mpr diff)
  apply u
  linarith only [eq]

end Sky
