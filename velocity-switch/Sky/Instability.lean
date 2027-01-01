module

public import Sky.Amplify
public import Sky.Witness
public import Sky.Repair

/-! No fixed finite diagonal load works for all configurations of the certified line. -/

@[expose] public section

noncomputable section
namespace Sky

variable {a b c d x y z u v h r s t J : ℝ} {A B K : ℝ → ℝ} {m n i j : ℕ}

theorem line_family (p : 0 < n) :
    Evidence proposed n 1 (-219/10000) (1/250) := by
  have r : Real.sqrt squaredHeight < 1/250 := by
    have q := Real.sq_sqrt chosen_offset.pos.le
    unfold squaredHeight at q
    unfold squaredHeight
    nlinarith only [q]
  exact amplify p (angular_cont _ _) (angular_cont _ _) chosen_offset verified_signal r
    (one_pow _)

theorem arbitrary_load (d : ℝ) :
    ∃ n, ∃ X : Fin n → Quad, Separated X ∧ (∀ i, Balanced (X i)) ∧ ray proposed X 1+d < 0 := by
  obtain ⟨n,h⟩ := exists_nat_gt (max 0 (10000*d/219))
  obtain ⟨p,v⟩ := max_lt_iff.mp h
  have z : 0 < n := by exact_mod_cast p
  obtain ⟨X,a,b,_,w⟩ := line_family z
  exact ⟨n,X,a,b,by linarith only [w,v]⟩

theorem fixed_cost (d b p q h r : ℝ) (e : Repairable (d+r) b p q h) :
    0 ≤ d-b-(p-q)+r+2*h := by
  obtain ⟨x,y,z,t,g,h1,h2,h3,h4⟩ := e
  linarith only [contrast_bound g,(abs_le.mp h1).1,(abs_le.mp h2).2,
    (abs_le.mp h3).2,(abs_le.mp h4).1]

theorem certificate_cost (h r : ℝ)
    (e : Repairable (long 1+r) (long (closeDot squaredHeight))
      (long (sameDot boundary squaredHeight)) (short (crossDot boundary squaredHeight)) h) :
    219/10000 < r + 2*h := by
  have w := verified_signal
  unfold signal at w
  linarith only [w,fixed_cost _ _ _ _ _ _ e]

end Sky
