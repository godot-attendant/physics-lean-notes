module

public import Halo.Range
public import Halo.Minimax

/-! Blind transcripts of adaptive ray queries, with the exact worst relative risk. -/

@[expose] public section

noncomputable section
namespace Halo

variable {L a b x y z u v M Q w t d : ℝ} {f h g W : ℝ → ℝ}

/-- A query returns the full density as a function of signed distance along the line. -/
def chord (E f : ℝ → ℝ) (b s : ℝ) :=
  let r := Real.sqrt (b^2+s^2)
  if r < 1 then f r else E r

theorem exterior_chord (E f g : ℝ → ℝ) (c : 1 ≤ b) : chord E f b = chord E g b := by
  funext s
  have z : 1 ≤ b^2+s^2 := le_add_of_le_of_nonneg (cap_at_least c) (sq_nonneg _)
  have h : 1 ≤ Real.sqrt (b^2+s^2) := by
    simpa using Real.sqrt_le_sqrt z
  simp only [chord,ite_eq_right (not_lt.mpr h)]

inductive Study where
  | stop (value : ℝ)
  | ask (impact : ℝ) (next : (ℝ → ℝ) → Study)

def Study.run (E f : ℝ → ℝ) : Study → ℝ
  | .stop v => v
  | .ask b next => run E f (next (chord E f b))

def Study.blind (E f : ℝ → ℝ) : Study → Prop
  | .stop _ => True
  | .ask b next => 1 ≤ b ∧ blind E f (next (chord E f b))

variable {E : ℝ → ℝ} {T : Study}

theorem same_output (p : Study.blind E f T) (g : ℝ → ℝ) :
    Study.blind E g T ∧ Study.run E f T = Study.run E g T := by
  induction T with
  | stop => exact ⟨True.intro,rfl⟩
  | ask b next ih =>
    rw [Study.blind] at p
    rw [Study.blind,Study.run,Study.run,← exterior_chord E f g p.1]
    exact ⟨⟨p.1,(ih _ p.2).1⟩,(ih _ p.2).2⟩

theorem min_positive (q : Allowed L M) : 0 < minLight M :=
  div_pos (by linarith only [q.2.1]) (sub_pos.mpr (below_three q))

theorem hidden_risk (q : Allowed L M) (p : Study.blind E f T) (h : 0 ≤ d) :
    ∃ g, Profile L g ∧ mass g = M ∧ Study.blind E g T ∧
      risk (d+minLight M) (d+maxLight L M) ≤ loss (Study.run E g T) (d+light g) := by
  have z := add_pos_of_nonneg_of_pos h (min_positive q)
  have v := add_le_add_right (min_le_max q) d
  rcases contact_lower z v (Study.run E f T) with w|w
  · obtain ⟨a,b,c⟩ := diffuse_data q
    obtain ⟨u,e⟩ := same_output p (diffuse M)
    exact ⟨_,a,b,u,by rw [c,← e]; exact w⟩
  · obtain ⟨g,a,b,c⟩ := realizable q (min_le_max q) le_rfl
    obtain ⟨u,e⟩ := same_output p g
    exact ⟨_,a,b,u,by rw [c,← e]; exact w⟩

theorem sharp_strategy (p : Profile L f) (e : mass f = M) (h : 0 ≤ d) :
    loss (center (d+minLight M) (d+maxLight L M)) (d+light f) ≤
      risk (d+minLight M) (d+maxLight L M) := by
  subst M
  exact center_bound (add_pos_of_nonneg_of_pos h (min_positive (mass_domain p)))
    ⟨add_le_add_right (light_bounds p).1 _,add_le_add_right (light_bounds p).2 _⟩

theorem example_hidden (p : Study.blind E f T) :
    ∃ g, Profile 1000 g ∧ mass g = 2 ∧ 998/1003 ≤ loss (Study.run E g T) (light g) := by
  obtain ⟨g,a,b,_,v⟩ := hidden_risk (L := 1000) (M := 2)
    (by norm_num [Allowed,maxMass]) p le_rfl
  norm_num [minLight,maxLight,risk] at v
  exact ⟨g,a,b,v⟩

end Halo
