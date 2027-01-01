module

public import Halo.Bias
public import Halo.Rigid
public import Halo.Query

/-! Mass data and same-aperture tracer data lead to different inference problems. -/

@[expose] public section

noncomputable section
namespace Halo

variable {L a b x y z u v M Q w t d : ℝ} {f h g W : ℝ → ℝ}

def leftBias (u M : ℝ) := u^2*(M/3)^2
def rightBias (u M : ℝ) := distortion u*(M/3)

theorem window (j : Exterior u) (p : Profile L f) (e : mass f = M) :
    second (detector u) f ∈ Set.Icc (minLight M+leftBias u M) (maxLight L M+rightBias u M) := by
  subst M
  rw [bias_decomp j p]
  exact ⟨add_le_add (light_bounds p).1 (bias_lower j p),add_le_add (light_bounds p).2
    (bias_upper j p)⟩

theorem dominates (j : Exterior u) (p : Profile L f) :
    light f ≤ second (detector u) f := by
  rw [bias_decomp j p]
  exact le_add_of_nonneg_right ((by positivity : 0 ≤ u^2*(mass f/3)^2).trans (bias_lower j p))

theorem no_detector_limit (j : Exterior u) (m : 1 < M) (k : M < 3) (Q : ℝ) :
    ∃ L f, Profile L f ∧ mass f = M ∧ Q < second (detector u) f := by
  obtain ⟨L,f,p,v,a⟩ := no_finite_limit m k Q
  exact ⟨L,f,p,v,a.trans_le (dominates j p)⟩

theorem mass_decision (j : Exterior u) (p : Profile L f) (e : mass f = M) (z : 0 ≤ d) :
    let a := d+(minLight M+leftBias u M)
    let b := d+(maxLight L M+rightBias u M)
    loss (center a b) (d+second (detector u) f) ≤ risk a b := by
  have q : Allowed L M := e ▸ mass_domain p
  have v := window j p e
  exact center_bound (add_pos_of_nonneg_of_pos z
    (add_pos_of_pos_of_nonneg (min_positive q) (by unfold leftBias; positivity)))
    ⟨add_le_add_right v.1 _,add_le_add_right v.2 _⟩

theorem detector_positive (j : Exterior u) (p : Profile L f) :
    0 < second (detector u) f :=
  ((min_positive (mass_domain p)).trans_le (light_bounds p).1).trans_le (dominates j p)

theorem detector_envelopes (j : Exterior u) (l : 1 ≤ L) (m : Feasible (detector u) L M) :
    ∃ f g, (∃ a, Scales L 1 a ∧ f = shelf 1 a) ∧ HighForm L g ∧
      Lower (detector u) L M f ∧ Upper (detector u) L M g :=
  weighted_envelopes (perspective_response j) l m

theorem detector_interval (j : Exterior u)
    (a : Lower (detector u) L M f) (b : Upper (detector u) L M g) :
    (∃ h, Profile L h ∧ first (detector u) h = M ∧ second (detector u) h = Q) ↔
      Q ∈ Set.Icc (second (detector u) f) (second (detector u) g) :=
  tracer_region (detector_response j) a b

theorem tracer_decision (j : Exterior u) (z : 0 ≤ d)
    (a : Lower (detector u) L M f) (b : Upper (detector u) L M g)
    (p : Profile L h) (e : first (detector u) h = M) :
    let A := d+second (detector u) f
    let B := d+second (detector u) g
    loss (center A B) (d+second (detector u) h) ≤ risk A B := by
  have v := (detector_interval j a b).mp ⟨h,p,e,rfl⟩
  exact center_bound (add_pos_of_nonneg_of_pos z (detector_positive j a.1))
    ⟨add_le_add_right v.1 _,add_le_add_right v.2 _⟩

theorem hidden_tracer (j : Exterior u) (z : 0 ≤ d)
    (a : Lower (detector u) L M f) (b : Upper (detector u) L M g)
    {E : ℝ → ℝ} {T : Study} (p : Study.blind E h T) :
    ∃ k, Profile L k ∧ first (detector u) k = M ∧ Study.blind E k T ∧
      risk (d+second (detector u) f) (d+second (detector u) g) ≤
        loss (Study.run E k T) (d+second (detector u) k) := by
  have v := (detector_interval j a b).mp ⟨g,b.1,b.2.1,rfl⟩
  have l := add_pos_of_nonneg_of_pos z (detector_positive j a.1)
  rcases contact_lower l (add_le_add_right v.1 d) (Study.run E h T) with q|q
  · obtain ⟨u,e⟩ := same_output p f
    exact ⟨_,a.1,a.2.1,u,by rw [← e]; exact q⟩
  · obtain ⟨u,e⟩ := same_output p g
    exact ⟨_,b.1,b.2.1,u,by rw [← e]; exact q⟩

end Halo
