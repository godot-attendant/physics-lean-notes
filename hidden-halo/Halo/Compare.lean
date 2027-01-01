module

public import Halo.Shelf
public import Halo.Moment

/-! The diffuse and concentrated extremizers, with quantitative remainder terms. -/

@[expose] public section

noncomputable section
namespace Halo

variable {L a b x y z u v M Q w t d : ℝ} {f h g W : ℝ → ℝ}

theorem lower_sign (p : Profile L f) (s : Scales L 1 a) (r : x ∈ unit) :
    0 ≤ (f x-shelf 1 a x)*(shelf 1 a x-1/a^2) := by
  rcases le_total x a with k|k
  · rw [plateau s k,one_pow,sub_self,mul_zero]
  · have z := p.wing r (s.core.trans_le k)
    rw [middle s k r.2,one_pow]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr z)
      (sub_nonpos.mpr (div_le_div_of_nonneg_left zero_le_one
        (pow_pos s.core 2) (pow_le_pow_left₀ s.core.le k 2)))

theorem upper_left (p : Profile L f) (s : Scales L b a) (j : L*a = b)
    (r : x ∈ unit) (z : x^2*f x ≤ b^2) : f x ≤ shelf b a x := by
  rcases le_total x a with k|k
  · rw [plateau s k,← j,mul_pow,mul_div_cancel_right₀ _ (pow_ne_zero _ s.core.ne')]
    exact p.ceiling x r
  · apply le_trans _ (le_max_right 1 (b^2/(max a x)^2))
    rw [max_eq_right k,le_div_iff₀ (pow_pos (s.core.trans_le k) 2),mul_comm]
    exact z

theorem upper_right (p : Profile L f) (s : Scales L b a)
    (r : x ∈ unit) (z : b^2 ≤ x^2*f x) : shelf b a x ≤ f x := by
  apply max_le (p.floor r)
  rw [div_le_iff₀ (pow_pos (s.core.trans_le (le_max_left a x)) 2),mul_comm]
  exact z.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ r.1 (le_max_right a x) _)
    (zero_le_one.trans (p.floor r)))

theorem upper_sign (p : Profile L f) (s : Scales L b a) (j : L*a = b) :
    ∃ y, ∀ x ∈ unit, 0 ≤ (shelf b a x-f x)*(f x-y) := by
  obtain ⟨t,ht,z⟩ := p.crossing s.bmid
  refine ⟨f t,?_⟩
  intro x hx
  rcases le_total x t with h|h
  · have u : x^2*f x ≤ t^2*f t := p.slope hx ht h
    exact mul_nonneg (sub_nonneg.mpr (upper_left p s j hx (u.trans_eq z)))
      (sub_nonneg.mpr (p.decreasing hx ht h))
  · have u : t^2*f t ≤ x^2*f x := p.slope ht hx h
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (upper_right p s hx (z.symm.trans_le u)))
      (sub_nonpos.mpr (p.decreasing ht hx h))

theorem low_stable (r : Response W) (p : Profile L f) (s : Scales L 1 a)
    (m : first W f = first W (shelf 1 a)) :
    second W (shelf 1 a) + deviation W f (shelf 1 a) ≤ second W f :=
  compared r p.continuous (shelf_profile s).continuous m (fun _ hx => lower_sign p s hx)

theorem high_stable (r : Response W) (p : Profile L f) (s : Scales L b a) (j : L*a = b)
    (m : first W f = first W (shelf b a)) :
    second W f + deviation W (shelf b a) f ≤ second W (shelf b a) := by
  obtain ⟨y,q⟩ := upper_sign p s j
  exact compared r (shelf_profile s).continuous p.continuous m.symm q

end Halo
