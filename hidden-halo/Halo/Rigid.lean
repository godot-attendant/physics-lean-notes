module

public import Halo.Tracer

/-! Strictness on positive-weight radii, including the continuous extension at the center. -/

@[expose] public section

noncomputable section
namespace Halo

variable {L a b x y z u v M Q w t d : ℝ} {f h g W : ℝ → ℝ}

theorem uniqueness_at (r : Response W) (c : ContinuousOn f unit) (d : ContinuousOn g unit)
    (e : deviation W f g ≤ 0) (hx : x ∈ unit) (z : 0 < W x) : f x = g x := by
  by_contra p
  exact (not_lt.mpr e) (intervalIntegral.integral_pos zero_lt_one
    (show ContinuousOn (fun y => W y*(f y-g y)^2) unit from
      r.continuous.mul ((c.sub d).pow 2))
    (fun y hy => mul_nonneg (r.nonneg y ⟨hy.1.le,hy.2⟩) (sq_nonneg _))
    ⟨x,hx,mul_pos z (sq_pos_of_ne_zero (sub_ne_zero.mpr p))⟩)

theorem uniqueness (r : Response W) (c : ContinuousOn f unit) (d : ContinuousOn g unit)
    (e : deviation W f g ≤ 0) (z : ∀ x ∈ Set.Ioc (0:ℝ) 1, 0 < W x) :
    Set.EqOn f g unit := by
  have h : Set.EqOn f g (Set.Ioc (0:ℝ) 1) :=
    fun _ hx => uniqueness_at r c d e ⟨hx.1.le,hx.2⟩ (z _ hx)
  have u : closure (Set.Ioc (0:ℝ) 1) = unit := closure_Ioc zero_ne_one
  exact h.of_subset_closure c d Set.Ioc_subset_Icc_self u.symm.subset

theorem lower_unique (p : Profile L f) (e : light f = minLight (mass f)) :
    Set.EqOn f (diffuse (mass f)) unit := by
  exact uniqueness volume_response p.continuous (diffuse_data (mass_domain p)).1.continuous
    (by linarith only [e,lower_bound p]) (fun x h => by
      have a := h.1
      unfold shell
      positivity)

theorem upper_unique (r : Response W) (p : Profile L f)
    (u : Upper W L M g) (m : first W f = M) (e : second W f = second W g)
    (z : ∀ x ∈ Set.Ioc (0:ℝ) 1, 0 < W x) : Set.EqOn f g unit :=
  (uniqueness r u.1.continuous p.continuous (by linarith only [u.2.2 f p m,e]) z).symm

theorem lower_weighted_unique (r : Response W) (p : Profile L f)
    (u : Lower W L M g) (m : first W f = M) (e : second W f = second W g)
    (z : ∀ x ∈ Set.Ioc (0:ℝ) 1, 0 < W x) : Set.EqOn f g unit :=
  uniqueness r p.continuous u.1.continuous (by linarith only [u.2.2 f p m,e]) z

end Halo
