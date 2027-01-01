module

public import Halo.Domain

/-! Sharp J brackets on a resolved shell with both endpoint densities measured. -/

@[expose] public section

noncomputable section
namespace Halo

variable {L a b x y z u v M Q w t d : ℝ} {f h g W : ℝ → ℝ}

variable {k : ℝ}

structure Cell (u k : ℝ) : Prop where
  inner : 0 < u
  outer : u < 1
  ratio : 1 ≤ k
  compatible : k*u ≤ 1

def near (u k : ℝ) := shelf (k*u) u
def far (k : ℝ) := shelf 1 (1/k)
def annular (u : ℝ) (f : ℝ → ℝ) := part (fun x => (f x)^2) u 1
def bottom (u k : ℝ) := 1+(3*k^4-4*k^3)*u^3
def top (u k : ℝ) := 4*k-3-k^4*u^3

theorem Cell.member (s : Cell u k) : u ∈ unit := ⟨s.inner.le,s.outer.le⟩
theorem Cell.low (s : Cell u k) : Scales k (k*u) u :=
  ⟨s.ratio,s.inner,le_mul_of_one_le_left s.inner.le s.ratio,s.compatible,le_rfl⟩
theorem Cell.high (s : Cell u k) : Scales k 1 (1/k) :=
  concentrated_scale s.ratio zero_lt_one le_rfl

theorem Cell.lim (s : Cell u k) : u ≤ 1/k :=
  (le_div_iff₀ (cap_positive s.ratio)).mpr (by rw [mul_comm]; exact s.compatible)

theorem near_plateau (s : Cell u k) (e : x ≤ u) : near u k x = k^2 := by
  rw [near,plateau s.low e,mul_pow,mul_div_cancel_right₀ _ (pow_ne_zero _ s.inner.ne')]

theorem far_plateau (s : Cell u k) (e : x ≤ u) : far k x = k^2 := by
  rw [far,plateau s.high (e.trans s.lim),one_pow,div_pow,one_pow,one_div_one_div]

theorem point_bounds (s : Cell u k) (p : Profile L f) (e : f u = k^2)
    (h : x ∈ Set.Icc u 1) : near u k x ≤ f x ∧ f x ≤ far k x := by
  have hx : x ∈ unit := ⟨s.inner.le.trans h.1,h.2⟩
  constructor
  · have a : u^2*f u ≤ x^2*f x := p.slope s.member hx h.1
    rw [e,mul_comm,← mul_pow] at a
    apply max_le (p.floor hx)
    rw [max_eq_right h.1,div_le_iff₀ (pow_pos (s.inner.trans_le h.1) 2),mul_comm (f x)]
    exact a
  · rcases le_total x (1/k) with r|r
    · rw [far,plateau s.high r,one_pow,div_pow,one_pow,one_div_one_div,← e]
      exact p.decreasing s.member hx h.1
    · rw [far,middle s.high r h.2,one_pow]
      exact p.wing hx (s.inner.trans_le h.1)

theorem annular_mono (s : Cell u k) {K : ℝ} (p : Profile L f) (q : Profile K g)
    (e : ∀ x ∈ Set.Icc u 1, f x ≤ g x) : annular u f ≤ annular u g := by
  have a := Set.Icc_subset_Icc s.inner.le (le_refl (1:ℝ))
  apply intervalIntegral.integral_mono_on s.outer.le
    (((volume_response.continuous.mul (p.continuous.pow 2)).mono a).intervalIntegrable_of_Icc
      s.outer.le)
    (((volume_response.continuous.mul (q.continuous.pow 2)).mono a).intervalIntegrable_of_Icc
      s.outer.le)
  exact fun x hx => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans (p.floor (a hx))) (e x hx) 2)
    (volume_response.nonneg _ (a hx))

theorem annular_pos (s : Cell u k) (p : Profile L f) : 0 < annular u f := by
  have a := Set.Icc_subset_Icc s.inner.le (le_refl (1:ℝ))
  apply intervalIntegral.integral_pos s.outer
    ((volume_response.continuous.mul (p.continuous.pow 2)).mono a)
  · intro x _
    exact mul_nonneg (by unfold shell; positivity) (sq_nonneg _)
  · refine ⟨1,⟨s.outer.le,le_rfl⟩,?_⟩
    change 0 < shell 1 * (f 1)^2
    norm_num [shell,p.edge]

theorem annular_cut (s : Cell u k) (p : Profile L f)
    (c : ∀ x ≤ u, f x = k^2) : annular u f = light f-k^4*u^3 := by
  have e : part (fun x => (f x)^2) 0 u = (k^2)^2*(u^3-0^3) :=
    (part_congr s.inner.le (f := fun x => (f x)^2) (g := fun _ => (k^2)^2)
      (fun _ h => congrArg (· ^ (2:ℕ)) (c _ h.2))).trans (constant_part _ _ _)
  have h : light f = part (fun x => (f x)^2) 0 u + annular u f := by
    rw [light,second,three_parts (f := fun x => (f x)^2) (p.continuous.pow 2)
      s.inner.le s.outer.le le_rfl,annular]
    simp [part]
  rw [h,e]
  ring

theorem near_value (s : Cell u k) : annular u (near u k) = bottom u k := by
  rw [annular_cut (f := near u k) s (shelf_profile s.low) (fun _ h => near_plateau s h),
    near,shelf_light s.low,bottom]
  have a := s.inner
  field_simp
  ring

theorem far_value (s : Cell u k) : annular u (far k) = top u k := by
  rw [annular_cut (f := far k) s (shelf_profile s.high) (fun _ h => far_plateau s h),
    far,(diffuse_formula s.high).2,top]
  have a := cap_positive s.ratio
  field_simp

theorem annular_interval (s : Cell u k) (p : Profile L f) (e : f u = k^2) :
    annular u f ∈ Set.Icc (bottom u k) (top u k) := by
  rw [← near_value s,← far_value s]
  exact ⟨annular_mono s (shelf_profile s.low) p (fun _ h => (point_bounds s p e h).1),
    annular_mono s p (shelf_profile s.high) (fun _ h => (point_bounds s p e h).2)⟩

end Halo
