module

public import Halo.Weighted
public import Halo.Range

/-! Parameter maps for first moments with a radial detector response. -/

@[expose] public section

noncomputable section
namespace Halo

variable {L a b x y z u v M Q w t d : ℝ} {f h g W : ℝ → ℝ}

variable {k : ℝ}

theorem broad_match (s : Scales L 1 a) (h : k*a^2 = 1)
    (x : ℝ) (hx : x ∈ unit) : broadCap k x = x^2*shelf 1 a x := by
  have z := s.core
  have u : k = 1/a^2 := (eq_div_iff (pow_pos z 2).ne').mpr h
  have k0 : 0 ≤ k := by rw [u]; positivity
  unfold broadCap
  rcases le_total x a with v|v
  · rw [plateau s v,one_pow, min_eq_left,u,mul_comm]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 v 2) k0).trans_eq h
  · rw [middle s v hx.2,one_pow,min_eq_right, mul_div_cancel₀ _ (pow_pos (z.trans_le v) 2).ne']
    exact h.symm.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ z.le v 2) k0)

theorem narrow_match (s : Scales L b a) (j : L*a = b) (x : ℝ) (hx : x ∈ unit) :
    narrowCap L (b^2) x = x^2*shelf b a x := by
  rw [narrowCap,scaled_shelf,max_comm]
  congr 1
  have h : b^2 = L^2*a^2 := by rw [← j,mul_pow]
  rcases le_total x a with v|v
  · rw [max_eq_left v,min_eq_right,h,div_pow]
    · have z := s.core
      field_simp
    · rw [h]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 v 2) (sq_nonneg _)
  · rw [max_eq_right v,div_self (s.core.trans_le v).ne',one_pow,mul_one,min_eq_left]
    rw [h]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s.core.le v 2) (sq_nonneg _)

theorem scale_k (l : 1 ≤ L) (r : k ∈ Set.Icc (1:ℝ) (L^2)) :
    ∃ a, Scales L 1 a ∧ k*a^2 = 1 := by
  have z := cap_positive r.1
  have u := Real.sqrt_pos.mpr z
  have v := (Real.sqrt_le_iff.mpr ⟨(cap_positive l).le,r.2⟩ : Real.sqrt k ≤ L)
  have j : 1 ≤ Real.sqrt k := by
    have c := Real.sqrt_le_sqrt r.1
    rwa [Real.sqrt_one] at c
  refine ⟨1/Real.sqrt k,⟨l,div_pos zero_lt_one u,div_le_self zero_le_one j,le_rfl,?_⟩,?_⟩
  · rw [← mul_div_assoc,le_div_iff₀ u]
    simpa using v
  · rw [div_pow,one_pow,Real.sq_sqrt z.le,mul_div_cancel₀ _ z.ne']

theorem weighted_limits (r : Response W) (p : Profile L f) :
    first W (fun _ => 1) ≤ first W f ∧ first W f ≤ first W (dense L 1) :=
  ⟨first_mono r continuousOn_const p.continuous (fun _ hx => p.floor hx),
    first_mono r p.continuous
    (shelf_profile (concentrated_scale p.valid zero_lt_one le_rfl)).continuous
    (maximal_profile p.valid p)⟩

theorem broad_end (W : ℝ → ℝ) (l : 1 ≤ L) :
    first W (broadCap 1) = first (radial W) (fun _ => 1) ∧
    first W (broadCap (L^2)) = first (radial W) (dense L 1) := by
  rw [move_shell,move_shell]
  constructor
  · refine first_congr fun x hx => ?_
    rw [broadCap,one_mul,mul_one,min_eq_left (pow_le_one₀ hx.1 hx.2)]
  · have v := cap_positive l
    exact first_congr (broad_match (concentrated_scale l zero_lt_one le_rfl)
      (by rw [← mul_pow,mul_div_cancel₀ _ v.ne',one_pow]))

theorem narrow_end (W : ℝ → ℝ) (l : 1 ≤ L) :
    first W (narrowCap L 0) = first (radial W) (fun _ => 1) ∧
    first W (narrowCap L 1) = first (radial W) (dense L 1) := by
  rw [move_shell,move_shell]
  constructor
  · refine first_congr fun x _ => ?_
    rw [narrowCap,max_eq_right ((min_le_left _ _).trans (sq_nonneg _)),mul_one]
  · apply first_congr
    intro x hx
    simpa only [one_pow,dense] using narrow_match (concentrated_scale l zero_lt_one le_rfl)
      (mul_div_cancel₀ _ (cap_positive l).ne') _ hx

end Halo
