module

public import Halo.Tracer

/-! Density bands and envelopes as a lattice of admissible profiles. -/

@[expose] public section

noncomputable section
namespace Halo

variable {L a b x y z u v M Q w t d : ℝ} {f h g W : ℝ → ℝ}

variable {l r : ℝ → ℝ} {k : ℝ}

def Below (f g : ℝ → ℝ) : Prop := ∀ x ∈ unit, f x ≤ g x
def Between (l r f : ℝ → ℝ) : Prop := Below l f ∧ Below f r

structure Band (L : ℝ) (l r : ℝ → ℝ) : Prop where
  low : Profile L l
  high : Profile L r
  order : Below l r

def cut (a b x : ℝ) := min (max x a) b
def clip (l r f : ℝ → ℝ) (x : ℝ) := cut (l x) (r x) (f x)

theorem cut_lip (a b x y : ℝ) : |cut a b x-cut a b y| ≤ |x-y| :=
  (min_lip _ _ _).trans (abs_max_sub_max_le_abs _ _ _)

theorem cut_mono (i : x ≤ y) (j : a ≤ b) (k : u ≤ v) :
    cut a u x ≤ cut b v y := min_le_min (max_le_max i j) k

theorem cut_mul (p : 0 ≤ z) (a b x : ℝ) :
    z*cut a b x = cut (z*a) (z*b) (z*x) := by
  rw [cut,cut,mul_min_of_nonneg _ _ p,mul_max_of_nonneg _ _ p]

theorem cut_in (p : a ≤ b) (x : ℝ) : cut a b x ∈ Set.Icc a b :=
  ⟨le_min (le_max_right _ _) p,min_le_right _ _⟩

theorem cut_lower (p : a ≤ b) (h : x ≤ a) : cut a b x = a := by
  rw [cut,max_eq_right h,min_eq_left p]

theorem cut_upper (h : b ≤ x) : cut a b x = b := min_eq_right (h.trans (le_max_left x a))

theorem cut_sign (lo : a ≤ x) (hi : x ≤ b) (t : ℝ) : 0 ≤ (x-cut a b t)*(cut a b t-t) := by
  rcases le_total t a with j|j
  · rw [cut_lower (lo.trans hi) j]
    exact mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr j)
  · rcases le_total b t with k|k
    · rw [cut_upper k]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hi) (sub_nonpos.mpr k)
    · rw [cut,max_eq_left j,min_eq_left k,sub_self,mul_zero]

theorem profile_max (p : Profile L f) (q : Profile L g) :
    Profile L (fun x => max (f x) (g x)) := by
  refine ⟨p.valid,p.continuous.sup q.continuous,by simp [p.edge,q.edge],
    fun x hx => max_le (p.ceiling _ hx) (q.ceiling _ hx),
    fun _ hx _ hy e => max_le_max (p.decreasing hx hy e) (q.decreasing hx hy e),?_⟩
  intro x hx y hy v
  change x^2*max (f x) (g x) ≤ y^2*max (f y) (g y)
  rw [mul_max_of_nonneg _ _ (sq_nonneg x),mul_max_of_nonneg _ _ (sq_nonneg y)]
  exact max_le_max (p.slope hx hy v) (q.slope hx hy v)

theorem profile_min (p : Profile L f) (q : Profile L g) :
    Profile L (fun x => min (f x) (g x)) := by
  refine ⟨p.valid,p.continuous.inf q.continuous,by simp [p.edge,q.edge],
    fun x hx => (min_le_left _ _).trans (p.ceiling _ hx),
    fun _ hx _ hy e => min_le_min (p.decreasing hx hy e) (q.decreasing hx hy e),?_⟩
  intro x hx y hy v
  change x^2*min (f x) (g x) ≤ y^2*min (f y) (g y)
  rw [mul_min_of_nonneg _ _ (sq_nonneg x),mul_min_of_nonneg _ _ (sq_nonneg y)]
  exact min_le_min (p.slope hx hy v) (q.slope hx hy v)

theorem clip_in (b : Band L l r) (f : ℝ → ℝ) : Between l r (clip l r f) :=
  ⟨fun x hx => (cut_in (b.order x hx) _).1, fun x hx => (cut_in (b.order x hx) _).2⟩

theorem clip_profile (b : Band L l r) (p : Profile L f) : Profile L (clip l r f) :=
  profile_min (profile_max p b.low) b.high

theorem level_profile (b : Band L l r) (z : 1 ≤ k) :
    Profile L (clip l r (fun _ => k)) := by
  refine ⟨b.low.valid,(continuousOn_const.sup b.low.continuous).inf b.high.continuous,
    cut_upper (b.high.edge.trans_le z) |>.trans b.high.edge,
    fun x hx => ((clip_in b _).2 x hx).trans (b.high.ceiling _ hx),
    fun _ hx _ hy e => cut_mono le_rfl (b.low.decreasing hx hy e)
      (b.high.decreasing hx hy e),?_⟩
  intro x hx y hy e
  change x^2*cut (l x) (r x) k ≤ y^2*cut (l y) (r y) k
  rw [cut_mul (sq_nonneg x),cut_mul (sq_nonneg y)]
  exact cut_mono (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.1 e 2)
    (zero_le_one.trans z)) (b.low.slope hx hy e) (b.high.slope hx hy e)

theorem between_blend (a : Between l r f) (b : Between l r g)
    (v : t ∈ unit) : Between l r (blend f g t) := by
  have z := sub_nonneg.mpr v.2
  constructor
  · intro x hx
    unfold blend
    linarith only [mul_le_mul_of_nonneg_left (a.1 _ hx) z,
      mul_le_mul_of_nonneg_left (b.1 _ hx) v.1]
  · intro x hx
    unfold blend
    linarith only [mul_le_mul_of_nonneg_left (a.2 _ hx) z,
      mul_le_mul_of_nonneg_left (b.2 _ hx) v.1]

end Halo
