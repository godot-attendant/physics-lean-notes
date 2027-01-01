module

public import Halo.Band
public import Halo.Annulus

/-! Every compatible finite list of radial density observations defines an exact band. -/

@[expose] public section

noncomputable section
namespace Halo

variable {L a b x y z u v M Q w t d : ℝ} {f h g W : ℝ → ℝ}

variable {l r : ℝ → ℝ} {k : ℝ}

def roof (L u k x : ℝ) := max (dense L (k*u) x) (far k x)

theorem roof_profile (s : Cell u k) (h : k ≤ L) : Profile L (roof L u k) :=
  profile_max (shelf_profile (concentrated_scale (s.ratio.trans h)
    s.low.positive s.compatible)) ((shelf_profile s.high).weaken h)

theorem roof_contact (s : Cell u k) (h : k ≤ L) : roof L u k u = k^2 := by
  have v := cap_positive (s.ratio.trans h)
  have m : k*u/L ≤ u :=
    (div_le_iff₀ v).mpr (by rw [mul_comm u];exact mul_le_mul_of_nonneg_right h s.inner.le)
  rw [roof,dense,middle (concentrated_scale (s.ratio.trans h) s.low.positive
    s.compatible) m s.low.order,far_plateau s le_rfl,mul_pow,
    mul_div_cancel_right₀ _ (pow_ne_zero _ s.inner.ne'),max_self]

theorem measured_band (s : Cell u k) (h : k ≤ L) (p : Profile L f) :
    f u = k^2 ↔ Between (near u k) (roof L u k) f := by
  constructor
  · intro j
    have a : ∀ x ∈ unit, near u k x ≤ f x ∧ f x ≤ roof L u k x := by
      intro x hx
      rcases le_total u x with z|z
      · obtain ⟨q,v⟩ := point_bounds s p j ⟨z,hx.2⟩
        exact ⟨q,v.trans (le_max_right _ _)⟩
      · have m : x^2*f x ≤ u^2*f u := p.slope hx s.member z
        rw [j,mul_comm (u^2),← mul_pow] at m
        exact ⟨(near_plateau s z).trans_le (j.symm.trans_le (p.decreasing hx s.member z)),
          (upper_left p (concentrated_scale p.valid s.low.positive s.compatible)
            (mul_div_cancel₀ _ p.pos.ne') hx m).trans (le_max_left _ _)⟩
    exact ⟨fun _ hx => (a _ hx).1,fun _ hx => (a _ hx).2⟩
  · intro j
    exact le_antisymm ((j.2 _ s.member).trans_eq (roof_contact s h))
      ((near_plateau s le_rfl).symm.trans_le (j.1 _ s.member))

structure Datum (L : ℝ) where
  radius : ℝ
  root : ℝ
  cell : Cell radius root
  valid : root ≤ L

def observed (D : List (Datum L)) (f : ℝ → ℝ) :=
  ∀ v ∈ D, f v.radius = v.root^2

def floorData (D : List (Datum L)) (x : ℝ) :=
  D.foldr (fun v z => max z (near v.radius v.root x)) 1

def ceilingData (D : List (Datum L)) (x : ℝ) :=
  D.foldr (fun v z => min z (roof L v.radius v.root x)) (dense L 1 x)

theorem data_profiles (z : 1 ≤ L) (D : List (Datum L)) :
    Profile L (floorData D) ∧ Profile L (ceilingData D) := by
  induction D with
  | nil => exact ⟨flat z,shelf_profile (concentrated_scale z zero_lt_one le_rfl)⟩
  | cons v _ ih =>
    exact ⟨profile_max ih.1 ((shelf_profile v.cell.low).weaken v.valid),
      profile_min ih.2 (roof_profile v.cell v.valid)⟩

theorem data_iff (D : List (Datum L)) (p : Profile L f) :
    observed D f ↔ Between (floorData D) (ceilingData D) f := by
  induction D with
  | nil =>
    exact ⟨fun _ => ⟨fun _ hx => p.floor hx,maximal_profile p.valid p⟩,
      fun _ _ h => by simp at h⟩
  | cons v D ih =>
    constructor
    · intro m
      have a := ih.mp fun _ h => m _ (List.mem_cons_of_mem _ h)
      have b := (measured_band v.cell v.valid p).mp (m v List.mem_cons_self)
      exact ⟨fun _ hx => max_le (a.1 _ hx) (b.1 _ hx),
        fun _ hx => le_min (a.2 _ hx) (b.2 _ hx)⟩
    · intro e y hy
      rcases List.mem_cons.mp hy with rfl|h
      · exact (measured_band y.cell y.valid p).mpr
          ⟨fun _ hx => (le_max_right _ _).trans (e.1 _ hx),
           fun _ hx => (e.2 _ hx).trans (min_le_right _ _)⟩
      · exact ih.mpr ⟨fun _ hx => (le_max_left _ _).trans (e.1 _ hx),
          fun _ hx => (e.2 _ hx).trans (min_le_left _ _)⟩ y h

theorem data_realizable (z : 1 ≤ L) (D : List (Datum L)) :
    (∃ f, Profile L f ∧ observed D f) ↔ Band L (floorData D) (ceilingData D) := by
  obtain ⟨a,b⟩ := data_profiles z D
  constructor
  · rintro ⟨f,p,m⟩
    obtain ⟨x,y⟩ := (data_iff D p).mp m
    exact ⟨a,b,fun t h => (x t h).trans (y t h)⟩
  · exact fun v => ⟨_,a,(data_iff D a).mpr ⟨fun _ _ => le_rfl,v.order⟩⟩

end Halo
