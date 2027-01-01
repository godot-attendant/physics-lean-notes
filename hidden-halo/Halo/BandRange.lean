module

public import Halo.ClipPath

/-! Exact second-moment bounds for bands with any common nonnegative continuous response. -/

@[expose] public section

noncomputable section
namespace Halo

variable {L a b x y z u v M Q w t d : ℝ} {f h g W : ℝ → ℝ}

variable {l r : ℝ → ℝ} {k : ℝ}

def InBand (L : ℝ) (l r f : ℝ → ℝ) : Prop := Profile L f ∧ Between l r f

def Least (W : ℝ → ℝ) (L M : ℝ) (l r f : ℝ → ℝ) : Prop :=
  InBand L l r f ∧ first W f = M ∧ ∀ h, InBand L l r h → first W h = M →
    second W f + deviation W h f ≤ second W h

def Greatest (W : ℝ → ℝ) (L M : ℝ) (l r g : ℝ → ℝ) : Prop :=
  InBand L l r g ∧ first W g = M ∧ ∀ h, InBand L l r h → first W h = M →
    second W h + deviation W g h ≤ second W g

def Plate (L : ℝ) (l r g : ℝ → ℝ) : Prop :=
  g = l ∨ ∃ b, 0 < b ∧ b ≤ 1 ∧ g = clip l r (dense L b)

theorem clipped_sign (a0 : a ≤ x) (b0 : x ≤ b) (e : 0 ≤ (y-x)*(x-z)) :
    0 ≤ (cut a b y-x)*(x-z) := by
  rcases mul_nonneg_iff.mp e with ⟨u,v⟩|⟨u,v⟩
  · exact mul_nonneg (sub_nonneg.mpr
      (le_min (le_max_of_le_left (sub_nonneg.mp u)) b0)) v
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr ((min_le_left _ _).trans (max_le (sub_nonpos.mp u) a0))) v

theorem band_low (v : Band L l r) (s : Response W) (z : 1 ≤ k)
    (e : first W (clip l r (fun _ => k)) = M) :
    Least W L M l r (clip l r (fun _ => k)) := by
  have p := level_profile v z
  refine ⟨⟨p,clip_in v _⟩,e,?_⟩
  intro h a q
  exact compared (t := k) s a.1.continuous p.continuous (q.trans e.symm)
    (fun x hx => cut_sign (a.2.1 x hx) (a.2.2 x hx) k)

theorem band_high (v : Band L l r) (s : Response W) (z : 0 < b) (w : b ≤ 1)
    (e : first W (clip l r (dense L b)) = M) :
    Greatest W L M l r (clip l r (dense L b)) := by
  have j := concentrated_scale v.low.valid z w
  have p := clip_profile v (shelf_profile j)
  refine ⟨⟨p,clip_in v _⟩,e,?_⟩
  intro h a q
  obtain ⟨t,y⟩ := upper_sign a.1 j (mul_div_cancel₀ _ v.low.pos.ne')
  exact compared (t := t) s p.continuous a.1.continuous (e.trans q.symm)
    (fun x hx => clipped_sign (a.2.1 x hx) (a.2.2 x hx) (y x hx))

theorem band_at_floor (v : Band L l r) (s : Response W) (e : first W l = M) :
    Greatest W L M l r l := by
  refine ⟨⟨v.low,fun _ _ => le_rfl,v.order⟩,e,?_⟩
  intro h a q
  exact compared (t := L^2) s v.low.continuous a.1.continuous (e.trans q.symm)
    (fun x hx => mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (a.2.1 x hx))
      (sub_nonpos.mpr (a.1.ceiling x hx)))

theorem band_endpoints (v : Band L l r) (s : Response W)
    (m : covered (radial W) l r M) :
    ∃ k g, k ∈ Set.Icc (1:ℝ) (L^2) ∧ Plate L l r g ∧
      Least (radial W) L M l r (clip l r (fun _ => k)) ∧ Greatest (radial W) L M l r g := by
  obtain ⟨k,z,e⟩ := find_level v s m
  have low := band_low v (radial_response s) z.1 e
  rcases m.1.eq_or_lt with a|a
  · exact ⟨_,_,z,Or.inl rfl,low,band_at_floor v (radial_response s) a⟩
  obtain ⟨b,u,w,d⟩ := find_plate v s m a
  exact ⟨_,_,z,Or.inr ⟨b,u,w,rfl⟩,low,band_high v (radial_response s) u w d⟩

theorem band_domain (v : Band L l r) (s : Response W) :
    (∃ f, InBand L l r f ∧ first (radial W) f = M) ↔ covered (radial W) l r M := by
  constructor
  · rintro ⟨f,a,rfl⟩
    exact ⟨first_mono (radial_response s) v.low.continuous a.1.continuous a.2.1,
      first_mono (radial_response s) a.1.continuous v.high.continuous a.2.2⟩
  · intro m
    obtain ⟨k,g,_,_,a,_⟩ := band_endpoints v s m
    exact ⟨_,a.1,a.2.1⟩

theorem band_region (s : Response W) (a : Least W L M l r f) (b : Greatest W L M l r g) :
    (∃ h, InBand L l r h ∧ first W h = M ∧ second W h = Q) ↔
      Q ∈ Set.Icc (second W f) (second W g) := by
  constructor
  · rintro ⟨h,p,e,rfl⟩
    exact ⟨(le_add_of_nonneg_right (deviation_nn s h f)).trans (a.2.2 h p e),
      (le_add_of_nonneg_right (deviation_nn s g h)).trans (b.2.2 h p e)⟩
  · intro j
    have z := a.2.1.trans b.2.1.symm
    obtain ⟨t,ht,d⟩ := blend_hits s a.1.1 b.1.1 j
    exact ⟨_,⟨blend_profile a.1.1 b.1.1 ht,between_blend a.1.2 b.1.2 ht⟩,
      (blend_first s a.1.1 b.1.1 z t).trans a.2.1,d⟩

end Halo
