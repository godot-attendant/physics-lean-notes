module

public import Halo.Parameters
public import Halo.Blend

/-! Sharp range at fixed detector-weighted decay signal, even for vanishing responses. -/

@[expose] public section

noncomputable section
namespace Halo

variable {L a b x y z u v M Q w t d : ℝ} {f h g W : ℝ → ℝ}

def Feasible (W : ℝ → ℝ) (L M : ℝ) : Prop :=
  first W (fun _ => 1) ≤ M ∧ M ≤ first W (dense L 1)

theorem broad_solution (r : Response W) (l : 1 ≤ L) (j : Feasible (radial W) L M) :
    ∃ a, Scales L 1 a ∧ first (radial W) (shelf 1 a) = M := by
  obtain ⟨u,v⟩ := broad_end W l
  have c := broad_cont (u := 1) (v := L^2) r
  obtain ⟨k,h,e⟩ := intermediate_value_Icc (cap_at_least l) c
    (show M ∈ Set.Icc (first W (broadCap 1)) (first W (broadCap (L^2))) from
      ⟨u.trans_le j.1,j.2.trans_eq v.symm⟩)
  obtain ⟨a,s,q⟩ := scale_k l h
  refine ⟨a,s,?_⟩
  rw [move_shell,← first_congr (broad_match s q)]
  exact e

theorem narrow_solution (r : Response W) (l : 1 ≤ L) (j : Feasible (radial W) L M)
    (m : first (radial W) (fun _ => 1) < M) :
    ∃ b, 0 < b ∧ b ≤ 1 ∧ first (radial W) (dense L b) = M := by
  obtain ⟨u,v⟩ := narrow_end W l
  obtain ⟨z,h,e⟩ := intermediate_value_Icc zero_le_one (narrow_cont r L)
    (show M ∈ Set.Icc (first W (narrowCap L 0)) (first W (narrowCap L 1)) from
      ⟨u.trans_le j.1,j.2.trans_eq v.symm⟩)
  have z0 := lt_of_le_of_ne h.1 (fun bad => m.ne (u.symm.trans (bad ▸ e)))
  have a := Real.sqrt_pos.mpr z0
  have b : Real.sqrt z ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using h.2⟩
  have p := concentrated_scale l a b
  refine ⟨_,a,b,?_⟩
  rw [move_shell,dense,← first_congr (narrow_match p (mul_div_cancel₀ _ (cap_positive l).ne')),
    Real.sq_sqrt h.1]
  exact e

def HighForm (L : ℝ) (g : ℝ → ℝ) : Prop :=
  g = (fun _ => 1) ∨ ∃ b, 0 < b ∧ b ≤ 1 ∧ g = dense L b

def Upper (W : ℝ → ℝ) (L M : ℝ) (g : ℝ → ℝ) : Prop :=
  Profile L g ∧ first W g = M ∧ ∀ f, Profile L f → first W f = M →
    second W f + deviation W g f ≤ second W g

theorem upper_solution (r : Response W) (l : 1 ≤ L) (j : Feasible (radial W) L M) :
    ∃ g, HighForm L g ∧ Upper (radial W) L M g := by
  rcases j.1.eq_or_lt with c|c
  · refine ⟨_,Or.inl rfl,flat l,c,?_⟩
    intro f p m
    exact compared (t := L^2) (radial_response r) continuousOn_const p.continuous
      (c.trans m.symm) (fun x hx =>
        mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (p.floor hx))
          (sub_nonpos.mpr (p.ceiling x hx)))
  obtain ⟨b,z,w,d⟩ := narrow_solution r l j c
  have s := concentrated_scale l z w
  exact ⟨_,Or.inr ⟨_,z,w,rfl⟩,shelf_profile s,d,fun _ p e =>
    high_stable (radial_response r) p s (mul_div_cancel₀ _ p.pos.ne') (e.trans d.symm)⟩

def Lower (W : ℝ → ℝ) (L M : ℝ) (g : ℝ → ℝ) : Prop :=
  Profile L g ∧ first W g = M ∧ ∀ f, Profile L f → first W f = M →
    second W g + deviation W f g ≤ second W f

theorem weighted_envelopes (r : Response W) (l : 1 ≤ L) (j : Feasible (radial W) L M) :
    ∃ f g, (∃ a, Scales L 1 a ∧ f = shelf 1 a) ∧ HighForm L g ∧
      Lower (radial W) L M f ∧ Upper (radial W) L M g := by
  obtain ⟨a,s,d⟩ := broad_solution r l j
  obtain ⟨g,h,u⟩ := upper_solution r l j
  exact ⟨_,g,⟨a,s,rfl⟩,h,⟨shelf_profile s,d,fun _ p e =>
    low_stable (radial_response r) p s (e.trans d.symm)⟩,u⟩

theorem tracer_region (r : Response W) (a : Lower W L M f) (b : Upper W L M g) :
    (∃ h, Profile L h ∧ first W h = M ∧ second W h = Q) ↔
      Q ∈ Set.Icc (second W f) (second W g) := by
  constructor
  · rintro ⟨h,p,e,rfl⟩
    exact ⟨(le_add_of_nonneg_right (deviation_nn r h f)).trans (a.2.2 h p e),
      (le_add_of_nonneg_right (deviation_nn r g h)).trans (b.2.2 h p e)⟩
  · intro v
    obtain ⟨h,p,e,d⟩ := fill_interval r a.1 b.1 (a.2.1.trans b.2.1.symm) v
    exact ⟨h,p,e.trans a.2.1,d⟩

theorem tracer_domain (r : Response W) (l : 1 ≤ L) :
    (∃ h, Profile L h ∧ first (radial W) h = M) ↔ Feasible (radial W) L M := by
  constructor
  · rintro ⟨h,p,rfl⟩
    exact weighted_limits (radial_response r) p
  · intro j
    obtain ⟨a,s,d⟩ := broad_solution r l j
    exact ⟨_,shelf_profile s,d⟩

end Halo
