module

public import Halo.Domain

/-! A concentrated envelope at each mass and a sharp upper bound with remainder. -/

@[expose] public section

noncomputable section
namespace Halo

variable {L a b x y z u v M Q w t d : ℝ} {f h g W : ℝ → ℝ}

theorem dense_data (l : 1 ≤ L) (z : 0 < b) (h : b ≤ 1) :
    Profile L (dense L b) ∧ mass (dense L b) = 1+2*(1-1/L)*b^3 ∧
    light (dense L b) = maxLight L (mass (dense L b)) := by
  have s := concentrated_scale l z h
  have k := (cap_positive l).ne'
  obtain ⟨u,v⟩ := concentrated_formula s (mul_div_cancel₀ b k)
  unfold dense
  refine ⟨shelf_profile s,u,?_⟩
  rw [maxLight,u,v]
  field_simp
  ring

theorem dense_match (q : Allowed L M) (m : 1 < M) :
    ∃ b, 0 < b ∧ b ≤ 1 ∧ mass (dense L b) = M := by
  let h := fun b : ℝ => 1+2*(1-1/L)*b^3
  have c : ContinuousOn h unit :=
    continuousOn_const.add (continuousOn_const.mul (continuousOn_id.pow 3))
  have a : h 0 = 1 := by simp [h]
  have k : h 1 = maxMass L := by unfold h maxMass; ring
  have r : M ∈ Set.Icc (h 0) (h 1) := ⟨a.trans_le m.le,q.2.2.trans_eq k.symm⟩
  obtain ⟨b,hb,e⟩ := intermediate_value_Icc zero_le_one c r
  have z := lt_of_le_of_ne hb.1 (fun bad => m.ne (a.symm.trans (bad ▸ e)))
  exact ⟨b,z,hb.2,(dense_data q.1 z hb.2).2.1.trans e⟩

theorem unit_mass (p : Profile L f) (e : mass f = 1) :
    light f + deviation shell (fun _ => 1) f ≤ 1 := by
  have l : mass (fun _ => 1) = mass f := flat_formula.1.trans e.symm
  have k := compared (t := L^2) (f := fun _ => 1) volume_response
    continuousOn_const p.continuous l (fun x hx =>
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (p.floor hx))
        (sub_nonpos.mpr (p.ceiling x hx)))
  exact k.trans_eq flat_formula.2

theorem upper_bound (p : Profile L f) :
    ∃ g, Profile L g ∧ mass g = mass f ∧ light g = maxLight L (mass f) ∧
      light f + deviation shell g f ≤ light g := by
  have q := mass_domain p
  rcases q.2.1.eq_or_lt with j|j
  · exact ⟨_,flat p.valid,flat_formula.1.trans j,
      by rw [flat_formula.2,maxLight,← j]; ring,
      (unit_mass p j.symm).trans_eq flat_formula.2.symm⟩
  obtain ⟨b,z,h,m⟩ := dense_match q j
  obtain ⟨g,_,y⟩ := dense_data q.1 z h
  exact ⟨_,g,m,by rw [y,m],high_stable volume_response p
    (concentrated_scale q.1 z h) (mul_div_cancel₀ _ p.pos.ne') m.symm⟩

theorem light_bounds (p : Profile L f) :
    minLight (mass f) ≤ light f ∧ light f ≤ maxLight L (mass f) := by
  obtain ⟨g,_,_,e,h⟩ := upper_bound p
  exact ⟨(le_add_of_nonneg_right (deviation_nn volume_response _ _)).trans (lower_bound p),
    ((le_add_of_nonneg_right (deviation_nn volume_response g f)).trans h).trans_eq e⟩

end Halo
