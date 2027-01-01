module

public import Modal.Local

/-!
A compatibility test using four experiments on the very same spatial step.
There is no smoothness, linearity or locality hypothesis on the proposed
two charge functions beyond single-valued dependence on each endpoint.
-/

@[expose] public section

noncomputable section
namespace Modal

/-- C and D are charge laws at the two spatial points, evaluated on an
angular factor. The coefficient k multiplies the entire turn source. -/
def trial (s : Sweep) (C D : ℂ → ℂ) (k : ℂ) (p : Phase) :=
  D p.new - C p.old + (s.axial p).div + (s.radial p).div - k * turn s.w p

theorem trial_value (s : Sweep) (hs : s.valid) (C D : ℂ → ℂ) (k : ℂ) (p : Phase) :
    trial s C D k p =
    (1 - k) * turn s.w p + (D p.new - s.w.b * p.new) - (C p.old - s.w.a * p.old) := by
  have h := unreflected_defect s p hs k
  unfold Sweep.residual balance delta at h
  rw [← h]
  unfold trial
  ring

theorem cross_difference (s : Sweep) (hs : s.valid) (C D : ℂ → ℂ) (k u v g : ℂ) :
    trial s C D k ⟨u,v,g⟩ + trial s C D k ⟨v,u,g⟩ -
    trial s C D k ⟨u,u,u⟩ - trial s C D k ⟨v,v,v⟩ =
      (1 - k) * s.w.diff * (u+v-2*g) := by
  simp only [trial_value _ hs, turn, Shape.diff]
  ring

def fourTests (s : Sweep) (C D : ℂ → ℂ) (k u v g : ℂ) : Prop :=
  trial s C D k ⟨u,v,g⟩ = 0 ∧ trial s C D k ⟨v,u,g⟩ = 0 ∧
  trial s C D k ⟨u,u,u⟩ = 0 ∧ trial s C D k ⟨v,v,v⟩ = 0

/-- Necessity and sufficiency for a shape-changing step and a genuine
geometric angular midpoint. The scalar must be common to the two turns.
Its value on either no-turn step has no effect. -/
theorem charge_exists_iff (s : Sweep) (hs : s.valid) (k u v g : ℂ)
    (hw : s.w.diff ≠ 0) (hg : u+v-2*g ≠ 0) :
    (∃ C D, fourTests s C D k u v g) ↔ k = 1 := by
  constructor
  · rintro ⟨C,D,h₁,h₂,h₃,h₄⟩
    have h := cross_difference s hs C D k u v g
    rw [h₁,h₂,h₃,h₄,add_zero,sub_zero,sub_zero] at h
    have h' := (mul_eq_zero.mp (mul_eq_zero.mp h.symm |>.resolve_right hg)).resolve_right hw
    exact (sub_eq_zero.mp h').symm
  · rintro rfl
    refine ⟨fun z => s.w.a * z, fun z => s.w.b * z, ?_⟩
    simp [fourTests, trial_value _ hs]

/-- With the grid coefficient, balancing all pairs fixes both endpoint
charge laws up to the very same additive constant. -/
theorem all_angles (s : Sweep) (hs : s.valid) (C D : ℂ → ℂ)
    (mid : ℂ → ℂ → ℂ) (P : ℂ → Prop) (witness : ℂ) (hw : P witness) :
    (∀ u v, P u → P v → trial s C D 1 ⟨u,v,mid u v⟩ = 0) ↔
    ∃ c, (∀ z, P z → C z = s.w.a * z + c) ∧ (∀ z, P z → D z = s.w.b * z + c) := by
  simp only [trial_value _ hs, sub_self, zero_mul, zero_add, sub_eq_zero]
  constructor
  · intro h
    refine ⟨C witness - s.w.a * witness, ?_, ?_⟩
    · intro z hz
      rw [← h witness witness hw hw, h z witness hz hw]
      ring
    · intro z hz
      rw [← h witness z hw hz]
      ring
  · rintro ⟨c,hc,hd⟩ u v hu hv
    rw [hc _ hu,hd _ hv]
    ring

end Modal
