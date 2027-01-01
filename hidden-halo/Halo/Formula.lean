module

public import Halo.Integrate

/-! Closed expressions for arbitrary transition radii and their saturated subclasses. -/

@[expose] public section

noncomputable section
namespace Halo

variable {L a b x y z u v M Q w t d : ℝ} {f h g W : ℝ → ℝ}

theorem shelf_mass (p : Scales L b a) :
    mass (shelf b a) = 1+2*b^3-2*a*b^2 := by
  have i : part (shelf b a) 0 a = b^2/a^2 * (a^3-0^3) :=
    (part_congr p.core.le (g := fun _ => b^2/a^2) (fun _ h => plateau p h.2)).trans
      (constant_part _ _ _)
  have j : part (shelf b a) b 1 = 1*(1^3-b^3) :=
    (part_congr p.outer (g := fun _ => 1) (fun _ h => outer_part p h.1)).trans
      (constant_part _ _ _)
  have z := p.core
  unfold mass
  rw [three_parts (shelf_profile p).continuous z.le p.order p.outer,i,j,wing_mass p]
  field_simp
  ring

theorem shelf_light (p : Scales L b a) :
    light (shelf b a) = 1-4*b^3+4*b^4/a := by
  have i : part (fun x => (shelf b a x)^2) 0 a = (b^2/a^2)^2*(a^3-0^3) :=
    (part_congr p.core.le (f := fun x => (shelf b a x)^2) (g := fun _ => (b^2/a^2)^2)
      (fun _ h => congrArg (· ^ (2:ℕ)) (plateau p h.2))).trans (constant_part _ _ _)
  have j : part (fun x => (shelf b a x)^2) b 1 = 1^2*(1^3-b^3) :=
    (part_congr p.outer (f := fun x => (shelf b a x)^2) (g := fun _ => 1^2)
      (fun _ h => congrArg (· ^ (2:ℕ)) (outer_part p h.1))).trans (constant_part _ _ _)
  have z := p.core
  have b0 := p.positive
  have c : ContinuousOn (fun x => (shelf b a x)^2) unit := (shelf_profile p).continuous.pow 2
  rw [light,second,three_parts c z.le p.order p.outer,i,j,wing_light p]
  field_simp
  ring

theorem diffuse_formula (p : Scales L 1 a) :
    mass (shelf 1 a) = 3-2*a ∧ light (shelf 1 a) = 4/a-3 := by
  rw [shelf_mass p,shelf_light p]
  constructor <;> ring

theorem concentrated_formula (p : Scales L b a) (h : L*a = b) :
    mass (shelf b a) = 1+2*(1-1/L)*b^3 ∧ light (shelf b a) = 1+4*(L-1)*b^3 := by
  rw [shelf_mass p,shelf_light p,← h]
  have z := p.core
  have u := cap_positive p.valid
  constructor <;> field_simp <;> ring

theorem flat_formula : mass (fun _ => 1) = 1 ∧ light (fun _ => 1) = 1 := by
  have u : mass (fun _ => 1) = 1 := by
    change part (fun _ => 1) 0 1 = 1
    rw [constant_part]
    norm_num
  exact ⟨u,by simpa [light,second,mass] using u⟩

end Halo
