module

public import Halo.Compare

/-! Every second moment in a tracer interval is attained by an admissible density. -/

@[expose] public section

noncomputable section
namespace Halo

variable {L a b x y z u v M Q w t d : ℝ} {f h g W : ℝ → ℝ}

def blend (f g : ℝ → ℝ) (t x : ℝ) := (1-t)*f x+t*g x

theorem blend_profile (p : Profile L f) (q : Profile L g) (u : t ∈ unit) :
    Profile L (blend f g t) := by
  have l := u.1
  have j := sub_nonneg.mpr u.2
  refine ⟨p.valid,(continuousOn_const.mul p.continuous).add
    (continuousOn_const.mul q.continuous),by simp [blend,p.edge,q.edge],?_,?_,?_⟩
  · intro x hx
    unfold blend
    linarith only [mul_le_mul_of_nonneg_left (p.ceiling _ hx) j,
      mul_le_mul_of_nonneg_left (q.ceiling _ hx) l]
  · intro x hx y hy a
    exact add_le_add (mul_le_mul_of_nonneg_left (p.decreasing hx hy a) j)
      (mul_le_mul_of_nonneg_left (q.decreasing hx hy a) l)
  · intro x hx y hy a
    change x^2*blend f g t x ≤ y^2*blend f g t y
    unfold blend
    have h : x^2*f x ≤ y^2*f y := p.slope hx hy a
    have k : x^2*g x ≤ y^2*g y := q.slope hx hy a
    linarith only [mul_le_mul_of_nonneg_left h j,mul_le_mul_of_nonneg_left k l]

theorem blend_first (r : Response W) (p : Profile L f) (q : Profile L g)
    (z : first W f = first W g) (t : ℝ) : first W (blend f g t) = first W f := by
  unfold blend
  rw [first_add (f := fun x => (1-t)*f x) (g := fun x => t*g x) r
    (continuousOn_const.mul p.continuous) (continuousOn_const.mul q.continuous),
    first_scale,first_scale,z]
  ring

theorem blend_second (r : Response W) (p : Profile L f) (q : Profile L g) (t : ℝ) :
    second W (blend f g t) = (1-t)^2*second W f +
      (2*t*(1-t))*first W (fun x => f x*g x) + t^2*second W g := by
  let A := fun x => (1-t)^2*(f x)^2
  let B := fun x => (2*t*(1-t))*(f x*g x)
  let C := fun x => t^2*(g x)^2
  have a : ContinuousOn A unit := continuousOn_const.mul (p.continuous.pow 2)
  have b : ContinuousOn B unit := continuousOn_const.mul (p.continuous.mul q.continuous)
  have c : ContinuousOn C unit := continuousOn_const.mul (q.continuous.pow 2)
  have e : (fun x => (blend f g t x)^2) = fun x => A x+B x+C x := by
    funext x
    unfold blend A B C
    ring
  have d : ContinuousOn (fun x => A x+B x) unit := a.add b
  unfold second
  rw [e,first_add r d c,first_add r a b]
  unfold A B C
  rw [first_scale,first_scale,first_scale]

theorem blend_hits (r : Response W) (p : Profile L f) (q : Profile L g)
    (v : Q ∈ Set.Icc (second W f) (second W g)) :
    ∃ t ∈ unit, second W (blend f g t) = Q := by
  let F := fun t => second W (blend f g t)
  have c : ContinuousOn F unit := by
    have e : F = (fun t => (1-t)^2*second W f +
        (2*t*(1-t))*first W (fun x => f x*g x) + t^2*second W g) :=
      funext (blend_second r p q)
    rw [e]
    have u : ContinuousOn (fun x : ℝ => 1-x) unit := continuousOn_const.sub continuousOn_id
    exact (((u.pow 2).mul continuousOn_const).add
      (((continuousOn_const.mul continuousOn_id).mul u).mul continuousOn_const)).add
      ((continuousOn_id.pow 2).mul continuousOn_const)
  have a : F 0 = second W f := by simp [F,blend_second r p q]
  have b : F 1 = second W g := by simp [F,blend_second r p q]
  obtain ⟨t,ht,d⟩ := intermediate_value_Icc zero_le_one c
    (show Q ∈ Set.Icc (F 0) (F 1) by rwa [a,b])
  exact ⟨t,ht,d⟩

theorem fill_interval (r : Response W) (p : Profile L f) (q : Profile L g)
    (z : first W f = first W g) (v : Q ∈ Set.Icc (second W f) (second W g)) :
    ∃ h, Profile L h ∧ first W h = first W f ∧ second W h = Q := by
  obtain ⟨t,ht,d⟩ := blend_hits r p q v
  exact ⟨_,blend_profile p q ht,blend_first r p q z t,d⟩

end Halo
