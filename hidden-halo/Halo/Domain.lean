module

public import Halo.Formula
public import Halo.Compare

/-! The exact mass domain, including constant density and saturation. -/

@[expose] public section

noncomputable section
namespace Halo

variable {L a b x y z u v M Q w t d : ℝ} {f h g W : ℝ → ℝ}

def maxMass (L : ℝ) := 3-2/L
def minLight (M : ℝ) := (3*M-1)/(3-M)
def maxLight (L M : ℝ) := 1+2*L*(M-1)
def diffuse (M : ℝ) := shelf 1 ((3-M)/2)
def dense (L b : ℝ) := shelf b (b/L)
def Allowed (L M : ℝ) : Prop := 1 ≤ L ∧ 1 ≤ M ∧ M ≤ maxMass L

theorem concentrated_scale (l : 1 ≤ L) (z : 0 < b) (h : b ≤ 1) :
    Scales L b (b/L) := by
  have v := cap_positive l
  exact ⟨l,div_pos z v,div_le_self z.le l,h,(mul_div_cancel₀ b v.ne').symm.le⟩

theorem maximal_profile (l : 1 ≤ L) (p : Profile L f) (x : ℝ) (hx : x ∈ unit) :
    f x ≤ dense L 1 x := by
  have s := concentrated_scale l zero_lt_one le_rfl
  exact upper_left p s (mul_div_cancel₀ _ p.pos.ne') hx (by simpa using p.radial hx)

theorem mass_domain (p : Profile L f) : Allowed L (mass f) := by
  have s := concentrated_scale p.valid zero_lt_one le_rfl
  have m : mass (dense L 1) = maxMass L := by
    rw [dense,(diffuse_formula s).1,maxMass]
    ring
  refine ⟨p.valid,?_,?_⟩
  · have b := first_mono volume_response continuousOn_const p.continuous
      (fun _ hx => p.floor hx)
    exact flat_formula.1.symm.trans_le b
  · exact (first_mono volume_response p.continuous (shelf_profile s).continuous
      (maximal_profile p.valid p)).trans_eq m

theorem below_three (q : Allowed L M) : M < 3 :=
  q.2.2.trans_lt (sub_lt_self 3 (div_pos (by norm_num) (cap_positive q.1)))

theorem diffuse_scale (q : Allowed L M) : Scales L 1 ((3-M)/2) := by
  refine ⟨q.1,by linarith only [below_three q],by linarith only [q.2.1],le_rfl,?_⟩
  have a := q.2.2
  unfold maxMass at a
  have v := cap_positive q.1
  have h : 2/L ≤ 3-M := by linarith
  linarith only [(div_le_iff₀ v).mp h]

theorem diffuse_data (q : Allowed L M) :
    Profile L (diffuse M) ∧ mass (diffuse M) = M ∧ light (diffuse M) = minLight M := by
  obtain ⟨a,b⟩ := diffuse_formula (diffuse_scale q)
  have z : 0 < 3-M := sub_pos.mpr (below_three q)
  unfold diffuse
  refine ⟨shelf_profile (diffuse_scale q),by linarith only [a],?_⟩
  rw [b,minLight]
  field_simp
  ring

theorem allowed_iff : (∃ f, Profile L f ∧ mass f = M) ↔ Allowed L M := by
  constructor
  · rintro ⟨f,p,rfl⟩
    exact mass_domain p
  · intro q
    exact ⟨_,(diffuse_data q).1,(diffuse_data q).2.1⟩

theorem lower_bound (p : Profile L f) :
    minLight (mass f) + deviation shell f (diffuse (mass f)) ≤ light f := by
  have u := mass_domain p
  obtain ⟨_,a,b⟩ := diffuse_data u
  rw [← b]
  exact low_stable volume_response p (diffuse_scale u) a.symm

end Halo
