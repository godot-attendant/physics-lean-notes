module

public import Halo.Dense

/-! Exact joint attainable region, including zero mass excess. -/

@[expose] public section

noncomputable section
namespace Halo

variable {L a b x y z u v M Q w t d : ℝ} {f h g W : ℝ → ℝ}

theorem Profile.weaken (p : Profile a f) (h : a ≤ L) : Profile L f :=
  { p with
    valid := p.valid.trans h
    ceiling := fun x hx => (p.ceiling x hx).trans (pow_le_pow_left₀ p.pos.le h 2)}

theorem low_iff (q : Allowed L M) : minLight M ≤ Q ↔ 3*M-1 ≤ Q*(3-M) :=
  div_le_iff₀ (sub_pos.mpr (below_three q))

theorem effective_cap (q : Allowed L M) (m : 1 < M) (e : minLight M ≤ Q)
    (h : Q ≤ maxLight L M) :
    ∃ a, a ≤ L ∧ Allowed a M ∧ maxLight a M = Q := by
  let a := (Q-1)/(2*(M-1))
  have p : 0 < 2*(M-1) := by linarith
  have j : a ≤ L := (div_le_iff₀ p).mpr (by unfold maxLight at h; linarith)
  have u : a*(2*(M-1)) = Q-1 := div_mul_cancel₀ _ p.ne'
  have k : 2 ≤ (3-M)*a := by
    apply le_of_mul_le_mul_right _ p
    rw [mul_assoc (3-M),u]
    linarith only [(low_iff q).mp e]
  have z : 1 ≤ a := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr (below_three q))
    linarith only [m,k]
  have b : 2/a ≤ 3-M := (div_le_iff₀ (cap_positive z)).mpr k
  exact ⟨a,j,⟨z,q.2.1,by unfold maxMass; linarith only [b]⟩,by unfold maxLight; linarith only [u]⟩

theorem realizable (q : Allowed L M) (e : minLight M ≤ Q)
    (h : Q ≤ maxLight L M) : ∃ f, Profile L f ∧ mass f = M ∧ light f = Q := by
  rcases q.2.1.eq_or_lt with j|j
  · subst M
    norm_num [minLight,maxLight] at e h
    exact ⟨_,flat q.1,flat_formula.1,flat_formula.2.trans (by linarith)⟩
  obtain ⟨a,ha,v,k⟩ := effective_cap q j e h
  obtain ⟨b,z,x,m⟩ := dense_match v j
  obtain ⟨g,_,y⟩ := dense_data v.1 z x
  exact ⟨_,g.weaken ha,m,by rw [y,m,k]⟩

theorem exact_region :
    (∃ f, Profile L f ∧ mass f = M ∧ light f = Q) ↔
      Allowed L M ∧ minLight M ≤ Q ∧ Q ≤ maxLight L M := by
  constructor
  · rintro ⟨f,p,rfl,rfl⟩
    exact ⟨mass_domain p,light_bounds p⟩
  · rintro ⟨q,e,h⟩
    exact realizable q e h

theorem min_le_max (q : Allowed L M) : minLight M ≤ maxLight L M := by
  obtain ⟨p,a,b⟩ := diffuse_data q
  rw [← b]
  exact (light_bounds p).2.trans_eq (by rw [a])

theorem saturated (l : 1 ≤ L) : minLight (maxMass L) = 4*L-3 ∧
    maxLight L (maxMass L) = 4*L-3 := by
  have h := cap_positive l
  unfold minLight maxLight maxMass
  constructor <;> field_simp <;> ring

theorem no_finite_limit (m : 1 < M) (k : M < 3) (Q : ℝ) :
    ∃ L f, Profile L f ∧ mass f = M ∧ Q < light f := by
  let L := max (max (1:ℝ) (2/(3-M))) (Q/(2*(M-1)))
  have l : 1 ≤ L := le_max_of_le_left (le_max_left _ _)
  have j : 2/(3-M) ≤ L := le_max_of_le_left (le_max_right _ _)
  have r : Q/(2*(M-1)) ≤ L := le_max_right _ _
  have u : 2/L ≤ 3-M := (div_le_iff₀ (cap_positive l)).mpr
    (by rw [mul_comm]; exact (div_le_iff₀ (sub_pos.mpr k)).mp j)
  have q : Allowed L M := ⟨l,m.le,by unfold maxMass; linarith only [u]⟩
  obtain ⟨f,p,d,v⟩ := realizable q (min_le_max q) le_rfl
  refine ⟨L,f,p,d,?_⟩
  rw [v,maxLight]
  linarith only [(div_le_iff₀ (by linarith only [m] : 0 < 2*(M-1))).mp r]

end Halo
