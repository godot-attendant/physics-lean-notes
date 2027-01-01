module

public import Thermal.Optimal
public import Thermal.Exact
public import Mathlib.Data.Fintype.Sum

/-! Reindex two endpoint labels and all the interior labels. The left
and right endpoints are distinct as labels, including when their values
coincide. No assumption of a simple spectrum is made. -/

@[expose] public section

noncomputable section
namespace Thermal.Star

abbrev Label (ι : Type*) := Bool ⊕ ι

variable {ι : Type*} {f : Frame}

def levels (z : Interior ι f) (offset : ℝ) : Label ι → ℝ
  | .inl false => offset
  | .inl true => offset + f.L
  | .inr i => offset + z.x i

def values (r : Rates ι) : Label ι → ℝ
  | .inl false => r.u
  | .inl true => r.v
  | .inr i => r.p i

def unpack (p : Label ι → ℝ) : Rates ι :=
  ⟨p (.inl false),p (.inl true),fun i => p (.inr i)⟩

theorem repack (p : Label ι → ℝ) : values (unpack p) = p := by
  funext i
  rcases i with (_|_) | j <;> rfl

def PairFit {α : Type*} (d p : α → ℝ) (s e : ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∀ i j, i ≠ j → within e (p i+p j) (grouped s (d i) (d j))

theorem unscaled_iff (z : Interior ι f) (offset e : ℝ) (r : Rates ι) :
    PairFit (levels z offset) (values r) 1 e ↔ Fits z r e := by
  constructor
  · rintro ⟨hp,h⟩
    refine ⟨hp (.inl false),hp (.inl true),fun i => hp (.inr i),?_,?_,?_,?_⟩
    · have q := h (.inl false) (.inl true) (by simp)
      simpa [levels,values,grouped] using q
    · intro i
      have q := h (.inl false) (.inr i) (by simp)
      simpa [levels,values,grouped] using q
    · intro i
      have q := h (.inl true) (.inr i) (by simp)
      simpa [levels,values,grouped] using q
    · intro i j hne
      have q := h (.inr i) (.inr j) (by simpa)
      simpa [levels,values,grouped] using q
  · intro h
    constructor
    · rintro ((_ | _) | i)
      · exact h.u0
      · exact h.v0
      · exact h.p0 i
    · rintro ((_ | _) | i) ((_ | _) | j) hij <;>
        simp only [values, levels, grouped, one_mul] <;> try exact (hij rfl).elim
      · simpa using h.outer
      · simpa using h.left j
      · simpa [add_comm] using h.outer
      · simpa using h.right j
      · simpa [add_comm] using h.left i
      · simpa [add_comm, show (z.x i-f.L)^2 = (f.L-z.x i)^2 by ring] using h.right i
      · simpa using h.inner i j (by simpa using hij)

theorem unit_minimax (z : Interior ι f) (offset e : ℝ) :
    (∃ p, PairFit (levels z offset) p 1 e) ↔ f.optimum ≤ e := by
  rw [← minimax z e]
  constructor
  · rintro ⟨p,h⟩
    refine ⟨unpack p,(unscaled_iff _ offset _ _).mp ?_⟩
    rwa [repack]
  · rintro ⟨r,h⟩
    exact ⟨values r,(unscaled_iff _ _ _ _).mpr h⟩

theorem rescale {α : Type*} (d p : α → ℝ) (s e : ℝ) (hs : 0 < s) :
    PairFit d (fun i => s*p i) s e ↔ PairFit d p 1 (e/s) := by
  have h (i j : α) :
      within e (s*p i+s*p j) (grouped s (d i) (d j)) ↔
        within (e/s) (p i + p j) (grouped 1 (d i) (d j)) := by
    unfold within grouped
    rw [one_mul,← mul_add,← mul_sub,abs_mul,abs_of_pos hs,le_div_iff₀ hs,mul_comm s]
  unfold PairFit
  simp only [mul_nonneg_iff_of_pos_left hs,h]

theorem physical_minimax (z : Interior ι f) (offset s e : ℝ) (hs : 0 < s) :
    (∃ p, PairFit (levels z offset) p s e) ↔ s*f.optimum ≤ e := by
  rw [mul_comm s,← le_div_iff₀ hs,← unit_minimax z offset]
  constructor
  · rintro ⟨p,h⟩
    refine ⟨fun i => p i / s,(rescale _ _ _ _ hs).mp ?_⟩
    simpa only [mul_div_cancel₀ _ hs.ne'] using h
  · rintro ⟨p,h⟩
    exact ⟨_,(rescale _ _ _ _ hs).mpr h⟩

end Thermal.Star
