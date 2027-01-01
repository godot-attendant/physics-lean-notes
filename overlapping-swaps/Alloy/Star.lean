module

public import Alloy.Query

/-! Query bounds on arbitrary nonempty sets of compatible rows. -/

@[expose] public section

noncomputable section
namespace Alloy

variable {a b c d x y z w u v h r s t f g p q l j k m n A B C D L H U V W : ℝ}

variable {S : Set ℝ}

theorem price_iff (hne : S.Nonempty) (hv : ∀ t ∈ S, allowed 1 u v t) :
    (∃ z, Nonnegative z ∧ 1-z.total ≤ h ∧ ∀ t ∈ S, Below z (row 1 u v t)) ↔
    ∀ x ∈ S, ∀ y ∈ S, 2*(y-x) ≤ h := by
  constructor
  · rintro ⟨z,_,b,k⟩ x hx y hy
    exact (query_lower (k x hx) (k y hy)).trans b
  intro k
  have lo : BddBelow S := ⟨_,fun t ht => (hv t ht).1⟩
  have hi : BddAbove S := ⟨_,fun t ht => (hv t ht).2⟩
  obtain ⟨z,hz⟩ := hne
  have hne : S.Nonempty := ⟨z,hz⟩
  have ord := (csInf_le lo hz).trans (le_csSup hi hz)
  have left := le_csInf hne (fun t ht => (hv t ht).1)
  have right := csSup_le hne (fun t ht => (hv t ht).2)
  have base : allowed 1 u v (sInf S) := ⟨left,ord.trans right⟩
  have top : allowed 1 u v (sSup S) := ⟨left.trans ord,right⟩
  have lim : sSup S ≤ sInf S + h/2 := by
    apply csSup_le hne
    intro y hy
    have b : y-h/2 ≤ sInf S := le_csInf hne fun x hx => by linarith only [k x hx y hy]
    linarith only [b]
  exact ⟨shared u v (sInf S) (sSup S),shared_valid base top,
    by rw [common_mass];linarith only [lim],
    fun t ht => below_row u v (csInf_le lo ht) (le_csSup hi ht)⟩

theorem normalization (ha : 0 < a) (h : allowed a u v t) :
    allowed 1 (u/a) (v/a) (t/a) := by
  simp only [allowed,max_le_iff,le_min_iff] at h ⊢
  exact ⟨⟨div_nonneg h.1.1 ha.le, by
    rw [←add_div,div_sub_one ha.ne',div_le_div_iff_of_pos_right ha]
    exact h.1.2⟩,div_le_div_of_nonneg_right h.2.1 ha.le,
    div_le_div_of_nonneg_right h.2.2 ha.le⟩

theorem price_scale (ha : 0 < a) : 2*(y/a-x/a) ≤ h ↔ 2*(y-x) ≤ h*a := by
  rw [←sub_div,←mul_div_assoc,div_le_iff₀ ha]

end Alloy
