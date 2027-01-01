module

public import Excision.Clock

/-! Equivalence of two bounded-growth clocks for the spherical marginal surface. -/

@[expose] public section

noncomputable section
namespace Excision

variable {p : Limits} {R E T d t r s W y : ℝ} {n : ℕ}

def influx (g : ℝ) := g/(1+g)
def linked (F H : ℝ → ℝ) : Prop := ∀ t, F (t+H t) = H t

variable {H F : ℝ → ℝ} {g : ℝ}

theorem influx_range (h : 0 ≤ g) : 0 ≤ influx g ∧ influx g < 1 := by
  have a : 0 < 1+g := by linarith
  exact ⟨div_nonneg h a.le,(div_lt_iff₀ a).mpr (by linarith)⟩

theorem speed_conv (hg : 0 ≤ g) (x y : ℝ) :
    x ≤ influx g*(y+x) ↔ x ≤ g*y := by
  have a : 0 < 1+g := by linarith
  rw [influx,div_mul_eq_mul_div,le_div_iff₀ a]
  constructor <;> intro z <;> linarith

theorem physical_mass (h : Trend g H) :
    ∃ F : ℝ → ℝ, Trend (influx g) F ∧ linked F H := by
  let c := advanced_clock h
  refine ⟨fun x => H (undo c x),⟨(influx_range h.nonneg).1,fun _ => h.positive _,
    h.mono.comp (undo_mono c),?_⟩,?_⟩
  · intro x y l
    have a : undo c x + H (undo c x) = x := clock_back c _
    have b : undo c y + H (undo c y) = y := clock_back c _
    have u := h.rise _ _ (undo_mono c l)
    have z := (speed_conv h.nonneg (H (undo c y)-H (undo c x)) (undo c y-undo c x)).mpr u
    rw [show undo c y-undo c x + (H (undo c y)-H (undo c x)) = y-x by linarith] at z
    exact z
  · intro t
    exact congrArg H (back_clock c t)

theorem physical_horizon (hg : 0 ≤ g) (m : Trend (influx g) F) :
    ∃ H : ℝ → ℝ, Trend g H ∧ linked F H := by
  let c := slice_clock m (influx_range hg).2
  refine ⟨fun x => F (undo c x),⟨hg,fun _ => m.positive _,m.mono.comp (undo_mono c),?_⟩,?_⟩
  · intro x y l
    have a : undo c x - F (undo c x) = x := clock_back c _
    have b : undo c y - F (undo c y) = y := clock_back c _
    have u := m.rise _ _ (undo_mono c l)
    rw [show undo c y-undo c x = y-x + (F (undo c y)-F (undo c x)) by linarith] at u
    exact (speed_conv hg _ _).mp u
  · intro t
    have z : undo c t-F (undo c t) = t := clock_back c _
    exact congrArg F (show t+F (undo c t) = undo c t by linarith)

theorem root_unique (hg : 0 ≤ g) (m : Trend (influx g) F) (c : linked F H)
    (h : F (t+r) = r) : r = H t := by
  have h1 : slice F (t+r) = t := by rw [slice,h]; ring
  have h2 : slice F (t+H t) = t := by rw [slice,c t]; ring
  exact add_left_cancel ((clock_strict (slice_clock m (influx_range hg).2)).injective
    (h1.trans h2.symm))

theorem linked_unique (h : Trend g H) (m : linked F H) {B : ℝ → ℝ}
    (k : linked B H) : F = B := by
  funext v
  obtain ⟨t,rfl⟩ := clock_onto (advanced_clock h) v
  exact (m t).trans (k t).symm

theorem compatible_iff_mass (p : Limits) (R : ℝ) (H : ℝ → ℝ) :
    compatible p R H ↔
    H 0 = R ∧ ∃ F : ℝ → ℝ, Trend (influx p.rate) F ∧ linked F H := by
  refine ⟨fun h => ⟨h.2,physical_mass h.1⟩,?_⟩
  rintro ⟨h,F,m,u⟩
  obtain ⟨J,q,k⟩ := physical_horizon p.growing.le m
  have z : H = J := funext (fun t => root_unique p.growing.le m k (u t))
  exact ⟨z.symm ▸ q,h⟩

end Excision
