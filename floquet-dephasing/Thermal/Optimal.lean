module

public import Thermal.Allocation

/-! Uniform approximation on every off-diagonal pair. -/

@[expose] public section

noncomputable section
namespace Thermal.Star

theorem min3 (t a b c d f g : ℝ)
    (h₁ : t ≤ a+d) (h₂ : t ≤ a+f) (h₃ : t ≤ a+g)
    (h₄ : t ≤ b+d) (h₅ : t ≤ b+f) (h₆ : t ≤ b+g)
    (h₇ : t ≤ c+d) (h₈ : t ≤ c+f) (h₉ : t ≤ c+g) :
    t ≤ min a (min b c) + min d (min f g) := by
  rw [← sub_le_iff_le_add, le_min_iff, le_min_iff]
  simp only [sub_le_iff_le_add]
  refine ⟨?_,?_,?_⟩ <;> rw [← sub_le_iff_le_add', le_min_iff, le_min_iff] <;>
    simp only [sub_le_iff_le_add'] <;> exact ⟨by assumption,by assumption,by assumption⟩

theorem cap_mixed (L x y u e : ℝ) (hy : 0 ≤ y) (hL : y ≤ L)
    (hu : u ≤ e/2 + L*x) (h : x*(L-y) ≤ 2*e) (k : y*(L-x) ≤ 2*e) :
    (x-y)^2-e ≤ (e+x^2-u) + e/2 := by
  rcases le_total x y with hxy | hxy
  · linarith only [hu,k,mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hL)]
  · linarith only [hu,h,mul_nonneg hy (sub_nonneg.mpr hxy)]

namespace Caps
variable {f : Frame} {e u v : ℝ} (c : Caps f e u v)
include c

theorem crossed {x y : ℝ} (hx : x ≤ f.b) (hy : f.a ≤ y) (hy' : y ≤ f.L) :
    x*(f.L-y) ≤ 2*e :=
  (mul_le_mul hx (sub_le_sub_left hy _) (sub_nonneg.mpr hy') f.b_nonneg).trans c.cross

theorem pair_bound {x y : ℝ} (hxa : f.a ≤ x) (hxb : x ≤ f.b)
    (hya : f.a ≤ y) (hyb : y ≤ f.b) :
    within e (allocate f.L e u v x + allocate f.L e u v y) ((x-y)^2) := by
  have hx := f.ha.trans hxa
  have hy := f.ha.trans hya
  have hL := hxb.trans f.hb
  have hR := hyb.trans f.hb
  have h := c.crossed hxb hya hR
  have k := c.crossed hyb hxa hL
  have hu : u ≤ e/2 + f.L*x :=
    c.u2.trans (add_le_add_right (mul_le_mul_of_nonneg_left hxa f.length_nonneg) _)
  have hu' : u ≤ e/2 + f.L*y :=
    c.u2.trans (add_le_add_right (mul_le_mul_of_nonneg_left hya f.length_nonneg) _)
  have hv : v ≤ e/2 + f.L*(f.L-x) :=
    c.v2.trans (add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_left hxb _) f.length_nonneg) _)
  have hv' : v ≤ e/2 + f.L*(f.L-y) :=
    c.v2.trans (add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_left hyb _) f.length_nonneg) _)
  have hxy : (x-y)^2 ≤ 2*e := by
    rcases le_total x y with hxy | hxy
    · have hh := mul_le_mul (show y-x ≤ y by linarith) (show y-x ≤ f.L-x by linarith)
        (sub_nonneg.mpr hxy) hy
      linarith only [hh,k]
    · have hh := mul_le_mul (show x-y ≤ x by linarith) (show x-y ≤ f.L-y by linarith)
        (sub_nonneg.mpr hxy) hx
      linarith only [hh,h]
  have vp := cap_mixed f.L (f.L-x) (f.L-y) v e (sub_nonneg.mpr hR)
    (by linarith) hv (by linarith only [k]) (by linarith only [h])
  have vq := cap_mixed f.L (f.L-y) (f.L-x) v e (sub_nonneg.mpr hL)
    (by linarith) hv' (by linarith only [h]) (by linarith only [k])
  rw [within_iff]
  unfold allocate
  constructor
  · apply min3
    · linarith only [hxy]
    · linarith only [cap_mixed _ _ _ _ _ hx hL hu' k h]
    · linarith only [vq]
    · exact cap_mixed _ _ _ _ _ hy hR hu h k
    · have ha : f.a^2 ≤ x*y := by
        rw [pow_two]
        exact mul_le_mul hxa hya f.ha hx
      linarith only [c.en,c.u1,ha]
    · linarith only [c.endpoints,k]
    · linarith only [vp]
    · linarith only [c.endpoints,h]
    · have hb : (f.L-f.b)^2 ≤ (f.L-x)*(f.L-y) := by
        rw [pow_two]
        exact mul_le_mul (sub_le_sub_left hxb _) (sub_le_sub_left hyb _)
          (sub_nonneg.mpr f.hb) (sub_nonneg.mpr hL)
      linarith only [c.en,c.v1,hb]
  · apply le_trans (add_le_add (min_le_left _ _) (min_le_left _ _))
    linarith only [sq_nonneg (x-y)]

end Caps

variable {ι : Type*} {f : Frame}

def optimalRates (z : Interior ι f) : Rates ι :=
  let e := f.optimum
  ⟨f.u e, f.v e, fun i => allocate f.L e (f.u e) (f.v e) (z.x i)⟩

theorem attains (z : Interior ι f) : Fits z (optimalRates z) f.optimum := by
  have c := f.choose
  refine ⟨c.un,c.vn,fun i => c.nonneg (z.inside i).1 (z.inside i).2,?_,
          fun i => c.at_left (z.inside i).1 (z.inside i).2,
          fun i => c.at_right (z.inside i).1 (z.inside i).2,?_⟩
  · rw [within_iff]
    dsimp only [optimalRates]
    rw [c.endpoints]
    exact ⟨le_rfl, by linarith [c.en]⟩
  · exact fun i j _ => c.pair_bound (z.inside i).1 (z.inside i).2
      (z.inside j).1 (z.inside j).2

theorem minimax (z : Interior ι f) (e : ℝ) :
    (∃ r, Fits z r e) ↔ f.optimum ≤ e := by
  constructor
  · rintro ⟨r,h⟩
    exact necessary z r e h
  · intro he
    have w := attains z
    exact ⟨_,w.u0,w.v0,w.p0,le_trans w.outer he,
      fun i => le_trans (w.left i) he,fun i => le_trans (w.right i) he,
      fun i j h => le_trans (w.inner i j h) he⟩

theorem exact_iff (z : Interior ι f) :
    (∃ r, Fits z r 0) ↔ f.b = 0 ∨ f.a = f.L := by
  rw [minimax, ← f.optimum_zero_iff]
  exact ⟨fun h => le_antisymm h f.optimum_nonneg, Eq.le⟩

end Thermal.Star
