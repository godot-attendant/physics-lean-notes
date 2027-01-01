module

public import Thermal.Geometry

/-! An explicit optimizer on any collection of interior levels. -/

@[expose] public section

noncomputable section
namespace Thermal.Star

structure Caps (f : Frame) (e u v : ℝ) : Prop where
  en : 0 ≤ e
  un : 0 ≤ u
  vn : 0 ≤ v
  endpoints : u + v = f.L^2 - e
  u1 : u ≤ e + f.a^2
  v1 : v ≤ e + (f.L-f.b)^2
  u2 : u ≤ e/2 + f.L*f.a
  v2 : v ≤ e/2 + f.L*(f.L-f.b)
  cross : f.b*(f.L-f.a) ≤ 2*e

namespace Frame

variable (f : Frame)

def capL (e : ℝ) := min (e+f.a^2) (e/2 + f.L*f.a)
def capR (e : ℝ) := min (e+(f.L-f.b)^2) (e/2 + f.L*(f.L-f.b))

theorem combined (e : ℝ) (he : f.optimum ≤ e) :
    f.L^2 - e ≤ f.capL e + f.capR e := by
  obtain ⟨⟨ht,hq⟩,hL,hR⟩ := (f.optimum_le_iff e).mp he
  unfold tri at ht
  unfold quad at hq
  unfold tiltL at hL
  unfold tiltR at hR
  have h := mul_nonneg f.ha (sub_nonneg.mpr f.hb)
  unfold capL capR
  rw [← sub_le_iff_le_add]
  apply le_min <;> rw [sub_le_iff_le_add, ← sub_le_iff_le_add'] <;>
    apply le_min <;> linarith

def u (e : ℝ) := min (f.capL e) (f.L^2-e)
def v (e : ℝ) := f.L^2-e-f.u e

theorem choose : Caps f f.optimum (f.u f.optimum) (f.v f.optimum) := by
  let e := f.optimum
  have he : 0 ≤ e := f.optimum_nonneg
  have hs : 0 ≤ f.L^2-e := sub_nonneg.mpr f.optimum_upper
  have hL : 0 ≤ f.capL e := le_min (add_nonneg he (sq_nonneg _))
    (add_nonneg (by linarith) (mul_nonneg f.length_nonneg f.ha))
  have hR : 0 ≤ f.capR e := le_min (add_nonneg he (sq_nonneg _))
    (add_nonneg (by linarith) (mul_nonneg f.length_nonneg (sub_nonneg.mpr f.hb)))
  have hu : f.u e ≤ f.capL e := min_le_left _ _
  have hv : f.v e ≤ f.capR e := by
    rw [v, sub_le_comm, u]
    apply le_min
    · linarith only [f.combined e le_rfl]
    · linarith only [hR]
  have cross := ((f.optimum_le_iff e).mp le_rfl).1.2
  unfold quad at cross
  exact ⟨he,le_min hL hs,sub_nonneg.mpr (min_le_right _ _),by unfold v; ring,
    hu.trans (min_le_left _ _),hv.trans (min_le_left _ _),
    hu.trans (min_le_right _ _),hv.trans (min_le_right _ _),by linarith⟩

end Frame

/-- The smallest of three admissible upper bounds. -/
def allocate (L e u v x : ℝ) := min (e/2) (min (e+x^2-u) (e+(L-x)^2-v))

namespace Caps

variable {f : Frame} {e u v : ℝ} (c : Caps f e u v)
include c

theorem nonneg {x : ℝ} (hx : f.a ≤ x) (hy : x ≤ f.b) :
    0 ≤ allocate f.L e u v x := by
  unfold allocate
  refine le_min (by linarith [c.en]) (le_min ?_ ?_)
  · linarith only [c.u1, mul_nonneg (sub_nonneg.mpr hx)
      (add_nonneg (f.ha.trans hx) f.ha)]
  · linarith only [c.v1, mul_nonneg (sub_nonneg.mpr hy)
      (add_nonneg (sub_nonneg.mpr (hy.trans f.hb)) (sub_nonneg.mpr f.hb))]

theorem at_left {x : ℝ} (hx : f.a ≤ x) (hy : x ≤ f.b) :
    within e (u+allocate f.L e u v x) (x^2) := by
  rw [within_iff]
  have h₁ := mul_nonneg f.length_nonneg (sub_nonneg.mpr hy)
  have h₂ := mul_nonneg (f.ha.trans hx) (sub_nonneg.mpr (hy.trans f.hb))
  unfold allocate
  constructor
  · rw [← sub_le_iff_le_add']
    refine le_min ?_ (le_min ?_ ?_) <;>
      linarith only [c.endpoints,c.v2,c.en,h₁,h₂]
  · have h := (min_le_right (e/2) (min (e+x^2-u) (e+(f.L-x)^2-v))).trans (min_le_left _ _)
    linarith only [h]

theorem at_right {x : ℝ} (hx : f.a ≤ x) (hy : x ≤ f.b) :
    within e (v+allocate f.L e u v x) ((f.L-x)^2) := by
  rw [within_iff]
  have h₁ := mul_nonneg f.length_nonneg (sub_nonneg.mpr hx)
  have h₂ := mul_nonneg (f.ha.trans hx) (sub_nonneg.mpr (hy.trans f.hb))
  unfold allocate
  constructor
  · rw [← sub_le_iff_le_add']
    refine le_min ?_ (le_min ?_ ?_) <;>
      linarith only [c.endpoints,c.u2,c.en,h₁,h₂]
  · have h := (min_le_right (e/2) (min (e+x^2-u) (e+(f.L-x)^2-v))).trans (min_le_right _ _)
    linarith only [h]

end Caps
end Thermal.Star
