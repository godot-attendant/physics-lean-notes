module

public import Impulse.Restart
public import Impulse.Criteria
public import Impulse.Sharp

/-! Exact spectral tests, restricting necessity to matrices with two fixed gains
and to restarts with an empty force cache. -/

@[expose] public section

noncomputable section
namespace Impulse.Principal

open Resistance Orbit Contrast
variable {n r a b w : ℝ}

theorem exact_band {X Y : ℕ → Plane} (h : Uses n r a (b^2) X Y) (ha : b^2 < a^2) :
    ∀ k, Band a b (sample r (X k) (Y k)) (Y (k+1)) := by
  obtain ⟨_,f,hf,hd⟩ := h
  intro k
  rw [hd k]
  exact sector (hf k) le_rfl ha _

theorem cold_adverse (h : Active n r a w) (ha : b^2 < a^2)
    (he : radiusSq n r a w < b^2) :
    ∃ X Y, Uses n r a (b^2) X Y ∧ Y 0 = 0 ∧ Unbounded X := by
  obtain ⟨R,hR,X,Y,hm,hx⟩ := unstable h ha he
  apply cold_growth hm ha
  intro L
  have hn := h.hn
  have hp := zero_lt_one.trans hR
  obtain ⟨k,hk⟩ := divergence hR (by positivity : 0 < n^2*R) L
  exact ⟨k,by rwa [hx]⟩

theorem bounded_cold_iff (h : Active n r a w) (ha : b^2 < a^2) :
    (∀ X Y, Uses n r a (b^2) X Y → Y 0 = 0 → ∃ L, ∀ k, Q (X k) ≤ L)
      ↔ b^2 ≤ radiusSq n r a w := by
  constructor
  · intro hs
    by_contra! he
    obtain ⟨X,Y,hm,hy,hu⟩ := cold_adverse h ha he
    obtain ⟨L,hL⟩ := hs X Y hm hy
    obtain ⟨j,hj⟩ := hu L
    exact (hL j).not_gt hj
  intro he X Y hm _
  exact (bounded_iff h ha).mpr he 2 X Y hm.1 (exact_band hm ha)

theorem decay_cold_iff (h : Active n r a w) (ha : b^2 < a^2) :
    (∀ X Y, Uses n r a (b^2) X Y → Y 0 = 0 →
      ∀ ε : ℝ, 0 < ε → ∃ j, ∀ k, j ≤ k → Q (X k) < ε)
      ↔ b^2 < radiusSq n r a w := by
  constructor
  · intro hs
    by_contra! he
    rcases he.eq_or_lt with he|he
    · obtain ⟨X,Y,hm,hx⟩ := neutral h ha he
      have hu : Persists X :=
        ⟨n^2,sq_pos_of_pos h.hn,fun j => ⟨j,le_rfl,(hx j).ge⟩⟩
      obtain ⟨U,V,hp,hv,ε,hε,hu'⟩ := cold_persistent hm ha hu
      obtain ⟨j,hj⟩ := hs U V hp hv ε hε
      obtain ⟨k,hk,hl⟩ := hu' j
      exact hl.not_gt (hj k hk)
    obtain ⟨U,V,hp,hv,hu⟩ := cold_adverse h ha he
    obtain ⟨j,hj⟩ := hs U V hp hv 1 zero_lt_one
    let S := Finset.range (j+1)
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image S (fun k => Q (U k))
      ⟨0,Finset.mem_range.mpr (by omega)⟩
    obtain ⟨k,hk⟩ := hu (max 1 (Q (U i)))
    rcases le_total j k with h1|h1
    · exact (hj k h1).not_ge ((le_max_left _ _).trans hk.le)
    exact (hi k (Finset.mem_range.mpr (by omega))).not_gt ((le_max_right _ _).trans_lt hk)
  intro he X Y hm _
  exact (decay_iff h ha).mpr he 2 X Y hm.1 (exact_band hm ha)

theorem upper_cold {p : ℝ} (hn : 0 < n) (hp : 0 < p) (he : 2*p < n+2*r) :
    ∃ (b t : ℝ) (X Y : ℕ → Plane), 0 < b ∧ 0 ≤ t ∧ t ≤ b^2 ∧
      Uses n r (p+b) t X Y ∧ Y 0 = 0 ∧ Unbounded X ∧
      ∀ k, Passive p (sample r (X k) (Y k)) (Y (k+1)) := by
  obtain ⟨b,R,hb,hR,t,f,X,Y,ht,hu,hf,hd,hm,hx⟩ := Window.sharp hp he
  have ha : b^2 < (p+b)^2 := by nlinarith
  have hz : Uses n r (p+b) t X Y := ⟨hm,f,hf,fun k => (hd k).symm⟩
  have hi : Unbounded X := by
    intro L
    have hr := zero_lt_one.trans hR
    obtain ⟨k,hk⟩ := divergence hR (by positivity : 0 < n^2*R) L
    exact ⟨k,by rwa [hx]⟩
  obtain ⟨U,V,hs,hv,hw⟩ := cold_growth hz (hu.trans_lt ha) hi
  refine ⟨b,t,U,V,hb,ht,hu,hs,hv,hw,?_⟩
  obtain ⟨_,g,hg,hy⟩ := hs
  intro k
  rw [hy k]
  simpa using (sector (hg k) hu ha (sample r (U k) (V k))).passive hb.le

end Impulse.Principal
