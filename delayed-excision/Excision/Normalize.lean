module

public import Excision.Arc
public import Excision.Relative

/-! A stationary excision attains both sharp rate limits for normalized growth. -/

@[expose] public section

noncomputable section
namespace Excision

variable {p : Limits} {R E T d t r s W y : ℝ} {n : ℕ}

variable {k g x a b z : ℝ} {h : ℝ → ℝ} {forward : Prop}


variable {H B : ℝ → ℝ} {u v δ : ℝ}

def normalized (E : ℝ) (H B : ℝ → ℝ) (t : ℝ) := E*(H t/B t)

structure TrackLeg (k g E : ℝ) (H B : ℝ → ℝ) (T : ℝ) : Prop where
  duration : 0 ≤ T
  base : 0 < E
  bounds : ∀ t ∈ Set.Icc 0 T, 0 < H t ∧ E ≤ B t
  contH : ContinuousOn H (Set.Icc 0 T)
  contB : ContinuousOn B (Set.Icc 0 T)
  motion : ∀ t ∈ Set.Ioo 0 T, ∃ a u : ℝ, HasDerivAt H a t ∧ HasDerivAt B u t ∧
    0 ≤ a ∧ a ≤ g ∧ 0 ≤ u ∧ |weighted (H t) (B t) a u| ≤ k*E

theorem two_rates (e : 0 < E) (r : 0 < R) (j : E ≤ x)
    (a0 : 0 ≤ a) (ag : a ≤ g) (u0 : 0 ≤ u) (hk : 0 < k)
    (q : |weighted R x a u| ≤ k*E) :
    E*((a*x-R*u)/x^2) ≤ g ∧ E*((a*x-R*u)/x^2) ≤ k*(E*(R/x)) := by
  have hx := e.trans_le j
  have s := (abs_le.mp q).1
  unfold weighted at s
  have c : x*a/R ≤ u+k*E := by linarith
  have v := (div_le_iff₀ r).mp c
  have d : a*x-R*u ≤ g*x := by
    linarith only [mul_nonneg r.le u0,mul_le_mul_of_nonneg_right ag hx.le]
  have f := mul_le_mul_of_nonneg_left d e.le
  have z := mul_le_mul_of_nonneg_left j (mul_nonneg (a0.trans ag) hx.le)
  have m := mul_le_mul_of_nonneg_left j (mul_nonneg hk.le (mul_pos e r).le)
  constructor
  · field_simp
    linarith only [z,f]
  · field_simp
    nlinarith only [v,mul_le_mul_of_nonneg_left j (mul_nonneg hk.le r.le),
      mul_le_mul_of_nonneg_left v e.le,m]

theorem to_arc (hk : 0 < k) (q : TrackLeg k g E H B T) :
    Arc k g False (normalized E H B) T := by
  have b (x) (hx : x ∈ Set.Icc 0 T) : 0 < B x := q.base.trans_le (q.bounds x hx).2
  refine ⟨q.duration,fun t ht => mul_pos q.base
    (div_pos (q.bounds t ht).1 (b t ht)),continuousOn_const.mul
    (q.contH.div q.contB fun x hx => (b x hx).ne'),?_⟩
  intro t ht
  have l := Set.Ioo_subset_Icc_self ht
  obtain ⟨a,u,d,f,m,n,w,s⟩ := q.motion t ht
  obtain ⟨v,z⟩ := two_rates q.base (q.bounds t l).1 (q.bounds t l).2 m n w hk s
  exact ⟨_,(d.div f (b t l).ne').const_mul E,v,z,False.elim⟩

theorem stationary_leg (e : 0 < E) (q : Arc k g True H T) :
    TrackLeg k g E H (fun _ => E) T := by
  refine ⟨q.duration,e,fun t ht => ⟨q.positive t ht,le_rfl⟩,
    q.continuous,continuousOn_const,?_⟩
  intro t ht
  obtain ⟨a,d,m,l,w⟩ := q.slope t ht
  have r := q.positive t (Set.Ioo_subset_Icc_self ht)
  refine ⟨a,0,d,hasDerivAt_const t E,w trivial,m,le_rfl,?_⟩
  rw [weighted,zero_sub,abs_neg,abs_of_nonneg (div_nonneg
    (mul_nonneg e.le (w trivial)) r.le),div_le_iff₀ r]
  linarith only [mul_le_mul_of_nonneg_left l e.le]

end Excision
