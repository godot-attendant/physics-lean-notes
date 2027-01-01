module

public import Alloy.Layers

/-! Finite loss budget and zero flux on every base square. -/

@[expose] public section

noncomputable section
namespace Alloy

variable {a b c d x y z w u v h r s t f g p q l j k m n A B C D L H U V W : ℝ}

open Finset Filter Topology
variable {F : LocalRule} {w : Four}

theorem rectangle_step (hp : p ≤ 1) (hq : q ≤ 1) (hu : Universal F p q k r)
    (hw : w.Pos) (he : w.a*w.d=k*w.b*w.c) (hr : 0 < r) (hr1 : r < 1) (N n : ℕ) :
    mass N (stream F w r n) ≤ mass N (stream F w r (n+1)) +
      (N+1:ℝ) * (2*w.b*r^N+2*w.a*r^N) := by
  have c := layer_control hp hq hu hw he hr
  refine mass_shift N _ _ (fun i j => (c _ i j).nonneg)
    (fun i j => (c _ i j).parity) (boundary hp hq hu hw he hr n) (bridge hp hq hu hw he hr n) ?_ ?_
  · intro i
    rw [mul_assoc]
    exact (c n i N).smallB
  · intro j
    rw [mul_assoc]
    refine (c (n+1) (N+1) j).smallA.trans ?_
    simp only [layer,low]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hr.le hr1.le (Nat.le_succ N)) hw.1.le) (by norm_num)

theorem last_face (hp : p ≤ 1) (hq : q ≤ 1) (hu : Universal F p q k r)
    (hw : w.Pos) (he : w.a*w.d=k*w.b*w.c) (hr : 0 < r) (hr1 : r < 1) (N : ℕ) :
    mass N (stream F w r (2*N)) ≤ (N+1:ℝ)^2 * (2*w.c*r^N) := by
  refine le_trans (b := ∑ _i ∈ range (N+1), ∑ _j ∈ range (N+1), 2*w.c*r^N) ?_ ?_
  · unfold mass
    refine sum_le_sum fun i _ => sum_le_sum fun j hj => ?_
    refine (layer_control hp hq hu hw he hr (2*N) i j).smallC.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (high_cap hw.2.2.1 hr hr1.le
      (Nat.le_of_lt_succ (mem_range.mp hj))) (by norm_num)
  · simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    exact le_of_eq (by ring)

theorem finite_escape (hp : p ≤ 1) (hq : q ≤ 1) (hu : Universal F p q k r)
    (hw : w.Pos) (he : w.a*w.d=k*w.b*w.c) (hr : 0 < r) (hr1 : r < 1) (N : ℕ) :
    (F.apply w).a + (F.apply w).d ≤ (N+1:ℝ)^2 * (2*w.c*r^N) +
      (2*N:ℝ) * ((N+1:ℝ) * (2*w.b*r^N+2*w.a*r^N)) := by
  have e := mass_start N (stream F w r 0)
    (fun i j => (layer_control hp hq hu hw he hr 0 i j).nonneg)
  have at0 : stream F w r 0 0 0 = F.apply w := by rw [stream,layer_zero]
  rw [at0] at e
  have it := iterate_bound (fun n => mass N (stream F w r n))
    (rectangle_step hp hq hu hw he hr hr1 N) (2*N)
  simp only [Nat.cast_mul,Nat.cast_ofNat] at it
  exact e.trans (it.trans (add_le_add (last_face hp hq hu hw he hr hr1 N) le_rfl))

theorem base_zero (hp : p ≤ 1) (hq : q ≤ 1) (hu : Universal F p q k r)
    (hw : w.Pos) (he : w.a*w.d=k*w.b*w.c) (hr : 0 < r) (hr1 : r < 1) :
    F.apply w = Four.flat 0 := by
  have e := hu w hw (.inl he)
  exact control_zero (control hw hp hq e.1 e.2)
    (ge_of_tendsto (escape_bound w.a w.b w.c hr.le hr1)
      (Eventually.of_forall (finite_escape hp hq hu hw he hr hr1)))

end Alloy
