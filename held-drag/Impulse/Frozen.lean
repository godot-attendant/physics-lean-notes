module

public import Impulse.Criteria
public import Impulse.Turn

/-! Each constant orientation in the example is asymptotically stable. -/

@[expose] public section

noncomputable section
namespace Impulse.Frozen

open Resistance Contrast

def channel (w u v : ℝ) (x : Plane) := w • x + reflect u v x

theorem add (w u v c : ℝ) (x y : Plane) :
    channel w u v (x+c • y) = channel w u v x + c • channel w u v y := by
  funext i
  fin_cases i <;> simp [channel,reflect] <;> ring

theorem split {w u v : ℝ} (hw : u^2 + v^2 = w^2) (x : Plane) :
    Q (channel w u v x) + Q (channel (-w) u v x) = 4*w^2*Q x := by
  simp only [channel,norm_add,norm_scale,dot_scaleL,reflection_norm,hw]
  ring

theorem eigenspace {w u v : ℝ} (a : ℝ) (hw : u^2+v^2=w^2)
    (ha : w^2 < a^2) (s : Plane) :
    channel w u v s = (a+w) • channel w u v (drag a u v s) := by
  have he : s = a • drag a u v s + reflect u v (drag a u v s) := by
    rw [← right_inverse a u v (hw.trans_lt ha), add_sub_cancel]
  conv_lhs => rw [he]
  generalize drag a u v s = d
  funext i
  fin_cases i <;> simp [channel,reflect]
  · linear_combination d 0*hw
  · linear_combination d 1*hw

theorem relax {n r a w u v : ℝ} (hw : u^2+v^2=w^2)
    (ha : w^2 < a^2) (hn : 0 < n) (hr : 0 < r)
    (hc : r < a+w) (hf : n < 2*((a+w)+r))
    {X Y : ℕ → Plane} (hm : Moves (fun _ => n) X Y)
    (hd : ∀ k, Y (k+1) = drag a u v (sample r (X k) (Y k)))
    (ε : ℝ) (he : 0 < ε) :
    ∃ j, ∀ k, j ≤ k → Q (channel w u v (X k)) < ε := by
  have hp := chosen hn hr hc hf
  have hu : 0 < a+w := hr.trans hc
  have hs : Decays n r (a+w) 0 :=
    (decay_iff hp (by nlinarith)).mpr (by simpa using radius_pos hp)
  apply hs 2 (fun k => channel w u v (X k)) (fun k => channel w u v (Y k)) _ _ ε he
  · intro k
    dsimp
    rw [hm k]
    simpa [advance,sub_eq_add_neg] using add w u v (-n) (X k) (Y (k+1))
  intro k
  unfold Band sample
  rw [← add, hd k, eigenspace a hw ha,sample,sub_self,(norm_zero _).mpr rfl]
  simp

theorem fixed (j : ℕ) {X Y : ℕ → Plane} (hm : Moves (fun _ => 1) X Y)
    (hd : ∀ k, Y (k+1) = Example.K j (sample Example.r (X k) (Y k)))
    (ε : ℝ) (he : 0 < ε) : ∃ k₀, ∀ k, k₀ ≤ k → Q (X k) < ε := by
  obtain ⟨u,v,hu,hf⟩ := Example.fixed_spectrum j
  rw [hf] at hd
  have hl : u^2+v^2=(-Example.b)^2 := by rw [neg_sq,hu]
  have hp : 0 < Example.b^2 := by norm_num [Example.b]
  have ht := mul_pos hp he
  obtain ⟨i,hi⟩ := relax hu (by norm_num [Example.a,Example.b]) (by norm_num)
    (by norm_num [Example.r]) (by norm_num [Example.r,Example.a,Example.b])
    (by norm_num [Example.r,Example.a,Example.b]) hm hd _ ht
  obtain ⟨l,hl'⟩ := relax hl (by norm_num [Example.a,Example.b]) (by norm_num)
    (by norm_num [Example.r]) (by norm_num [Example.r,Example.a,Example.b])
    (by norm_num [Example.r,Example.a,Example.b]) hm hd _ ht
  refine ⟨max i l,fun k hk => ?_⟩
  obtain ⟨hi',hl''⟩ := max_le_iff.mp hk
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [hi k hi', hl' k hl'', ht, split hu (X k)]

end Impulse.Frozen
