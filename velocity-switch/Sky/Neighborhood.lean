module

public import Sky.Pair

/-! An open square of strict cross-boundary interactions, sampled at distinct heights. -/

@[expose] public section

noncomputable section
namespace Sky

variable {a b c d x y z u v h r s t J : ℝ} {A B K : ℝ → ℝ} {m n i j : ℕ}

theorem sheet_cont (c : ℝ) : Continuous (fun p : ℝ × ℝ => sheet c p.1 p.2) :=
  ((continuous_const.mul (continuous_const.sub (continuous_fst.pow 2)).sqrt).mul
    (continuous_const.sub (continuous_snd.pow 2)).sqrt).add (continuous_fst.mul continuous_snd)

theorem sheet_op_cont (c : ℝ) : Continuous (fun p : ℝ × ℝ => sheet c p.1 (-p.2)) :=
  (sheet_cont c).comp (continuous_fst.prodMk continuous_snd.neg)

theorem coupling_cont (a : Continuous A) (b : Continuous B) (c t : ℝ) :
    Continuous (fun p : ℝ × ℝ => coupling A B c t p.1 p.2) :=
  ((a.comp (sheet_cont 1)).sub (a.comp (sheet_op_cont 1))).sub
    (((a.comp (sheet_cont c)).sub (b.comp (sheet_op_cont c))).const_mul t)

theorem good_square (a : Continuous A) (b : Continuous B)
    (o : Offset c h) (w : signal A B c h t < s) (k : Real.sqrt h < u) :
    ∃ z δ : ℝ, 0 < δ ∧ ∀ p q, |p-z| < δ → |q-z| < δ →
      p < u ∧ rectangle c p q ∧ coupling A B c t p q < s := by
  let z := Real.sqrt h
  have j : z^2 = h := Real.sq_sqrt o.pos.le
  have v := j.trans_le o.lt.le
  have z0 : 0 < z := Real.sqrt_pos.mpr o.pos
  have z1 : z < 1 := by nlinarith only [j,o.lt]
  have t1 : c < sheet 1 z z := by rw [(diag_values v).1];exact o.right
  have t2 : c < sheet 1 z (-z) := by rw [(diag_values v).2,j];exact o.close
  have t3 : c < sheet c z z := by rw [(sheet_diag v c).1,j];exact o.same
  have t4 : sheet c z (-z) < c := by rw [(sheet_diag v c).2,j];exact o.cross
  have t5 : coupling A B c t z z < s := by rwa [coupling_diag v,j]
  have f : ContinuousAt (fun p : ℝ × ℝ => p.1) (z,z) := continuous_fst.continuousAt
  have g : ContinuousAt (fun p : ℝ × ℝ => p.2) (z,z) := continuous_snd.continuousAt
  have r (x : ℝ) : ContinuousAt (fun _ : ℝ × ℝ => x) (z,z) := continuousAt_const
  have ww : ∀ᶠ p : ℝ × ℝ in nhds (z,z),
      p.1 < u ∧ rectangle c p.1 p.2 ∧ coupling A B c t p.1 p.2 < s := by
    refine (f.eventually_lt (r u) k).and (Filter.Eventually.and ?_
      ((coupling_cont a b c t).continuousAt.eventually_lt (r s) t5))
    unfold rectangle
    exact ((r 0).eventually_lt f z0).and ((f.eventually_lt (r 1) z1).and
      (((r 0).eventually_lt g z0).and ((g.eventually_lt (r 1) z1).and
      (((r c).eventually_lt (sheet_cont 1).continuousAt t1).and
      (((r c).eventually_lt (sheet_op_cont 1).continuousAt t2).and
      (((r c).eventually_lt (sheet_cont c).continuousAt t3).and
      ((sheet_op_cont c).continuousAt.eventually_lt (r c) t4)))))))
  obtain ⟨δ,e,gδ⟩ := Metric.eventually_nhds_iff.mp ww
  refine ⟨z,δ,e,fun p q hp hq => gδ (y := (p,q)) ?_⟩
  simpa [Prod.dist_eq,Real.dist_eq] using (max_lt hp hq)

theorem pick (n : ℕ) (z : ℝ) (e : 0 < h) :
    ∃ f : Fin n → ℝ, Function.Injective f ∧ ∀ i, |f i-z| < h := by
  have : Infinite (Set.Ioo z (z+h)) := Set.Ioo.infinite (lt_add_of_pos_right z e)
  let r := Infinite.natEmbedding (Set.Ioo z (z+h))
  refine ⟨fun i => (r i.val).val,
    Subtype.val_injective.comp (r.injective.comp Fin.val_injective),?_⟩
  intro i
  obtain ⟨a,b⟩ := (r i.val).property
  exact abs_lt.mpr ⟨by linarith only [a,e],by linarith only [b]⟩

end Sky
