module

public import Sky.Neighborhood
public import Sky.Distinct

/-! Sharp growth of the negative Rayleigh quotient using distinct directions. -/

@[expose] public section

noncomputable section
namespace Sky

variable {a b c d x y z u v h r s t J : ℝ} {A B K : ℝ → ℝ} {m n i j : ℕ}

def ray (K : ℝ → ℝ) (X : Fin n → Quad) (t : ℝ) :=
  (∑ i, ∑ j, interact K (X i) (X j) t)/(n:ℝ)

theorem amplification {X : Fin n → Quad} (hn : 0 < n)
    (a : ∀ i j, interact K (X i) (X j) t < s) :
    ray K X t < n*s := by
  have e : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have k : (∑ i, ∑ j, interact K (X i) (X j) t) < ∑ _ : Fin n, ∑ _ : Fin n, s :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => a i j
  rw [ray,div_lt_iff₀ (by exact_mod_cast hn : 0 < (n:ℝ))]
  simpa [mul_comm,mul_left_comm,mul_assoc] using k

def Evidence (K : ℝ → ℝ) (n : ℕ) (t s u : ℝ) :=
  ∃ X : Fin n → Quad, Separated X ∧ (∀ i, Balanced (X i)) ∧
    (∀ i p q, |(site (X i) p q).z| < u) ∧ ray K X t < n*s

theorem amplify (hn : 0 < n) (a : Continuous A) (b : Continuous B)
    (o : Offset c h) (w : signal A B c h t < s) (k : Real.sqrt h < u) (e : t^2 = 1) :
    Evidence (switch c A B) n t s u := by
  obtain ⟨z,δ,hd,hw⟩ := good_square a b o w k
  obtain ⟨f,hf,g⟩ := pick n z hd
  have d (i j : Fin n) := hw _ _ (g i) (g j)
  have p (i : Fin n) : 0 < f i := (d i i).2.1.1
  have q (i : Fin n) : (f i)^2 < 1 := by nlinarith only [p i,(d i i).2.1.2.1]
  refine ⟨_,distinct_tiles o.toBoundary hf p q,fun _ => tile_balanced _ _,?_,?_⟩
  · intro i b t
    cases b <;> cases t <;>
      simpa [site,tile,leftDir,rightDir,abs_of_pos (p i)] using (d i i).1
  · apply amplification hn
    intro i j
    rw [tile_eq _ _ _ (d i j).2.1 e]
    exact (d i j).2.2

theorem sharp (hn : 0 < n) (a : Continuous A) (b : Continuous B)
    (q : Boundary c) (j : s < |A c-B c|) (z : 0 < u) :
    ∃ t, t^2 = 1 ∧ Evidence (switch c A B) n t (-s) u := by
  obtain ⟨h,X,t,o,r,p,_,e,w⟩ := split_negative a b q j (pow_pos z 2)
  rw [cost_formula p o e] at w
  have k := Real.sqrt_lt_sqrt o.pos.le r
  rw [Real.sqrt_sq z.le] at k
  exact ⟨t,e,amplify hn a b o w k e⟩

end Sky
