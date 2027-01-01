module

public import Sky.Pair

/-! Recovering the side, sign and absolute height from each sky position. -/

@[expose] public section

noncomputable section
namespace Sky

variable {a b c d x y z u v h r s t J : ℝ} {A B K : ℝ → ℝ} {m n i j : ℕ}

def site (X : Quad) : Bool → Bool → Dir
  | false,true => X.p
  | false,false => X.q
  | true,true => X.r
  | true,false => X.s

def Separated (X : Fin n → Quad) :=
  ∀ i j p q r s, site (X i) p q = site (X j) r s → i=j ∧ p=r ∧ q=s

def readSite (p : Dir) : ℝ × Bool × Bool :=
  (|p.z|,decide (0 < p.y),decide (0 < p.z))

theorem decode (k : Boundary c) (z0 : 0 < z) (z1 : z^2 < 1) (p q : Bool) :
    readSite (site (tile k z z1.le) p q) = (z,p,q) := by
  have u : 0 < 1-c^2 := by
    linarith only [mul_pos (sub_pos.mpr k.right) (sub_pos.mpr k.left)]
  have w := Real.sqrt_pos.mpr u
  have y := Real.sqrt_pos.mpr (sub_pos.mpr z1)
  have a : ¬ 0 < -z := by linarith
  cases p <;> cases q <;>
    simp [site,tile,leftDir,rightDir,readSite,abs_of_pos z0,z0,a,mul_pos w y]

theorem distinct_tiles (k : Boundary c) {f : Fin n → ℝ} (e : Function.Injective f)
    (p : ∀ i, 0 < f i) (q : ∀ i, (f i)^2 < 1) :
    Separated (fun i => tile k (f i) (q i).le) := by
  intro i j b t d u h
  have z := congrArg readSite h
  rw [decode k (p i) (q i),decode k (p j) (q j)] at z
  obtain ⟨h1,h2,h3⟩ := Prod.mk.inj z |>.imp_right Prod.mk.inj
  exact ⟨e h1,h2,h3⟩

end Sky
