module

public import Impulse.Principal
public import Impulse.Decay

/-! Eliminating the initially stored force by linear superposition. -/

@[expose] public section

noncomputable section
namespace Impulse.Principal

open Resistance

abbrev Law := ℕ → Plane → Plane

def prepend (f : Law) : Law
  | 0 => f 0
  | k+1 => f k

def march (n r : ℝ) (f : Law) (z : Plane) : ℕ → Plane × Plane
  | 0 => (z,0)
  | k+1 =>
    let w := march n r f z k
    let d := f k (sample r w.1 w.2)
    (advance n w.1 d,d)

def A (n r : ℝ) (f : Law) (z : Plane) (k : ℕ) := (march n r f z k).1
def B (n r : ℝ) (f : Law) (z : Plane) (k : ℕ) := (march n r f z k).2

variable {n r a t : ℝ} {f : Law} {X Y : ℕ → Plane}

theorem follows (n r : ℝ) (f : Law) (z : Plane) :
    Moves (fun _ => n) (A n r f z) (B n r f z) ∧
    ∀ k, B n r f z (k+1) = f k (sample r (A n r f z k) (B n r f z k)) :=
  ⟨fun _ => rfl,fun _ => rfl⟩

theorem preimage (ht : t < a^2) {g : Plane → Plane} (h : Spectrum a t g)
    (y : Plane) : ∃ z, g z = y := by
  obtain ⟨u,v,hu,rfl⟩ := h
  exact ⟨_,left_inverse _ _ _ (hu.trans_lt ht) y⟩

theorem residual {g : Plane → Plane} (h : Spectrum a t g) (x y u v : Plane) (r : ℝ) :
    g (sample r x y) - g (sample r u v) = g (sample r (x-u) (y-v)) := by
  obtain ⟨c,d,_,rfl⟩ := h
  have he : sample r (x-u) (y-v) = sample r x y + (-1:ℝ) • sample r u v := by
    funext i
    simp [sample]
    ring
  rw [he,linear]
  simp [sub_eq_add_neg]

theorem split (h : Uses n r a t X Y) (ht : t < a^2) :
    ∃ U V W Z : ℕ → Plane,
      Uses n r a t U V ∧ V 0 = 0 ∧ Uses n r a t W Z ∧ Z 0 = 0 ∧
      ∀ k, X k = U k + W (k+1) := by
  obtain ⟨hm,f,hf,hd⟩ := h
  obtain ⟨z,hz⟩ := preimage ht (hf 0) (Y 0)
  let W := A n r (prepend f) z
  let Z := B n r (prepend f) z
  have hw := follows n r (prepend f) z
  have hj : Uses n r a t W Z := by
    refine ⟨hw.1,prepend f,?_,hw.2⟩
    rintro (_|k)
    · exact hf 0
    exact hf k
  have he : Z 1 = Y 0 := by
    change f 0 (sample r z 0) = Y 0
    simpa [sample] using hz
  refine ⟨fun k => X k-W (k+1),fun k => Y k-Z (k+1),W,Z,?_,
    sub_eq_zero.mpr he.symm,hj,rfl,fun k => (sub_add_cancel _ _).symm⟩
  refine ⟨?_,f,hf,?_⟩
  · intro k
    have hv : W (k+1+1) = advance n (W (k+1)) (Z (k+1+1)) := hw.1 (k+1)
    change X (k+1) - W (k+1+1) = _
    rw [hm k,hv]
    funext i
    simp [advance]
    ring
  intro k
  have hv : Z (k+1+1) = f k (sample r (W (k+1)) (Z (k+1))) := hw.2 (k+1)
  change Y (k+1) - Z (k+1+1) = _
  rw [hd k,hv]
  exact residual (hf k) _ _ _ _ r

def Unbounded (X : ℕ → Plane) := ∀ L : ℝ, ∃ k, L < Q (X k)
def Persists (X : ℕ → Plane) :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ j, ∃ k, j ≤ k ∧ ε ≤ Q (X k)

theorem cold_growth (h : Uses n r a t X Y) (ht : t < a^2) (hu : Unbounded X) :
    ∃ U V, Uses n r a t U V ∧ V 0 = 0 ∧ Unbounded U := by
  obtain ⟨U,V,W,Z,ha,hv,hb,hz,he⟩ := split h ht
  by_cases ho : Unbounded U
  · exact ⟨U,V,ha,hv,ho⟩
  unfold Unbounded at ho
  push Not at ho
  obtain ⟨L,hL⟩ := ho
  refine ⟨W,Z,hb,hz,fun T => ?_⟩
  obtain ⟨k,hk⟩ := hu (2*L+2*T)
  rw [he k] at hk
  exact ⟨k+1, by linarith only [hk,hL k,Contrast.sum_norm (U k) (W (k+1))]⟩

theorem cold_persistent (h : Uses n r a t X Y) (ht : t < a^2) (hu : Persists X) :
    ∃ U V, Uses n r a t U V ∧ V 0 = 0 ∧ Persists U := by
  obtain ⟨U,V,W,Z,ha,hv,hb,hz,he⟩ := split h ht
  by_cases ho : Persists U
  · exact ⟨U,V,ha,hv,ho⟩
  unfold Persists at ho
  push Not at ho
  obtain ⟨ε,hε,hx⟩ := hu
  obtain ⟨l,hl⟩ := ho (ε/4) (by positivity)
  refine ⟨W,Z,hb,hz,ε/4,by positivity,fun j => ?_⟩
  obtain ⟨k,hk,hg⟩ := hx (max j l)
  rw [he k] at hg
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hk
  refine ⟨k+1,by omega,?_⟩
  linarith only [hg,hl k h₂,Contrast.sum_norm (U k) (W (k+1))]

end Impulse.Principal
