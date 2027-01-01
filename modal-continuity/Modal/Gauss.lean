module

public import Modal.Fold

/-! Discrete divergence of the standard, non-spectral Ampère update.
Each component has already been scaled by its divergence weight.
This is a positive-ring equation, including the first ring. -/

@[expose] public section

noncomputable section
namespace Modal

structure Cochain where
  l : Faces
  r : Faces
  t : ℂ

def Cochain.div (e : Cochain) := e.l.div + e.r.div - e.t

structure Magnetic where
  /-- Weighted azimuthal magnetic amplitudes at the four dual corners.
  The first letter is longitudinal and the second is radial. -/
  ll : ℂ
  lh : ℂ
  hl : ℂ
  hh : ℂ
  /-- Weighted radial magnetic amplitudes on the longitudinal pair. -/
  br : Faces
  /-- Weighted longitudinal magnetic amplitudes on the radial pair. -/
  bl : Faces

def Magnetic.curl (h : Magnetic) : Cochain :=
  ⟨⟨h.lh - h.ll + h.br.lo, h.hh - h.hl + h.br.hi⟩,
   ⟨-(h.hl - h.ll) - h.bl.lo, -(h.hh - h.lh) - h.bl.hi⟩,
   h.br.div - h.bl.div⟩

theorem div_curl (h : Magnetic) : h.curl.div = 0 := by
  unfold Magnetic.curl Cochain.div Faces.div
  ring

def ampere (e : Cochain) (h : Magnetic) (j : Cochain) : Cochain :=
  ⟨(e.l.combine h.curl.l 1).minus j.l, (e.r.combine h.curl.r 1).minus j.r,
    e.t + h.curl.t - j.t⟩

def gauss (e : Cochain) (Q : ℂ) := e.div - Q

theorem gauss_increment (e : Cochain) (h : Magnetic) (j : Cochain) (a b : ℂ) :
    gauss (ampere e h j) b - gauss e a = -(b - a + j.div) := by
  have h₀ : (ampere e h j).div = e.div + h.curl.div - j.div := by
    unfold ampere Cochain.div Faces.div Faces.combine Faces.minus
    ring
  rw [gauss, gauss, h₀, div_curl]
  ring

def foldedCurrent (u v : Sweep) (p : Phase) (a b T : ℂ) : Cochain :=
  ⟨(u.axial p).combine (v.axial p) a,
   (u.radial p).combine (v.radial p).reflect b, T⟩

theorem gauss_fold (u v : Sweep) (p : Phase) (hu : u.valid) (hv : v.valid)
    (a b T : ℂ) (e : Cochain) (h : Magnetic) :
    let w := u.w.combine v.w a
    let j := foldedCurrent u v p a b T
    gauss (ampere e h j) (w.b * p.new) - gauss e (w.a * p.old) =
      T - required u v p a b := by
  dsimp only
  rw [gauss_increment, ← neg_sub (required u v p a b) T, ← reflected_identity _ _ _ hu hv]
  unfold foldedCurrent Cochain.div foldBalance balance delta
  ring

/-- Linear superposition, using one common physical scale for all particles. -/
theorem sum_balance {ι : Type*} (A : Finset ι) (q₀ q₁ : ι → ℂ) (j : ι → Cochain)
    (valid : ∀ k ∈ A, q₁ k - q₀ k + (j k).div = 0) :
    (∑ k ∈ A, q₁ k) - (∑ k ∈ A, q₀ k) + (∑ k ∈ A, (j k).div) = 0 := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero valid

end Modal
