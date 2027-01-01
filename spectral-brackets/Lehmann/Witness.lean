module

public import Lehmann.Pole
public import Lehmann.Join

/-! Exact eV witnesses relative to the light local root. -/

@[expose] public section

noncomputable section
namespace Lehmann

variable {A B w t L R g m h u v : ℝ} {n : ℕ}

def splitE : ℝ := 751/500
def wt0 : ℝ := 1/4
def stepWide : ℝ := 1/100
def rad : ℝ := 3/2

theorem two_energies : qp wt0 splitE 0 = 0 ∧ qp wt0 splitE splitE = 0 ∧
    residue wt0 splitE 0 = 1/4 ∧ residue wt0 splitE splitE = 3/4 := by
  norm_num [qp,reference,residue,sigma,amp,pole,wt0,splitE]

theorem passes_filters :
    2/100 < fdWeight wt0 splitE 0 (1/10000) ∧
    fdWeight wt0 splitE 0 (1/10000) < fdWeight wt0 splitE splitE ((1+splitE)/10000) ∧
    fdWeight wt0 splitE splitE ((1+splitE)/10000) ≤ 105/100 := by
  norm_num [fdWeight,sigma,amp,pole,wt0,splitE]

theorem retarded_witness (z : ℂ) (hz : 0 < z.im) :
    ((amp wt0 splitE : ℂ) / (z - (pole wt0 splitE : ℂ))).im < 0 :=
  retarded (by norm_num [wt0]) (by norm_num [wt0]) (by norm_num [splitE]) z hz

def firstNode (x : ℝ) := min (-(6/1000)) x - 8
def node (x : ℝ) (j : ℕ) := firstNode x + j*stepWide

theorem cell_nodes {x : ℝ} (δ : |x| ≤ 1/100000) :
    node x 950 = 1494/1000 ∧ node x 951 = 1504/1000 ∧ node x 1301 = 5004/1000 := by
  have u : - (6/1000) ≤ x := by linarith [(abs_le.mp δ).1]
  simp only [node,stepWide,firstNode,min_eq_left u]
  norm_num

theorem half_open_seam {x : ℝ} (δ : |x| ≤ 1/100000) :
    x+rad < splitE ∧ node x 950 < splitE ∧ splitE < node x 951 ∧
      skipped (node x 950-x) (node x 951-x) rad ∧
      clipped (node x 950-x) (node x 951-x) rad 5 (splitE-x) := by
  obtain ⟨a,b,_⟩ := cell_nodes δ
  obtain ⟨l,r⟩ := abs_le.mp δ
  rw [a,b]
  unfold rad splitE
  refine ⟨by linarith,by norm_num,by norm_num,?_,?_⟩
  · exact abs_lt.mpr ⟨by linarith,by linarith⟩
  · apply (clip_iff (by linarith)).mpr
    exact ⟨by linarith, by linarith, by linarith,
      lt_of_lt_of_le (by linarith) (le_abs_self _)⟩

theorem isolated_rival :
    0 < qp wt0 splitE (1494/1000) ∧ qp wt0 splitE (1504/1000) < 0 ∧
    pole wt0 splitE < 1494/1000 ∧
    ∀ t, 1494/1000 ≤ t → t ≤ 1504/1000 → (qp wt0 splitE t = 0 ↔ t = splitE) := by
  have h : pole wt0 splitE < 1494/1000 := by norm_num [pole,wt0,splitE]
  refine ⟨?_,?_,h,?_⟩
  · norm_num [qp,reference,sigma,amp,pole,wt0,splitE]
  · norm_num [qp,reference,sigma,amp,pole,wt0,splitE]
  · intro t l _
    rw [qp_roots (show t ≠ pole wt0 splitE by linarith), or_iff_right (by linarith : t ≠ 0)]

theorem outer_cap {x : ℝ} (δ : |x| ≤ 1/100000) :
    max (-(6/1000)) x + 5 < 5002/1000 ∧
    5002/1000 < node x 1301 ∧
    ¬ clipped (node x 1300-x) (node x 1301-x) rad 5 (5002/1000-x) := by
  obtain ⟨_,_,q⟩ := cell_nodes δ
  obtain ⟨l,r⟩ := abs_le.mp δ
  have h : -(6/1000) ≤ x := by linarith
  rw [max_eq_right h,q]
  refine ⟨by linarith,by linarith,?_⟩
  intro z
  have j : node x 1300 = 4994/1000 := by
    simp only [node,firstNode,min_eq_left h,stepWide]
    norm_num
  have k := (clip_iff (by unfold rad; linarith)).mp z
  linarith [k.1]

end Lehmann
