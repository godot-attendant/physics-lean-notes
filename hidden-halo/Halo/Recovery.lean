module

public import Halo.Data
public import Halo.BandRange
public import Halo.Aperture

/-! Recovery from any finite collection of radial probes plus one common tracer. -/

@[expose] public section

noncomputable section
namespace Halo

variable {L a b x y z u v M Q w t d : ℝ} {f h g W : ℝ → ℝ}

variable {D : List (Datum L)}

def Fits (D : List (Datum L)) (W : ℝ → ℝ) (M : ℝ) (f : ℝ → ℝ) : Prop :=
  Profile L f ∧ observed D f ∧ first W f = M

theorem fits_iff : Fits D W M f ↔ InBand L (floorData D) (ceilingData D) f ∧ first W f = M := by
  constructor
  · exact fun h => ⟨⟨h.1,(data_iff D h.1).mp h.2.1⟩,h.2.2⟩
  · exact fun h => ⟨h.1.1,(data_iff D h.1.1).mpr h.1.2,h.2⟩

theorem observations_possible (z : 1 ≤ L) (s : Response W) :
    (∃ f, Fits D (radial W) M f) ↔
      Band L (floorData D) (ceilingData D) ∧ covered (radial W) (floorData D) (ceilingData D) M := by
  constructor
  · rintro ⟨f,p⟩
    have b := (data_realizable z D).mp ⟨_,p.1,p.2.1⟩
    exact ⟨b,(band_domain b s).mp ⟨_,fits_iff.mp p⟩⟩
  · rintro ⟨b,q⟩
    obtain ⟨f,m⟩ := (band_domain b s).mpr q
    exact ⟨f,fits_iff.mpr m⟩

theorem recovery (s : Response W) (p : Fits D (radial W) M h) :
    ∃ f g, Fits D (radial W) M f ∧ Fits D (radial W) M g ∧
      (∃ k ∈ Set.Icc (1:ℝ) (L^2), f = clip (floorData D) (ceilingData D) (fun _ => k)) ∧
      Plate L (floorData D) (ceilingData D) g ∧
      (∀ Q, (∃ A, Fits D (radial W) M A ∧ second (radial W) A = Q) ↔
        Q ∈ Set.Icc (second (radial W) f) (second (radial W) g)) ∧
      ∀ A, Fits D (radial W) M A →
        second (radial W) f + deviation (radial W) A f ≤ second (radial W) A ∧
        second (radial W) A + deviation (radial W) g A ≤ second (radial W) g := by
  obtain ⟨v,m⟩ := (observations_possible p.1.valid s).mp ⟨h,p⟩
  obtain ⟨k,g,w,d,a,b⟩ := band_endpoints v s m
  refine ⟨_,_,fits_iff.mpr ⟨a.1,a.2.1⟩,fits_iff.mpr ⟨b.1,b.2.1⟩,
    ⟨k,w,rfl⟩,d,?_,?_⟩
  · intro Q
    rw [← band_region (radial_response s) a b]
    exact ⟨fun ⟨F,r,e⟩ => ⟨F,(fits_iff.mp r).1,r.2.2,e⟩,
      fun ⟨F,r,y,e⟩ => ⟨F,fits_iff.mpr ⟨r,y⟩,e⟩⟩
  · intro F q
    obtain ⟨r,y⟩ := fits_iff.mp q
    exact ⟨a.2.2 _ r y,b.2.2 _ r y⟩

theorem detector_recovery (j : Exterior u) (p : Fits D (detector u) M h) :
    ∃ f g, Fits D (detector u) M f ∧ Fits D (detector u) M g ∧
      ∀ Q, (∃ A, Fits D (detector u) M A ∧ second (detector u) A = Q) ↔
        Q ∈ Set.Icc (second (detector u) f) (second (detector u) g) := by
  obtain ⟨f,g,a,b,_,_,r,_⟩ := recovery (perspective_response j) p
  exact ⟨f,g,a,b,r⟩

end Halo
