import Ericksen.ScrewReferenceTransfer
import Ericksen.ScrewLimitCandidates

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Cartesian Matrix Phase ScrewExterior Compatibility

/-- Each nonzero signed director has a positive dot product with one of
the six signed Cartesian coordinate axes. -/
theorem finite_director_anchor (u : V) (nz : u≠0) :
    ∃ j : Fin 3,∃ b : Bool,0<dotProduct u (if b then basisVector j else -basisVector j) := by
  obtain ⟨j,ne⟩ : ∃ j,u j≠0 := by simpa only [Function.ne_iff] using nz
  have read : dotProduct u (basisVector j)=u j := by simp [basisVector,dotProduct]
  rcases lt_or_gt_of_ne ne with neg|pos
  · exact ⟨j,false,by simpa [dotProduct_neg,read] using neg⟩
  · exact ⟨j,true,by simpa [read] using pos⟩

/-- At fixed spectrum, spin magnitudes and slopes, only finitely many
actual signed twenty-entry states decode from the three calibrated unit
cylinder jets. No nonzero pressure or consistent choice of eigenframe is assumed. -/
theorem finite_signed_cylinder_cores {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (G H k l : ℝ) :
    Set.Finite {v | v∈actualLocus d G H k l ∧ ∃ a : Fin 3,readCartesianState d G v=
      unitScrewThirdJet (screwLimitBlock d G H k a)} := by
  let anchor (p : Fin 3 × Bool) : V := if p.2 then basisVector p.1 else -basisVector p.1
  let run (p : Fin 3 × (Fin 3 → Fin 3 × Bool)) :=
    decodeCartesianState d G (fun i=>anchor (p.2 i)) (unitScrewThirdJet (screwLimitBlock d G H k p.1))
  apply (Set.finite_range run).subset
  rintro v ⟨mem,j,jet⟩
  have pick (i : Fin 3) : ∃ p,0<dotProduct ((directionMatrix G v).transpose i) (anchor p) := by
    have hemi := (local_spectral_sign pos inj mem i).2.self_of_nhds
    have ne : (directionMatrix G v).transpose i≠0 := by
      intro e; rw [e] at hemi; simp at hemi
    obtain ⟨a,b,h⟩ := finite_director_anchor _ ne
    exact ⟨(a,b),h⟩
  choose p hp using pick
  refine ⟨(j,p),?_⟩
  unfold run; rw [←jet]; exact cartesian_mark_recovery pos inj mem _ hp

end
end Ericksen.Plane.CylinderModes
