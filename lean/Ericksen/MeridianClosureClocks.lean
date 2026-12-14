import Ericksen.InwardCylinderRigidity
import Ericksen.CompactMeridianFlow

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Cartesian Compatibility

/-- All positive-radius states of one measured meridian, with limit states included. -/
def meridianStateClosure (z : ℝ → ℝ → AugmentedIndex → ℝ) : Set (AugmentedIndex → ℝ) :=
  closure {x | ∃ i r : ℝ,0<r ∧ z i r=x}

/-- The radial and axial clocks on a compact meridian closure, including their
fixed-time values on the original (possibly nonclosed) physical orbit. -/
structure MeridianClosureClocks (d : V) (G : ℝ) (z : ℝ → ℝ → AugmentedIndex → ℝ) where
  R : CompactFieldCutoff (meridianStateClosure z) (stateField d G 0)
  Z : CompactFieldCutoff (meridianStateClosure z) (stateField d G 1)
  radial : ∀ i r t : ℝ,0<r → cutoffFlow R (t,z i r)=z i (r*Real.exp t)
  axial : ∀ i r t : ℝ,0<r → cutoffFlow Z (t,z i r)=z (i+r*t) r

/-- Whole-half-plane radial and axial equations and compactness construct both
continuous cutoff clocks and identify them with physical rebasings at every finite time. -/
theorem meridian_closure_clocks {d : V} {G : ℝ} {z : ℝ → ℝ → AugmentedIndex → ℝ}
    (compact : IsCompact (meridianStateClosure z))
    (rad : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (z i) (r⁻¹ • stateField d G 0 (z i r)) r)
    (ax : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (fun t => z t r) (r⁻¹ • stateField d G 1 (z i r)) i) :
    Nonempty (MeridianClosureClocks d G z) := by
  obtain ⟨R⟩ := exists_compact_field_cutoff _ _ compact (polynomial_velocity_smooth_all (normalizedRadialPoly d G))
  obtain ⟨Z⟩ := exists_compact_field_cutoff _ _ compact (polynomial_velocity_smooth_all (normalizedAxialPoly d (Real.sqrt G)))
  have mem (i r : ℝ) (p : 0<r) : z i r∈meridianStateClosure z := subset_closure ⟨i,r,p,rfl⟩
  refine ⟨⟨R,Z,?_,?_⟩⟩
  · intro i r t pr
    apply congrFun (complete_curves_agree R.field (R.smooth.of_le (by simp)) _ _
      (fun s => cutoff_flow_time_derivative R s (z i r)) _ _) t
    · intro s
      have p := mul_pos pr (Real.exp_pos s)
      rw [(R.agrees _ (mem i _ p)).self_of_nhds]
      simpa only [Function.comp_def,smul_smul,mul_inv_cancel₀ p.ne',one_smul] using
        (rad _ p i).scomp s ((Real.hasDerivAt_exp s).const_mul r)
    · simp [cutoff_flow_zero]
  · intro i r t pr
    apply congrFun (complete_curves_agree Z.field (Z.smooth.of_le (by simp)) _ _
      (fun s => cutoff_flow_time_derivative Z s (z i r)) _ _) t
    · intro s
      rw [(Z.agrees _ (mem (i+r*s) r pr)).self_of_nhds]
      simpa only [Function.comp_def,id_eq,mul_one,smul_smul,mul_inv_cancel₀ pr.ne',one_smul] using
        (ax r pr (i+r*s)).scomp s (((hasDerivAt_id s).const_mul r).const_add i)
    · simp [cutoff_flow_zero]

variable {d : V} {G : ℝ} {z : ℝ → ℝ → AugmentedIndex → ℝ}

/-- Both clocks preserve the entire closure even for starts never attained by the original meridian. -/
theorem closure_clock_invariance (C : MeridianClosureClocks d G z) (t : ℝ) :
    MapsTo (fun x => cutoffFlow C.R (t,x)) (meridianStateClosure z) (meridianStateClosure z) ∧
    MapsTo (fun x => cutoffFlow C.Z (t,x)) (meridianStateClosure z) (meridianStateClosure z) := by
  have extClock (f : (AugmentedIndex → ℝ) → (AugmentedIndex → ℝ)) (ct : Continuous f)
      (st : ∀ i r : ℝ,0<r → f (z i r)∈meridianStateClosure z) :
      MapsTo f (meridianStateClosure z) (meridianStateClosure z) :=
    closure_minimal (fun _ ⟨i,r,p,h⟩ => h ▸ st i r p) (isClosed_closure.preimage ct)
  constructor
  · apply extClock _ ((cutoff_flow_continuous _).comp (continuous_const.prodMk continuous_id))
    intro i r p; change cutoffFlow C.R (t,z i r)∈_; rw [C.radial i r t p]; exact subset_closure ⟨i,_,mul_pos p (Real.exp_pos t),rfl⟩
  · apply extClock _ ((cutoff_flow_continuous _).comp (continuous_const.prodMk continuous_id))
    intro i r p; change cutoffFlow C.Z (t,z i r)∈_; rw [C.axial i r t p]; exact subset_closure ⟨_,r,p,rfl⟩

/-- The two clocks satisfy the affine conjugation law on the closed orbit.
It follows by continuity from reindexing the original positive-radius states. -/
theorem closure_clock_conjugation (C : MeridianClosureClocks d G z) (s t : ℝ)
    {x} (hx : x∈meridianStateClosure z) :
    cutoffFlow C.R (t,cutoffFlow C.Z (s,x)) =
      cutoffFlow C.Z (s/Real.exp t,cutoffFlow C.R (t,x)) := by
  have ct {K V} (W : CompactFieldCutoff K V) (v : ℝ) :
      Continuous (fun y : AugmentedIndex → ℝ => cutoffFlow W (v,y)) :=
    (cutoff_flow_continuous W).comp (continuous_const.prodMk continuous_id)
  apply closure_minimal (s:={v | ∃ i r : ℝ,0<r ∧ z i r=v})
    (t:={y | cutoffFlow C.R (t,cutoffFlow C.Z (s,y))=cutoffFlow C.Z (s/Real.exp t,cutoffFlow C.R (t,y))})
    _ (isClosed_eq ((ct C.R t).comp (ct C.Z s)) ((ct C.Z _).comp (ct C.R t))) hx
  rintro _ ⟨i,r,p,rfl⟩
  change cutoffFlow C.R (_,cutoffFlow C.Z (_,_))=cutoffFlow C.Z (_,cutoffFlow C.R (_,_))
  rw [C.axial _ _ _ p,C.radial _ _ _ p,C.radial _ _ _ p,C.axial _ _ _ (mul_pos p (Real.exp_pos _))]
  rw [show r*Real.exp t*(s/Real.exp t)=r*s by field_simp; ring]

end
end Ericksen.Plane.CylinderModes
