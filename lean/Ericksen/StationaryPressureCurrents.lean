import Ericksen.CylinderAxialOrderTwo

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility

/-- Along a first-jet variation with stationary meridian columns and the Cartesian angular rotation law, the two constitutive force differentials have a common chain rule. -/
theorem stress_current_differential (b : Bool) (J U : StrainOne)
    (jr : J.2 0=0) (jz : J.2 2=0) (ja : J.2 1=turningEntry J.1)
    (ua : U.2 1=turningEntry U.1) :
    let D := fun i j=>fderiv ℝ (fun C => jetStress b C i j) J.1
    fderiv ℝ (forceReading b 1) J U=D 1 0 (U.2 0)+D 0 1 U.1+D 1 0 U.1+D 1 2 (U.2 2) := by
  intro D
  let L : ℝ →L[ℝ] StrainOne := (ContinuousLinearMap.id ℝ ℝ).smulRight U
  let q := fun t : ℝ => J+L t
  have path : HasDerivAt q U 0 := by
    simpa [q,L] using ((hasDerivAt_const (0:ℝ) J).add (L.hasDerivAt (x:=(0:ℝ))))
  have at0 : q 0=J := by simp [q]
  have der := (force_reading_analytic b 1 J).differentiableAt.hasFDerivAt
  have left := (at0 ▸ der : HasFDerivAt (forceReading b 1) (fderiv ℝ (forceReading b 1) J) (q 0)).comp_hasDerivAt 0 path
  let C := fun t => (q t).1
  have dc : HasDerivAt C U.1 0 := path.fst
  have c0 : C 0=J.1 := congrArg Prod.fst at0
  let f := fun i j (T : RulerColumns) => jetStress b T i j
  have rder (i j : Fin 3) (X : RulerColumns) : HasDerivAt (fun t : ℝ=>t * fderiv ℝ (f i j) (C t) X) (D i j X) 0 := by
    have af : AnalyticAt ℝ (fun z=>fderiv ℝ (f i j) z X) (C 0) := ((ContinuousLinearMap.apply ℝ ℝ X).analyticAt _).comp (jet_stress_analytic b i j (C 0)).fderiv
    have dh := (af.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 dc)
    simpa [D,f,c0] using ((hasDerivAt_id (0:ℝ)).mul dh)
  have sd (i j : Fin 3) := ((jet_stress_analytic b i j (C 0)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 dc)
  have eq : forceReading b 1 ∘ q=fun t=>t*fderiv ℝ (f 1 0) (C t) (U.2 0)+
      f 0 1 (C t)+f 1 0 (C t)+t*fderiv ℝ (f 1 2) (C t) (U.2 2) := by
    funext t
    have radial : (q t).2 0=t • U.2 0 := by change J.2 0+t • U.2 0=_;rw [jr,zero_add]
    have axial : (q t).2 2=t • U.2 2 := by change J.2 2+t • U.2 2=_;rw [jz,zero_add]
    have ang : (q t).2 1=turningEntry (C t) := by
      ext i j
      change (J.2 1) i j+t*(U.2 1) i j=_
      rw [ja,ua];fin_cases i <;> fin_cases j <;> simp [turningEntry,C,q,L] <;> ring
    change (∑ a,fderiv ℝ (f 1 a) (C t) ((q t).2 a))=_
    rw [Fin.sum_univ_three,radial,axial,ang,map_smul,map_smul,stress_turning_differential]
    change t*fderiv ℝ (f 1 0) (C t) (U.2 0)+(f 0 1 (C t)+f 1 0 (C t))+t*fderiv ℝ (f 1 2) (C t) (U.2 2)=_;ring
  have right := (((rder 1 0 (U.2 0)).add (sd 0 1)).add (sd 1 0)).add (rder 1 2 (U.2 2))
  rw [eq] at left
  simpa [c0,f,D] using left.unique right

end
end Ericksen.Plane.CylinderModes
