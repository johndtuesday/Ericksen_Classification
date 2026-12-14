import Ericksen.PosedKillingDevelopment
import Ericksen.KillingCylinderArea
namespace Ericksen.OneTwist
open scoped ContDiff
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Phase
noncomputable section

/-- Radius and axial position of a point of a canonical rotating development. -/
def rotationOrbitCoordinates (x : V) : ℝ × ℝ := (Real.sqrt (x 0^2+x 1^2),x 2)

/-- The true Cartesian differential of the orbit map, valid on the
whole complement of the axis, including every longitude. -/
theorem rotation_orbit_coordinate_derivative (x u : V) (hr : 0<x 0^2+x 1^2) :
    DifferentiableAt ℝ rotationOrbitCoordinates x ∧ fderiv ℝ rotationOrbitCoordinates x u=
      ((x 0*u 0+x 1*u 1)/(rotationOrbitCoordinates x).1,u 2) := by
  let pr (i : Fin 3):=(ContinuousLinearMap.proj i : V →L[ℝ] ℝ)
  have d (i : Fin 3):=(pr i).hasFDerivAt (x:=x)
  have sq:=((d 0).mul (d 0)).add ((d 1).mul (d 1))
  have nz : x 0*x 0+x 1*x 1≠0:=by simpa only [pow_two] using hr.ne'
  have rad:=(Real.hasDerivAt_sqrt nz).comp_hasFDerivAt x sq
  have row := rad.prodMk (d 2)
  let D : V →L[ℝ] ℝ × ℝ:=((1/(2*Real.sqrt (x 0*x 0+x 1*x 1))) • (x 0 • pr 0+x 0 • pr 0+(x 1 • pr 1+x 1 • pr 1))).prod (pr 2)
  have jet : HasFDerivAt rotationOrbitCoordinates D x:=by
    change HasFDerivAt (fun y : V=>(Real.sqrt (y 0^2+y 1^2),y 2)) D x
    simpa only [rotationOrbitCoordinates,pow_two,Function.comp_def,pr,ContinuousLinearMap.proj_apply,D] using row
  refine ⟨jet.differentiableAt,?_⟩
  rw [jet.fderiv]
  ext <;> simp [D,pr,rotationOrbitCoordinates,ContinuousLinearMap.smul_apply,smul_eq_mul,pow_two] <;> ring

/-- The Schur metric of an actual pure rotation agrees with the pullback
of the hyperbolic half-plane metric, on arbitrary Cartesian tangent pairs. -/
theorem rotation_orbit_metric {b : ℝ} (spin : b≠0) (x u v : V) (hr : 0<x 0^2+x 1^2) :
    let r:=(rotationOrbitCoordinates x).1
    let P:=fderiv ℝ rotationOrbitCoordinates x
    normalizedKillingMetric ((netCanonicalScrew b 0).field x) u v=
      ((P u).1*(P v).1+(P u).2*(P v).2)/(b^2*r^2) := by
  intro r P
  let Y:=(netCanonicalScrew b 0).field x
  have den : dot Y Y=b^2*(x 0^2+x 1^2):=by simp [Y,net_canonical_screw_field,dot,Fin.sum_univ_three];ring
  have pr : 0<r:=Real.sqrt_pos.mpr hr
  have rs:r^2=x 0^2+x 1^2:=Real.sq_sqrt hr.le
  change normalizedKillingMetric Y u v=_
  rw [(normalized_killing_projection _ _ _ (den.trans_ne (mul_pos (sq_pos_of_ne_zero spin) hr).ne')).2,den]
  dsimp only [P]
  rw [(rotation_orbit_coordinate_derivative x u hr).2,(rotation_orbit_coordinate_derivative x v hr).2]
  change _=((_ /r)*(_ /r)+_)/(b^2*r^2)
  simp [Y,net_canonical_screw_field,dot,Fin.sum_univ_three]
  rw [←rs]
  field_simp [spin,pr.ne']
  ring_nf
  linear_combination (u 0*v 0+u 1*v 1)*b^6*r^6*rs


/-- The orbit map of a canonically posed development, restricted to the
two horizontal clock labels. -/
def developedRotationSection (G : V → V) := rotationOrbitCoordinates ∘ G ∘ coverPlaneSlice

/-- A rotating development of a positive ruler misses its axis everywhere.
In radius-height coordinates its actual section pulls the half-plane metric
back to the same Killing Gram form on every pair of tangent vectors. -/
theorem developed_rotation_section_metric (S : ℝ × ℝ → Vec 6 × V) (w : V) (G : V → V) {b : ℝ} (spin : b≠0)
    (positive : ∀ p i,0<(S p).2 i) (weights : ∀ i,0<w i) (an : ∀ z,AnalyticAt ℝ G z)
    (met : ∀ z u v,Tilt.derivativeMetric G z u v=principalCoverMetric S 0 w z u v)
    (vert : ∀ z,fderiv ℝ G z (basisVector 2)=(netCanonicalScrew b 0).field (G z)) :
    (∀ z,0<((G z) 0)^2+((G z) 1)^2) ∧
    ∀ p,let P:=developedRotationSection G
      AnalyticAt ℝ P p ∧ 0<(P p).1 ∧ ∀ h k,
      let u:=fderiv ℝ P p h
      let v:=fderiv ℝ P p k
      (u.1*v.1+u.2*v.2)/(b^2*(P p).1^2)=killingSectionGram (killingShares S w p) h k := by
  have away (z) : 0<((G z) 0)^2+((G z) 1)^2 := by
    have nz:=cover_similarity_nonvanishing _ G z (cover_development_derivative_bijective positive 0 weights G z (met z)).1 (vert z)
    by_contra! van
    have x : (G z) 0=0:=by nlinarith [sq_nonneg ((G z) 0),sq_nonneg ((G z) 1)]
    have y : (G z) 1=0:=by nlinarith [sq_nonneg ((G z) 0),sq_nonneg ((G z) 1)]
    apply nz;rw [net_canonical_screw_field,x,y];ext i;fin_cases i <;> simp
  refine ⟨away,fun p=>?_⟩
  let z:=coverPlaneSlice p
  let x:=G z
  have c (i : Fin 3):=(ContinuousLinearMap.proj i : V →L[ℝ] ℝ).analyticAt x
  have P : AnalyticAt ℝ rotationOrbitCoordinates x:=
    (((((c 0).pow 2).add ((c 1).pow 2)).contDiffAt (n:=ω)).sqrt (away z).ne').analyticAt.prod (c 2)
  have reg:=(P.comp (an z)).comp (coverPlaneSlice.analyticAt p)
  refine ⟨reg,Real.sqrt_pos.mpr (away z),fun h k=>?_⟩
  have der (h : ℝ × ℝ) : fderiv ℝ (developedRotationSection G) p h=
      fderiv ℝ rotationOrbitCoordinates x (fderiv ℝ G z (coverPlaneSlice h)) := by
    exact DFunLike.congr_fun ((P.differentiableAt.hasFDerivAt.comp p
      ((an z).differentiableAt.hasFDerivAt.comp p coverPlaneSlice.hasFDerivAt)).fderiv) h
  dsimp only
  rw [der,der]
  exact (rotation_orbit_metric spin x _ _ (away z)).symm.trans ((vert z) ▸
    developed_killing_quotient_gram S w G p (positive p) weights (met z) h k)

end
end Ericksen.OneTwist
