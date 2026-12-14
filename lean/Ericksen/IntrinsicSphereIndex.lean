import Ericksen.DirectorIndexSign
import Ericksen.SphereRulerNeighborhood

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Matrix Local Phase Compatibility Frame Cartesian CylinderModes
local notation "C" => ContinuousLinearEquiv.finTwoArrow ℝ ℝ

/-- Small-circle index of the actual coordinate velocity of a sphere field.
The complex disk is centered at the specified angular label. -/
def sphereVelocityIndex (A : V → V) (U : Mat) (z : ℝ×ℝ) (k : ℤ) : Prop :=
  let J:=angularQuotientFlux A 0 U 0
  let F:=planarComplexField (chartFluxField (fun w=>(Real.sin w.1)⁻¹ • J w)) ((C).symm z)
  ∃ R : ℝ,0<R ∧ (∀ v : ℂ,‖v‖<R → (F v=0 ↔ v=0)) ∧
    ∀ r : ℝ,0<r → r<R → hasCircleIndex (fun t=>F (circleMap 0 r t)) k

/-- A constant reversal of a Cartesian sphere field preserves both its
isolated coordinate zero and the angular velocity index. -/
theorem sphere_velocity_index_neg {A : V → V} {U : Mat} {z : ℝ×ℝ} {k : ℤ}
    (idx : sphereVelocityIndex A U z k) : sphereVelocityIndex (-A) U z k := by
  let read (B : V → V) := planarComplexField
    (chartFluxField (fun w=>(Real.sin w.1)⁻¹ • angularQuotientFlux B 0 U 0 w)) ((C).symm z)
  have flip (v : ℂ) : read (-A) v= -read A v := by
    simp only [read,planarComplexField,chartFluxField,tangent_flux_neg,smul_neg,map_neg]
  obtain ⟨R,hR,isol,wind⟩ := idx
  refine ⟨R,hR,fun v hv=>?_,fun r hr small=>?_⟩
  · change read (-A) v=0 ↔ v=0;rw [flip,neg_eq_zero];exact isol v hv
  · change hasCircleIndex (fun t=>read (-A) (circleMap 0 r t)) k
    simpa only [flip] using (circle_index_neg (γ:=fun t=>read A (circleMap 0 r t)) (wind r hr small))

/-- An isolated angular zero in a regular chart gives an isolated zero
on the physical sphere itself. Only the implication from a Cartesian zero
to a zero angular reading is needed here. -/
theorem sphere_velocity_isolates {A : V → V} {U : Mat} {z : ℝ×ℝ} {k : ℤ}
    (ort : U.transpose*U=1) (det : U.det=1) (regular : Real.sin z.1≠0)
    (zero : A (regularShellMark 0 U z)=0) (idx : sphereVelocityIndex A U z k) :
    let x:=regularShellMark 0 U z
    ∀ᶠ y in 𝓝 x,dot y y=1 → (A y=0 ↔ y=x) := by
  obtain ⟨R,hR,isol,_⟩:=idx
  apply (ruler_unit_sphere_germ U ort det z regular _).mpr
  let p:=(C).symm z
  let delta:=fun w : ℝ×ℝ => planarComplexCoord ((C).symm w-p)
  have cd : Continuous delta := planarComplexCoord.continuous.comp ((C).symm.continuous.sub continuous_const)
  have dz : delta z=0:=by simp [delta,p]
  have near : ∀ᶠ w in 𝓝 z,‖delta w‖<R := cd.continuousAt.norm.eventually (gt_mem_nhds (by simpa [dz] using hR : ‖delta z‖<R))
  filter_upwards [near] with w hw
  constructor
  · intro az
    have hit := (isol (delta w) hw).mp (by simp [planarComplexField,chartFluxField,delta,p,angularQuotientFlux,az,dot])
    have eq : (C).symm w - p=0 := planarComplexCoord.injective (by simpa [delta] using hit)
    have wz : w=z := (C).symm.injective (sub_eq_zero.mp eq)
    rw [wz]
  · intro eq; rw [eq,zero]

/-- At a zero of nonpositive slope on any unit-sphere mark, an outward signed
director with intrinsically nontrivial helicity has an isolated zero of the
physical tangent field and angular-velocity index minus one in an equatorial ruler. -/
theorem outward_unit_sphere_index (e : V → V) (Y : Generator 1) (x : V)
    (center : Y.field 0=0) (sphere : dot x x=1) (ae : AnalyticAt ℝ e x)
    (unit : (fun y=>dot (e y) (e y)) =ᶠ[𝓝 x] fun _=>1)
    (bal : ∃ p,pressureBalances (Tilt.tensor e e) p x)
    (moves : Tilt.dir Y.field e =ᶠ[𝓝 x] fun y=>Y.rotation (e y))
    (zero : directorSphereField Y e x=0) (outward : 0<along e normRadius x)
    (nonpos : dot (divergence (Tilt.tensor e e) x) (Y.field x)≤0)
    (live : ¬ (∀ᶠ y in 𝓝 x,dot y y=1 → directorHelicity e y=0)) :
    (∀ᶠ y in 𝓝 x,dot y y=1 → (directorSphereField Y e y=0 ↔ y=x)) ∧
    ∃ U : Mat,U.transpose*U=1 ∧ U.det=1 ∧ regularShellMark 0 U (Real.pi/2,0)=x ∧
      sphereVelocityIndex (directorSphereField Y e) U (Real.pi/2,0) (-1) := by
  obtain ⟨U,ort,det,mark⟩:=equatorial_ruler_at_unit x sphere
  subst x
  let z : ℝ×ℝ := (Real.pi/2,0)
  have pos : 0<Real.sin z.1:=by simp [z]
  have active := fun h => live ((ruler_unit_sphere_germ U ort det z pos.ne' (fun y=>directorHelicity e y=0)).mpr h)
  have idx := (director_arbitrary_chart_index e Y U center ort det z pos ae unit bal moves zero outward nonpos active).2
  have vel := chart_flux_remove_density _ z pos (-1) idx
  exact ⟨sphere_velocity_isolates ort det pos.ne' zero vel,U,ort,det,rfl,vel⟩

/-- Intrinsic local saddle conclusion for either sign of an analytic director.
Only nontrivial helicity on the physical sphere is assumed. The regular
equatorial ruler and the sign used in the proof are both constructed. -/
theorem unit_sphere_director_index (e : V → V) (Y : Generator 1) (x : V)
    (center : Y.field 0=0) (sphere : dot x x=1) (ae : AnalyticAt ℝ e x)
    (unit : (fun y=>dot (e y) (e y)) =ᶠ[𝓝 x] fun _=>1)
    (bal : ∃ p,pressureBalances (Tilt.tensor e e) p x)
    (moves : Tilt.dir Y.field e =ᶠ[𝓝 x] fun y=>Y.rotation (e y))
    (zero : directorSphereField Y e x=0)
    (nonpos : dot (divergence (Tilt.tensor e e) x) (Y.field x)≤0)
    (live : ¬ (∀ᶠ y in 𝓝 x,dot y y=1 → directorHelicity e y=0)) :
    (∀ᶠ y in 𝓝 x,dot y y=1 → (directorSphereField Y e y=0 ↔ y=x)) ∧
    ∃ U : Mat,U.transpose*U=1 ∧ U.det=1 ∧ regularShellMark 0 U (Real.pi/2,0)=x ∧
      sphereVelocityIndex (directorSphereField Y e) U (Real.pi/2,0) (-1) := by
  by_cases pos : 0<along e normRadius x
  · exact outward_unit_sphere_index e Y x center sphere ae unit bal moves zero pos nonpos live
  have one : normRadius x=1 := by simp [normRadius,sphere]
  have neg := lt_of_le_of_ne (le_of_not_gt pos) (director_zero_radial_ne e Y one unit.self_of_nhds zero)
  have outward : 0<along (-e) normRadius x := by rw [(director_horizontal_neg Y e x).1]; linarith
  have unit' : (fun y=>dot ((-e) y) ((-e) y)) =ᶠ[𝓝 x] fun _=>1 := by
    filter_upwards [unit] with y h; simpa only [Pi.neg_apply,show dot=dotProduct from rfl,neg_dotProduct_neg] using h
  have move' : Tilt.dir Y.field (-e) =ᶠ[𝓝 x] fun y=>Y.rotation ((-e) y) := by
    filter_upwards [moves] with y h
    simpa only [Tilt.dir,fderiv_neg',ContinuousLinearMap.neg_apply,Pi.neg_apply,map_neg] using congrArg Neg.neg h
  have flip : directorSphereField Y (-e) = -directorSphereField Y e := funext fun y=>(director_horizontal_neg Y e y).2
  obtain ⟨isol,U,ort,det,mark,vel⟩:=outward_unit_sphere_index (-e) Y x center sphere ae.neg unit'
    (by rwa [director_projector_neg]) move' (by simp [flip,zero]) outward (by rwa [director_projector_neg])
    (by rwa [director_helicity_neg])
  rw [flip] at isol vel
  exact ⟨by simpa using isol,U,ort,det,mark,by simpa using sphere_velocity_index_neg vel⟩

end
end Ericksen.Plane.Dilation
