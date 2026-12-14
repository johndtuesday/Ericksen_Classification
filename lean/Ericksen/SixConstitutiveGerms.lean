import Ericksen.PhysicalInvariantDifferentials
import Ericksen.CriticalVariableAssembly
import Ericksen.RegularInvariantBall

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- The six real energies in Table 9, in the order of the paper. Their
arguments are the two spatial strain invariants. -/
def sixTrialEnergy (i:Fin 6) (q:Pair) : ℝ :=
  let s:=q 0;let t:=q 1
  (![s,t,(s^2-t^2)/2,s*t,(s^3-3*s*t^2)/6,(3*s^2*t-t^3)/6]:Fin 6→ℝ) i

/-- All six energies have the regularity demanded by the original
universal equilibrium predicate. -/
theorem six_trial_smooth (i:Fin 6) : ContDiff ℝ ∞ (sixTrialEnergy i) := by
  have pr (j:Fin 2):ContDiff ℝ ∞ (fun q:Pair=>q j):=(ContinuousLinearMap.proj j : Pair→L[ℝ]ℝ).contDiff
  fin_cases i
  · exact pr 0
  · exact pr 1
  · exact (((pr 0).pow 2).sub ((pr 1).pow 2)).div_const _
  · exact (pr 0).mul (pr 1)
  · exact (((pr 0).pow 3).sub ((contDiff_const.mul (pr 0)).mul ((pr 1).pow 2))).div_const _
  · exact (((contDiff_const.mul ((pr 0).pow 2)).mul (pr 1)).sub ((pr 1).pow 3)).div_const _

/-- Universal equilibrium produces one fixed pressure per trial and one
shared open current neighborhood. Each of the six pressures remains valid
as a pressure germ at every point in that neighborhood. -/
theorem six_physical_pressure_germs {c:Chart} (inc:incompressible c) :
    ∃ p:Fin 6→V→ℝ,∀ᶠ y in 𝓝 (placed c c.base.coords),
      ∀ i:Fin 6,pressureBalances (elastic c (sixTrialEnergy i)) (p i) y := by
  have each (i:Fin 6):∃ p:V→ℝ,pressureBalances (elastic c (sixTrialEnergy i)) p (placed c c.base.coords):=by
    obtain ⟨p,N,op,mem,_,eq⟩:=inc.2 univ (sixTrialEnergy i) isOpen_univ (mem_univ _) ((six_trial_smooth i).of_le (by decide)).contDiffOn
    exact ⟨p,Filter.mem_of_superset (op.mem_nhds mem) fun y hy=>(eq y hy).2⟩
  choose p law using each
  exact ⟨p,Filter.eventually_all.mpr fun i=>eventually_eventually_nhds.mpr (law i)⟩

/-- The exact regular physical data available before spectral
reconstruction. One current invariant is regular and differs from three,
multiplicity is fixed in the discriminant sense, and all six pressure
germs coexist with unit Cartesian volume on the same ball. -/
def regularSixTestBall (c:Chart) (z:V) (r:ℝ) : Prop :=
  let U:=Metric.ball z r;let I:=fun y=>tracePair (spatialB c y)
  0<r ∧ U⊆c.target ∧
    (∀ y∈U,(spatialB c y).det=1) ∧
    (∃ p:Fin 6→V→ℝ,∀ y∈U,∀ i,pressureBalances (elastic c (sixTrialEnergy i)) (p i) y) ∧
    (∃ j:Fin 2,∀ y∈U,fderiv ℝ (fun q=>I q j) y≠0 ∧ I y j≠3) ∧
    ((∀ y∈U,strainDiscriminant (I y 0) (I y 1)=0) ∨ ∀ y∈U,strainDiscriminant (I y 0) (I y 1)≠0)

/-- Select a regular six-test ball inside any prescribed material
neighborhood of a variable-invariant germ, with the six pressure functions
and physical inverse coordinates taken from the original chart. -/
theorem select_regular_six_test_ball {c:Chart} (inc:incompressible c)
    (vary:∀ s:ℝ,0<s → ∃ y∈Metric.ball (placed c c.base.coords) s,∃ w∈Metric.ball (placed c c.base.coords) s,
      tracePair (spatialB c y)≠tracePair (spatialB c w)) {R:ℝ} (pr:0<R) :
    ∃ (z:V) (r:ℝ),regularSixTestBall c z r ∧
      ∀ y∈Metric.ball z r,inverseCoord c y∈Metric.ball c.base.coords R := by
  let o:=placed c c.base.coords
  have target:o∈c.target:=c.mapsTo _ c.hasBase
  have at0:inverseCoord c o=c.base.coords:=congrArg Material.coords (c.leftInv _ c.hasBase)
  have back:ContinuousAt (inverseCoord c) o:=(c.smoothInverse.contDiffAt (c.openTarget.mem_nhds target)).continuousAt
  obtain ⟨p,germs⟩:=six_physical_pressure_germs inc
  have inside:∀ᶠ y in 𝓝 o,y∈c.target ∧ inverseCoord c y∈Metric.ball c.base.coords R ∧
      (spatialB c y).det=1 ∧ ∀ i,pressureBalances (elastic c (sixTrialEnergy i)) (p i) y:=
    Filter.Eventually.and (c.openTarget.mem_nhds target) (Filter.Eventually.and
      (back.tendsto.eventually (at0.symm ▸ Metric.ball_mem_nhds _ pr)) (Filter.Eventually.and (spatial_isochoric_determinant inc.1) germs))
  obtain ⟨s,ps,hood⟩:=Metric.mem_nhds_iff.mp inside
  obtain ⟨a,ha,b,hb,diff⟩:=vary s ps
  obtain ⟨j,z,r,pr',sub,active,mult⟩:=physical_regular_invariant_ball c Metric.isOpen_ball (convex_ball o s).isPreconnected (fun y hy=>(hood hy).1) ha hb diff
  exact ⟨z,r,⟨pr',fun y hy=>(hood (sub hy)).1,fun y hy=>(hood (sub hy)).2.2.1,⟨p,fun y hy=>(hood (sub hy)).2.2.2⟩,⟨j,active⟩,mult⟩,fun y hy=>(hood (sub hy)).2.1⟩
end
end Ericksen.Variable
