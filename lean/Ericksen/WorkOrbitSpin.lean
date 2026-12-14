import Ericksen.PrincipalWorkCharges
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- Work entries by ordered pair in the (a,b,c,d,e,f) convention. -/
def workPairTable (u : Vec 6) : Mat :=
  ![![0,u 0,u 1],![u 2,0,u 3],![u 4,u 5,0]]

/-- The cyclic spin coordinates of an arbitrary work state. -/
def workOrbitSpin (t : V) (u : Vec 6) : V :=
  ![t 1*u 3-t 2*u 5,t 2*u 4-t 0*u 1,t 0*u 0-t 1*u 2]

/-- The six-coordinate spin map is precisely the cyclic readout on pairs. -/
theorem work_orbit_spin_eq (t : V) (u : Vec 6) :
    workOrbitSpin t u = netWorkSpin t (workPairTable u) := by
  ext l; fin_cases l <;> rfl

/-- Each spin map is linear, with the same differential at every state. -/
theorem work_orbit_spin_derivative (t : V) (u v : Vec 6) :
    HasDerivAt (fun s : ℝ=>workOrbitSpin t (u+s • v)) (workOrbitSpin t v) 0 := by
  have d (i : Fin 6) : HasDerivAt (fun s : ℝ=>(u+s • v) i) (v i) 0 := by
    simpa using ((hasDerivAt_id 0).mul_const (v i)).const_add (u i)
  apply hasDerivAt_pi.mpr
  intro i;fin_cases i
  · exact ((d 3).const_mul (t 1)).sub ((d 5).const_mul (t 2))
  · exact ((d 4).const_mul (t 2)).sub ((d 1).const_mul (t 0))
  · exact ((d 0).const_mul (t 0)).sub ((d 2).const_mul (t 1))

/-- The first or second printed work field selected by its flow parameter. -/
def workOrbitField (d : V) (r : Fin 2) (u : Vec 6) :=
  if r=0 then netFirstWorkField (netWorkLambda d) u else netSecondWorkField (netWorkLambda d) u

/-- Both printed systems induce the spin transport law throughout work
space, for the unit ruler and the second ruler. -/
theorem work_orbit_spin_transport {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (r : Fin 2) (u : Vec 6) (t : V) (ht : t=(fun _=>1) ∨ t=d) :
    workOrbitSpin t (workOrbitField d r u) =
      fun l=>netSpinRate t (workPairTable u) (workOrbitSpin t u) r.castSucc l := by
  have gaps:=net_work_gaps inj
  have g (i j : Fin 3) (h : i≠j) := sub_ne_zero.mpr (inj.ne h)
  have g01:=g 0 1 (by decide)
  have g02:=g 0 2 (by decide)
  have g12:=g 1 2 (by decide)
  have nz (i : Fin 3) := (pos i).ne'
  rcases ht with rfl|rfl <;> ext l <;> fin_cases r <;> fin_cases l <;>
    simp [workOrbitSpin,workOrbitField,netFirstWorkField,netSecondWorkField,netSpinRate,
      workPairTable,Fin.sum_univ_three,gaps.2.2.2.2,gaps.2.2.2.1,netWorkLambda] <;>
    (try field_simp [g01,g02,g12,nz]) <;> ring
end
end Ericksen.OneTwist
