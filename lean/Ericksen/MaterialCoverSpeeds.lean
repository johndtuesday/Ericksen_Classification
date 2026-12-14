import Ericksen.MaterialCoverCoordinates
namespace Ericksen.OneTwist
open Set Filter Topology Metric Matrix Ericksen.Local Ericksen.Frame Ericksen.Compatibility Ericksen.Plane.CylinderModes
noncomputable section

/-- Vary the common clock at a fixed pair of principal parameters. -/
def coverVertical (z : V) (t : ℝ) : V := ![z 0,z 1,t]

/-- The vertical parameter line passes through the given point and has
constant velocity equal to the common parameter direction. -/
theorem cover_vertical_direction (z : V) (t : ℝ) :
    coverVertical z (z 2)=z ∧ HasDerivAt (coverVertical z) (basisVector 2) t := by
  constructor
  · ext i;fin_cases i <;> rfl
  · apply hasDerivAt_pi.mpr
    intro i;fin_cases i
    · exact hasDerivAt_const t (z 0)
    · exact hasDerivAt_const t (z 1)
    · exact hasDerivAt_id t

/-- A local vertical scalar transport equation integrates over a whole
neighborhood of the marked three-clock point, uniformly in the other two
coordinates. Only derivatives on that neighborhood enter. -/
theorem cover_vertical_exponential (T : V → ℝ) (a : ℝ)
    (law : ∀ᶠ y in 𝓝 0,HasDerivAt (fun s=>T (coverVertical y s)) (a*T y) (y 2)) :
    ∀ᶠ y in 𝓝 0,T y=Real.exp (a*y 2)*T (coverVertical y 0) := by
  obtain ⟨r,hr,inside⟩:=Metric.mem_nhds_iff.mp law
  filter_upwards [ball_mem_nhds (0:V) hr] with y hy
  have coord:= (pi_norm_lt_iff hr).mp (show ‖y‖<r by simpa only [mem_ball,dist_zero_right] using hy)
  have sub (s : ℝ) (hs : s∈ball 0 r) : coverVertical y s∈ball (0:V) r := by
    rw [mem_ball,dist_zero_right,pi_norm_lt_iff hr]
    intro i;fin_cases i
    · exact coord 0
    · exact coord 1
    · simpa only [mem_ball,dist_zero_right] using hs
  have curve (s : ℝ) (hs : s∈ball 0 r) :
      HasDerivAt (fun v=>T (coverVertical y v)) (a*T (coverVertical y s)) s := inside (sub s hs)
  have model (s : ℝ) : HasDerivAt (fun t=>Real.exp (a*t)*T (coverVertical y 0)) (a*(Real.exp (a*s)*T (coverVertical y 0))) s := by
    convert ((((hasDerivAt_id s).const_mul a).exp).mul_const (T (coverVertical y 0))) using 1
    simp;ring
  have same:=connected_ode_agreement (F:=fun z : ℝ=>a*z) (contDiff_const.mul contDiff_id) isOpen_ball
    (convex_ball (0:ℝ) r).isPreconnected (mem_ball_self hr)
    (f:=fun t=>T (coverVertical y t)) (g:=fun t=>Real.exp (a*t)*T (coverVertical y 0))
    (by simp) curve (fun t _=>model t) (show y 2∈ball (0:ℝ) r by simpa only [mem_ball,dist_zero_right] using coord 2)
  simpa only [(cover_vertical_direction y 0).1] using same

set_option maxHeartbeats 550000 in
/-- The signed cover speeds agree locally with the measured material
speeds in all three parameters. This extends the horizontal matching
by integrating the common similarity drift along vertical lines. -/
theorem physical_material_cover_speeds {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} {γ : ℝ} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X γ y) :
    let o:=F.base.coords
    let C:=materialCoverMap o (X o) (fun i=>netAxisRate L X γ i o)
    let S:=workParameterPlane pos inj γ (physicalWorkLift L X o)
    ∀ᶠ z in 𝓝 0,∀ i,netSpeed L X i (C z)=principalCoverSpeed S γ i z := by
  let o:=F.base.coords
  let A:=fun i=>netAxisRate L X γ i o
  let C:=materialCoverMap o (X o) A
  let S:=workParameterPlane pos inj γ (physicalWorkLift L X o)
  have rc:=material_cover_regular o (X o) A
  have cont : Tendsto C (𝓝 0) (𝓝 o) := rc.2 ▸ (rc.1 0).continuousAt.tendsto
  have pr : Continuous (fun z : V=>(z 0,z 1)):=(continuous_apply 0).prodMk (continuous_apply 1)
  apply eventually_all.mpr
  intro i
  have ode : ∀ᶠ z in 𝓝 0,HasDerivAt (fun t=>netSpeed L X i (C (coverVertical z t))) (-γ*netSpeed L X i (C z)) (z 2) := by
    filter_upwards [cont.eventually (net.2.2.2.and law),physical_material_cover_derivative inj net law] with z hp dc
    have center:=(cover_vertical_direction z 0).1
    have vert:= (cover_vertical_direction z (z 2)).2
    have cm : HasDerivAt (fun t=>C (coverVertical z t)) (X (C z)) (z 2) := by
      have cv:=((rc.1 (coverVertical z (z 2))).differentiableAt.hasFDerivAt.comp_hasDerivAt _ vert)
      rw [center] at cv
      apply cv.congr_deriv
      ext j
      rw [dc]
      have unit : principalCoverRead j (basisVector 2)=1 := by fin_cases j <;> simp +decide [principalCoverRead,basisVector]
      rw [unit,mul_one]
    have reg : DifferentiableAt ℝ (netSpeed L X i) (C z) :=
      ((hp.1.1 i).differentiableAt (by decide)).exp.mul (differentiableAt_pi.mp hp.2.1 i)
    have reg' : DifferentiableAt ℝ (netSpeed L X i) (C (coverVertical z (z 2))) := center.symm ▸ reg
    have dv:=reg'.hasFDerivAt.comp_hasDerivAt (z 2) cm
    rw [center] at dv
    have drift := net_similarity_speed_drift (fun k=>(hp.1.1 k).differentiableAt (by decide)) (inv_injective.comp inj) hp.2 i
    change fderiv ℝ (netSpeed L X i) (C z) (X (C z))=_ at drift
    rw [drift] at dv
    exact dv
  filter_upwards [cover_vertical_exponential (fun z=>netSpeed L X i (C z)) (-γ) ode,
    pr.continuousAt.tendsto.eventually (physical_work_plane_continuation pos inj net law).1] with z expEq eq
  change netSpeed L X i (C z)=Real.exp (-γ*z 2)*(S (z 0,z 1)).2 i
  rw [expEq]
  congr 1
  change netSpeed L X i (materialCoverMap o (X o) A ![z 0,z 1,0])=_
  rw [material_cover_section]
  exact (congrArg (fun x : Vec 6 × V=>x.2 i) eq).symm
end
end Ericksen.OneTwist
