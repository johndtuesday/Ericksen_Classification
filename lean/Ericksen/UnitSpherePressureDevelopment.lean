import Ericksen.UnitSphereDevelopment

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- Extend a unit-section pressure by affine drift in the measured time. -/
def unitSpherePressure (P : V→ℝ) (Y : Generator 1) (q : V) (k : ℝ) (x : V) :=
  P (unitOrbitFoot Y q x)+centeredLogRadius q x*k

/-- A single balanced pressure on Cartesian neighborhoods of the entire
unit section has a common slope across that section. The angular
coordinate cut does not enter the connectedness argument. -/
theorem unit_pressure_slope_exists (F : V→V) (P : V→ℝ) (Y D : Generator 1) (q : V)
    (cy : Y.field q=0) (data : unitSpherePlacement F Y D q)
    (balance : ∀ a,a≠q → centeredLogRadius q a=0 → pressureBalances (pullMetric F) P a) :
    ∃ k : ℝ,∀ a,a≠q → centeredLogRadius q a=0 → fderiv ℝ P a (Y.field a)=k := by
  let X:={z : V // z≠q}
  let foot:=fun z : X=>unitOrbitFoot Y q z.val
  let slope:=fun z : X=>fderiv ℝ P (foot z) (Y.field (foot z))
  have rank : 1<Module.rank ℝ V:=by rw [rank_fin_fun];norm_num
  have conn : IsConnected {z : V | z≠q}:=isConnected_compl_singleton_of_one_lt_rank rank q
  letI : ConnectedSpace X:=isConnected_iff_connectedSpace.mp conn
  have lc : IsLocallyConstant slope:=(IsLocallyConstant.iff_eventually_eq slope).mpr (by
    intro z;obtain ⟨away,unit,_⟩:=unit_orbit_foot_data Y q z.val cy z.2
    obtain ⟨reg,_,law⟩:=data _ away unit
    have flat:=proper_pressure_constant Y D F _ reg law P (balance _ away unit)
    have ct : ContinuousAt foot z:=(unit_orbit_foot_smooth Y q z.val z.2).continuousAt.comp continuous_subtype_val.continuousAt
    filter_upwards [ct.tendsto.eventually flat] with v hv
    exact hv)
  obtain ⟨base⟩:=(inferInstance : Nonempty X)
  refine ⟨slope base,?_⟩;intro a na ua
  have equal:=IsLocallyConstant.iff_is_const.mp lc (⟨a,na⟩ : X) base
  simpa only [slope,foot,unitOrbitFoot,ua,neg_zero,(proper_ray_time Y q a cy 0).1] using equal

/-- All finite flow shifts change the extended pressure by time times
the slope, for any prescribed section pressure values. -/
theorem unit_pressure_drift (P : V→ℝ) (Y : Generator 1) (q x : V) (k t : ℝ) (nx : x≠q) :
    unitSpherePressure P Y q k (properRay Y q x t)=unitSpherePressure P Y q k x+t*k := by
  unfold unitSpherePressure;rw [unit_orbit_foot_invariant Y q x t nx,(orbit_centered_time Y q x t nx).2];ring

/-- The pressure development is C¹ with constant work along the
generator everywhere on the punctured source. -/
theorem unit_pressure_global_slope (P : V→ℝ) (Y : Generator 1) (q : V) (k : ℝ) (cy : Y.field q=0)
    (reg : ∀ a,a≠q → centeredLogRadius q a=0 → ContDiffAt ℝ 1 P a) :
    puncturedPressureSlope (unitSpherePressure P Y q k) Y q k := by
  intro x nx
  let A:=unitSpherePressure P Y q k
  obtain ⟨na,ua,_⟩:=unit_orbit_foot_data Y q x cy nx
  have da : ContDiffAt ℝ 1 A x:=((reg _ na ua).comp x ((unit_orbit_foot_smooth Y q x nx).of_le (by decide))).add
    (((centered_log_radius_smooth q x nx).of_le (by decide)).mul contDiffAt_const)
  have jet:=(da.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt_of_eq 0 (proper_ray_time Y q x cy 0).2 (proper_ray_time Y q x cy 0).1.symm
  have drift : (fun t=>A (properRay Y q x t))=fun t=>A x+t*k:=funext fun t=>unit_pressure_drift P Y q x k t nx
  have linear : HasDerivAt (fun t : ℝ=>A x+t*k) k 0:=by simpa using ((hasDerivAt_id (0:ℝ)).mul_const k).const_add (A x)
  exact ⟨da,by simpa only [(proper_ray_time Y q x cy 0).1] using jet.unique (linear.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq drift))⟩

/-- If the physical pressure balances the trace stress near a unit mark,
its affine-drift extension agrees on a Cartesian neighborhood there. -/
theorem unit_pressure_agrees (F : V→V) (P : V→ℝ) (Y D : Generator 1) (q x : V) (k : ℝ) (cy : Y.field q=0)
    (nx : x≠q) (unit : centeredLogRadius q x=0) (reg : ContDiffAt ℝ 2 F x)
    (law : ∀ᶠ z in 𝓝 x,fderiv ℝ F z (Y.field z)=D.field (F z))
    (bal : pressureBalances (pullMetric F) P x) (val : fderiv ℝ P x (Y.field x)=k) :
    unitSpherePressure P Y q k =ᶠ[𝓝 x] P := by
  have near : Tendsto (fun z : V=>(z,-centeredLogRadius q z)) (𝓝 x) (𝓝 (x,0)):=by
    simpa [unit] using (continuousAt_id.prodMk (centered_log_radius_smooth q x nx).continuousAt.neg).tendsto
  filter_upwards [near.eventually (proper_pressure_drift Y D q cy F x reg law P bal)] with z eq
  change P (unitOrbitFoot Y q z)=P z+(-centeredLogRadius q z)*fderiv ℝ P x (Y.field x) at eq
  rw [unitSpherePressure,eq,val];ring

end
end Ericksen.Plane.Dilation
