import Ericksen.PhysicalTwoTwistExclusion
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
  Ericksen.Plane.Dilation Ericksen.Plane.CylinderModes Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- Three smooth closed covectors with positively oriented values at the
mark integrate simultaneously. The inverse chart pulls each given covector
back to its prescribed coordinate covector on the same open germ. -/
theorem integrated_principal_coframe {a : Fin 3 → LeafForm} {z : V}
    (sm : ∀ᶠ y in 𝓝 z,∀ i,ContDiffAt ℝ ∞ (a i) y)
    (closed : ∀ᶠ y in 𝓝 z,∀ i S T,leafExterior (a i) y S T=0)
    (pos : 0<(Matrix.of (fun i j=>a i z (basisVector j)) : Mat).det) :
    ∃ F : Chart,placed F F.base.coords=z ∧
      ∀ᶠ y in 𝓝 F.base.coords,∀ i S,leafPull (placed F) (a i) y S=S i := by
  choose T prim using fun i=>smooth_leaf_primitive (sm.mono fun _ h=>h i) (closed.mono fun _ h=>h i)
  let chartRead:=fun y i=>T i y
  let D:=fun y=>ContinuousLinearMap.pi (fun i=>a i y)
  have data : ∀ᶠ y in 𝓝 z,ContDiffAt ℝ ∞ chartRead y ∧ HasFDerivAt chartRead (D y) y := by
    filter_upwards [eventually_all.mpr prim] with y h
    exact ⟨contDiffAt_pi.mpr fun i=>(h i).1,hasFDerivAt_pi.mpr fun i=>(h i).2⟩
  have mat : jac chartRead z=Matrix.of (fun i j=>a i z (basisVector j)) := by
    ext i j;unfold jac;rw [data.self_of_nhds.2.fderiv];rfl
  obtain ⟨F,mark,_,inverse⟩:=inverse_leaf_readings (data.mono fun _ h=>h.1) (mat ▸ pos)
  have lim : Tendsto (placed F) (𝓝 F.base.coords) (𝓝 z):=mark ▸
    (F.smooth.contDiffAt (F.openSource.mem_nhds F.hasBase)).continuousAt.tendsto
  refine ⟨F,mark,?_⟩
  filter_upwards [inverse,lim.eventually data] with y h dy
  intro i S
  have eq:=h S
  rw [dy.2.fderiv] at eq
  exact congrFun eq i

/-- With vanishing signed twists the three physical projector pressures
give smooth closed scaled principal covectors. The additive normalization
holds simultaneously for their three potentials. -/
theorem physical_closed_principal_coframe {d : V} (f : BasedFrame d) (inj : Function.Injective d)
    (zero : ∀ᶠ t in 𝓝 f.point,∀ i,principalTwist f.axes i t=0) :
    ∃ p : Fin 3 → V → ℝ,(∀ y,∑ i,p i y=0) ∧
      (∀ i,pressureBalances (Tilt.tensor (principalColumn f.axes i) (principalColumn f.axes i)) (p i) f.point) ∧
      ∀ᶠ y in 𝓝 f.point,∀ i,ContDiffAt ℝ ∞ (p i) y ∧
        ContDiffAt ℝ ∞ (pressureLeafForm (principalColumn f.axes i) (p i)) y ∧
        ∀ S T,leafExterior (pressureLeafForm (principalColumn f.axes i) (p i)) y S T=0 := by
  obtain ⟨p,sum,bal,reg⟩:=physical_leaf_pressures f inj
  refine ⟨p,fun y=>by simpa only [Fin.sum_univ_three] using sum y,bal,?_⟩
  have bp:=eventually_all.mpr (fun i=>eventually_eventually_nhds.mpr (bal i))
  filter_upwards [f.frame,eventually_eventually_nhds.mpr f.frame,reg,bp,zero,physical_leaf_twist_zero_iff f]
    with y fr loc sy hy vanish sign
  intro i
  have smooth : ContDiffAt ℝ ∞ (principalColumn f.axes i) y:=contDiffAt_pi.mpr fun j=>by
    simpa only [principalColumn_apply] using fr.2.2.2 j i
  refine ⟨sy i,pressure_leaf_form_smooth smooth (sy i),fun S T=>?_⟩
  simpa only [(sign i).mp (vanish i),mul_zero,zero_mul] using
    principal_leaf_exterior i (loc.mono fun _ h=>h.2.1) fr.1 (sum y) (smooth.differentiableAt (by decide)) (hy i) S T
end
end Ericksen.OneTwist
