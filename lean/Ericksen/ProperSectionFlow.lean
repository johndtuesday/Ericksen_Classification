import Ericksen.ProperRayTransport

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes KillingFlow
open scoped ContDiff

/-- Time in this section chart is the zoom time. Restore the physical section,
flow by its original generator for scale times time, then return to zoom units. -/
def properSectionFlow (s : OrbitSection) (Y : Generator 1) (q : V) (z : V) : V :=
  zoomAt s.origin s.scale (properRay Y q (physicalPoint s (orbitProjection z)) (s.scale*z 2))

/-- Restoring the normalized flow chart recovers the exact finite physical ray. -/
theorem proper_flow_restored (s : OrbitSection) (Y : Generator 1) (q z : V) (nz : s.scale≠0) :
    undilate s.origin s.scale (properSectionFlow s Y q z)=properRay Y q (physicalPoint s (orbitProjection z)) (s.scale*z 2) :=
  undilate_zoomAt _ nz _

/-- The zero-time trace is the prescribed normalized section. -/
theorem proper_flow_slice (s : OrbitSection) (Y : Generator 1) (q : V) (x : P) (nz : s.scale≠0) :
    properSectionFlow s Y q (sliceMap x)=s.position x := by
  simp [properSectionFlow,labels_slice,time_slice,properRay,rotation_zero,physicalPoint,zoomAt_undilate _ nz]

/-- The proper section chart inherits any specified finite smoothness order
from the transverse section. -/
theorem proper_flow_regular (s : OrbitSection) (Y : Generator 1) (q z : V) (n : ℕ)
    (reg : ContDiffAt ℝ n s.position (orbitProjection z)) : ContDiffAt ℝ n (properSectionFlow s Y q) z := by
  let W:=sphereRotation 0 Y.spin
  let T:=fun z : V=>s.scale*z 2
  have t : ContDiff ℝ n T:=contDiff_const.mul (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℝ) 2).contDiff
  have a : ContDiffAt ℝ n (fun w=>physicalPoint s (orbitProjection w)-q) z :=
    (contDiffAt_const.add (contDiffAt_const.smul (reg.comp z orbitProjection.contDiff.contDiffAt))).sub contDiffAt_const
  have rot := ((smooth W n).comp t).contDiffAt (x:=z) |>.clm_apply (a.prodMk (contDiffAt_const (c:=(0:ℝ))))
  exact contDiffAt_const.smul ((contDiffAt_const.add (t.exp.contDiffAt.smul rot.fst)).sub contDiffAt_const)

/-- Along a vertical line through the section the normalized derivative at
zero is the unscaled, true proper velocity at the restored point. -/
theorem proper_flow_time_column (s : OrbitSection) (Y : Generator 1) (q : V) (x : P)
    (cen : Y.field q=0) (nz : s.scale≠0) :
    HasDerivAt (fun t : ℝ=>properSectionFlow s Y q (sliceMap x+t • basisVector 2)) (Y.field (physicalPoint s x)) 0 := by
  have proj (t : ℝ) : orbitProjection (sliceMap x+t • basisVector 2)=x := by
    funext j;fin_cases j <;> simp [orbitProjection,sliceMap,basisVector,Matrix.cons_val,Fin.succ]
  have last (t : ℝ) : (sliceMap x+t • basisVector 2 : V) 2=t:=by simp [sliceMap,basisVector,Matrix.cons_val,Fin.succ]
  simp only [properSectionFlow,proj,last,zoomAt]
  have h:=((proper_ray_time Y q (physicalPoint s x) cen (s.scale*0)).2.scomp 0 ((hasDerivAt_id (0:ℝ)).const_mul s.scale))
  simpa [smul_smul,nz,(proper_ray_time Y q (physicalPoint s x) cen 0).1] using (h.sub_const s.origin).const_smul s.scale⁻¹

/-- The three zero-time columns are the two actual label derivatives and the
proper velocity evaluated at the restored position. -/
theorem proper_flow_basis (s : OrbitSection) (Y : Generator 1) (q : V) (x : P)
    (cen : Y.field q=0) (nz : s.scale≠0) (reg : ContDiffAt ℝ 1 s.position x) :
    chartJac (properSectionFlow s Y q) (sliceMap x)=(properOrbitReading Y s x).axes x := by
  let F:=properSectionFlow s Y q
  have df : DifferentiableAt ℝ F (sliceMap x):=(proper_flow_regular s Y q _ 1 (by simpa only [labels_slice] using reg)).differentiableAt le_rfl
  have eq : F ∘ sliceMap=s.position:=funext fun z=>proper_flow_slice s Y q z nz
  have row (j : Fin 2) : fderiv ℝ F (sliceMap x) (basisVector j.castSucc)=dir (basisVector j) s.position x:=by
    have sb : sliceMap (basisVector j)=basisVector j.castSucc:=by
      funext k;fin_cases j <;> fin_cases k <;> simp [sliceMap,basisVector,Matrix.cons_val,Fin.succ]
    have d:=df.hasFDerivAt.comp x sliceMap.hasFDerivAt
    rw [eq] at d
    simp only [dir,d.fderiv,ContinuousLinearMap.comp_apply,sb]
  have path : HasDerivAt (fun t : ℝ=>sliceMap x+t • basisVector 2) (basisVector 2) 0:=by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const (basisVector 2 : V)).const_add (sliceMap x))
  have d:=(df.hasFDerivAt.comp_hasDerivAt_of_eq 0 path (by simp)).unique (proper_flow_time_column s Y q x cen nz)
  rw [chartJac_eq df];ext i j;fin_cases j
  · exact congrFun (row 0) i
  · exact congrFun (row 1) i
  · change fderiv ℝ F _ _ i=(properOrbitReading Y s x).velocity x i
    rw [proper_reading_velocity];exact congrFun d i

end
end Ericksen.Plane.Dilation
