import Ericksen.PureDilationRadialTwist

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- On a spectral germ, if a continuous vector field is principal at every nearby
point, one fixed principal value works locally at each mark with nonzero velocity.
No choice of eigenvalue is required to be continuous. -/
theorem principal_velocity_label {d : V} {A T : V → Mat} {x : V} (Y : V → V) (cy : ContinuousAt Y x) (spec : spectralGerm d T A x)
    (off : Y x≠0) (eig : ∀ᶠ y in 𝓝 x,∃ a : ℝ,(T y).mulVec (Y y)=a • (Y y)) :
    ∃ i,∀ᶠ y in 𝓝 x,(T y).mulVec (Y y)=d i • (Y y) := by
  let w:=fun y=>(A y).transpose.mulVec (Y y)
  have restore : (A x).mulVec (w x)=Y x:=by simp [w,mulVec_mulVec,mul_eq_one_comm.mp spec.self_of_nhds.1]
  obtain ⟨i,ni⟩ : ∃ i,w x i≠0:=by
    by_contra! all
    rw [show w x=0 from funext all,mulVec_zero] at restore
    exact off restore.symm
  have ct (j : Fin 3) : ContinuousAt (fun y=>A y j i*Y y j) x:=
    (spec.self_of_nhds.2.2 j i).continuousAt.mul (continuousAt_pi.mp cy j)
  have wc : ContinuousAt (fun y=>w y i) x:=by
    simpa [w,mulVec,dotProduct,Fin.sum_univ_three] using ((ct 0).add (ct 1)).add (ct 2)
  refine ⟨i,?_⟩
  filter_upwards [spec,eig,wc.eventually_ne ni] with y sp e nonzero
  obtain ⟨a,h⟩:=e
  have col:=congrArg ((A y).transpose.mulVec ·) h
  change (A y).transpose.mulVec ((T y).mulVec (Y y))=(A y).transpose.mulVec (a • (Y y)) at col
  rw [sp.2.1,BlockStress.conjugate,mulVec_mulVec,←Matrix.mul_assoc,←Matrix.mul_assoc,sp.1,one_mul,←mulVec_mulVec,mulVec_smul] at col
  have m : d i*w y i=a*w y i:=by simpa [w,mulVec_diagonal] using congrFun col i
  rw [mul_right_cancel₀ nonzero m];exact h

/-- On a spectral germ, if the radial vector is principal at every nearby
point, one fixed principal value works locally at each noncentral mark.
No choice of eigenvalue is required to be continuous. -/
theorem radial_principal_label {d : V} {A T : V → Mat} {x p : V} (spec : spectralGerm d T A x)
    (off : x≠p) (eig : ∀ᶠ y in 𝓝 x,∃ a : ℝ,(T y).mulVec (y-p)=a • (y-p)) :
    ∃ i,∀ᶠ y in 𝓝 x,(T y).mulVec (y-p)=d i • (y-p) :=
  principal_velocity_label (fun y=>y-p) (continuousAt_id.sub continuousAt_const) spec (sub_ne_zero.mpr off) eig

/-- A radial principal direction on an open spectral patch forces a zero
twist at its mark, including a mark at the center where the radial vector
itself vanishes. The spectral labels are positive or negative arbitrarily. -/
theorem radial_principal_germ_loses_twist {d : V} (inj : Function.Injective d) {A T : V → Mat} {x p : V}
    (spec : spectralGerm d T A x)
    (eig : ∀ᶠ y in 𝓝 x,∃ a : ℝ,(T y).mulVec (y-p)=a • (y-p)) :
    ∃ i,principalTwist A i x=0 := by
  by_contra! full
  have nonzero : ∀ᶠ y in 𝓝 x,∀ i,principalTwist A i y≠0:=by
    rw [Filter.eventually_all];intro i
    exact (principalTwist_continuousAt spec.self_of_nhds.2.2 i).eventually_ne (full i)
  have near:=((eventually_eventually_nhds.mpr spec).and (eventually_eventually_nhds.mpr eig)).and nonzero
  have existsOff : ∃ y,y≠p ∧ spectralGerm d T A y ∧
      (∀ᶠ z in 𝓝 y,∃ a : ℝ,(T z).mulVec (z-p)=a • (z-p)) ∧ ∀ i,principalTwist A i y≠0 := by
    by_cases eq : x=p
    · subst p
      obtain ⟨y,hy,ne⟩:=((near.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : ∀ᶠ y in 𝓝[≠] x,y∈({x}ᶜ : Set V))).exists
      exact ⟨y,ne,hy.1.1,hy.1.2,hy.2⟩
    · exact ⟨x,eq,spec,eig,full⟩
  obtain ⟨y,off,sp,eg,nz⟩:=existsOff
  obtain ⟨i,fix⟩:=radial_principal_label sp off eg
  obtain ⟨j,_,z⟩:=radial_eigenvector_zero_twist inj sp off fix
  exact nz j z

/-- A material eigenvector is pushed to a spatial eigenvector with the
same eigenvalue by the derivative of the actual chart. -/
theorem push_principal_column (c : Chart) (x v : V) (hx : x∈c.source) (a : ℝ)
    (h : (pullMetric (placed c) x).mulVec v=a • v) :
    (spatialB c (placed c x)).mulVec (fderiv ℝ (placed c) x v)=a • fderiv ℝ (placed c) x v := by
  let G:=placed c
  have df : DifferentiableAt ℝ G x:=(c.smooth.contDiffAt (c.openSource.mem_nhds hx)).differentiableAt (by simp)
  change (gradient c.place (c.inverse (c.place ⟨x⟩)).coords*(gradient c.place (c.inverse (c.place ⟨x⟩)).coords).transpose).mulVec _=_
  rw [c.leftInv x hx]
  change (jac G x*(jac G x).transpose).mulVec (fderiv ℝ G x v)=_
  change ((chartJac G x).transpose * chartJac G x).mulVec v=a • v at h
  rw [chartJac_eq df] at h
  change (jac G x*(jac G x).transpose).mulVec (fderiv ℝ G x v)=a • fderiv ℝ G x v
  simp only [←mat_action,←mulVec_mulVec] at h ⊢
  rw [h,mulVec_smul]

/-- If the matched material proper field is principal throughout a germ,
the pure spatial radius is principal throughout the corresponding spatial germ. -/
theorem mixed_principal_radial (c : Chart) (Y : Generator 1) (p : V)
    (eu : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (Y.field x)=placed c x-p)
    (pr : ∀ᶠ x in 𝓝 c.base.coords,∃ a : ℝ,(pullMetric (placed c) x).mulVec (Y.field x)=a • Y.field x) :
    ∀ᶠ y in 𝓝 (placed c c.base.coords),∃ a : ℝ,(spatialB c y).mulVec (y-p)=a • (y-p) := by
  rw [←show map (placed c) (𝓝 c.base.coords)=𝓝 (placed c c.base.coords) from F3.place_map_nhds c c.hasBase]
  change ∀ᶠ x in 𝓝 c.base.coords,_
  filter_upwards [c.openSource.mem_nhds c.hasBase,eu,pr] with x hx e h
  obtain ⟨a,m⟩:=h
  exact ⟨a,e ▸ push_principal_column c x (Y.field x) hx a m⟩

end
end Ericksen.Plane.Dilation
