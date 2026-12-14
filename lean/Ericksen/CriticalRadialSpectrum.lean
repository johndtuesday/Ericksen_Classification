import Ericksen.RankOneTargetRotation
import Ericksen.MaterialEnergyFrame

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- The radial unit vector at a positive-radius zero of the angular speed
is an actual eigenvector of the strain, with the radial reading as eigenvalue. -/
theorem critical_radial_eigen (T : V → Mat) (p x : V) (hz : coneSpeed T p x=0) :
    (T x).mulVec (coneUnit p x)=coneReading T p x • coneUnit p x := by
  have nonneg : 0≤dot (coneGradient T p x) (coneGradient T p x):=Finset.sum_nonneg fun i _=>mul_self_nonneg _
  have z : coneGradient T p x=0:=dotProduct_self_eq_zero.mp (by
    have sq:=Real.sq_sqrt nonneg
    change coneSpeed T p x^2=_ at sq;rw [hz] at sq;exact sq.symm.trans (by norm_num))
  exact sub_eq_zero.mp ((smul_eq_zero.mp z).resolve_left (by norm_num : (2:ℝ)≠0))

/-- A nonzero eigenvector of an orthogonal conjugate of a fixed real
diagonal has eigenvalue among the three specified stretches squared. -/
theorem radial_eigenvalue_label (E : Mat) (d v : V) (u : ℝ) (ort : E.transpose*E=1) (nv : v≠0)
    (eq : (BlockStress.conjugate E (diagonal d)).mulVec v=u • v) : ∃ i,d i=u := by
  let w:=E.transpose.mulVec v
  have back : E.mulVec w=v:=by rw [show E.mulVec w=(E*E.transpose).mulVec v from mulVec_mulVec ..,mul_eq_one_comm.mp ort,one_mulVec]
  have nz : ∃ j,w j≠0:=by
    by_contra! z;apply nv;rw [←back,show w=0 from funext z,mulVec_zero]
  obtain ⟨j,nj⟩:=nz
  have a:=congrArg (fun t : V=>E.transpose.mulVec t) eq
  change E.transpose.mulVec ((E*diagonal d*E.transpose).mulVec v)=E.transpose.mulVec (u • v) at a
  rw [mulVec_mulVec,←Matrix.mul_assoc,←Matrix.mul_assoc,ort,one_mul,←mulVec_mulVec,mulVec_smul] at a
  have m : d j*w j=u*w j:=by simpa [w,mulVec_diagonal] using congrFun a j
  exact ⟨j,mul_right_cancel₀ nj m⟩

/-- A continuous scalar taking values in a fixed finite list on a germ
equals its value at the mark on a possibly smaller neighborhood. -/
theorem finite_reading_germ {E I : Type*} [TopologicalSpace E] [Finite I] (f : E → ℝ) (d : I → ℝ) (x : E)
    (c : ContinuousAt f x) (labels : ∀ᶠ y in 𝓝 x,∃ i,d i=f y) : f =ᶠ[𝓝 x] fun _=>f x := by
  have sep (i : I) : ∀ᶠ y in 𝓝 x,f x≠d i → f y≠d i:=by
    by_cases e : f x=d i
    · exact Eventually.of_forall fun _ h=>(h e).elim
    · exact (c.eventually_ne e).mono fun y hy _=>hy
  filter_upwards [labels,eventually_all.mpr sep] with y l h
  obtain ⟨i,hi⟩:=l
  by_contra ne;exact h i (hi ▸ Ne.symm ne) hi.symm

/-- Away from the center the actual radial reading is continuous even
on the critical set where the normalized angular frame is undefined. -/
theorem radial_reading_continuous (T : V → Mat) (p x : V) (hr : 0<coneRadius p x)
    (reg : ∀ i j,ContinuousAt (fun y=>T y i j) x) : ContinuousAt (coneReading T p) x := by
  have ce:=(cone_radial_regular p x hr).2.continuousAt
  have de (j : Fin 3) := continuousAt_pi.mp ce j
  change ContinuousAt (fun y=>∑ i,coneUnit p y i*(∑ j,T y i j*coneUnit p y j)) x
  simp only [Fin.sum_univ_three];fun_prop (disch:=assumption)

/-- For a centered Euler map the physical scalar reading is the exact
squared-radius ratio. The identity is in product form. -/
theorem centered_radial_ratio {F : V → V} (p q x : V) (hr : 0<coneRadius p x)
    (df : DifferentiableAt ℝ F x) (eu : fderiv ℝ F x (x-p)=F x-q) :
    dot (F x-q) (F x-q)=coneReading (pullMetric F) p x*dot (x-p) (x-p) := by
  let e:=coneUnit p x;let r:=coneRadius p x
  have off : x-p=r • e:=by have h:=(cone_radius_reconstruct p x hr).1;change x=p+r • e at h;rw [h];abel
  have eq := read_pull_metric df e e
  have read : readTensor (pullMetric F x) e e=coneReading (pullMetric F) p x:=by
    simp only [readTensor,coneReading,dot,e,mulVec,dotProduct,Finset.mul_sum]
    congr 1;ext i;congr 1;ext j;ring
  rw [←eu,off,map_smul]
  change dotProduct (r • _) (r • _)=_*dotProduct (r • e) (r • e)
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul]
  have one : dotProduct e e=1:=(cone_radius_reconstruct p x hr).2
  change _=dotProduct _ _ at eq
  rw [one,←eq,read];ring

end
end Ericksen.Plane.Dilation
