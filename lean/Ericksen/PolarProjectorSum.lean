import Ericksen.DevelopedProjectorEstimates

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

open scoped ContDiff

/-- The three interpolation polynomials for a simple triple sum to the identity
for every matrix argument. This algebraic cancellation needs no spectral factor at the argument. -/
theorem polar_projector_partition (d : V) (inj : Function.Injective d) (A : Mat) :
    principalProjector d A 0+principalProjector d A 1+principalProjector d A 2=1 := by
  have a : d 0≠d 1:=inj.ne (by decide)
  have b : d 1≠d 2:=inj.ne (by decide)
  have c : d 2≠d 0:=inj.ne (by decide)
  ext i j
  simp only [principalProjector,Spectrum.nextIndex,Spectrum.lastIndex,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.cons_val_fin_one,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  field_simp [sub_ne_zero.mpr a,sub_ne_zero.mpr a.symm,sub_ne_zero.mpr b,sub_ne_zero.mpr b.symm,sub_ne_zero.mpr c,sub_ne_zero.mpr c.symm]
  <;> ring

/-- The sum of the three actual Cartesian projector forces vanishes on each
physical chart of positive radius, by differentiating the identity partition. -/
theorem material_projector_force_sum (d : V) (inj : Function.Injective d) (c : Chart) {x : V} (hx : x∈c.source) :
    let L:=fun i=>forceForm (materialProjectorStress d (placed c) i) x
    L 0+L 1+L 2=0 := by
  intro L
  let B:=materialProjectorStress d (placed c)
  have df (i a j : Fin 3) : DifferentiableAt ℝ (fun y=>B i y a j) x:=(material_projector_smooth d c i a j hx).differentiableAt (by simp)
  have eq (a j : Fin 3) : (fun y=>B 0 y a j+B 1 y a j+B 2 y a j)=fun _ : V=>(1:Mat) a j:=by
    funext y;exact congrArg (fun M : Mat=>M a j) (polar_projector_partition d inj (pullMetric (placed c) y))
  have row (a j : Fin 3) : fderiv ℝ (fun y=>B 0 y a j) x (basisVector j)+
      fderiv ℝ (fun y=>B 1 y a j) x (basisVector j)+fderiv ℝ (fun y=>B 2 y a j) x (basisVector j)=0:=by
    have h:=(((df 0 a j).hasFDerivAt.add (df 1 a j).hasFDerivAt).add (df 2 a j).hasFDerivAt).fderiv
    rw [eq] at h
    simpa using (DFunLike.congr_fun h (basisVector j)).symm
  have div (a : Fin 3) : divergence (B 0) x a+divergence (B 1) x a+divergence (B 2) x a=0:=by
    simp only [divergence,←Finset.sum_add_distrib,row,Finset.sum_const_zero]
  ext v
  change dot (divergence (B 0) x) v+dot (divergence (B 1) x) v+dot (divergence (B 2) x) v=0
  simp only [dot,←Finset.sum_add_distrib,←add_mul,div,zero_mul,Finset.sum_const_zero]

/-- The sum of all three normalized physical pressures vanishes everywhere on
the cover. Thus their increments sum to zero even before imposing descent. -/
theorem developed_pressure_partition {d c q U spinRate S} (inj : Function.Injective d)
    (g : DevelopedPolarFamily d c q U spinRate S) (o : V) (P : Fin 3→V→ℝ)
    (norm : ∀ i,P i o=0)
    (dp : ∀ i x,HasFDerivAt (P i) ((forceForm (materialProjectorStress d (placed (g.frame x).chart) i) (tubeLogPosition x)).comp
      (fderiv ℝ tubeLogPosition x)) x) :
    ∀ x,P 0 x+P 1 x+P 2 x=0 := by
  let F:=fun x=>P 0 x+P 1 x+P 2 x
  have df (x : V) : HasFDerivAt F (0 : V →L[ℝ] ℝ) x:=by
    have hx : tubeLogPosition x∈(g.frame x).chart.source:=g.mark x ▸ (g.frame x).chart.hasBase
    have sum:=material_projector_force_sum d inj (g.frame x).chart hx
    apply ((dp 0 x).add (dp 1 x)|>.add (dp 2 x)).congr_fderiv
    ext v;exact DFunLike.congr_fun sum (fderiv ℝ tubeLogPosition x v)
  intro x
  have eq:=isOpen_univ.is_const_of_fderiv_eq_zero (convex_univ : Convex ℝ (univ : Set V)).isPreconnected
    (fun y _=>(df y).differentiableAt.differentiableWithinAt) (fun y _=>(df y).fderiv) (mem_univ x) (mem_univ o)
  simpa only [F,norm,add_zero] using eq

end
end Ericksen.Plane.Dilation
