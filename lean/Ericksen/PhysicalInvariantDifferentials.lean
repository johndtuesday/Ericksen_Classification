import Ericksen.DiagonalInvariantRates
import Ericksen.OrbitReadings

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- The spatial left strain of an isochoric chart has determinant one on
a full neighborhood of its marked current point. -/
theorem spatial_isochoric_determinant {c:Chart} (iso:isochoric c) :
    ∀ᶠ y in 𝓝 (placed c c.base.coords),(spatialB c y).det=1 := by
  obtain ⟨N,op,mem,_,vol⟩:=iso
  have inv:ContinuousAt (inverseCoord c) (placed c c.base.coords):=
    (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds (c.mapsTo _ c.hasBase))).continuousAt
  have at0:inverseCoord c (placed c c.base.coords)=c.base.coords:=congrArg Material.coords (c.leftInv _ c.hasBase)
  filter_upwards [inv.tendsto.eventually (at0.symm ▸ op.mem_nhds mem)] with y hy
  simp only [spatialB,det_mul,det_transpose]
  have d : (gradient c.place (inverseCoord c y)).det=1:=vol _ hy
  change (gradient c.place (inverseCoord c y)).det*(gradient c.place (inverseCoord c y)).det=1
  rw [d,one_mul]

/-- At a double eigenvalue of the actual spatial strain the two invariant
differentials are proportional. At a triple eigenvalue both vanish. The
principal basis is fixed only at the mark, so no differentiability of
eigenvectors or constancy of multiplicity is assumed. -/
theorem physical_repeated_invariant_differentials {c:Chart} (iso:isochoric c) {Q:Mat} (orth:Q.transpose*Q=1)
    {d e:ℝ} (nz:d≠0) (diag:BlockStress.conjugate Q (spatialB c (placed c c.base.coords))=Matrix.diagonal ![d,d,e]) :
    let z:=placed c c.base.coords;let I:=fun y=>tracePair (spatialB c y)
    (fderiv ℝ (fun y=>I y 1) z=d • fderiv ℝ (fun y=>I y 0) z) ∧
      (e=d → fderiv ℝ (fun y=>I y 0) z=0 ∧ fderiv ℝ (fun y=>I y 1) z=0) := by
  intro z I
  have target:z∈c.target:=c.mapsTo _ c.hasBase
  have sm (i:Fin 2):DifferentiableAt ℝ (fun y=>I y i) z:=((contDiffAt_pi.mp (tracePair_smooth c z target)) i).differentiableAt (by simp)
  have rates (v:V) :
      fderiv ℝ (fun y=>I y 1) z v=d*fderiv ℝ (fun y=>I y 0) z v ∧
      (e=d → fderiv ℝ (fun y=>I y 0) z v=0 ∧ fderiv ℝ (fun y=>I y 1) z v=0):=by
    let path (t:ℝ):=z+t • v
    have at0:path 0=z:=by simp [path]
    have vel:HasDerivAt path v 0:=by simpa [path] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add z
    let G (t:ℝ):=BlockStress.conjugate Q (spatialB c (path t))
    have cell (i j:Fin 3) : DifferentiableAt ℝ (fun t=>G t i j) 0:=by
      dsimp [G,BlockStress.conjugate];simp only [Matrix.mul_apply]
      apply DifferentiableAt.sum;intro k _
      apply DifferentiableAt.mul _ (differentiableAt_const _)
      apply DifferentiableAt.sum;intro l _
      have ds : DifferentiableAt ℝ (fun y=>spatialB c y l k) (path 0):=at0.symm ▸ (strain_entries_smooth c z target l k).1.differentiableAt (by simp)
      exact (differentiableAt_const _).mul (ds.comp 0 vel.differentiableAt)
    have detG (t:ℝ):(G t).det=(spatialB c (path t)).det:=by
      have one:=congrArg Matrix.det orth;simp only [det_mul,det_transpose,det_one] at one
      simp only [G,BlockStress.conjugate,det_mul,det_transpose];linear_combination (spatialB c (path t)).det*one
    have near:=vel.continuousAt.tendsto
    rw [at0] at near
    have vv : ∀ᶠ t in 𝓝 (0:ℝ),(G t).det=(G 0).det:=by
      filter_upwards [near.eventually (spatial_isochoric_determinant iso)] with t h
      rw [detG,detG,at0,h,(spatial_isochoric_determinant iso).self_of_nhds]
    have rr:=repeated_invariant_rates nz (fun i j=>(cell i j).hasDerivAt) (show G 0=Matrix.diagonal ![d,d,e] by simpa [G,at0] using diag) vv
    have tr : (fun t=>(G t).trace)=(fun t=>I (path t) 0):=funext fun t=>OrbitPair.trace_orthogonal Q _ orth
    have ad : (fun t=>(G t).adjugate.trace)=(fun t=>I (path t) 1):=by
      funext t;dsimp only [G];rw [BlockStress.adjugate_conj Q _ orth];exact OrbitPair.trace_orthogonal Q _ orth
    have rate (i:Fin 2) : deriv (fun t=>I (path t) i) 0=fderiv ℝ (fun y=>I y i) z v:=by
      have a:HasFDerivAt (fun y=>I y i) (fderiv ℝ (fun y=>I y i) z) (path 0):=at0.symm ▸ (sm i).hasFDerivAt
      exact (a.comp_hasDerivAt 0 vel).deriv
    rwa [tr,ad,rate,rate] at rr
  constructor
  · ext v;exact (rates v).1
  · intro h;constructor <;> ext v
    · exact ((rates v).2 h).1
    · exact ((rates v).2 h).2
end
end Ericksen.Variable
