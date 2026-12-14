import Ericksen.NormalizeOrbitPair

namespace Ericksen.OrbitPair
noncomputable section
open Set Filter Topology Matrix Local Cartesian Phase Frame Compatibility Tilt

/-- Unit angular generator about the third Cartesian axis. -/
def angularGenerator : Generator 0 where
  translation := 0
  rotation := SourcePose.linear (!![0,-1,0;1,0,0;0,0,0] : Mat)
  skew u w := by simp [SourcePose.linear,dot,Matrix.mulVecLin_apply,mulVec,dotProduct,Fin.sum_univ_three]; ring

theorem angular_model (x : V) : angularGenerator.field x=model 0 1 x := by
  funext i; fin_cases i <;> simp [angularGenerator,Generator.field,SourcePose.linear,model,Matrix.mulVecLin_apply,mulVec,dotProduct,Fin.sum_univ_three]

private theorem angular_spin : angularGenerator.spin=basisVector 2 := by
  funext i; fin_cases i <;> simp [Generator.spin,angularGenerator,SourcePose.linear,Matrix.mulVecLin_apply,mulVec,dotProduct,basisVector,Fin.sum_univ_three]

/-- For a physical incompressible chart with a fixed material spectrum, matched
nonzero axial translations and an independent commuting common infinitesimal
isometry force the affine-or-principal alternative at the marked point. -/
theorem commuting_pair_of_readings (c : Chart) (L S : ℝ) (inc : incompressible c)
    (spec : fixedReadings c L S)
    (v : V) (nv : v≠0)
    (ax : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (basisVector 2)=v)
    (K : V → V) (ind : ∀ t : ℝ,K c.base.coords≠t • basisVector 2)
    (law : ∀ᶠ x in 𝓝 c.base.coords,DifferentiableAt ℝ K x ∧ bracket axial K x=0 ∧
      rate (fderiv ℝ K x) 0 ∧ kills (fun y u w => pulledMetric c ⟨y⟩ u w) K x) :
    affinePositive c ∨ principalSource c c.base.coords (basisVector 2) := by
  obtain ⟨g,h,kg,dg,_,paired⟩ := paired_axial_generators c K v ax law
  have aligned : g.spin=g.spin 2 • basisVector 2 := by
    have hv := dg; rw [g.rotation_eq_cross] at hv
    have a := congrFun hv 0; have b := congrFun hv 1
    funext i; fin_cases i <;> simp [crossProduct,basisVector] at a b ⊢ <;> simp_all
  have independent : ∀ t : ℝ,g.field c.base.coords≠t • basisVector 2 := by rwa [← kg.self_of_nhds]
  rcases regular_orbit_normal_forms g c.base.coords aligned independent with ⟨p,s,b,fit⟩ | ⟨p,s,b,R,hR,fit⟩
  · left; apply SourcePose.chart_affine_back (p := p) (mark := fit.mark)
    let k := p.chart c (ray 0 0) fit.mark
    have move := fit.transport ax paired
    have v1 : ∀ x : V,model 1 0 x=basisVector 1 := by intro x; funext i; fin_cases i <;> simp [model,basisVector]
    apply canonical_plane_affine k (SourcePose.chart_incompressible inc) L S (SourcePose.chart_readings spec)
      (adjusted h v s b) v nv (move.mono fun _ e => e.1)
    exact move.mono fun x e => by simpa only [v1 x] using e.2
  · right; apply SourcePose.chart_principal_back (mark := fit.mark) fit.axis
    let k := p.chart c (ray 0 R) fit.mark
    have move := fit.transport ax paired
    apply canonical_cylinder_principal k (SourcePose.chart_incompressible inc) L S (SourcePose.chart_readings spec)
      angularGenerator (adjusted h v s b) 0 R hR rfl angular_spin rfl v nv (move.mono fun _ e => e.1)
    exact move.mono fun x e => by simpa only [angular_model x] using e.2

/-- The fixed-spectrum interface for the original commuting-pair obligation. -/
theorem commuting_pair_rigidity (c : Chart) (d : Vec 3) (inc : incompressible c)
    (spec : ∀ᶠ x in 𝓝 c.base.coords,∃ O : Mat,O.transpose*O=1 ∧
      pullMetric (placed c) x=BlockStress.conjugate O (diagonal d))
    (v : V) (nv : v≠0)
    (ax : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (basisVector 2)=v)
    (K : V → V) (ind : ∀ t : ℝ,K c.base.coords≠t • basisVector 2)
    (law : ∀ᶠ x in 𝓝 c.base.coords,DifferentiableAt ℝ K x ∧ bracket axial K x=0 ∧
      rate (fderiv ℝ K x) 0 ∧ kills (fun y u w => pulledMetric c ⟨y⟩ u w) K x) :
    affinePositive c ∨ principalSource c c.base.coords (basisVector 2) :=
  commuting_pair_of_readings c _ _ inc (fixedReadings_of_spectrum c d spec) v nv ax K ind law

end
end Ericksen.OrbitPair
