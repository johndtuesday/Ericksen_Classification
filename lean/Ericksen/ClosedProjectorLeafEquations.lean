import Ericksen.PhysicalPairedLeafEquations
namespace Ericksen.OneTwist
open Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Plane Ericksen.Phase
  Ericksen.Frame Ericksen.Plane.Dilation Ericksen.Plane.CylinderModes Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- Closedness of the Cartesian projector work one-form for a specified
principal direction, as a germ of exterior derivative equations. -/
def closedLeafProjector (U : V → Mat) (i : Fin 3) (z : V) : Prop :=
  let T:=Tilt.tensor (principalColumn U i) (principalColumn U i)
  ∀ᶠ y in 𝓝 z,∀ S R,leafExterior (forceForm T) y S R=0

/-- Closed projector work supplies an actual differentiable balancing
pressure by local integration. The work-form regularity is derived from
smoothness of the chosen Cartesian principal frame. -/
theorem pressure_of_closed_leaf_projector {U : V → Mat} {i : Fin 3} {z : V}
    (sm : ∀ᶠ y in 𝓝 z,∀ j k,ContDiffAt ℝ ∞ (fun x=>U x j k) y)
    (closed : closedLeafProjector U i z) :
    ∃ p : V → ℝ,pressureBalances (fun x=>BlockStress.conjugate (U x) (diagonal (basisVector i))) p z := by
  let T:=Tilt.tensor (principalColumn U i) (principalColumn U i)
  have reg : ∀ᶠ y in 𝓝 z,ContDiffAt ℝ ∞ (forceForm T) y := by
    filter_upwards [sm] with y s
    apply ContDiffAt.sum;intro j _
    apply ContDiffAt.smul _ contDiffAt_const
    apply ContDiffAt.sum;intro k _
    have ent : ContDiffAt ℝ ∞ (fun x=>T x j k) y := by simpa only [T,Tilt.tensor,principalColumn_apply] using (s j i).mul (s k i)
    exact (ent.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  obtain ⟨p,near⟩:=smooth_leaf_primitive reg closed
  have eq : (fun x=>BlockStress.conjugate (U x) (diagonal (basisVector i)))=T := by
    funext x j k;simp [T,BlockStress.conjugate,mul_apply,diagonal_apply,basisVector,Tilt.tensor,principalColumn_apply]
  exact ⟨p,eq ▸ (pressure_iff_primitive T p z).mpr (near.mono fun _ h=>h.2)⟩

/-- Positive orientation selects unit Jacobian when the product of
the eigenvalues of the spatial Gram matrix is one throughout a germ. -/
theorem isochoric_of_unit_leaf_spectrum (c : Chart) {d : V} {U : V → Mat} (unit : d 0*d 1*d 2=1)
    (spec : ∀ᶠ y in 𝓝 (placed c c.base.coords),(U y).det=1 ∧ spatialB c y=BlockStress.conjugate (U y) (diagonal d)) :
    isochoric c := by
  have lim : Tendsto (placed c) (𝓝 c.base.coords) (𝓝 (placed c c.base.coords)) :=
    (c.smooth.contDiffAt (c.openSource.mem_nhds c.hasBase)).continuousAt.tendsto
  apply BlockStress.near_of_eventually c.openSource c.hasBase
  filter_upwards [lim.eventually spec,c.openSource.mem_nhds c.hasBase] with x h hx
  have gram : spatialB c (placed c x)=gradient c.place x*(gradient c.place x).transpose := by
    unfold spatialB;change gradient c.place (c.inverse (c.place ⟨x⟩)).coords*(gradient c.place (c.inverse (c.place ⟨x⟩)).coords).transpose=_
    rw [c.leftInv x hx]
  have eq:=congrArg Matrix.det (gram.symm.trans h.2)
  simp only [BlockStress.conjugate,det_mul,det_transpose,det_diagonal,h.1,Fin.prod_univ_three,unit,one_mul,mul_one] at eq
  change (gradient c.place x).det=1
  nlinarith [c.oriented x hx]

/-- Lemma D.1 directly from its local closed-work hypotheses. Start
with a chart, a smooth oriented principal frame at positive simple fixed
unit-product spectrum, and an integrable normal plane. Closedness of just
two projector forms suffices; no universal equilibrium, pre-existing
pressure, coframe, or adapted coordinates are supplied. -/
theorem closed_projector_paired_leaf_equations (c : Chart) {d : V} (U : V → Mat)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (unit : d 0*d 1*d 2=1)
    (frame : ∀ᶠ y in 𝓝 (placed c c.base.coords),(U y).det=1 ∧ (U y).transpose*U y=1 ∧
      spatialB c y=BlockStress.conjugate (U y) (diagonal d) ∧ ∀ i j,ContDiffAt ℝ ∞ (fun x=>U x i j) y)
    (closed₀ : closedLeafProjector U 0 (placed c c.base.coords)) (closed₁ : closedLeafProjector U 1 (placed c c.base.coords))
    (normal : ∀ᶠ y in 𝓝 (placed c c.base.coords),directorHelicity (principalColumn U 0) y=0) :
    ∃ (f : BasedFrame d) (F J : Chart) (u v P Q : V → ℝ),f.chart=c ∧ f.axes=U ∧ physicalLeafPair f F J u v P Q ∧
      ∀ᶠ y in 𝓝 F.base.coords,pairedShapeAt F J u v P Q (d 1)⁻¹ (d 2)⁻¹ (d 0)⁻¹ y ∧
        pairedGaussCodazziAt u v P Q (d 1)⁻¹ (d 2)⁻¹ (d 0)⁻¹ y ∧ pairedEvolutionAt u v P Q (d 1)⁻¹ (d 2)⁻¹ (d 0)⁻¹ y := by
  have sm:=frame.mono fun _ h=>h.2.2.2
  obtain ⟨p,hp⟩:=pressure_of_closed_leaf_projector sm closed₀
  obtain ⟨q,hq⟩:=pressure_of_closed_leaf_projector sm closed₁
  have iso:=isochoric_of_unit_leaf_spectrum c unit (frame.mono fun _ h=>⟨h.1,h.2.2.1⟩)
  have inc:=(Spectrum.two_projectors_iff c d inj U (frame.mono fun _ h=>⟨h.2.1,h.2.2.1⟩)).mpr ⟨iso,p,q,hp,hq⟩
  let f : BasedFrame d:=⟨c,inc,U,frame⟩
  obtain ⟨F,J,u,v,P,Q,pair,eq⟩:=physical_paired_leaf_equations f pos inj normal
  exact ⟨f,F,J,u,v,P,Q,rfl,rfl,pair,eq⟩
end
end Ericksen.OneTwist
