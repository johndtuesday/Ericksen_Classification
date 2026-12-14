import Ericksen.PairedSimilarityGauge

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Phase Frame Compatibility Cartesian Matrix OrbitPair

/-- The physical forward placement in independently centered proper
Cartesian poses. -/
def posedPlacement (p q : SourcePose) (f : V → V) := q.back ∘ f ∘ p.act

/-- Its actual Cartesian derivative at a point in the original source. -/
theorem posed_placement_derivative (p q : SourcePose) (f : V → V) (z v : V)
    (df : DifferentiableAt ℝ f (p.act z)) :
    fderiv ℝ (posedPlacement p q f) z v=q.Q.transpose.mulVec (fderiv ℝ f (p.act z) (p.Q.mulVec v)) := by
  have A : HasFDerivAt p.act (Cartesian.linear p.Q) z := (Cartesian.linear p.Q).hasFDerivAt.add_const _
  have B : HasFDerivAt q.back (Cartesian.linear q.Q.transpose) (f (p.act z)) := by
    change HasFDerivAt (fun x => q.Q.transpose.mulVec (x-q.shift)) _ _
    simpa only [Cartesian.linear_apply,mulVec_sub] using
      (Cartesian.linear q.Q.transpose).hasFDerivAt (x:=f (p.act z)) |>.sub_const (q.Q.transpose.mulVec q.shift)
  exact DFunLike.congr_fun (B.comp z (df.hasFDerivAt.comp z A)).fderiv v

/-- At every point of a physical germ the reposed placement has unit
source angular rate and residual target Euler drift computed from the
two generator poses. -/
theorem normalized_posed_germs {a : ℝ} {D E : Generator a} {s t : Generator 0} (c : Chart)
    (S : CenteredSimilarityPose D s) (T : CenteredSimilarityPose E t) (ha : a≠0) {o : V}
    (mark : S.pose.act o=c.base.coords)
    (rot : ∀ᶠ z in 𝓝 c.base.coords,fderiv ℝ (placed c) z (s.field z)=t.field (placed c z))
    (dil : ∀ᶠ z in 𝓝 c.base.coords,fderiv ℝ (placed c) z (D.field z)=E.field (placed c z)) :
    let F := posedPlacement S.pose T.pose (placed c)
    ∀ᶠ z in 𝓝 o,fderiv ℝ F z ((Meridian.axisRotation 1).field z)=(Meridian.axisRotation (pairedAngularRatio S T)).field (F z) ∧
      fderiv ℝ F z z=F z+pairedEulerDrift S T • (Meridian.axisRotation (pairedAngularRatio S T)).field (F z) := by
  intro F
  have ct : ContinuousAt S.pose.act o := ((Cartesian.linear S.pose.Q).hasFDerivAt.add_const S.pose.shift).continuousAt
  rw [←mark] at rot dil
  filter_upwards [ct.eventually rot,ct.eventually dil,ct.eventually (c.openSource.mem_nhds (mark.symm ▸ c.hasBase))]
    with z hr hd hz
  have df : DifferentiableAt ℝ (placed c) (S.pose.act z) := (c.smooth.contDiffAt (c.openSource.mem_nhds hz)).differentiableAt (by norm_num)
  have back : T.pose.act (F z)=placed c (S.pose.act z) := T.pose.act_back _
  obtain ⟨r,h⟩ := normalize_paired_linear_map S T ha (fderiv ℝ (placed c) (S.pose.act z)) z (F z)
    (back.symm ▸ hr) (back.symm ▸ hd)
  constructor
  · rw [posed_placement_derivative _ _ _ _ _ df,r,mulVec_mulVec,T.pose.unit,one_mulVec]
  · rw [posed_placement_derivative _ _ _ _ _ df,h,mulVec_add,mulVec_smul,mulVec_mulVec,mulVec_mulVec,T.pose.unit,one_mulVec,one_mulVec]

/-- A proper source reparametrization retains the physical based frame
and its fixed spatial spectrum. -/
theorem based_source_pose {d : V} (f : BasedFrame d) (p : SourcePose) (o : V)
    (mark : p.act o=f.chart.base.coords) : ∃ h : BasedFrame d,h.chart=p.chart f.chart o mark := by
  let c := f.chart
  let k := p.chart c o mark
  have same : placed k o=placed c c.base.coords := congrArg (placed c) mark
  refine ⟨⟨k,p.chart_incompressible f.inc,f.axes,?_⟩,rfl⟩
  change ∀ᶠ y in 𝓝 (placed k o),_
  rw [same]
  filter_upwards [f.frame,c.openTarget.mem_nhds (c.mapsTo _ c.hasBase)] with y h hy
  refine ⟨h.1,h.2.1,?_,h.2.2.2⟩
  rw [←h.2.2.1]
  let x := inverseCoord c y
  have hx : p.act (p.back x)∈c.source := by rw [p.act_back]; exact c.inverseMapsTo _ hy
  change jac (placed c ∘ p.act) (p.back x)*(jac (placed c ∘ p.act) (p.back x)).transpose=jac (placed c) x*(jac (placed c) x).transpose
  rw [p.placed_jac c hx,p.act_back,transpose_mul]
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc p.Q p.Q.transpose,mul_eq_one_comm.mp p.unit,one_mul]

private theorem reverse_frame {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d) :
    ∃ h : BasedFrame (fun i => (d i)⁻¹),h.chart=reciprocalChart f.chart :=
  basedFrame_of_chart _ (reciprocal_equilibrium f pos) _ (fun _ _ e => inj (inv_injective e)) (reciprocal_spectral_germ f pos)

/-- Independent proper poses on the two sides still give an actual
incompressible based chart with the same simple positive spectrum.
Its forward placement and material mark are identified explicitly. -/
theorem based_paired_pose {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (p q : SourcePose) (o : V) (mark : p.act o=f.chart.base.coords) :
    ∃ h : BasedFrame d,h.chart.base.coords=o ∧ placed h.chart=posedPlacement p q (placed f.chart) := by
  obtain ⟨h,hh⟩ := based_source_pose f p o mark
  obtain ⟨v,hv⟩ := reverse_frame h pos inj
  let t := q.back v.chart.base.coords
  obtain ⟨k,hk⟩ := based_source_pose v q t (q.act_back _)
  obtain ⟨j,hj⟩ := reverse_frame k (fun i => inv_pos.mpr (pos i)) (fun i j e => inj (inv_injective e))
  let g : BasedFrame d := ⟨j.chart,j.inc,j.axes,by simpa only [inv_inv] using j.frame⟩
  refine ⟨g,?_,?_⟩
  · change j.chart.base.coords=o
    rw [hj,hk]
    change placed v.chart (q.act t)=o
    rw [show q.act t=v.chart.base.coords from q.act_back _,hv]
    change inverseCoord h.chart (placed h.chart h.chart.base.coords)=o
    exact (congrArg Material.coords (h.chart.leftInv _ h.chart.hasBase)).trans (by rw [hh]; rfl)
  · change placed j.chart=_
    rw [hj,hk]
    funext z
    change q.back (inverseCoord v.chart z)=_
    rw [hv,hh]; rfl

end
end Ericksen.Plane
