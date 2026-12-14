import Ericksen.CylinderPhysicalPatch
import Ericksen.CylinderTangentDerivations

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian Compatibility

/-- All actual normalized pure-rotation marks for one labelled spectrum, two
squared angular speeds and two measured slopes. Radius is the physical orbit
radius of the chosen source rotation. No closure or smoothness is built into this set. -/
def actualLocus (d : V) (G H k l : ℝ) : Set (AugmentedIndex → ℝ) :=
  {x | ∃ (f : BasedFrame d) (s t : Generator 0) (r : ℝ),
    0<r ∧ s.spin≠0 ∧ t.spin≠0 ∧ dot s.spin s.spin=G ∧ dot t.spin t.spin=H ∧
    dot s.spin s.translation=0 ∧ dot t.spin t.translation=0 ∧
    forwardMatch f s t ∧ speedSq s f.chart.base.coords=r^2*G ∧
    forceSlope (placed f.chart) s f.chart.base.coords=k ∧
    forceSlope (inverseCoord f.chart) t f.point=l ∧ x=normMark f t r}

/-- Every member of the fixed-data locus has a local two-parameter realization
entirely inside the same locus with both normalized physical vector fields. -/
theorem actual_locus_patch {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {x} (mem : x∈actualLocus d G H k l) :
    ∃ (y : P) (Ξ : P → AugmentedIndex → ℝ), 0<y 0 ∧ Ξ y=x ∧
      ∀ᶠ q in 𝓝 y, Ξ q∈actualLocus d G H k l ∧ ContDiffAt ℝ 2 Ξ q ∧
        ∀ i,fderiv ℝ Ξ q (meridianInputField i q)=stateField d G i (Ξ q) := by
  obtain ⟨f,s,t,r,hr,ss,ts,sg,tg,sp,tp,push,speed,fs,is,mark⟩ := mem
  let y : P := ![r,0]
  have hy : 0<y 0 := hr
  have ns : dot s.spin s.spin≠0 := fun eq => ss (dotProduct_self_eq_zero.mp eq)
  obtain ⟨g,Ξ,_,base,near⟩ := local_physical_patch f s t y hy pos inj ss push
  refine ⟨y,Ξ,hy,base.trans mark.symm,?_⟩
  filter_upwards [near] with q hq
  obtain ⟨hq,point,xq,pq,fq,iq,sm,fields⟩ := hq
  have speedQ : speedSq s (g q).chart.base.coords=(q 0)^2*G := by
    unfold speedSq at speed ⊢
    rw [point,slice_pure_velocity f s y q hy.ne' ns sp]
    change dotProduct ((q 0/r) • _) ((q 0/r) • _) = _
    rw [smul_dotProduct,dotProduct_smul]
    change q 0/r*(q 0/r*dot (s.field f.chart.base.coords) (s.field f.chart.base.coords))=_
    rw [speed]; field_simp [hr.ne']; ring
  exact ⟨⟨g q,s,t,q 0,hq,ss,ts,sg,tg,sp,tp,pq,speedQ,fq.trans fs,iq.trans is,xq⟩,sm,sg ▸ fields⟩

/-- The normalized radial and axial velocities are each realized by a curve on
the same physical locus, through the specified state. -/
theorem actual_field_velocity {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {x} (mem : x∈actualLocus d G H k l) (i : Fin 2) :
    realizedVelocity (actualLocus d G H k l) x (stateField d G i x) := by
  obtain ⟨y,Ξ,_,mark,near⟩ := actual_locus_patch pos inj mem
  let path := meridianTimePath i y
  have base : path 0=y := meridian_time_path_base i y
  have dv : HasDerivAt path (meridianInputField i y) 0 := base ▸ meridian_time_path_derivative i y 0
  have sm := near.self_of_nhds.2.1.differentiableAt (by decide)
  have outer : HasFDerivAt Ξ (fderiv ℝ Ξ y) (path 0) := base.symm ▸ sm.hasFDerivAt
  have jet := outer.comp_hasDerivAt 0 dv
  refine ⟨Ξ ∘ path,by simp [Function.comp_apply,base,mark],?_,?_⟩
  · rw [←mark,←near.self_of_nhds.2.2 i]
    exact jet
  · exact (base ▸ dv.continuousAt.tendsto).eventually (near.mono fun _ h => h.1)

/-- The polynomial radial and axial fields are real analytic on the full ambient
state space. This includes singular points of the physically realized locus. -/
theorem state_field_analytic (d : V) (G : ℝ) (i : Fin 2) (x : AugmentedIndex → ℝ) :
    AnalyticAt ℝ (stateField d G i) x := by
  apply AnalyticAt.pi
  intro j
  let poly := (if i=0 then normalizedRadialPoly d G else normalizedAxialPoly d (Real.sqrt G)) j
  change AnalyticAt ℝ (fun y => MvPolynomial.eval y poly) x
  induction poly using MvPolynomial.induction_on with
  | C c => simpa using (analyticAt_const : AnalyticAt ℝ (fun _ : AugmentedIndex → ℝ => c) x)
  | add p q hp hq => simpa using hp.add hq
  | mul_X p j hp => simpa using hp.mul ((ContinuousLinearMap.proj j : (AugmentedIndex → ℝ) →L[ℝ] ℝ).analyticAt x)

/-- The actual nonlinear bracket identity holds at every physical normalized state
with the fixed data. No parametrization of the full locus and no global meridian are assumed. -/
theorem actual_state_bracket {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {x} (mem : x∈actualLocus d G H k l) :
    lieReading (stateField d G 1) (stateField d G 0) x-
      lieReading (stateField d G 0) (stateField d G 1) x=stateField d G 1 x := by
  obtain ⟨y,Ξ,_,mark,near⟩ := actual_locus_patch pos inj mem
  let V := stateField d G
  have rel (i : Fin 2) := near.mono fun q h => h.2.2 i
  have eq := bracket_of_related_fields Ξ (meridianInputField 0) (meridianInputField 1) (V 0) (V 1) y
    near.self_of_nhds.2.1 (meridianInputField 0).differentiableAt (meridianInputField 1).differentiableAt
    (state_field_analytic d G 0 _).differentiableAt (state_field_analytic d G 1 _).differentiableAt
    (rel 0) (rel 1)
  rw [meridian_input_bracket,near.self_of_nhds.2.2 1,mark] at eq
  exact eq

end
end Ericksen.Plane.CylinderModes
