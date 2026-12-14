import Ericksen.NonremovableBracketGrowth

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior AmbientGerm

/-- A removable cap has exact angular return of the entire ambient germ
at every pair of labels in the cap with the same Cartesian base point. -/
theorem polar_cap_germ_return {d} (c : MaterialCircleBand) (U : Mat) (r e : ℝ)
    (S : C(shellStrip,AmbientGerm (id : V → V))) (base : ∀ z,(S z).base=materialShellMark c.sourceCenter U r z)
    (extends_ : polarCapExtends d c U r e S) :
    ∃ δ>0,∀ b z : shellStrip,|b.val.1-e|<δ → |z.val.1-e|<δ →
      materialShellMark c.sourceCenter U r b=materialShellMark c.sourceCenter U r z → S b=S z := by
  obtain ⟨h,δ,pδ,_,_,_,ag⟩:=extends_
  refine ⟨δ,pδ,?_⟩;intro b z hb hz eq
  have same:=(base b).trans (eq.trans (base z).symm)
  have represent (a : shellStrip) (ha : |a.val.1-e|<δ) : sheet (placed h.chart) (S a).base=S a := by
    obtain ⟨F,an,rep⟩:=(S a).analytic
    have g:=ag a ha
    exact sheet_eq (S a) _ (an.congr (Germ.coe_eq.mp (rep.symm.trans g.2))) g.2
  rw [←represent b hb,←represent z hz,same]

/-- Both traces of a specified spherical section, with the same placement
as its ambient germs. A common bound works for its two poles. -/
theorem specified_section_pole_traces {d} (pos : ∀ i,0<d i) (c : MaterialCircleBand) (p : V)
    (cp : c.spatial.field p=0) (U : Mat) {r : ℝ} (ort : U.transpose*U=1) (hr : 0<r)
    (S : C(shellStrip,AmbientGerm (id : V → V))) (G : shellStrip → V)
    (phys : ∀ z,(S z).base=materialShellMark c.sourceCenter U r z ∧ materialRealizedGerm d c (S z))
    (read : ∀ z (F : V → V),S z∈graph F univ → G =ᶠ[𝓝 z] F ∘ materialShellMark c.sourceCenter U r) :
    ∃ C≥0,∀ e : ℝ,e=0 ∨ e=Real.pi → ∃ T : V,dot T T=1 ∧
      ∀ z : shellStrip,dist (corotatingDirection c.spatial p (G z)) T≤C*|z.val.1-e| := by
  obtain ⟨A,compact,away,member⟩:=physical_shell_image_compact pos c.material c.spatial c.sourceCenter p c.source_zero cp U ort hr
  have inside (z) : G z∈A := by
    obtain ⟨h,m,image,_,law,_⟩:=polar_section_representative c U r S G phys read z
    rw [←image];exact member z h m law.self_of_nhds
  let T:=corotatingDirection c.spatial p
  have smoothAt (y) (hy : y∈A) := (corotating_direction_regular c.spatial p y (fun e=>away (e ▸ hy))).2
  obtain ⟨M,mb⟩:=compact.exists_bound_of_continuousOn (f:=fun y=>fderiv ℝ T y)
    fun y hy=>((smoothAt y hy).fderiv_right (m:=1) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨C,pc,N,P,est⟩:=developed_observable_pole_traces pos c.sourceCenter U ort hr G T (M:=max M 0) (le_max_right ..)
    (fun z=>by obtain ⟨h,m,_,_,_,rep⟩:=polar_section_representative c U r S G phys read z;exact ⟨h,m,read z _ rep⟩)
    (fun z=>⟨(smoothAt _ (inside z)).differentiableAt (by decide),(mb _ (inside z)).trans (le_max_left ..)⟩)
  have unit:=polar_traces_in_closed_set (fun z=>T (G z)) {x | dot x x=1} (isClosed_eq (by unfold dot;fun_prop) continuous_const)
    (fun z=>(corotating_direction_regular c.spatial p _ (fun e=>away (e ▸ inside z))).1) N P pc est
  refine ⟨C,pc,?_⟩;rintro e (rfl|rfl)
  · exact ⟨N,unit.1,fun z=>by simpa [abs_of_pos z.property.1.1] using (est z).1⟩
  · exact ⟨P,unit.2,fun z=>by simpa [abs_of_neg (sub_neg.mpr z.property.1.2)] using (est z).2⟩

/-- The circle data supplied by one starting frame have its exact force
slopes; compact bands used subsequently are constructed around the paths. -/
def poleSeedBand {d} (f : BasedFrame d) (Y D : Generator 1) (q : V) (cy : Y.field q=0) : MaterialCircleBand where
  material:=Y
  spatial:=D
  sourceCenter:=q
  source_zero:=cy
  band:=∅
  compact_band:=isCompact_empty
  off_axis:=by simp
  accelerationBound:=0
  forwardSlope:=(materialSlopePair f Y D).1
  inverseSlope:=(materialSlopePair f Y D).2

/-- From one physical off-axis mark, on one developed section, either pole
extends across a full cap or has an axial unit opposite trace and uniform
inverse-distance bracket growth. All reads agree with the original germ. -/
theorem physical_paired_pole_alternative {d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (f : BasedFrame d) (Y D : Generator 1) (q p : V) (cy : Y.field q=0) (cp : D.field p=0)
    (off : Y.rotation (f.chart.base.coords-q)≠0)
    (law : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (Y.field y)=D.field (placed f.chart y)) :
    let c:=poleSeedBand f Y D q cy
    ∃ (U : Mat) (r ω : ℝ) (b : shellStrip),U.transpose*U=1 ∧ U.det=1 ∧ Y.spin=ω • U.mulVec (basisVector 2) ∧
      0<r ∧ 0<ω ∧ f.chart.base.coords=materialShellMark q U r b ∧
      ∃ (S : C(shellStrip,AmbientGerm (id : V → V))) (G : shellStrip → V),
        S b=sheet (placed f.chart) (materialShellMark q U r b) ∧
        (∀ z,(S z).base=materialShellMark q U r z ∧ materialRealizedGerm d c (S z)) ∧
        (∀ z (F : V → V),S z∈graph F univ → G =ᶠ[𝓝 z] F ∘ materialShellMark q U r) ∧
        ∃ C≥0,∃ k>0,∀ e : ℝ,e=0 ∨ e=Real.pi → ∃ T : V,dot T T=1 ∧
          (∀ z : shellStrip,dist (corotatingDirection D p (G z)) T≤C*|z.val.1-e|) ∧
          (polarCapExtends d c U r e S ∨ (D.rotation T=0 ∧ ∀ (z : shellStrip) (h : BasedFrame d),
            h.chart.base.coords=materialShellMark q U r z → S z∈graph (placed h.chart) univ →
            |z.val.1-e|≤k → k/|z.val.1-e|≤‖brackets h.state‖)) := by
  intro c
  obtain ⟨w,pw,growth⟩:=nonremovable_bracket_growth pos inj
  obtain ⟨U,r,ω,b,ort,proper,spin,pω,hr,mark⟩:=off_axis_material_label Y q _ off
  have seed : materialRealizedAt d c (placed f.chart) (materialShellMark q U r b):=
    ⟨f,mark,EventuallyEq.rfl,rfl,by rw [←mark];exact law⟩
  obtain ⟨S,base,phys,_⟩:=material_shell_development pos inj c U hr ort proper spin pω.ne' b _ seed
  obtain ⟨G,_,read⟩:=material_section_placement (materialShellMark q U r) S phys
  obtain ⟨C,pc,traces⟩:=specified_section_pole_traces pos c p cp U ort hr S G phys read
  refine ⟨U,r,ω,b,ort,proper,spin,hr,pω,mark,S,G,base,phys,read,C,pc,w/(8*r),by positivity,?_⟩
  intro e pole
  obtain ⟨T,unit,err⟩:=traces e pole
  refine ⟨T,unit,err,?_⟩
  by_cases yes : polarCapExtends d c U r e S
  · exact Or.inl yes
  · refine Or.inr ⟨nonremovable_trace_on_axis pos inj c p U T cp ort hr pole S G phys read ⟨C,pc,err⟩ yes,?_⟩
    intro z h m gr small
    simpa only [div_div] using (growth c U r e S ort hr pole phys yes z h m gr).2 small

end
end Ericksen.Plane.Dilation
