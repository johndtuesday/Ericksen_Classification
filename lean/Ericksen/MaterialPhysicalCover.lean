import Ericksen.MaterialShellDevelopment
import Ericksen.OffAxisPhysicalShell

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility ScrewExterior AmbientGerm
open scoped unitInterval

/-- An off-axis Cartesian material point has a proper spin-aligned
representation with colatitude strictly inside the actual covering strip. -/
theorem off_axis_material_label (Y : Generator 1) (q x : V) (off : Y.rotation (x-q)≠0) :
    ∃ (U : Mat) (r ω : ℝ) (b : shellStrip),U.transpose*U=1 ∧ U.det=1 ∧
      Y.spin=ω • U.mulVec (basisVector 2) ∧ 0<ω ∧ 0<r ∧ x=materialShellMark q U r b := by
  obtain ⟨U,r,θ,φ,ω,ort,proper,spin,pω,pr,hs,eq⟩ := off_axis_shell_exists Y q x off
  let a:=Real.arccos (Real.cos θ)
  have co : Real.cos a=Real.cos θ := Real.cos_arccos (Real.neg_one_le_cos _) (Real.cos_le_one _)
  have si : Real.sin a=Real.sin θ := by
    rw [show Real.sin a=Real.sqrt (1-Real.cos θ^2) from Real.sin_arccos _,
      show 1-Real.cos θ^2=Real.sin θ^2 by linarith [Real.sin_sq_add_cos_sq θ],Real.sqrt_sq hs.le]
  have pa : 0<a := lt_of_le_of_ne (Real.arccos_nonneg _) (by intro e;rw [←e,Real.sin_zero] at si;linarith)
  have ap : a<Real.pi := lt_of_le_of_ne (Real.arccos_le_pi _) (by intro e;rw [e,Real.sin_pi] at si;linarith)
  let b : shellStrip := ⟨(a,φ),⟨⟨pa,ap⟩,mem_univ _⟩⟩
  refine ⟨U,r,ω,b,ort,proper,spin,pω,pr,eq.trans ?_⟩
  change shellPoint q U r θ φ=shellPoint q U r a φ
  simp [shellPoint,polarDirections,co,si]

/-- A single placement on the lifted strip is locally read by
physical forward charts. The local identity is a neighborhood identity for
each representative of the ambient germ, regardless of its principal signs. -/
theorem material_section_placement {d c} (x : shellStrip → V)
    (S : C(shellStrip,AmbientGerm (id : V → V)))
    (physical : ∀ z,(S z).base=x z ∧ materialRealizedGerm d c (S z)) :
    ∃ G : shellStrip → V,(∀ z,∃ f : BasedFrame d,f.chart.base.coords=x z ∧
      materialSlopePair f c.material c.spatial=(c.forwardSlope,c.inverseSlope) ∧
      (∀ᶠ y in 𝓝 (x z),fderiv ℝ (placed f.chart) y (c.material.field y)=c.spatial.field (placed f.chart y)) ∧
      S z∈graph (placed f.chart) univ) ∧
      ∀ z (H : V → V),S z∈graph H univ → G =ᶠ[𝓝 z] H ∘ x := by
  choose F rep agree using fun z=>(physical z).2
  refine ⟨fun z=>F z (x z),?_,?_⟩
  · intro z
    obtain ⟨f,b,g,sl,law⟩ := rep z
    exact ⟨f,b.trans (physical z).1,sl,(physical z).1 ▸ law,mem_univ _,
      (agree z).trans g.germ_eq.symm⟩
  · intro z H h
    filter_upwards [S.continuous.continuousAt.eventually ((graph_open H isOpen_univ).mem_nhds h)] with a ha
    have eq : F a =ᶠ[𝓝 (S a).base] H := Germ.coe_eq.mp ((agree a).symm.trans ha.2)
    change F a (x a)=H (x a)
    simpa only [(physical a).1] using eq.self_of_nhds

/-- A placement on the strip that agrees locally with actual charts is
continuous whenever the physical basepoint map is continuous. -/
theorem material_placement_continuous {d : V} {x G : shellStrip → V} (cx : Continuous x)
    (localCharts : ∀ z,∃ f : BasedFrame d,f.chart.base.coords=x z ∧ G =ᶠ[𝓝 z] placed f.chart ∘ x) :
    Continuous G := continuous_iff_continuousAt.mpr (by
  intro z
  obtain ⟨f,b,agree⟩ := localCharts z
  have cont : ContinuousAt (placed f.chart) f.chart.base.coords :=
    (f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).continuousAt
  rw [b] at cont
  exact (cont.comp cx.continuousAt).congr agree.symm)

/-- From an actual frame, one matched proper pair and an off-axis material
mark, construct the entire unwrapped spherical development. The radius,
aligned ruler, base label, force readings and all continuation data are
obtained from this single germ. Each new label has an actual chart with the
original ordered spectrum and slopes, locally inducing one placement on the strip. -/
theorem material_physical_cover {d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (f : BasedFrame d) (Y D : Generator 1) (q : V) (center : Y.field q=0)
    (off : Y.rotation (f.chart.base.coords-q)≠0)
    (push : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (Y.field y)=D.field (placed f.chart y)) :
    ∃ (U : Mat) (r ω : ℝ) (b : shellStrip),U.transpose*U=1 ∧ U.det=1 ∧ Y.spin=ω • U.mulVec (basisVector 2) ∧
      0<ω ∧ 0<r ∧ f.chart.base.coords=materialShellMark q U r b ∧
      let x:=materialShellMark q U r
      ∃ (S : C(shellStrip,AmbientGerm (id : V → V))) (G : shellStrip → V),
        Continuous G ∧ S b=sheet (placed f.chart) (x b) ∧ G =ᶠ[𝓝 b] placed f.chart ∘ x ∧
        (∀ z,(S z).base=x z ∧ ∃ h : BasedFrame d,h.chart.base.coords=x z ∧
          materialSlopePair h Y D=materialSlopePair f Y D ∧
          (∀ᶠ y in 𝓝 (x z),fderiv ℝ (placed h.chart) y (Y.field y)=D.field (placed h.chart y)) ∧
          S z∈graph (placed h.chart) univ ∧ G =ᶠ[𝓝 z] placed h.chart ∘ x) ∧
        ∀ (p : C(I,shellStrip)) (L : C(I,AmbientGerm (id : V → V))),p 0=b → L 0=S b →
          (∀ t,(L t).base=x (p t)) → ∀ t,L t=S (p t) := by
  obtain ⟨U,r,ω,b,ort,proper,spin,pω,pr,mark⟩ := off_axis_material_label Y q _ off
  let slopes:=materialSlopePair f Y D
  let c : MaterialCircleBand :=
    { material:=Y,spatial:=D,sourceCenter:=q,source_zero:=center,band:=∅,compact_band:=isCompact_empty
      off_axis:=by simp,accelerationBound:=0,forwardSlope:=slopes.1,inverseSlope:=slopes.2 }
  let x:=materialShellMark q U r
  have seed : materialRealizedAt d c (placed f.chart) (x b) :=
    ⟨f,mark,EventuallyEq.rfl,rfl,by change ∀ᶠ y in 𝓝 (materialShellMark q U r b),_;rw [←mark];exact push⟩
  obtain ⟨S,base,phys,unique⟩ := material_shell_development pos inj c U pr ort proper spin pω.ne' b _ seed
  obtain ⟨G,charts,read⟩ := material_section_placement x S phys
  have original : S b∈graph (placed f.chart) univ := base ▸
    (sheet_graph (mark:=(id : V → V)) (x:=x b) _ (material_realized_analytic pos inj seed) _ univ).mpr ⟨mem_univ _,EventuallyEq.rfl⟩
  have cG : Continuous G := material_placement_continuous (d:=d) (material_shell_mark_continuous q U r) (by
    intro z; obtain ⟨h,bh,_,_,rep⟩ := charts z;exact ⟨h,bh,read z _ rep⟩)
  refine ⟨U,r,ω,b,ort,proper,spin,pω,pr,mark,S,G,cG,base,read b _ original,?_,unique⟩
  intro z
  obtain ⟨h,bh,sl,law,rep⟩ := charts z
  exact ⟨(phys z).1,h,bh,sl,law,rep,read z _ rep⟩

end
end Ericksen.Plane.Dilation
