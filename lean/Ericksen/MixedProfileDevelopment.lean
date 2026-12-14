import Ericksen.MixedShellLocalData

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior AmbientGerm

/-- Normalize a developed target radius on the angular strip. The extension
outside the strip is arbitrary and gives the usual two real scalar arguments. -/
def materialDevelopedProfile (G : shellStrip → V) (p : V) (r s t : ℝ) : ℝ := by
  classical
  exact if h : (s,t)∈shellStrip then (r^2)⁻¹*dot (G ⟨(s,t),h⟩-p) (G ⟨(s,t),h⟩-p) else 0

/-- A local representative on the strip gives the same full angular germ of
the normalized squared radius in the ambient two-dimensional coordinate plane. -/
theorem material_profile_germ {G : shellStrip → V} (p q : V) (U : Mat) (r : ℝ)
    (z : shellStrip) (F : V → V) (eq : G =ᶠ[𝓝 z] F ∘ materialShellMark q U r) :
    Function.uncurry (materialDevelopedProfile G p r) =ᶠ[𝓝 z.val]
      Function.uncurry (shellProfile (fun x=>dot (F x-p) (F x-p)) q U r) := by
  classical
  let a:=Function.uncurry (materialDevelopedProfile G p r)
  let b:=Function.uncurry (shellProfile (fun x=>dot (F x-p) (F x-p)) q U r)
  have near : ∀ᶠ w : shellStrip in 𝓝 z,a w.val=b w.val := eq.mono (fun w h=>by
    change (if m : w.val∈shellStrip then _ else 0)=_
    rw [dif_pos w.property];change (r^2)⁻¹*dot (G w-p) (G w-p)=_
    rw [h];rfl)
  have ambient:=(eventually_nhds_subtype_iff shellStrip z (fun w=>a w=b w)).mp near
  have op : IsOpen shellStrip:=isOpen_Ioo.prod isOpen_univ
  rwa [op.nhdsWithin_eq z.property] at ambient

/-- At one physical representative transfer the measured source, joint
regularity and angular estimates to the developed shell. -/
theorem mixed_profile_transfer {d} (f : BasedFrame d) (Y D : Generator 1)
    (q p : V) (U : Mat) {r ω C : ℝ} (z : shellStrip) (a : ℝ → ℝ → ℝ)
    (cen : Y.field q=0) (dp : D.field p=0) (pure : D.spin=0) (hr : 0<r)
    (ort : U.transpose*U=1) (proper : U.det=1) (spin : Y.spin=ω • U.mulVec (basisVector 2))
    (base : f.chart.base.coords=materialShellMark q U r z)
    (push : ∀ᶠ y in 𝓝 (materialShellMark q U r z),fderiv ℝ (placed f.chart) y (Y.field y)=D.field (placed f.chart y))
    (germ : Function.uncurry a =ᶠ[𝓝 z.val] Function.uncurry
      (shellProfile (fun x=>dot (placed f.chart x-p) (placed f.chart x-p)) q U r))
    (bounds : let b:=shellProfile (fun x=>dot (placed f.chart x-p) (placed f.chart x-p)) q U r
      |b z.val.1 z.val.2|≤C ∧ |deriv (fun s=>b s z.val.2) z.val.1|≤C ∧
        |deriv (b z.val.1) z.val.2|≤C*Real.sin z.val.1) :
    ContDiffAt ℝ 3 (Function.uncurry a) z.val ∧
      shellOperator ω a z.val.1 z.val.2=2*((materialSlopePair f Y D).1+(diagonal d).trace) ∧
      |a z.val.1 z.val.2|≤C ∧ |deriv (fun s=>a s z.val.2) z.val.1|≤C ∧ |deriv (a z.val.1) z.val.2|≤C*Real.sin z.val.1 := by
  obtain ⟨v,ds,dt,pde⟩:=mixed_shell_germ_rows germ ω
  have eq:=(marked_mixed_shell_source f Y D q p cen dp pure (base.symm ▸ push)).self_of_nhds
    U r z.val.1 z.val.2 ω ort proper spin hr (Real.sin_pos_of_pos_of_lt_pi z.property.1.1 z.property.1.2).ne' base
  rw [v,ds,dt,pde]
  exact ⟨(marked_mixed_shell_regular f p q U r z.val base).congr_of_eventuallyEq germ,eq,bounds⟩

/-- Every signed, spin-aligned ruler through the specified physical mark
carries the bounded C³ mixed Poisson solution on the entire cover. -/
theorem material_mixed_shell_from_germ {d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (f : BasedFrame d) (Y D : Generator 1) (q p : V) (U : Mat) (r ω : ℝ) (b : shellStrip)
    (cen : Y.field q=0) (dp : D.field p=0) (pure : D.spin=0) (ort : U.transpose*U=1)
    (proper : U.det=1) (spin : Y.spin=ω • U.mulVec (basisVector 2)) (nw : ω≠0) (hr : 0<r)
    (base : f.chart.base.coords=materialShellMark q U r b)
    (push : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (Y.field y)=D.field (placed f.chart y)) :
    hasMixedShellLift (fun y=>dot (placed f.chart y-p) (placed f.chart y-p)) q U r ω
      (2*((materialSlopePair f Y D).1+(diagonal d).trace)) b.val.1 b.val.2 := by
  let slopes:=materialSlopePair f Y D
  let c : MaterialCircleBand :=
    { material:=Y,spatial:=D,sourceCenter:=q,source_zero:=cen,band:=∅,compact_band:=isCompact_empty
      off_axis:=by simp,accelerationBound:=0,forwardSlope:=slopes.1,inverseSlope:=slopes.2 }
  let x:=materialShellMark q U r
  have seed : materialRealizedAt d c (placed f.chart) (x b) :=
    ⟨f,base,EventuallyEq.rfl,rfl,by change ∀ᶠ y in 𝓝 (materialShellMark q U r b),_;rw [←base];exact push⟩
  obtain ⟨S,atBase,phys,_⟩:=material_shell_development pos inj c U hr ort proper spin nw b _ seed
  obtain ⟨G,reps,read⟩:=material_section_placement x S phys
  let a:=materialDevelopedProfile G p r
  obtain ⟨C,_,bounds⟩:=physical_mixed_shell_estimates pos Y D
  have rows (z : shellStrip) :
      ContDiffAt ℝ 3 (Function.uncurry a) z.val ∧
      shellOperator ω a z.val.1 z.val.2=2*(slopes.1+(diagonal d).trace) ∧
      |a z.val.1 z.val.2|≤C ∧ |deriv (fun s=>a s z.val.2) z.val.1|≤C ∧
      |deriv (a z.val.1) z.val.2|≤C*Real.sin z.val.1 := by
    obtain ⟨h,m,sl,law,rep⟩:=reps z
    have pm : ∀ᶠ y in 𝓝 h.chart.base.coords,fderiv ℝ (placed h.chart) y (Y.field y)=D.field (placed h.chart y) := m.symm ▸ law
    have localBounds:=bounds h q p U r z.val.1 z.val.2 cen dp ort hr
      (Real.sin_pos_of_pos_of_lt_pi z.property.1.1 z.property.1.2).le m pm.self_of_nhds
    have result:=mixed_profile_transfer h Y D q p U z a cen dp pure hr ort proper spin m law
      (material_profile_germ p q U r z _ (read z _ rep)) localBounds
    have same : (materialSlopePair h Y D).1=slopes.1 := congrArg Prod.fst sl
    rw [same] at result
    exact result
  have source : S b∈graph (placed f.chart) univ := atBase ▸
    (sheet_graph (mark:=(id : V → V)) (x:=x b) _ (material_realized_analytic pos inj seed) _ univ).mpr ⟨mem_univ _,EventuallyEq.rfl⟩
  exact ⟨a,C,fun z hz=>⟨(rows ⟨z,hz⟩).1.of_le (by decide),(rows ⟨z,hz⟩).2⟩,
    fun z hz=>(rows ⟨z,hz⟩).1,(material_profile_germ p q U r b _ (read b _ source)).symm⟩

end
end Ericksen.Plane.Dilation
