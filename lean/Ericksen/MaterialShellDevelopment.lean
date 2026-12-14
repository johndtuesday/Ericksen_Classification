import Ericksen.MaterialPolarPaths
import Ericksen.MaterialSweepHomotopy

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility ScrewExterior AmbientGerm
open scoped unitInterval

/-- Linear interpolation of two lifted angular labels stays in the open strip. -/
def shellSegment (b : shellStrip) (t : I) (z : shellStrip) : shellStrip :=
  ⟨(1-(t:ℝ)) • b.val+(t:ℝ) • z.val,
    ((convex_Ioo (0:ℝ) Real.pi).prod (convex_univ : Convex ℝ (univ : Set ℝ)))
      b.property z.property (sub_nonneg.mpr t.property.2) t.property.1 (by ring)⟩

/-- Joint continuity of the straight contraction in lifted angular coordinates. -/
theorem shell_segment_continuous (b : shellStrip) : Continuous fun z : I × shellStrip=>shellSegment b z.1 z.2 := by
  apply Continuous.subtype_mk
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
    continuous_const).add ((continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd))

private theorem segment_start (b z : shellStrip) : shellSegment b 0 z=b := by
  apply Subtype.ext;simp [shellSegment]

private theorem segment_end (b z : shellStrip) : shellSegment b 1 z=z := by
  apply Subtype.ext;simp [shellSegment]

private theorem segment_fixed (b : shellStrip) (t : I) : shellSegment b t b=b := by
  apply Subtype.ext;change (1-(t:ℝ)) • b.val+(t:ℝ) • b.val=_
  rw [←add_smul,sub_add_cancel,one_smul]

/-- One continuous development of full physical forward germs on the
entire lifted angular strip, through the specified single initial germ.
Every based continuous path lift agrees with this section, so every fixed-end
homotopy gives the same terminal germ without a longitude-period assumption. -/
theorem material_shell_development {d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (c : MaterialCircleBand) (U : Mat) {ρ ω : ℝ} (hr : 0<ρ) (ort : U.transpose*U=1) (proper : U.det=1)
    (spin : c.material.spin=ω • U.mulVec (basisVector 2)) (nonzero : ω≠0)
    (b : shellStrip) (old : V → V) (seed : materialRealizedAt d c old (materialShellMark c.sourceCenter U ρ b)) :
    let x:=materialShellMark c.sourceCenter U ρ
    ∃ S : C(shellStrip,AmbientGerm (id : V → V)),S b=sheet old (x b) ∧
      (∀ z,(S z).base=x z ∧ materialRealizedGerm d c (S z)) ∧
      ∀ (p : C(I,shellStrip)) (L : C(I,AmbientGerm (id : V → V))),p 0=b → L 0=S b →
        (∀ t,(L t).base=x (p t)) → ∀ t,L t=S (p t) := by
  intro x
  have cx : Continuous x := material_shell_mark_continuous .. 
  let path (z : shellStrip) : C(I,shellStrip) :=
    ⟨fun t=>shellSegment b t z,(shell_segment_continuous b).comp (continuous_id.prodMk continuous_const)⟩
  have atZero z : path z 0=b := segment_start b z
  have atOne z : path z 1=z := segment_end b z
  have initial z : materialRealizedAt d c old (x (path z 0)) := (atZero z).symm ▸ seed
  choose L first phys using fun z=>material_polar_path pos inj c U hr ort proper spin nonzero (path z) old (initial z)
  let G (z : I × shellStrip) := L z.2 z.1
  let H : C(I × shellStrip,V) := ⟨_,cx.comp (shell_segment_continuous b)⟩
  have cG : Continuous G := by
    apply (base_localHomeomorph continuous_id).continuous_lift (base_separated continuous_id) H
      (funext fun z=>(phys z.2 z.1).1)
    · apply continuous_const.congr
      intro z; change sheet old (x b)=L z 0; rw [first z,atZero]
    · exact fun z=>(L z).continuous
  let S : C(shellStrip,AmbientGerm (id : V → V)) := ⟨fun z=>G (1,z),cG.comp (continuous_const.prodMk continuous_id)⟩
  have section_ z : (S z).base=x z := (phys z 1).1.trans (congrArg x (atOne z))
  have fixed : (L b : I → _) = fun _=>sheet old (x b) := by
    refine (base_separated continuous_id).eq_of_comp_eq (base_localHomeomorph continuous_id).isLocallyInjective
      (L b).continuous continuous_const ?_ 0 ?_
    · exact funext fun t=>((phys b t).1.trans (congrArg x (segment_fixed b t))).trans (sheet_base ..).symm
    · simpa only [atZero] using first b
  refine ⟨S,congrFun fixed 1,fun z=>⟨section_ z,(phys z 1).2⟩,?_⟩
  intro p K base start track
  have same : (K : I → _) = fun t=>S (p t) := by
    refine (base_separated continuous_id).eq_of_comp_eq (base_localHomeomorph continuous_id).isLocallyInjective
      K.continuous (S.continuous.comp p.continuous) ?_ 0 ?_
    · exact funext fun t=>(track t).trans (section_ _).symm
    · simpa only [base] using start
  exact congrFun same

end
end Ericksen.Plane.Dilation
