import Ericksen.SpinChartReadings

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- At any specified nonpolar spin-chart representative there are C²
inverse coordinates on a Cartesian neighborhood. The time coordinate
of this inverse is the actual log radius throughout that neighborhood. -/
theorem local_spin_coordinates (q : V) (U : Mat) (g : ℝ) (v : V) (o : U.transpose*U=1) (d : U.det=1)
    (ns : Real.sin (v 1)≠0) :
    let X:=spinShellChart q U g
    ∃ L : V→V,L (X v)=v ∧ ContDiffAt ℝ 2 L (X v) ∧
      ∀ᶠ x in 𝓝 (X v),X (L x)=x ∧ (L x) 0=centeredLogRadius q x := by
  intro X
  obtain ⟨e,eq,mem,sm⟩:=regular_parameters (spin_chart_smooth q U g).contDiffAt
    ((spin_shell_volume q U g v d).2.symm ▸ mul_ne_zero (Real.exp_pos _).ne' ns)
  have h : (e : V→V)=X:=eq
  have tgt : X v∈e.target:=h ▸ e.map_source mem
  refine ⟨e.symm,by rw [←h];exact e.left_inv mem,sm,?_⟩
  filter_upwards [e.open_target.mem_nhds tgt] with x hx
  have pair : X (e.symm x)=x:=h ▸ e.right_inv hx
  exact ⟨pair,(spin_chart_radius q U g o (e.symm x)).2.symm.trans (congrArg _ pair)⟩

/-- Pulling the Cartesian coordinates back along the target section
constructs a local angular label map. Its value at the base mark is the
specified longitude lift and its time coordinate is the measured inverse radius. -/
theorem prescribed_inverse_section (G : V→V) (q p : V) (U T : Mat) (g : ℝ) (b : ℝ×ℝ) (v : V)
    (ou : U.transpose*U=1) (du : U.det=1) (ns : Real.sin (v 1)≠0)
    (based : spinShellChart q U g v=G (regularShellMark p T b))
    (reg : ContDiffAt ℝ 2 G (regularShellMark p T b)) :
    ∃ M : ℝ×ℝ→ℝ×ℝ,M b=(v 1,v 2) ∧ ContDiffAt ℝ 2 M b ∧
      ∀ᶠ a in 𝓝 b,G (regularShellMark p T a)=spinShellChart q U g ![inverseRadiusProfile G q p T a,(M a).1,(M a).2] := by
  obtain ⟨L,back,rl,law⟩:=local_spin_coordinates q U g v ou du ns
  rw [based] at back rl law
  let f:=fun a=>G (regularShellMark p T a)
  have rf : ContDiffAt ℝ 2 f b:=reg.comp b (regular_shell_mark_smooth p T).contDiffAt
  have rr:=rl.comp b rf
  refine ⟨fun a=>((L (f a)) 1,(L (f a)) 2),by dsimp [f];rw [back],(contDiffAt_pi.mp rr 1).prodMk (contDiffAt_pi.mp rr 2),?_⟩
  filter_upwards [rf.continuousAt.tendsto.eventually law] with a ha
  change f a=spinShellChart q U g ![centeredLogRadius q (f a),L (f a) 1,L (f a) 2]
  rw [←ha.2];exact ha.1.symm

/-- On a germ off the source axis the actual inverse placement constructs
a C² co-rotating quotient map from differential matching. No inverse
Jacobian, determinant or preselected angular output map is required. -/
theorem physical_inverse_quotient_germ (G : V→V) (Y D : Generator 1) (q p : V) (U T : Mat)
    (g c : ℝ) (b : ℝ×ℝ)
    (cy : Y.field q=0) (cd : D.field p=0) (ou : U.transpose*U=1) (du : U.det=1)
    (ot : T.transpose*T=1) (dt : T.det=1) (sg : Y.spin=g • U.mulVec (basisVector 2)) (sc : D.spin=c • T.mulVec (basisVector 2))
    (off : (U.transpose.mulVec (G (regularShellMark p T b)-q) 0)^2+(U.transpose.mulVec (G (regularShellMark p T b)-q) 1)^2>0)
    (reg : ContDiffAt ℝ 2 G (regularShellMark p T b))
    (law : ∀ᶠ y in 𝓝 (regularShellMark p T b),fderiv ℝ G y (D.field y)=Y.field (G y)) :
    ∃ M : ℝ×ℝ→ℝ×ℝ,ContDiffAt ℝ 2 M b ∧ (M b).1∈Ioo 0 Real.pi ∧
      G ∘ spinShellChart p T c =ᶠ[𝓝 (![0,b.1,b.2] : V)] spinShellChart q U g ∘ angularLift (inverseRadiusProfile G q p T) M := by
  obtain ⟨v,inner,based⟩:=spin_chart_off_axis q _ U g ou off
  obtain ⟨M,atBase,rm,sectionEq⟩:=prescribed_inverse_section G q p U T g b v ou du (Real.sin_pos_of_pos_of_lt_pi inner.1 inner.2).ne' based reg
  refine ⟨M,rm,by simpa [atBase] using inner,propagate_angular_section G Y D q p U T g c b cy cd ou du ot dt sg sc _ M sectionEq ?_⟩
  filter_upwards [reg.eventually (by norm_num),law] with y ry ly
  exact ⟨ry.differentiableAt (by decide),ly⟩

end
end Ericksen.Plane.Dilation
