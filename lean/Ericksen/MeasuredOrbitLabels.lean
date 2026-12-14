import Ericksen.AngularFundamentalDomain

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes MeasureTheory

/-- Angular map read by evaluating the placement on the input unit
section and taking the output orbit's chosen closed-rectangle representative. -/
def measuredOrbitMap (G : V→V) (p q : V) (T U : Mat) (g : ℝ) (b : ℝ×ℝ) :=
  physicalOrbitLabel q U g (G (regularShellMark p T b))

/-- The unit section misses its physical center in any orthogonal ruler. -/
theorem unit_mark_noncentral (p : V) (T : Mat) (ot : T.transpose*T=1) (b : ℝ×ℝ) : regularShellMark p T b≠p := by
  rw [←spin_shell_zero p T 0 b];exact spin_chart_noncentral p T 0 ot _

/-- The chosen label and measured inverse log radius reconstruct the physical
unit-section image, even when the chosen output label is on the cut. -/
theorem measured_section_value (G : V→V) (p q : V) (T U : Mat) (g : ℝ) (b : ℝ×ℝ) (ou : U.transpose*U=1)
    (away : G (regularShellMark p T b)≠q) :
    let M:=measuredOrbitMap G p q T U g;let u:=inverseRadiusProfile G q p T
    M b∈sphereWorkDomain ∧ spinShellChart q U g ![u b,(M b).1,(M b).2]=G (regularShellMark p T b) :=
  orbit_label_represents q _ U g ou away

/-- The chosen global label map agrees locally with a smooth lifted branch
wherever its output label lies in the open rectangle. The input can be
a seam or pole. This asymmetric regularity is used to control cut images. -/
theorem measured_label_regular (G : V→V) (p q : V) (T U : Mat) (g : ℝ) (b : ℝ×ℝ)
    (ou : U.transpose*U=1) (du : U.det=1) (away : G (regularShellMark p T b)≠q)
    (reg : ContDiffAt ℝ 2 G (regularShellMark p T b)) :
    let M:=measuredOrbitMap G p q T U g;let u:=inverseRadiusProfile G q p T
    M b∈openAngularRectangle → ContDiffAt ℝ 2 M b ∧
      ∀ᶠ a in 𝓝 b,G (regularShellMark p T a)=spinShellChart q U g ![u a,(M a).1,(M a).2] := by
  intro M u interior
  have rep:=(measured_section_value G p q T U g b ou away).2
  let v : V:=![u b,(M b).1,(M b).2]
  have ns : Real.sin (v 1)≠0:=(Real.sin_pos_of_pos_of_lt_pi interior.1.1 interior.1.2).ne'
  obtain ⟨L,base,rl,sect⟩:=prescribed_inverse_section G q p U T g b v ou du ns rep reg
  have atBase : L b=M b:=base
  have inside : ∀ᶠ a in 𝓝 b,L a∈openAngularRectangle:=rl.continuousAt (angular_rectangle_open.1.mem_nhds (atBase.symm ▸ interior))
  have eq : M =ᶠ[𝓝 b] L:=by
    filter_upwards [sect,inside] with a ha hi
    change physicalOrbitLabel q U g (G (regularShellMark p T a))=L a
    rw [ha,orbit_label_on_chart q U g (u a) ou (L a) hi]
  exact ⟨rl.congr_of_eventuallyEq eq,by filter_upwards [sect,eq] with a ha he;simpa only [he] using ha⟩

/-- A Cartesian map on the punctured input space misses the output center,
is C² there, and sends one proper generator to the other by its derivative. -/
def puncturedMatched (G : V→V) (D Y : Generator 1) (p q : V) : Prop :=
  ∀ x,x≠p → G x≠q ∧ ContDiffAt ℝ 2 G x ∧ fderiv ℝ G x (D.field x)=Y.field (G x)

/-- The co-rotating lift identity for the selected angular map on a full
neighborhood of any target parameter whose output label is interior. -/
theorem measured_quotient_lift (G : V→V) (Y D : Generator 1) (q p : V) (U T : Mat) (g c : ℝ) (b : ℝ×ℝ)
    (cy : Y.field q=0) (cd : D.field p=0) (ou : U.transpose*U=1) (du : U.det=1)
    (ot : T.transpose*T=1) (dt : T.det=1) (sg : Y.spin=g • U.mulVec (basisVector 2)) (sc : D.spin=c • T.mulVec (basisVector 2))
    (smooth : puncturedMatched G D Y p q) :
    let M:=measuredOrbitMap G p q T U g;let u:=inverseRadiusProfile G q p T
    M b∈openAngularRectangle → ContDiffAt ℝ 2 M b ∧
      G ∘ spinShellChart p T c =ᶠ[𝓝 (![0,b.1,b.2] : V)] spinShellChart q U g ∘ angularLift u M := by
  intro M u interior
  have nz:=unit_mark_noncentral p T ot b
  have pt:=smooth _ nz
  obtain ⟨rm,localEq⟩:=measured_label_regular G p q T U g b ou du pt.1 pt.2.1 interior
  refine ⟨rm,propagate_angular_section G Y D q p U T g c b cy cd ou du ot dt sg sc u M localEq ?_⟩
  filter_upwards [eventually_ne_nhds nz] with y hy
  exact ⟨(smooth y hy).2.1.differentiableAt (by decide),(smooth y hy).2.2⟩

/-- Along an entire regular spin ray the chosen unit-section representation
extends to all real times by physical ODE uniqueness. This identity remains
valid even when the output representative belongs to the angular cut. -/
theorem punctured_spin_development (G : V→V) (Y D : Generator 1) (q p : V) (U T : Mat) (g c t : ℝ) (b : ℝ×ℝ)
    (cy : Y.field q=0) (cd : D.field p=0) (ou : U.transpose*U=1) (du : U.det=1)
    (ot : T.transpose*T=1) (dt : T.det=1) (sg : Y.spin=g • U.mulVec (basisVector 2)) (sc : D.spin=c • T.mulVec (basisVector 2))
    (smooth : puncturedMatched G D Y p q) :
    let a:=measuredOrbitMap G p q T U g b;let u:=inverseRadiusProfile G q p T b
    G (spinShellChart p T c ![t,b.1,b.2])=spinShellChart q U g ![t+u,a.1,a.2] := by
  intro a u
  apply proper_trajectory_unique Y q cy isOpen_univ isPreconnected_univ (mem_univ 0)
    (a:=fun s=>G (spinShellChart p T c ![s,b.1,b.2])) (b:=fun s=>spinShellChart q U g ![s+u,a.1,a.2]) _ _ _ (mem_univ t)
  · intro s _
    have pt:=smooth _ (spin_chart_noncentral p T c ot ![s,b.1,b.2])
    exact pt.2.2 ▸ (pt.2.1.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s (spin_shell_time D p T c s b cd ot dt sc)
  · intro s _
    simpa only [Function.comp_def,one_smul] using (spin_shell_time Y q U g (s+u) a cy ou du sg).scomp s ((hasDerivAt_id s).add_const u)
  · dsimp only;rw [spin_shell_zero,zero_add]
    exact (measured_section_value G p q T U g b ou (smooth _ (unit_mark_noncentral p T ot b)).1).2.symm

end
end Ericksen.Plane.Dilation
