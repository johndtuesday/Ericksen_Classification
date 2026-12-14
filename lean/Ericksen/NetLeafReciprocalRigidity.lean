import Ericksen.NetReciprocalDegree
namespace Ericksen.OneTwist
open Set Filter Topology Polynomial Ericksen.Local Ericksen.Local.Cartesian Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- For two smooth reciprocal fields, a nonzero horizontal second derivative
constant in both leaf directions forces the transverse second derivative of
the reciprocal to vanish at the mark if it is constant horizontally. -/
theorem net_leaf_reciprocal_rigidity {w h a c : V → ℝ} {p : V} (i j : Fin 3)
    (reg : ∀ᶠ x in 𝓝 p,ContDiffAt ℝ ∞ w x ∧ ContDiffAt ℝ ∞ h x ∧
      DifferentiableAt ℝ a x ∧ DifferentiableAt ℝ c x)
    (law : ∀ᶠ x in 𝓝 p,w x*h x=1 ∧ pd i (pd i w) x=a x ∧ pd j (pd j h) x=c x ∧
      pd i a x=0 ∧ pd j a x=0 ∧ pd i c x=0) (nz : a p≠0) : c p=0 := by
  by_contra cn
  let line:=netLeafLine p i
  have sw:=reg.mono fun _ u=>u.1
  have sg:=sw.mono fun _ s=>pd_smooth s j
  have sh:=sg.mono fun _ s=>pd_smooth s j
  have horiz : pd i (pd i w) =ᶠ[𝓝 p] a :=law.mono fun _ u=>u.2.1
  have aLine:=net_leaf_line_constant (g:=a) i ((reg.and law).mono fun _ u=>⟨u.1.2.2.1,u.2.2.2.2.1⟩)
  have cLine:=net_leaf_line_constant (g:=c) i ((reg.and law).mono fun _ u=>⟨u.1.2.2.2,u.2.2.2.2.2.2⟩)
  have trans:=net_leaf_line_tendsto p i
  have mix : ∀ᶠ x in 𝓝 p,pd i (pd i (pd j w)) x=0 := by
    filter_upwards [net_leaf_mixed_jet i j sw,horiz.eventually_nhds,law] with x comm germ eq
    exact comm.trans ((pd_congr germ j).trans eq.2.2.2.2.1)
  have mix2 : ∀ᶠ x in 𝓝 p,pd i (pd i (pd j (pd j w))) x=0 := by
    filter_upwards [net_leaf_mixed_jet i j sg,mix.eventually_nhds] with x comm germ
    rw [comm,pd_congr (show pd i (pd i (pd j w)) =ᶠ[𝓝 x] fun _=>0 from germ) j]
    simp [pd]
  obtain ⟨W,_,lead,wEq⟩:=net_leaf_line_polynomial (w:=w) i (a p) sw
    (((trans.eventually horiz).and aLine).mono fun _ u=>u.1.trans u.2)
  obtain ⟨G,dG,_,gEq⟩:=net_leaf_line_polynomial (w:=pd j w) i 0 sg (trans.eventually mix)
  obtain ⟨H,dH,_,hEq⟩:=net_leaf_line_polynomial (w:=pd j (pd j w)) i 0 sh (trans.eventually mix2)
  have clear : ∀ᶠ x in 𝓝 p,2*(pd j w x)^2-w x*pd j (pd j w) x=c x*(w x)^3 := by
    filter_upwards [reg,law.eventually_nhds] with x rx lx
    rw [←lx.self_of_nhds.2.2.1]
    exact net_reciprocal_second_identity j rx.1 rx.2.1 (lx.mono fun _ k=>k.1)
  apply net_leaf_degree_contradiction W G H cn (lead nz) dG dH
  filter_upwards [wEq,gEq,hEq,cLine,trans.eventually clear] with t wt gt ht ct eq
  rw [wt,gt,ht,←ct];exact eq
end
end Ericksen.OneTwist
