import Ericksen.DoubleLeafDirections
import Ericksen.PairedLeafCurvatureRows
namespace Ericksen.OneTwist
open Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Plane Ericksen.Phase
open scoped ContDiff
noncomputable section

/-- A vanishing horizontal partial on a neighborhood gives a zero
gradient entry and a zero Hessian column for the residual shift. -/
theorem double_leaf_zero_column {g : V → ℝ} {z : V} (c e k : ℝ) (sg : ContDiffAt ℝ 2 g z)
    {i : Fin 3} (hi : i≠0) (zero : pd i g =ᶠ[𝓝 z] fun _=>0) :
    let j:=leafJet (fun y=>g (doubleLeafMap z c e y)-k) z
    j.grad i=0 ∧ ∀ m,j.hess m i=0 := by
  intro j
  let φ:=doubleLeafMap z c e
  have sm:=(double_leaf_calculus z c e).2.1
  have lim : Tendsto φ (𝓝 z) (𝓝 z) := by simpa only [(double_leaf_calculus z c e).1] using (sm.continuous.continuousAt (x:=z)).tendsto
  have eq : pd i (fun y=>g (φ y)-k) =ᶠ[𝓝 z] fun _=>0 := by
    filter_upwards [lim.eventually ((sg.eventually (by norm_num)).and zero)] with y h
    have dg:=h.1.differentiableAt (by decide)
    change pd i (fun y=>(g ∘ φ) y-k) y=0
    rw [show pd i (fun y=>(g ∘ φ) y-k) y=pd i (g ∘ φ) y by unfold pd;rw [((dg.comp y (sm.differentiable (by simp) y)).hasFDerivAt.sub_const k).fderiv]]
    exact (double_leaf_partial hi dg).trans h.2
  exact ⟨eq.self_of_nhds,fun m=>by simpa [pd] using pd_congr eq m⟩

/-- The jets of all four profiles measured in the centered coordinates,
with both constant shift values subtracted. -/
def measuredPairRows (z : V) (u v P Q : V → ℝ) (w : V) : Prop :=
  let φ:=doubleLeafMap z (P z) (Q z)
  PairedFlatRows (w 0*Real.exp (2*u z)) (w 1*Real.exp (-(2*u z+2*v z))) (w 2*Real.exp (2*v z))
    (leafJet (u ∘ φ) z) (leafJet (v ∘ φ) z)
    (leafJet (fun y=>P (φ y)-P z) z) (leafJet (fun y=>Q (φ y)-Q z) z)

/-- One genuine Euclidean development of the full metric supplies all
six measured curvature rows at an arbitrary mark with arbitrary shifts. -/
theorem measured_pair_flat {f : V → V} {u v P Q : V → ℝ} {z : V} (w : V) (pos : ∀ i,0<w i)
    (sf : ∀ᶠ y in 𝓝 z,ContDiffAt ℝ ∞ f y)
    (su : ContDiffAt ℝ 2 u z) (sv : ContDiffAt ℝ 2 v z) (sp : ContDiffAt ℝ 2 P z) (sq : ContDiffAt ℝ 2 Q z)
    (xp : pd 1 P =ᶠ[𝓝 z] fun _=>0) (yq : pd 2 Q =ᶠ[𝓝 z] fun _=>0)
    (metric : ∀ᶠ y in 𝓝 z,∀ S T,Tilt.derivativeMetric f y S T=fullLeafMetric u v P Q w y S T) :
    measuredPairRows z u v P Q w := by
  let φ:=doubleLeafMap z (P z) (Q z)
  have pt : φ z=z := (double_leaf_calculus z (P z) (Q z)).1
  have sm := (double_leaf_calculus z (P z) (Q z)).2.1
  have lim : Tendsto φ (𝓝 z) (𝓝 z) := by simpa only [(double_leaf_calculus z (P z) (Q z)).1] using (sm.continuous.continuousAt (x:=z)).tendsto
  have reg {g : V → ℝ} (s : ContDiffAt ℝ 2 g z) : ContDiffAt ℝ 2 (g ∘ φ) z :=
    (show ContDiffAt ℝ 2 g (φ z) by rwa [pt]).comp z (sm.contDiffAt.of_le (by decide))
  let p:=fun y=>P (φ y)-P z
  let q:=fun y=>Q (φ y)-Q z
  have meters : ∀ᶠ y in 𝓝 z,∀ S T,Tilt.derivativeMetric (f ∘ φ) y S T=
      fullLeafMetric (u ∘ φ) (v ∘ φ) p q w y S T := by
    filter_upwards [lim.eventually (sf.and metric)] with y h
    intro S T
    have der:=(h.1.differentiableAt (by decide)).hasFDerivAt.comp y ((double_leaf_calculus z (P z) (Q z)).2.2 y)
    unfold Tilt.derivativeMetric
    rw [der.fderiv];exact (h.2 _ _).trans (double_leaf_metric z (P z) (Q z) u v P Q w y S T)
  have pr : ContDiffAt ℝ 2 p z:=(reg sp).sub contDiffAt_const
  have qr : ContDiffAt ℝ 2 q z:=(reg sq).sub contDiffAt_const
  have p0 : p z=0 :=by simp [p,pt]
  have q0 : q z=0 :=by simp [q,pt]
  have flat:=centered_pair_flat w pos ((lim.eventually sf).mono fun y h=>h.comp y sm.contDiffAt) (reg su) (reg sv) pr qr p0 q0 meters
  simp only [Function.comp_apply,pt] at flat
  have pcol:=double_leaf_zero_column (P z) (Q z) (P z) sp (by decide : (1:Fin 3)≠0) xp
  have qcol:=double_leaf_zero_column (P z) (Q z) (Q z) sq (by decide : (2:Fin 3)≠0) yq
  exact paired_flat_rows_of_curvature (mul_ne_zero (pos 0).ne' (Real.exp_ne_zero _))
    (mul_ne_zero (pos 1).ne' (Real.exp_ne_zero _)) (mul_ne_zero (pos 2).ne' (Real.exp_ne_zero _))
    (leaf_jet_symmetric pr) (leaf_jet_symmetric qr)
    p0 q0 pcol.1 qcol.1 pcol.2 qcol.2 flat

end
end Ericksen.OneTwist
