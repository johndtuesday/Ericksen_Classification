import Ericksen.SourceSphereForceWork
import Ericksen.FiniteSphereTransport
import Ericksen.ForwardSphereArea

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes KillingFlow MeasureTheory

/-- The target unit mark of the measured label is reached from the physical
image by flowing backwards for its measured log radius. -/
theorem measured_unit_return (F : V→V) (D : Generator 1) (q p : V) (U T : Mat) (c : ℝ)
    (cd : D.field p=0) (ot : T.transpose*T=1) (dt : T.det=1)
    (sc : D.spin=c • T.mulVec (basisVector 2)) (b : ℝ×ℝ) (ny : F (regularShellMark q U b)≠p) :
    let y:=F (regularShellMark q U b);let ell:=inverseRadiusProfile F p q U b
    let a:=measuredOrbitMap F q p U T c b
    properRay D p y (-ell)=regularShellMark p T a := by
  intro y ell a
  have tr (t : ℝ) : spinShellChart p T c ![t,a.1,a.2]=properRay D p (regularShellMark p T a) t := by
    apply proper_trajectory_unique D p cd isOpen_univ isPreconnected_univ (mem_univ 0)
      (a:=fun s=>spinShellChart p T c ![s,a.1,a.2]) (b:=properRay D p (regularShellMark p T a))
      (fun s _=>spin_shell_time D p T c s a cd ot dt sc) (fun s _=>(proper_ray_time D p _ cd s).2) _ (mem_univ t)
    dsimp only;rw [spin_shell_zero,(proper_ray_time D p _ cd 0).1]
  have rep : spinShellChart p T c ![ell,a.1,a.2]=y:=(measured_section_value F q p U T c b ot ny).2
  rw [←rep,tr,←proper_ray_add,neg_add_cancel,(proper_ray_time D p _ cd 0).1]

/-- The push of the signed inverse mismatch at an image point is minus
the original source mismatch. This uses the derivative of the actual local inverse. -/
theorem inverse_push_mismatch (F : V→V) (Y D : Generator 1) (q p x : V)
    (pl : puncturedVolumePlacement F Y D q p) (nx : x≠q) :
    let G:=puncturedPlacementInverse F q
    fderiv ℝ G (F x) (eulerMismatchField G p q (F x))= -eulerMismatchField F q p x := by
  intro G
  have pair:=(punctured_inverse_values F q p pl.1).1
  have inv : G ∘ F =ᶠ[𝓝 x] id:=(eventually_ne_nhds nx).mono fun z nz=>(pair z nz).2
  have df:=(pl.2 x nx).1.differentiableAt (by decide)
  have dg:=((punctured_inverse_calculus F Y D q p pl).2.1 _ (pair x nx).1).2.1.differentiableAt (by decide)
  have eq:=inv.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp x dg df,fderiv_id] at eq
  rw [inverse_mismatch_at_image F Y D q p x pl nx,map_neg]
  exact congrArg Neg.neg (DFunLike.congr_fun eq _)

/-- Both readings at the opposite unit section, referred to the actual source mark.
Force work changes sign; the squared inverse mismatch acquires the inverse square radius. -/
theorem reciprocal_work_readings (F : V→V) (Y D : Generator 1) (q p : V) (U T : Mat) (c : ℝ)
    (cy : Y.field q=0) (cd : D.field p=0) (ou : U.transpose*U=1)
    (ot : T.transpose*T=1) (dt : T.det=1) (sc : D.spin=c • T.mulVec (basisVector 2))
    (pl : puncturedVolumePlacement F Y D q p) (b : ℝ×ℝ) :
    let G:=puncturedPlacementInverse F q;let Z:=eulerMismatchField F q p;let Vg:=eulerMismatchField G p q
    let x:=regularShellMark q U b;let y:=F x;let f:=divergence (pullMetric G);let u:=inverseRadiusProfile F p q U b
    let v:=regularShellMark p T (measuredOrbitMap F q p U T c b);let w:=fderiv ℝ G v (Vg v)
    dot (f v) (Vg v)= -dot (f y) (fderiv ℝ F x (Z x)) ∧ dot w w=Real.exp (-2*u)*dot (Z x) (Z x) := by
  intro G Z Vg x y f u v w
  have nx:=unit_mark_noncentral q U ou b
  obtain ⟨rf,rg,vg⟩:=punctured_inverse_calculus F Y D q p pl
  have ny:=(rf _ nx).1
  let x' :=properRay Y q x (-u)
  have nx' : x'≠q:=(orbit_centered_time Y q x (-u) nx).1
  have endpt : properRay D p y (-u)=v:=measured_unit_return F D q p U T c cd ot dt sc b ny
  have fx : F x'=v:=(punctured_ray_match F Y D q p x cy cd rf nx (-u)).trans endpt
  have work:=finite_ray_force_work G D Y p q y cd cy rg vg ny (-u)
  change dot (f (properRay D p y (-u))) (Vg (properRay D p y (-u)))=dot (f y) (Vg y) at work
  rw [endpt] at work
  constructor
  · rw [work,show Vg y=_ from inverse_mismatch_at_image F Y D q p x pl nx]
    exact dotProduct_neg ..
  · have hit:=inverse_push_mismatch F Y D q p x' pl nx'
    change fderiv ℝ G (F x') (Vg (F x'))= -Z x' at hit
    rw [fx] at hit
    change w= -Z x' at hit
    have shift : Z x'=Real.exp (-u) • linearPart (sphereRotation 0 Y.spin) (-u) (Z x):=
      finite_ray_mismatch F Y D q p x cy cd pl.2 nx (-u)
    rw [hit,shift];change dotProduct (-_) (-_)=_
    rw [neg_dotProduct,dotProduct_neg,neg_neg,smul_dotProduct,dotProduct_smul]
    change Real.exp (-u)*(Real.exp (-u)*dot _ _)=_
    rw [dot_preserved,←mul_assoc,←Real.exp_add];ring_nf

end
end Ericksen.Plane.Dilation
