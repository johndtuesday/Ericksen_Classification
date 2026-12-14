import Ericksen.AngularSphereLabels

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Metric
local notation "𝕊" => {x : V // dot x x=1}
variable {E : Type*} [TopologicalSpace E]

/-- A single continuous section through the Cartesian pole agrees with the developed
lift on every longitude in a positive-width angular collar. -/
def angularCapSection (p : E → 𝕊) (U : Mat) (ort : U.transpose*U=1) (e : ℝ) (S : C(shellStrip,E)) : Prop :=
  ∃ (δ r : ℝ) (P : 𝕊 → E),0<δ ∧ 0<r ∧ ContinuousOn P (ball (angularSphereMap U ort (e,0)) r) ∧
    (∀ x∈ball (angularSphereMap U ort (e,0)) r,p (P x)=x) ∧
    ∀ z : shellStrip,|z.val.1-e|<δ → angularSphereMap U ort z.val∈ball (angularSphereMap U ort (e,0)) r ∧
      S z=P (angularSphereMap U ort z.val)

/-- A cap at either pole kills all longitude returns of the same developed lift.
The common germ propagates along equal-base meridians at every interior colatitude. -/
theorem one_cap_identifies_fibers (p : E → 𝕊) (loc : IsLocalHomeomorph p) (sep : IsSeparatedMap p)
    (U : Mat) (ort : U.transpose*U=1) (S : C(shellStrip,E)) (track : ∀ z,p (S z)=angularSphereMap U ort z.val)
    {e : ℝ} (pole : e=0 ∨ e=Real.pi) (cap : angularCapSection p U ort e S)
    {a b : shellStrip} (eq : angularSphereMap U ort a.val=angularSphereMap U ort b.val) : S a=S b := by
  obtain ⟨δ,r,P,pδ,_,_,_,onCap⟩:=cap
  obtain ⟨lat,h⟩:=angular_sphere_fiber U ort ⟨a.property.1.1.le,a.property.1.2.le⟩
    ⟨b.property.1.1.le,b.property.1.2.le⟩ eq
  obtain ⟨co,si⟩:=h a.property.1
  let mer (t : ℝ) (s : Ioo (0:ℝ) Real.pi) : shellStrip:=⟨(s.val,t),s.property,mem_univ _⟩
  have cont (t : ℝ) : Continuous (mer t) := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  have base (s : Ioo (0:ℝ) Real.pi) : angularSphereMap U ort (mer a.val.2 s).val=angularSphereMap U ort (mer b.val.2 s).val := by
    apply Subtype.ext
    simp [mer,angularSphereMap,regularShellMark,shellPoint,polarDirections,co,si]
  obtain ⟨z,close⟩:=pole_has_close_label pole pδ
  let start : Ioo (0:ℝ) Real.pi:=⟨z.val.1,z.property.1⟩
  have seed : S (mer a.val.2 start)=S (mer b.val.2 start):=
    ((onCap (mer a.val.2 start) close).2.trans (congrArg P (base start))).trans (onCap (mer b.val.2 start) close).2.symm
  letI : PreconnectedSpace (Ioo (0:ℝ) Real.pi):=Subtype.preconnectedSpace isPreconnected_Ioo
  have same:=sep.eq_of_comp_eq loc.isLocallyInjective (S.continuous.comp (cont a.val.2)) (S.continuous.comp (cont b.val.2))
    (funext fun s=>(track _).trans ((base s).trans (track _).symm)) start seed
  have atA:=congrFun same (⟨a.val.1,a.property.1⟩ : Ioo (0:ℝ) Real.pi)
  change S a=S (mer b.val.2 ⟨a.val.1,a.property.1⟩) at atA
  exact atA.trans (congrArg S (Subtype.ext (Prod.ext lat rfl)))

/-- The open angular strip has unique physical inverse development through a prescribed
germ. The projection and the entire initial germ are fixed. -/
theorem marked_inverse_strip {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) (D Y : Generator 1)
    (center : Y.field 0=0) (U : Mat) (ort : U.transpose*U=1) (proper : U.det=1) (ω : ℝ)
    (spin : Y.spin=ω • U.mulVec (basisVector 2)) (pw : 0<ω) (b : shellStrip) (a : realizedSphereInverses d D Y)
    (start : a.val.base=angularSphereMap U ort b.val) :
    ∃! S : C(shellStrip,realizedSphereInverses d D Y),S b=a ∧
      ∀ z,inverseSphereProjection d D Y (S z)=angularSphereMap U ort z.val := by
  letI : ContractibleSpace shellStrip:=((convex_Ioo (0:ℝ) Real.pi).prod (convex_univ : Convex ℝ (univ : Set ℝ))).contractibleSpace ⟨b.val,b.property⟩
  letI : LocPathConnectedSpace shellStrip:=(isOpen_Ioo.prod isOpen_univ).locPathConnectedSpace
  let F : C(shellStrip,𝕊):=(angularSphereMap U ort).comp ⟨Subtype.val,continuous_subtype_val⟩
  have off (z : shellStrip) : Y.rotation ((F z).val-0)≠0:=material_shell_off_axis Y 0 U zero_lt_one ort proper spin pw.ne' z
  obtain ⟨S,⟨base,h⟩,unique⟩:=off_axis_parameter_development pos inj D Y 0 center F off b a start
  exact ⟨S,⟨base,congrFun h⟩,fun T ht=>unique T ⟨ht.1,funext ht.2⟩⟩
end
end Ericksen.Plane.Dilation
