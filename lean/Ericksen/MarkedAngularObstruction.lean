import Ericksen.TwoCapSphereDescent

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix
local notation "𝕊" => {x : V // dot x x=1}

/-- On every projected strip through a fully twisting representative, at least one cap
fails. The argument uses the regular-sphere twist theorem on a section through that same mark. -/
theorem twisting_strip_blocks_cap {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) (D Y : Generator 1)
    (center : Y.field 0=0) (U : Mat) (ort : U.transpose*U=1) (S : C(shellStrip,realizedSphereInverses d D Y))
    (track : ∀ z,inverseSphereProjection d D Y (S z)=angularSphereMap U ort z.val)
    (b : shellStrip) (f : BasedFrame d) (rep : realizesSphereInverse D Y (S b).val f)
    (twist : ∀ i,principalTwist f.axes i f.point≠0) :
    ∃ e : ℝ,(e=0 ∨ e=Real.pi) ∧ ¬angularCapSection (inverseSphereProjection d D Y) U ort e S := by
  classical
  by_contra! all
  obtain ⟨loc,sep⟩:=inverse_sphere_local_projection pos inj D Y
  obtain ⟨g,right,ag⟩:=two_caps_descend _ loc sep U ort S track all
  obtain ⟨i,zero⟩:=based_paths_force_twist_zero pos inj D Y center (S b) (by
    intro γ st
    refine ⟨g.comp γ,?_,funext fun t=>right (γ t)⟩
    change g (γ 0)=S b
    rw [st,←show inverseSphereProjection d D Y (S b)=(S b).val.base from rfl,track,ag])
  exact twist i (zero f rep)

/-- The nonremovable pole and the unique developed strip arise from the given chart,
its signed twists and its matched motions at a single off-axis sphere mark. -/
theorem marked_angular_obstruction {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) (D Y : Generator 1)
    (center : Y.field 0=0) (f : BasedFrame d) (unit : dot f.point f.point=1) (off : Y.rotation f.point≠0)
    (law : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (D.field y)=Y.field (placed f.chart y))
    (twist : ∀ i,principalTwist f.axes i f.point≠0) :
    ∃ (U : Mat) (ω : ℝ) (b : shellStrip) (ort : U.transpose*U=1) (S : C(shellStrip,realizedSphereInverses d D Y)),
      U.det=1 ∧ 0<ω ∧ Y.spin=ω • U.mulVec (basisVector 2) ∧ realizesSphereInverse D Y (S b).val f ∧
      (∀ z,inverseSphereProjection d D Y (S z)=angularSphereMap U ort z.val) ∧
      ∃ e : ℝ,(e=0 ∨ e=Real.pi) ∧ ¬angularCapSection (inverseSphereProjection d D Y) U ort e S := by
  obtain ⟨z,rep⟩:=physical_inverse_seed pos inj D Y f unit law
  let a : realizedSphereInverses d D Y:=⟨z,f,rep⟩
  obtain ⟨U,ω,b,ort,proper,pw,spin,start⟩:=off_axis_unit_label Y a.val.base (by rw [←rep.1];exact off)
  obtain ⟨S,⟨st,track⟩,_⟩:=marked_inverse_strip pos inj D Y center U ort proper ω spin pw b a start
  have initial : realizesSphereInverse D Y (S b).val f:=st ▸ rep
  exact ⟨U,ω,b,ort,S,proper,pw,spin,initial,track,twisting_strip_blocks_cap pos inj D Y center U ort S track b f initial twist⟩

/-- Nonremovability stated directly for Cartesian caps and every lifted longitude, with
the original local physical hypotheses of the preceding checkpoint. -/
theorem marked_nonremovable_angular_cap (d : V) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (D Y : Generator 1) (center : Y.field 0=0) (f : BasedFrame d) (unit : dot f.point f.point=1)
    (off : Y.rotation f.point≠0)
    (law : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (D.field y)=Y.field (placed f.chart y))
    (twist : ∀ i,principalTwist f.axes i f.point≠0) :
    ∃ (U : Mat) (ω : ℝ) (b : shellStrip) (S : C(shellStrip,realizedSphereInverses d D Y)),
      U.transpose*U=1 ∧ U.det=1 ∧ 0<ω ∧ Y.spin=ω • U.mulVec (basisVector 2) ∧
      realizesSphereInverse D Y (S b).val f ∧ (∀ z,(S z).val.base.val=materialShellMark 0 U 1 z) ∧
      ∃ (e : ℝ) (o : 𝕊),(e=0 ∨ e=Real.pi) ∧ o.val=shellPoint 0 U 1 e 0 ∧
        ¬∃ (δ r : ℝ) (P : 𝕊 → realizedSphereInverses d D Y),0<δ ∧ 0<r ∧
          ContinuousOn P (ball o r) ∧ (∀ x∈ball o r,inverseSphereProjection d D Y (P x)=x) ∧
          ∀ z : shellStrip,|z.val.1-e|<δ → (S z).val.base∈ball o r ∧ S z=P (S z).val.base := by
  obtain ⟨U,ω,b,ort,S,proper,pw,spin,rep,track,e,pole,blocked⟩:=marked_angular_obstruction pos inj D Y center f unit off law twist
  refine ⟨U,ω,b,S,ort,proper,pw,spin,rep,fun z=>congrArg Subtype.val (track z),e,angularSphereMap U ort (e,0),pole,rfl,?_⟩
  rintro ⟨δ,r,P,pδ,pr,ct,rr,onCap⟩
  apply blocked
  exact ⟨δ,r,P,pδ,pr,ct,rr,fun z hz=>by rw [←track z];exact onCap z hz⟩
end
end Ericksen.Plane.Dilation
