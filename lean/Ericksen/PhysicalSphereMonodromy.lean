import Ericksen.PhysicalSphereGermSpace
import Ericksen.ContinuationPrefix

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Phase Frame Cartesian Matrix CylinderModes ScrewExterior AmbientGerm
open scoped unitInterval
local notation "𝕊" => {x : V // dot x x=1}

/-- A map out of a simply connected, locally path-connected space lifts
through a separated local homeomorphism if all paths from the one prescribed
mark lift. No lifting or covering hypothesis is imposed at other origins. -/
theorem based_monodromy_lift {A X E : Type*} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace E]
    [SimplyConnectedSpace A] [LocPathConnectedSpace A] (p : E → X) (homeo : IsLocalHomeomorph p)
    (sep : IsSeparatedMap p) (f : C(A,X)) (b : A) (a : E) (start : p a=f b)
    (lifts : ∀ γ : C(I,A),γ 0=b → ∃ L : C(I,E),L 0=a ∧ p ∘ L=f.comp γ) :
    ∃! S : C(A,E),S b=a ∧ p ∘ S=f := by
  apply homeo.existsUnique_continuousMap_lifts f b a start lifts
  intro γ η L K g0 h0 l0 k0 tr tk same
  let g : Path b (γ 1):=⟨γ,g0,rfl⟩
  let h : Path b (γ 1):=⟨η,h0,same.symm⟩
  obtain ⟨H⟩:=SimplyConnectedSpace.paths_homotopic g h
  choose Λ at0 tracks using fun t=>lifts (H.eval t).toContinuousMap (H.eval t).source
  have endpoints:=homeo.monodromy_theorem sep (H.map f) Λ
    (fun t s=>congrFun (tracks t) s) (fun t=>(at0 t).trans (at0 0).symm) 1
  have atL : (Λ 0 : I → E)=L:=by
    apply sep.eq_of_comp_eq homeo.isLocallyInjective (Λ 0).continuous L.continuous _ 0 ((at0 0).trans l0.symm)
    exact (tracks 0).trans (by rw [H.eval_zero];exact tr.symm)
  have atK : (Λ 1 : I → E)=K:=by
    apply sep.eq_of_comp_eq homeo.isLocallyInjective (Λ 1).continuous K.continuous _ 0 ((at0 1).trans k0.symm)
    exact (tracks 1).trans (by rw [H.eval_one];exact tk.symm)
  exact (congrFun atL 1).symm.trans (endpoints.symm.trans (congrFun atK 1))

/-- Pathwise continuation from a single physical sphere germ suffices
for a section through that germ. The full covering condition of the
regular-sphere theorem follows no longer as a required input. -/
theorem sphere_section_of_based_paths {E : Type*} [TopologicalSpace E] (p : E → 𝕊)
    (homeo : IsLocalHomeomorph p) (sep : IsSeparatedMap p) (a : E)
    (lifts : ∀ γ : C(I,𝕊),γ 0=p a → ∃ L : C(I,E),L 0=a ∧ p ∘ L=γ) :
    ∃ s : 𝕊 → E,Continuous s ∧ Function.RightInverse s p ∧ s (p a)=a := by
  let U:={x : V // x≠0}
  let inc (u : 𝕊) : U:=⟨u.1,fun eq=>by have h:=u.2;rw [eq] at h;simp [dot] at h⟩
  let N : C(U,𝕊):=⟨fun x=>⟨(normRadius x.1)⁻¹ • x.1,(radial_projection_unit x.2).2⟩,by
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (((director_radius_regular (radial_projection_unit x.2).1 1).continuousAt.inv₀
      (radial_projection_unit x.2).1.ne').smul continuousAt_id).comp continuous_subtype_val.continuousAt⟩
  have left (x : 𝕊) : N (inc x)=x:=by apply Subtype.ext;simp [N,inc,normRadius,x.2]
  letI : SimplyConnectedSpace U:=punctured_cartesian_simply_connected 0
  letI : LocPathConnectedSpace U:=(show IsOpen {x : V | x≠0} from isOpen_ne).locPathConnectedSpace
  obtain ⟨S,⟨st,tr⟩,_⟩:=based_monodromy_lift p homeo sep N (inc (p a)) a (left _).symm
    (fun γ h=>lifts (N.comp γ) ((congrArg N h).trans (left _)))
  exact ⟨S ∘ inc,S.continuous.comp (continuous_subtype_val.subtype_mk _),fun x=>(congrFun tr (inc x)).trans (left x),st⟩
end
end Ericksen.Plane.Dilation
