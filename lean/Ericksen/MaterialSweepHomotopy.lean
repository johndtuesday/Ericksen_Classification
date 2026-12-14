import Ericksen.MaterialTrackedGerms
import Mathlib.Topology.Homotopy.Lifting

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility ScrewExterior AmbientGerm
open scoped unitInterval

/-- Two continuous tracked lifts over the same material path agree everywhere
if their full starting germs agree. No choice of collar or mesh enters. -/
theorem material_tracked_unique (A B : C(I,AmbientGerm (id : V → V)))
    (same : ∀ t,(A t).base=(B t).base) (initial : A 0=B 0) : A=B := by
  exact DFunLike.coe_injective ((base_separated continuous_id).eq_of_comp_eq
    (base_localHomeomorph continuous_id).isLocallyInjective A.continuous B.continuous
    (funext same) 0 initial)

/-- A homotopy tracked by admissible material loops on each time path lifts
jointly from one fixed physical germ. The geometric sweep, period, band and
initial placement may be chosen separately on each slice. A fixed terminal
material point then has the same full ambient germ on every slice. -/
theorem material_sweep_homotopy {d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (P : C(I × I,V)) (c : I → MaterialCircleBand) (S : ∀ a,MaterialLoopSweep (c a))
    (old : I → V → V) (seed : ∀ a x,x∈range ((S a).loop 0).point → materialRealizedAt d (c a) (old a) x)
    (track : ∀ t a,P (t,a)∈range ((S a).loop t).point)
    (initial : ∀ a,sheet (mark:=id) (old a) (P (0,a))=sheet (old 0) (P (0,0)))
    (finish : ∀ a,P (1,a)=P (1,0)) :
    ∃ L : C(I × I,AmbientGerm (id : V → V)),
      (∀ t a,(L (t,a)).base=P (t,a) ∧ materialRealizedGerm d (c a) (L (t,a))) ∧
      (∀ a,L (0,a)=sheet (old 0) (P (0,0))) ∧ ∀ a,L (1,a)=L (1,0) := by
  let path (a : I) : C(I,V) := ⟨fun t=>P (t,a),P.continuous.comp (continuous_id.prodMk continuous_const)⟩
  choose ℓ F beginL _ phys _ using fun a=>material_tracked_sweep pos inj (S a) (old a) (seed a)
    (path a) (fun t=>track t a)
  let lift := fun z : I × I=>ℓ z.2 z.1
  have start a : lift (0,a)=sheet (mark:=id) (old 0) (P (0,0)) := (beginL a).trans (initial a)
  have ct : Continuous lift := by
    apply (base_localHomeomorph continuous_id).continuous_lift (base_separated continuous_id) P
      (funext fun z=>(phys z.2 z.1).1)
    · exact continuous_const.congr (fun a=>(start a).symm)
    · exact fun a=>(ℓ a).continuous
  have ends : (fun a : I=>lift (1,a)) = fun _=>lift (1,0) := by
    apply (base_separated continuous_id).eq_of_comp_eq (base_localHomeomorph continuous_id).isLocallyInjective
      (ct.comp (continuous_const.prodMk continuous_id)) continuous_const _ 0 rfl
    exact funext fun a=>((phys a 1).1.trans (finish a)).trans (phys 0 1).1.symm
  exact ⟨⟨lift,ct⟩,fun t a=>phys a t,start,fun a=>congrFun ends a⟩

end
end Ericksen.Plane.Dilation
