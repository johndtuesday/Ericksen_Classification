import Ericksen.PlaneClassification
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Phase
noncomputable section

/-- An affine germ of the actual isochoric placement realizes the unit-determinant
affine family on an open connected ball containing its original mark. -/
theorem net_affine_listed {c : Chart} (iso : isochoric c) {A : V →L[ℝ] V} {b : V}
    (agree : placed c =ᶠ[𝓝 c.base.coords] fun x=>A x+b) :
    ∃ (M : Mat) (v : V) (hm : M.det=1),listedFamily c (.affine M v hm) := by
  let M:=jac (placed c) c.base.coords
  have der := (A.hasFDerivAt.add_const b).congr_of_eventuallyEq agree
  have act (z : V) : M.mulVec z=A z:=(mat_action _ _ _).trans (DFunLike.congr_fun der.fderiv z)
  obtain ⟨U,_,base,_,vol⟩:=iso
  have hm : M.det=1:=vol _ base
  obtain ⟨r,hr,ball⟩:=Metric.mem_nhds_iff.mp (agree.and (c.openSource.mem_nhds c.hasBase))
  let B:=Metric.ball c.base.coords r
  have conn : IsConnected B:=⟨⟨_,Metric.mem_ball_self hr⟩,(convex_ball _ _).isPreconnected⟩
  let idm : Motion:=⟨1,by simp,0⟩
  have idact (z : V) : idm.act z=z:=by simp [Motion.act,idm]
  have src : (fun t=>idm.act ((Family.affine M b hm).source t))=id := by funext t;exact idact t
  refine ⟨M,b,hm,idm,idm,B,B,Metric.isOpen_ball,Metric.mem_ball_self hr,fun x h=>(ball h).2,conn,
    Metric.isOpen_ball,conn,fun _ _=>trivial,?_,?_,?_,?_⟩
  · rw [src];exact injOn_id B
  · rw [src,image_id]
  · rw [src,image_id];exact subset_closure
  · intro t ht;rw [idact,idact]
    exact ((ball ht).1).trans (congrArg (fun v : V=>v+b) (act t).symm)
end
end Ericksen.OneTwist
