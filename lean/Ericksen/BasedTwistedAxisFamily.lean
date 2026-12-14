import Ericksen.AnalyticAxisSectorReturn

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Phase.KillingFlow Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- The removable F3 boundary of Theorem B.17 as a listed family on the
original Cartesian axis mark in arbitrary fixed Euclidean poses. The physical
placement is analytic there and agrees on a positive-radius three-dimensional
sector. A connected dense regular chart and its neighborhood are constructed. -/
theorem listed_at_simultaneous_axis {c : Chart} (g h : Motion) {A k δ a b z θ : ℝ}
    (pos : 0<A) (vol : A*(k*b-δ*a)=1) (mark : g.act (![0,0,z] : V)=c.base.coords)
    (an : AnalyticAt ℝ (placed c) c.base.coords)
    (sector : let f:=Family.cylinderCylinder A 0 k δ a b vol
      ∀ᶠ v in 𝓝 (![0,θ,z] : V),0<v 0 → placed c (g.act (f.source v))=h.act (f.current v)) :
    a=0 ∧ (k=1 ∨ k= -1) ∧ b=1/(A*k) ∧ listedFamily c (.cylinderCylinder A 0 k δ a b vol) := by
  let x:V:=![0,0,z];let f:=Family.cylinderCylinder A 0 k δ a b vol
  obtain ⟨drift,freq,ax,agree⟩:=posed_axis_sector_return g h pos vol (mark.symm ▸ an) sector
  have cg : Continuous g.act:=continuous_iff_continuousAt.mpr fun y=>(g.act_deriv y).continuousAt
  have cu : Continuous g.undo:=continuous_iff_continuousAt.mpr fun y=>(g.undo_deriv y).continuousAt
  let H : V ≃ₜ V:={toFun:=g.act,invFun:=g.undo,left_inv:=g.undo_act,right_inv:=g.act_undo,continuous_toFun:=cg,continuous_invFun:=cu}
  have src : ∀ᶠ y in 𝓝 x,g.act y∈c.source:=cg.continuousAt.eventually (mark.symm ▸ c.openSource.mem_nhds c.hasBase)
  obtain ⟨N,T,op,hx,good,cn,ot,ct,pr,inj,inside,dense⟩:=dense_axis_cylindrical_parameters z (src.and agree)
  refine ⟨drift,freq,ax,g,h,H '' N,T,H.isOpenMap _ op,⟨x,hx,mark⟩,?_,cn.image _ cg.continuousOn,ot,ct,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩;exact (good hy).1
  · intro v hv;exact ⟨pr v hv,by change 0<A*(v 0)^2+0;rw [add_zero];exact mul_pos pos (sq_pos_of_pos (pr v hv))⟩
  · intro u hu v hv eq;exact inj hu hv (H.injective eq)
  · rintro _ ⟨v,hv,rfl⟩;exact ⟨_,inside ⟨v,hv,rfl⟩,rfl⟩
  · rintro _ ⟨y,hy,rfl⟩
    have lim:=image_closure_subset_closure_image cg (s:=F3.source '' T) ⟨y,dense hy,rfl⟩
    simpa only [Set.image_image] using lim
  · intro v hv
    have eq:=(good (inside ⟨v,hv,rfl⟩)).2
    refine eq.trans (congrArg h.act ?_)
    have calc':=(twisted_axis_cartesian pos freq δ b).2 (v 0) (pr v hv).le (v 1) (v 2)
    simpa only [Family.current,drift,zero_mul,zero_add,add_zero,F3.source] using calc'
end
end Ericksen.Variable
