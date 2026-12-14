import Ericksen.PhysicalPolarSlab

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Shifting a physical Cartesian placement by the matched similarity flow at a fixed time. -/
def polarTransport (Y D : Generator 1) (q : V) (t : ℝ) (F : V→V) (x : V) : V :=
  properRay D q (F (properRay Y 0 x (-t))) t

/-- The two opposite finite times undo each other everywhere, including translated centers. -/
theorem polar_ray_back (Y : Generator 1) (q x : V) (t : ℝ) :
    properRay Y q (properRay Y q x t) (-t)=x := by
  rw [←proper_ray_add,neg_add_cancel];simp [properRay,rotation_zero]

/-- Equivariance as a germ implies that the translated placements at nearby times agree
on a joint open neighborhood of the transported mark and time. -/
theorem polar_transport_locally_fixed (Y D : Generator 1) (q x : V) (T : ℝ) (F : V→V)
    (cy : Y.field 0=0) (cd : D.field q=0)
    (law : ∀ᶠ z in 𝓝 x,DifferentiableAt ℝ F z ∧ fderiv ℝ F z (Y.field z)=D.field (F z)) :
    ∀ᶠ p : V×ℝ in 𝓝 (properRay Y 0 x T,T),polarTransport Y D q p.2 F p.1=polarTransport Y D q T F p.1 := by
  let k (p : V×ℝ):=(properRay Y 0 p.1 (-p.2),p.2-T)
  have cont : Continuous k:=((proper_ray_joint_continuous Y 0).comp (continuous_fst.prodMk continuous_snd.neg)).prodMk (continuous_snd.sub continuous_const)
  have start : k (properRay Y 0 x T,T)=(x,0):=by simp [k,polar_ray_back]
  have tr:=proper_flow_match Y D 0 q cy cd F x law
  filter_upwards [cont.continuousAt.eventually (start.symm ▸ tr)] with p hp
  change F (properRay Y 0 (properRay Y 0 p.1 (-p.2)) (p.2-T))=properRay D q (F (properRay Y 0 p.1 (-p.2))) (p.2-T) at hp
  rw [←proper_ray_add,show p.2-T+ -p.2= -T by ring] at hp
  simp only [polarTransport,hp,←proper_ray_add,add_sub_cancel]

set_option maxHeartbeats 1200000 in
/-- Chart-valued lift obtained by transporting shell representatives to continuous
time and longitude labels. Adjacent choices agree as full ambient placement germs at
the new mark. No return, periodicity or global injectivity premise is used. -/
theorem coherent_polar_transport {X : Type*} [TopologicalSpace X] {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (c : MaterialCircleBand) (q : V) (sc : c.sourceCenter=0) (cd : c.spatial.field q=0)
    (U : Mat) (S : C(shellStrip,AmbientGerm (id : V→V)))
    (phys : ∀ z,(S z).base=materialShellMark c.sourceCenter U 1 z ∧ materialRealizedGerm d c (S z))
    (s : X→shellStrip) (t : X→ℝ) (cs : Continuous s) (ct : Continuous t) :
    let m:=fun v=>properRay c.material 0 (materialShellMark c.sourceCenter U 1 (s v)) (t v)
    ∃ g : X→BasedFrame d,(∀ v,(g v).chart.base.coords=m v ∧
      ∃ f : BasedFrame d,f.chart.base.coords=materialShellMark c.sourceCenter U 1 (s v) ∧
        S (s v)∈graph (placed f.chart) univ ∧ placed (g v).chart=polarTransport c.material c.spatial q (t v) (placed f.chart)) ∧
      ∀ v,∀ᶠ w in 𝓝 v,placed (g w).chart =ᶠ[𝓝 (m w)] placed (g v).chart := by
  intro m
  let n:=fun v=>materialShellMark c.sourceCenter U 1 (s v)
  have cn : Continuous n:=(material_shell_mark_continuous c.sourceCenter U 1).comp cs
  have cm : Continuous m:=by
    change Continuous ((fun p : V×ℝ=>properRay c.material 0 p.1 p.2) ∘ fun v=>(n v,t v))
    exact (proper_ray_joint_continuous c.material 0).comp (cn.prodMk ct)
  choose f mk _sl law gr using fun v=>section_marked_rep c (S (s v)) (phys _).1 (phys _).2
  choose g base pose using fun v=>finite_similarity_chart (f v) pos inj c.material c.spatial 0 q (t v)
  refine ⟨g,fun v=>⟨(base v).trans (congrArg (fun x=>properRay c.material 0 x (t v)) (mk v)),f v,mk v,gr v,pose v⟩,?_⟩
  intro v
  have nb:=((S.continuous.comp cs).continuousAt (x:=v)).eventually ((graph_open _ isOpen_univ).mem_nhds (gr v))
  have hy : ∀ᶠ x in 𝓝 (n v),DifferentiableAt ℝ (placed (f v).chart) x ∧
      fderiv ℝ (placed (f v).chart) x (c.material.field x)=c.spatial.field (placed (f v).chart x):=by
    rw [show n v=(f v).chart.base.coords from (mk v).symm]
    filter_upwards [(f v).chart.openSource.mem_nhds (f v).chart.hasBase,law v] with x hx hz
    exact ⟨((f v).chart.smooth.contDiffAt ((f v).chart.openSource.mem_nhds hx)).differentiableAt (by simp),hz⟩
  have matchT:=polar_transport_locally_fixed c.material c.spatial q (n v) (t v) _ (sc ▸ c.source_zero) cd hy
  have loc:=((cm.prodMk ct).continuousAt (x:=v)).eventually (eventually_eventually_nhds.mpr matchT)
  filter_upwards [nb,loc] with w hw ht
  have agree : placed (f w).chart =ᶠ[𝓝 (n w)] placed (f v).chart:=by
    have same:=((gr w).2.symm.trans hw.2)
    have eq:=Germ.coe_eq.mp same
    simpa only [id, (phys _).1,n] using eq
  have back : Tendsto (fun y=>properRay c.material 0 y (-(t w))) (𝓝 (m w)) (𝓝 (n w)):=by
    simpa only [m,polar_ray_back,n] using (proper_ray_position c.material 0 (-(t w)) (m w)).continuousAt.tendsto
  have fixed : Tendsto (fun y : V=>(y,t w)) (𝓝 (m w)) (𝓝 (m w,t w)):=continuousAt_id.tendsto.prodMk_nhds tendsto_const_nhds
  filter_upwards [back.eventually agree,fixed.eventually ht] with y eq same
  rw [pose w,pose v]
  exact (congrArg (fun b=>properRay c.spatial q b (t w)) eq).trans same

end
end Ericksen.Plane.Dilation
