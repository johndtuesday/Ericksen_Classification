import Ericksen.MovingReciprocal

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Set Metric Filter Topology Local Phase Frame Cartesian Matrix OrbitPair

/-- The two-zoom sequence has a nonaffine physical logarithmic cylinder,
strict axial interlacing and the exponential reciprocal profile in C² on
every compact subset of its inner disk. The only centripetal hypothesis
is nonvanishing at the limiting source velocity. -/
theorem moving_spiral_profile {d : V} (iso : IsolatedBrackets d) (pos : ∀ i,0<d i) (inj : Function.Injective d) :
    ∃ box : RulerBox d,∀ (g : ℕ → BasedFrame d) (s t : MovingMotion) (u v : V),
      u≠0 → v≠0 → s.nominal.rotation u≠0 → (∀ n,brackets (g n).state≠0) →
      Tendsto (fun n=>‖brackets (g n).state‖) atTop atTop →
      Tendsto (fun n=>(s.motion n).field (inverseCoord (g n).chart (g n).point)) atTop (𝓝 u) →
      Tendsto (fun n=>(t.motion n).field (g n).point) atTop (𝓝 v) →
      (∀ n,forwardMatch (g n) (s.motion n) (t.motion n)) → ∀ k l : ℝ,
      (∀ n,forceSlope (placed (g n).chart) (s.motion n) (g n).chart.base.coords=k) →
      (∀ n,forceSlope (inverseCoord (g n).chart) (t.motion n) (g n).point=l) →
      ∃ q : AnalyticTranslationTangent box g s.nominal t.nominal,q.u=u ∧ q.v=v ∧
      ∃ (a : TranslationChartAt d (rayEndpoint box.flow q.base) box.domain q.u q.v 0)
        (m : AlignedCylinder a.frame.chart q.u q.v) (D : SliceDisk q m.toMarkedCylinder) (i j k : Fin 3),
        let C:=phaseCylinder m s.nominal t.nominal D.radius (d j) (d k)
        let Z:=fun n=>sectionZoom (movingSourceSlice q m.toMarkedCylinder n) (movingTargetSlice q m.toMarkedCylinder n)
        d i=m.E^2 ∧ d j<d i ∧ d i<d k ∧ Tendsto (fun n=>(Z n).m m.label^2/(Z n).δ) atTop atTop ∧
        ∃ φ : ℕ → ℕ,StrictMono φ ∧ ∃ e : P,‖e‖=1 ∧ quad (inverseForm C.pencil) e=0 ∧
          C2Converges (fun n=>(Z (φ n)).phase m.label) (fun _=>e) C.inner.patch ∧
          ∃ c>0,∀ K : Set P,IsCompact K → K⊆C.inner.patch →
            ScalarC2Converges (fun n z=>(Z (φ n)).m m.label*(Z (φ n)).reciprocalAmplitude z)
              (fun z=>c*Real.exp (z 0)) K := by
  obtain ⟨box,get⟩:=moving_analytic_tangent iso pos inj
  refine ⟨box,?_⟩; intro g s t u v nu nv acc nz high su tv push k l sp tp
  obtain ⟨q,eq,ev⟩:=get g s t u v nu nv nz high su tv push
  obtain ⟨a⟩:=q.physical_chart pos inj nz (mem_ball_self box.flow.time_pos)
  obtain ⟨m⟩:=physical_aligned_cylinder a q.material_nonzero
  obtain ⟨m,good⟩:=positive_cylinder_orientation m
  obtain ⟨D,i,j,k',ax,lt,gt,big,φ,mono,e,unit,null,phase⟩:=
    moving_physical_phase q a m good pos inj nz high (eq ▸ acc) push k l sp tp
  have ne : e≠0:=by intro h; rw [h,norm_zero] at unit; norm_num at unit
  obtain ⟨c,pc,cv,_⟩:=moving_stationary_law m D nz high φ mono e ne phase
  exact ⟨q,eq,ev,a,m,D,i,j,k',ax,lt,gt,big,φ,mono,e,unit,null,phase,c,pc,cv⟩

end
end Ericksen.Plane.ScrewExterior
