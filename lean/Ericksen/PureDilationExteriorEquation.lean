import Ericksen.SphericalWorkCurl

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes
open scoped ContDiff

/-- Equation (A) of Appendix I.1.2 on the original physical germ. For an
arbitrary matched nonzero-rate pure-dilation pair it holds in every orthogonal
spherical frame at every nearby positive material radius. The density, pressures,
their regularity, and the two appearances of the angular gradient come from the
placement. Rank, nonzero angular gradient, and a dimension bound are unnecessary. -/
theorem matched_pure_dilation_equation_A {d : V} (f : BasedFrame d) {k : ℝ} (nk : k≠0)
    (D K : Generator k) (sd : D.spin=0) (sk : K.spin=0)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (D.field x)=K.field (placed f.chart x)) :
    ∃ p q,D.field p=0 ∧ K.field q=0 ∧
      ∀ᶠ x in 𝓝 f.chart.base.coords,∀ r : ℝ,0<r → ∀ E : Mat,E.transpose*E=1 → x=p+r • E 0 →
        angularExteriorIdentity (pullMetric (placed f.chart)) p r E := by
  obtain ⟨p,q,P,Q,S,hp,hq,euler,pressure⟩:=marked_reduced_pressures f nk D K sd sk push
  let F:=placed f.chart
  let T:=pullMetric F
  let L:=(diagonal d).trace
  obtain ⟨N,op,mem,sub,vol⟩:=f.inc.1
  have data : ∀ᶠ z in 𝓝 f.chart.base.coords,(chartJac F z).det=1 ∧ (T z).trace=L := by
    filter_upwards [op.mem_nhds mem,based_material_trace_pair f] with z hz h
    rw [chartJac_eq (F:=F) ((f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds (sub hz))).differentiableAt (by simp))]
    exact ⟨vol z hz,congrArg (fun v : Pair=>v 0) h⟩
  have sm {z} (hz : z∈f.chart.source) (i j : Fin 3) : ContDiffAt ℝ 2 (fun y=>T y i j) z:=
    (material_gram_smooth _ hz i j).of_le (by decide)
  have src : ∀ᶠ z in 𝓝 f.chart.base.coords,z∈f.chart.source := f.chart.openSource.mem_nhds f.chart.hasBase
  have all:= src.and
    ((eventually_eventually_nhds.mpr data).and ((eventually_eventually_nhds.mpr euler).and pressure))
  refine ⟨p,q,hp,hq,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr all] with x around
  rintro r hr E ort rfl
  let x:=p+r • E 0
  let u:=radialValue T p r
  let s:=angularSquareField T p r
  let Z:=fun z=>Q z-gaugeField T p r L z-s z/8
  let X:=blockDivergence weightedShape T p r E
  let Y:=fun B=>angularMetricWork (sphereGram T p r B)
  let good := fun z : V=>z∈f.chart.source ∧
    (∀ᶠ y in 𝓝 z,(chartJac F y).det=1 ∧ (T y).trace=L) ∧
    (∀ᶠ y in 𝓝 z,fderiv ℝ F y (y-p)=F y-q) ∧
    ContDiffAt ℝ 2 P z ∧ ContDiffAt ℝ 2 Q z ∧
      (∀ r : ℝ,0<r → ∀ B : Mat,B.transpose*B=1 → z=p+r • B 0 → reducedPressureLaws F p P Q S L r B)
  have near : ∀ᶠ z in 𝓝 x,good z:=around
  have atx:=near.self_of_nhds
  have exactAt (B : Mat) (orth : B.transpose*B=1) (h : good (p+r • B 0)) :=
    exact_metric_work (F:=F) p q P Q S L r hr B orth
      ((f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds h.1)).of_le (by decide))
      (sm h.1) h.2.2.1 h.2.1 ⟨h.2.2.2.1.differentiableAt (by norm_num),h.2.2.2.2.1.differentiableAt (by norm_num)⟩
      (h.2.2.2.2.2 r hr B orth rfl)
  have here:=exactAt E ort atx
  have uv:=sphere_scalar_values T p r hr.ne' E ort
  have fields:=sphere_scalars_smooth T p r L x (sm atx.1)
  have zreg : ContDiffAt ℝ 2 Z x := (atx.2.2.2.2.1.sub fields.2.2).sub (fields.2.1.div_const 8)
  have nz : u x≠0:=by
    change radialValue T p r (p+r • E 0)≠0
    rw [uv.1]
    exact radial_gram_ne_zero (F:=F)
      ((f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds atx.1)).differentiableAt (by simp)) atx.2.1.self_of_nhds.1 ort
  have curl:=spherical_work_curl p r S E u s P Z X Y
    ⟨fields.1,fields.2.1,atx.2.2.2.1,zreg⟩ nz (fun a=>(here a).2.2.1) (fun i j _=>by
      have tend:=(cone_circle_velocity p r E i.succ).continuousAt.tendsto
      rw [show coneCircle p r E i.succ 0=x by simp [coneCircle,x]] at tend
      filter_upwards [tend.eventually near] with t g
      exact (exactAt (circleRuler E i t) (circle_ruler_orthogonal E ort i t) g j).2.2.2)
  change angularExteriorIdentity T p r E
  dsimp only [angularExteriorIdentity,T]
  rw [(here 0).1,(here 1).1,(here 0).2.1,(here 1).2.1,←uv.1]
  exact curl

end
end Ericksen.Plane.Dilation
