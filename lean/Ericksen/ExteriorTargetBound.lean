import Ericksen.ExteriorMeridianLoop
import Ericksen.FarClosedCircles

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Set Filter Topology Metric Local Phase Frame Cartesian AmbientGerm

/-- For every sufficiently large target radius, that radius times the
original bracket norm is bounded on the continued exterior. The circle
and its periodic readings are constructed through the specified witness. -/
theorem exterior_target_bound {d r} (iso : IsolatedBrackets d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (g : BasedFrame d) (s t : Generator 0)
    (ss : s.spin≠0) (ts : t.spin≠0) {q} (axis : t.rotation (t.field q)=0)
    (m : PhysicalMeridian t q g.point) (S : C(Domain r,AmbientGerm (meridianMark m (r:=r))))
    (sec_ : ∀ u,(S u).base=u) (physical : ∀ u,PhysicallyRepresented g s t m (S u)) :
    ∃ M K : ℝ,0<M ∧ ∀ u h,ExteriorWitness g s t m S u h →
      K<u.val 0 → u.val 0*‖brackets h.state‖<M := by
  let c : CircleGeometry:=⟨s,t,q,ts,axis,1/2,1,by norm_num,by norm_num,1/4,by norm_num,
    forceSlope (placed g.chart) s g.chart.base.coords,forceSlope (inverseCoord g.chart) t g.point⟩
  obtain ⟨M,pm,cap⟩:=far_closed_circle_bound d iso pos inj c ss
  refine ⟨M,max M (2*r),pm,?_⟩
  intro u h ok high
  let a:=u.val 0
  have large : M<a:=(le_max_left ..).trans_lt high
  have pa:=pm.trans large
  have clear : r<a/2:=by linarith only [(le_max_right M (2*r)).trans_lt high]
  let C:=farCircle c a pa
  obtain ⟨p,start,ct,per,band,arc⟩:=exterior_meridian_loop m u pa clear
  obtain ⟨B,R,cb,meas⟩:=exterior_scaled_readings inj g s t m S sec_ physical pa
  let readings : CircleReadings d C := {
    bracket:=B ∘ p, reciprocal:=R ∘ p, period:=2*Real.pi*(1/4), positive:=by positivity
    repeatReadings:=fun x=>by simp only [Function.comp_apply,per x]
    continuousBracket:=cb.comp ct
    measured:=by
      intro x
      obtain ⟨f,rep⟩:=exterior_witness_exists g s t m S sec_ physical (p x)
      let k:=dilationFrame f a pa.ne'
      have point : k.point=a⁻¹ • meridianMark m (p x):=(dilationFrame_point f pa.ne').trans (congrArg (a⁻¹ • ·) rep.1)
      have slopes:=dilationFrame_slopes f pa.ne' s t
      have real : C.Realized k:=⟨by rw [point]; simpa only [C,c,farCircle,one_pow] using band x,
        dilationFrame_match f pa.ne' s t rep.2.1,slopes.1.trans rep.2.2.1,slopes.2.trans rep.2.2.2.1⟩
      obtain ⟨b,near⟩:=meas _ f rep
      refine ⟨k,real,x/(1/4),?_,?_⟩
      · change B (p x)=‖brackets (dilationFrame f a pa.ne').state‖
        rw [b,dilationFrame_brackets,norm_smul,Real.norm_of_nonneg pa.le]
      · have cv : Tendsto (fun y=>p (x+y)) (𝓝 0) (𝓝 (p x)):=by
          simpa only [Function.comp_apply,id_eq,add_zero] using (ct.comp ((continuous_const (y:=x)).add continuous_id)).continuousAt (x:=(0:ℝ)) |>.tendsto
        filter_upwards [cv.eventually near] with v hv
        change R (p (x+v))=intrinsicReciprocal k.chart _ _ (markedMeridianCircle _ _ k.point _ _ v)
        rw [point]
        exact hv.trans (congrArg (intrinsicReciprocal k.chart C.source C.target) (congrFun (arc x) v)) }
  have bound:=cap a pa large.le readings 0
  change B (p 0)<M at bound
  rwa [start,(meas u h ok).1] at bound

end
end Ericksen.Plane.ScrewExterior
