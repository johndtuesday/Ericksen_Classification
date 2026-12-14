import Ericksen.CenteredRotationFrame

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Metric Local Phase Frame Cartesian Compatibility Matrix ScrewExterior AmbientGerm

/-- Fixed unit target band for the two pure rotations about the chosen
Cartesian origins. Its circle has radius one quarter in target-normalized units. -/
def pureCircleGeometry (S T : V) (nt : T≠0) (k l : ℝ) : CircleGeometry where
  source := centeredRotation S
  target := centeredRotation T
  axisPoint := 0
  spin := (killingData_spin (T,0)) ▸ nt
  axis := by simp [centeredRotation,KillingData.generator_field,KillingData.field]
  minRadius := 1/2
  maxRadius := 1
  minRadius_pos := by norm_num
  order := by norm_num
  radius := 1/4
  radius_pos := by norm_num
  forwardSlope := k
  inverseSlope := l

/-- The reference annulus and both centered generators are unchanged by
every positive dilation, including arbitrarily small physical radii. -/
theorem pure_circle_scale (S T : V) (nt : T≠0) (k l a : ℝ) (pa : 0<a) :
    farCircle (pureCircleGeometry S T nt k l) a pa=pureCircleGeometry S T nt k l := by
  simp [farCircle,pureCircleGeometry,scaledScrew,centeredRotation,KillingData.generator]

/-- Starting from the specified local physical germ, continue its full inverse
on the positive target meridian. The resulting closed normalized circle
passes through the input germ and reads its target radius times its brackets. -/
theorem based_pure_circle_reading {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (iso : IsolatedBrackets d) (S T : V) (nt : T≠0) (k l : ℝ) (g : BasedFrame d)
    (m : PhysicalMeridian (centeredRotation T) 0 g.point)
    (push : forwardMatch g (centeredRotation S) (centeredRotation T))
    (plus : forceSlope (placed g.chart) (centeredRotation S) g.chart.base.coords=k)
    (minus : forceSlope (inverseCoord g.chart) (centeredRotation T) g.point=l) :
    ∃ b : CircleReadings d (pureCircleGeometry S T nt k l),b.bracket 0=m.radius*‖brackets g.state‖ := by
  let c := pureCircleGeometry S T nt k l
  let s := centeredRotation S
  let t := centeredRotation T
  obtain ⟨sec,first,sec_,physical,_⟩ := physical_inverse_section iso pos inj g s t c.spin c.axis push m
    (r:=0) le_rfl m.positive
  let u := meridianBase m m.positive
  have atBase : meridianMark m u=g.point := meridianMark_base m m.positive
  have germ : ExteriorWitness g s t m sec u g := by
    refine ⟨atBase.symm,push,rfl,rfl,?_⟩
    have an : AnalyticAt ℝ (inverseCoord g.chart) (meridianMark m u) := by rw [atBase]; exact inverse_analytic_at_mark iso pos inj g
    rw [first,(sheet_graph _ an _ _)]
    exact ⟨mem_univ _,EventuallyEq.rfl⟩
  let a := u.val 0
  have pa : 0<a := m.positive
  let C := farCircle c a pa
  obtain ⟨p,start,ct,per,band,arc⟩:=exterior_meridian_loop m u pa (half_pos pa)
  obtain ⟨B,R,cb,meas⟩:=exterior_scaled_readings inj g s t m sec sec_ physical pa
  let readings : CircleReadings d C := {
    bracket:=B ∘ p, reciprocal:=R ∘ p, period:=2*Real.pi*(1/4), positive:=by positivity
    repeatReadings:=fun x=>by simp only [Function.comp_apply,per x]
    continuousBracket:=cb.comp ct
    measured:=by
      intro x
      obtain ⟨f,rep⟩:=exterior_witness_exists g s t m sec sec_ physical (p x)
      let k:=dilationFrame f a pa.ne'
      have point : k.point=a⁻¹ • meridianMark m (p x):=(dilationFrame_point f pa.ne').trans (congrArg (a⁻¹ • ·) rep.1)
      have slopes:=dilationFrame_slopes f pa.ne' s t
      have real : C.Realized k:=⟨by rw [point]; simpa only [C,c,farCircle,pureCircleGeometry,one_pow] using band x,
        dilationFrame_match f pa.ne' s t rep.2.1,slopes.1.trans (rep.2.2.1.trans plus),slopes.2.trans (rep.2.2.2.1.trans minus)⟩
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
  have existsB : ∃ b : CircleReadings d C,b.bracket 0=m.radius*‖brackets g.state‖ :=
    ⟨readings,by change B (p 0)=_; rw [start,(meas u g germ).1]; rfl⟩
  rw [show C=pureCircleGeometry S T nt k l from pure_circle_scale S T nt k l a pa] at existsB
  exact existsB

end
end Ericksen.Plane.CylinderModes
