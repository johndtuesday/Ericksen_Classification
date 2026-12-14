import Ericksen.ExteriorTargetBound
import Ericksen.ExteriorPhysicalSection
import Ericksen.ExteriorRadiusComparison

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Set Filter Topology Metric Local Phase Frame Cartesian AmbientGerm

/-- Fix both generators, the target axis point and both pressure slopes first.
One circle threshold then applies at the mark of every matched chart,
even when each chart is continued on a different physical meridian. -/
theorem uniform_marked_circle_cap {d : V} (iso : IsolatedBrackets d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (s t : Generator 0) (ss : s.spin≠0) (ts : t.spin≠0)
    {q : V} (axis : t.rotation (t.field q)=0) (k l : ℝ) :
    ∃ M : ℝ,0<M ∧ ∀ (g : BasedFrame d) (m : PhysicalMeridian t q g.point),
      forwardMatch g s t → forceSlope (placed g.chart) s g.chart.base.coords=k →
      forceSlope (inverseCoord g.chart) t g.point=l → M<m.radius → m.radius*‖brackets g.state‖<M := by
  let c : CircleGeometry:=⟨s,t,q,ts,axis,1/2,1,by norm_num,by norm_num,1/4,by norm_num,k,l⟩
  obtain ⟨M,pm,cap⟩:=far_closed_circle_bound d iso pos inj c ss
  refine ⟨M,pm,?_⟩
  intro g m push fs bs high
  obtain ⟨S,base,sec_,physical,_⟩:=physical_inverse_section iso pos inj g s t ts axis push m (r:=0) le_rfl m.positive
  let u:=meridianBase m m.positive
  have ok : ExteriorWitness g s t m S u g := ⟨(meridianMark_base m m.positive).symm,push,rfl,rfl,
    by rw [show S u=_ from base]; apply (sheet_graph _ _ _ univ).mpr ⟨mem_univ _,EventuallyEq.rfl⟩; rw [meridianMark_base]; exact inverse_analytic_at_mark iso pos inj g⟩
  let a:=u.val 0
  have large : M<a:=high
  have pa:=pm.trans large
  have clear : 0<a/2:=by positivity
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
        dilationFrame_match f pa.ne' s t rep.2.1,slopes.1.trans (rep.2.2.1.trans fs),slopes.2.trans (rep.2.2.2.1.trans bs)⟩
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
  rwa [start,(meas u g ok).1] at bound

/-- A single comparison constant applies to both squared-speed profiles
at every matched mark, including target radius zero. -/
theorem uniform_matched_radius_comparison {d : V} (pos : ∀ i,0<d i) (s t : Generator 0)
    (ss : s.spin≠0) (ts : t.spin≠0) :
    ∃ C : ℝ,0<C ∧ ∀ (f : BasedFrame d) (δ a : ℝ),0≤a → forwardMatch f s t →
      speedSq s f.chart.base.coords=pitchSquare s+dot s.spin s.spin*δ^2 →
      speedSq t f.point=pitchSquare t+dot t.spin t.spin*a^2 → δ≤C*(1+a) := by
  let l:=Finset.univ.inf' Finset.univ_nonempty d
  let h:=Finset.univ.sup' Finset.univ_nonempty d
  have pl : 0<l:=(Finset.lt_inf'_iff _).mpr fun i _=>pos i
  have bounds (i) : d i∈Icc l h:=⟨Finset.inf'_le _ (Finset.mem_univ i),Finset.le_sup' _ (Finset.mem_univ i)⟩
  have spinPos (k : Generator 0) (nk : k.spin≠0) : 0<dot k.spin k.spin:=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _=>mul_self_nonneg _) (fun eq=>nk (dotProduct_self_eq_zero.mp eq.symm))
  let A:=l*dot s.spin s.spin
  let D:=dot t.spin t.spin
  let P:=pitchSquare t
  have pA : 0<A:=mul_pos pl (spinPos s ss)
  have pD : 0<D:=spinPos t ts
  have ps : 0≤pitchSquare s:=div_nonneg (sq_nonneg _) (spinPos s ss).le
  have pp : 0≤P:=div_nonneg (sq_nonneg _) pD.le
  let C:=Real.sqrt ((P+D)/A)
  have pc : 0<C:=Real.sqrt_pos.mpr (div_pos (add_pos_of_nonneg_of_pos pp pD) pA)
  have coeff : A*C^2=P+D:=by rw [show C^2=(P+D)/A from Real.sq_sqrt (by positivity)]; field_simp
  refine ⟨C,pc,?_⟩; intro f δ a pu push profile target
  have bound:=(matched_square_bounds pos bounds f s t push).1
  rw [profile,target] at bound
  have small : A*δ^2≤P+D*a^2:=by dsimp [A,D,P]; linarith only [bound,mul_nonneg pl.le ps]
  have b1 : 1≤(1+a)^2:=by nlinarith only [pu,sq_nonneg a]
  have b2 : a^2≤(1+a)^2:=by nlinarith only [pu]
  have bp := add_le_add (mul_le_mul_of_nonneg_left b1 pp) (mul_le_mul_of_nonneg_left b2 pD.le)
  rw [mul_one,←add_mul,←coeff,mul_assoc,←mul_pow] at bp
  have sq := le_of_mul_le_mul_left (small.trans bp) pA
  have nn : 0≤C*(1+a):=mul_nonneg pc.le (by linarith only [pu])
  nlinarith only [sq,nn]

end
end Ericksen.Plane.ScrewExterior
