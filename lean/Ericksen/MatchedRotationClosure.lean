import Ericksen.MarkedRotationFields
import Ericksen.RotationSlopeReadings

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Phase Frame Cartesian Matrix

/-- At every specified point of the joint radius-normalized closure the
realized chart matches two pure rotations, with their original angular
matrices, prescribed material velocity and both original force slopes. -/
theorem matched_rotation_closure :
  ∀ (d : V) (g : P → BasedFrame d) (u : P → V) (s t : Generator 0) (k l : ℝ),
    (∀ i,0<d i) → Function.Injective d → s.spin≠0 → t.spin≠0 →
    dot s.spin s.translation=0 → dot t.spin t.translation=0 →
    (∀ y : P,0<y 0 → let f:=g y
      (∀ᶠ x in 𝓝 f.chart.base.coords,
        fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x)) ∧
      s.field f.chart.base.coords=(∑ i,u y i • (radiusRulers f (y 0) 0).2.2.1 i) ∧
      squareSum (u y)=(y 0)^2*dot s.spin s.spin ∧
      forceSlope (placed f.chart) s f.chart.base.coords=k ∧
      forceSlope (inverseCoord f.chart) t f.point=l) →
    ∀ z∈closure (rotationReading (fun y => (g y).state) u '' {y | 0<y 0}),
    ∃ (f : BasedFrame d) (a b : Generator 0), f.point=0 ∧ f.chart.base.coords=0 ∧ f.state=z.1 ∧
      a.rotation=s.rotation ∧ b.rotation=t.rotation ∧
      dot a.spin a.translation=0 ∧ dot b.spin b.translation=0 ∧
      a.field 0≠0 ∧ b.field 0≠0 ∧
      a.field 0=(∑ i,z.2 i • (radiusRulers f 1 0).2.2.1 i) ∧
      (∀ᶠ x in 𝓝 f.chart.base.coords,
        fderiv ℝ (placed f.chart) x (a.field x)=b.field (placed f.chart x)) ∧
      forceSlope (placed f.chart) a f.chart.base.coords=k ∧
      forceSlope (inverseCoord f.chart) b f.point=l := by
  intro d g u s t k l pos inj ns _ ps pt input z hz
  obtain ⟨f,y,T,r,pr,hy,cv,mark,base,state,inv,ax,_,_,law,jets⟩ :=
    realized_rotation_closure pos inj g u hz
  let R n := y n 0
  let X n := radiusRulers (g (y n)) (R n)
  let val n := rotationReading (fun q => (g q).state) u (y n)
  let mat (q : V × RulerData) : V := ∑ i,q.1 i • q.2.2.2.1 i
  let sp (q : V × RulerData) : V := ∑ i,q.1 i • q.2.2.1 i
  let a : Generator 0 := {s with translation:=mat (z.2,T 0)}
  let b : Generator 0 := {t with translation:=sp (z.2,T 0)}
  let A n := radiusGenerator s (g (y n)).chart.base.coords (R n)
  let B n := radiusGenerator t (g (y n)).point (R n)
  have initial : Tendsto (fun n => X n 0) atTop (𝓝 (T 0)) := jets []
  have vel : Tendsto (fun n => (val n).2) atTop (𝓝 z.2) := continuous_snd.continuousAt.tendsto.comp cv
  have joint := vel.prodMk_nhds initial
  have input' n := input (y n) (hy n)
  have scale (n) (E : Fin 3 → V) : (R n)⁻¹ • (∑ i,u (y n) i • E i)=
      ∑ i,(val n).2 i • E i := by
    simp only [Finset.smul_sum,smul_smul,val,rotationReading,R,div_eq_inv_mul]
  have ma (n) : (A n).translation=mat ((val n).2,X n 0) := by
    change (R n)⁻¹ • s.field (g (y n)).chart.base.coords=_
    rw [(input' n).2.1]; exact scale _ _
  have sb (n) : (B n).translation=sp ((val n).2,X n 0) := by
    change (R n)⁻¹ • t.field (g (y n)).point=_
    rw [paired_mark_columns _ _ s t _ (input' n).1.self_of_nhds (input' n).2.1]; exact scale _ _
  have lA : Tendsto (fun n => (A n).translation) atTop (𝓝 a.translation) :=
    (((show Continuous mat by unfold mat; fun_prop).continuousAt.tendsto).comp joint).congr (fun n => (ma n).symm)
  have lB : Tendsto (fun n => (B n).translation) atTop (𝓝 b.translation) :=
    (((show Continuous sp by unfold sp; fun_prop).continuousAt.tendsto).comp joint).congr (fun n => (sb n).symm)
  have pure (h : Generator 0) {v : ℕ → V} {w : V} (lim : Tendsto v atTop (𝓝 w))
      (zero : ∀ n,dot h.spin (v n)=0) : dot h.spin w=0 := by
    have ct : Continuous (fun q : V => dot h.spin q) := by unfold dot; fun_prop
    exact tendsto_nhds_unique (ct.continuousAt.tendsto.comp lim) (tendsto_const_nhds.congr (fun n => (zero n).symm))
  have L : ∀ᶠ x in 𝓝 (0:V), spatialLaw (cartesianRate d) T x := mem_of_superset (ball_mem_nhds 0 pr) law
  have finite n := (radius_ruler_mark (g (y n)) (hy n) pos inj).2.2
  have pushI := rotation_push_at_limit finite L initial s.rotation t.rotation lA lB (by
    intro n
    simpa only [Generator.field,zero_smul,zero_add] using
      radius_inverse_push (g (y n)) s t (hy n) (input' n).1)
  have rev : ∀ᶠ x in 𝓝 f.point,fderiv ℝ (inverseCoord f.chart) x (b.field x)=a.field (inverseCoord f.chart x) := by
    rw [mark,inv]; simpa only [Generator.field,zero_smul,zero_add] using pushI
  have forward := forward_push_of_inverse_germ f.chart a b rev
  have columns := realized_mark_columns pos f mark inv ax L.self_of_nhds
  have material : a.field 0=∑ i,z.2 i • (radiusRulers f 1 0).2.2.1 i := by
    simp only [Generator.field,map_zero,smul_zero,zero_add,columns.2]; rfl
  have sq : squareSum z.2=dot s.spin s.spin := by
    have ct : Continuous (squareSum (n:=3)) := continuous_finset_sum _ fun i _ => (continuous_apply i).pow 2
    apply tendsto_nhds_unique (ct.continuousAt.tendsto.comp vel) (tendsto_const_nhds.congr ?_)
    intro n
    change dot s.spin s.spin=∑ i,(u (y n) i/(y n 0))^2
    simp_rw [div_pow]; rw [←Finset.sum_div,show (∑ i,(u (y n) i)^2)=_ from (input' n).2.2.1]
    field_simp [(hy n).ne']
  have ne : a.field 0≠0 := by
    intro atZero
    have gr := (radius_ruler_mark f zero_lt_one pos inj).2.1.2.2.1
    have coeff := (basis_tests gr (fun _ => one_ne_zero)).1 z.2 (fun i => by
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun (material.symm.trans atZero) i)
    apply ns
    have hzero : dotProduct s.spin s.spin=0 := by
      change dot s.spin s.spin=0
      simpa [coeff,squareSum] using sq.symm
    exact (dotProduct_self_eq_zero.mp hzero)
  have ne' : b.field 0≠0 := by
    intro zero
    have h := rev.self_of_nhds
    have ib : inverseCoord f.chart f.point=f.chart.base.coords := congrArg Material.coords (f.chart.leftInv _ f.chart.hasBase)
    rw [ib,base,mark,zero,map_zero] at h
    exact ne h.symm
  refine ⟨f,a,b,mark,base,state,rfl,rfl,pure s lA (fun _ => radius_generator_pitch _ _ _ ps),
    pure t lB (fun _ => radius_generator_pitch _ _ _ pt),ne,ne',material,forward,?_⟩
  have exactState : (T 0).1=z.1 := tendsto_nhds_unique
    (continuous_fst.continuousAt.tendsto.comp initial) ((continuous_fst.continuousAt.tendsto.comp cv).congr
      (fun n => (radius_ruler_mark (g (y n)) (hy n) pos inj).1.symm))
  have center : inverseProjection (T 0)=0 := by
    have ib := congrArg Material.coords (f.chart.leftInv _ f.chart.hasBase)
    change inverseCoord f.chart f.point=f.chart.base.coords at ib
    simpa only [mark,base,inv,Function.comp_apply] using ib
  have same : radiusRulers f 1 0=T 0 := by
    refine Prod.ext ?_ (Prod.ext columns.1 (Prod.ext columns.2 ?_))
    · rw [(radius_ruler_mark f zero_lt_one pos inj).1,exactState,state]
      funext i; simp [dilation]
    · change (radiusRulers f 1 0).2.2.2=inverseProjection (T 0)
      simp [center,radiusRulers,chartReading]
  have slope n := radius_mark_slopes pos inj (g (y n)) (hy n) s t (input' n).1
  have kEq := marked_state_force_limit (d:=d) (B:=stateStrain d) (fun i j => (strain_entries_analytic d i j).1)
    initial lB (fun n => (slope n).1.trans (input' n).2.2.2.1)
  have lEq := marked_state_force_limit (d:=d) (B:=fun X => (stateStrain d X).adjugate) (fun i j => (strain_entries_analytic d i j).2)
    initial lB (fun n => (slope n).2.trans (input' n).2.2.2.2)
  have lim := radius_mark_slopes pos inj f zero_lt_one a b forward
  simp only [same,mark,inv_one,one_smul,Generator.field,smul_zero,map_zero,zero_add] at lim
  exact ⟨lim.1.symm.trans kEq,by simpa only [mark] using lim.2.symm.trans lEq⟩

end
end Ericksen.Plane
