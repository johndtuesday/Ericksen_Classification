import Ericksen.MeridianAccessibility

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Matrix Local Phase Frame Cartesian

private theorem orth_square {Q : Mat} (h : Q.transpose*Q=1) (v : V) :
    dot (Q.mulVec v) (Q.mulVec v)=dot v v := by
  change dotProduct _ _=_; rw [dotProduct_mulVec,←mulVec_transpose,mulVec_mulVec,h,one_mulVec]; rfl

/-- Sharp Euclidean squared-speed bounds between the smallest and largest
squared stretches. The input bounds can be any enclosing endpoints of d. -/
theorem spectral_square_bounds (d : V) (pos : ∀ i,0<d i) {l h : ℝ} (bounds : ∀ i,d i∈Icc l h)
    (A Q : Mat) (ort : Q.transpose*Q=1) (strain : A*A.transpose=BlockStress.conjugate Q (diagonal d)) (v : V) :
    l*dot v v≤dot (A.mulVec v) (A.mulVec v) ∧ dot (A.mulVec v) (A.mulVec v)≤h*dot v v := by
  obtain ⟨W,wo,factor⟩ := spectral_rotation_factor d pos A Q ort strain
  let w := W.mulVec v
  have sum : dot (A.mulVec v) (A.mulVec v)=∑ i,d i*(w i*w i) := by
    rw [←factor]; simp only [←mulVec_mulVec,orth_square ort]
    apply Finset.sum_congr rfl; intro i _
    simp only [mulVec_diagonal]; change Real.sqrt (d i)*w i*(Real.sqrt (d i)*w i)=_
    calc
      _=(Real.sqrt (d i)*Real.sqrt (d i))*(w i*w i) := by ring
      _=_ := by rw [Real.mul_self_sqrt (pos i).le]
  have old : dot w w=dot v v := orth_square wo v
  rw [sum,←old]; simp only [dot,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (bounds i).1 (mul_self_nonneg _)),
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (bounds i).2 (mul_self_nonneg _))⟩

/-- The actual matched generator speeds at an original frame mark satisfy both
sharp stretch comparisons in the manuscript's Euclidean metric. -/
theorem matched_square_bounds {d} (pos : ∀ i,0<d i) {l h : ℝ} (bounds : ∀ i,d i∈Icc l h)
    (g : BasedFrame d) (s t : Generator 0) (push : forwardMatch g s t) :
    l*speedSq s g.chart.base.coords≤speedSq t g.point ∧
    speedSq t g.point≤h*speedSq s g.chart.base.coords := by
  let A := gradient g.chart.place g.chart.base.coords
  have base : inverseCoord g.chart g.point=g.chart.base.coords := congrArg Material.coords (g.chart.leftInv _ g.chart.hasBase)
  have trans : A.mulVec (s.field g.chart.base.coords)=t.field g.point := (mat_action _ _ _).trans push.self_of_nhds
  have sp := g.frame.self_of_nhds
  have strain : A*A.transpose=BlockStress.conjugate (g.axes g.point) (diagonal d) := by
    have e := sp.2.2.1
    change gradient g.chart.place (inverseCoord g.chart g.point) * (gradient g.chart.place (inverseCoord g.chart g.point)).transpose=_ at e
    rwa [base] at e
  have both := spectral_square_bounds d pos bounds A _ sp.2.1 strain (s.field g.chart.base.coords)
  rw [trans] at both; exact both

/-- On the target axis all points have the same generator velocity, including
the axial origin constructed from a given material chart's target mark. -/
theorem field_eq_on_axis (t : Generator 0) {q y : V} (axis : foot t.spin (y-q)=0) : t.field y=t.field q := by
  have par : y-q=height t.spin (y-q) • t.spin := sub_eq_zero.mp axis
  have rot : t.rotation (y-q)=0 := by rw [par,map_smul,t.rotation_eq_cross,cross_self,smul_zero]
  rw [map_sub] at rot
  simp only [Generator.field,zero_smul,zero_add]; rw [sub_eq_zero.mp rot]

/-- Any point attaining a global minimum of the source squared speed supplies a
sharp lower bound for the target axial squared speed, also when the initial
mark happens to lie on the target axis. -/
theorem angular_target_speed_floor {d} (iso : IsolatedBrackets d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {l h : ℝ} (pl : 0≤l) (bounds : ∀ i,d i∈Icc l h)
    (g : BasedFrame d) (s t : Generator 0) (push : forwardMatch g s t) (q : V)
    (spin : t.spin≠0) (axis : t.rotation (t.field q)=0) {floor : ℝ} (source : ∀ x,floor≤speedSq s x) :
    l*floor≤speedSq t q := by
  have read (a : BasedFrame d) (matchG : forwardMatch a s t) :=
    (mul_le_mul_of_nonneg_left (source a.chart.base.coords) pl).trans ((matched_square_bounds pos bounds a s t matchG).1)
  by_cases atAxis : foot t.spin (g.point-q)=0
  · have eq := field_eq_on_axis t atAxis; simpa only [speedSq,eq] using read g push
  obtain ⟨m⟩ := physical_meridian_exists t q g.point spin atAxis
  have low (r : ℝ) (pr : 0<r) : l*floor≤speedSq t (m.atCoord r 0) := by
    obtain ⟨k,mark,motion,_,_⟩ := m.access iso pos inj g s t spin axis push pr 0
    exact mark ▸ read k motion
  have ct : Continuous (fun r : ℝ => speedSq t (m.atCoord r 0)) := by
    unfold speedSq dot PhysicalMeridian.atCoord Generator.field; fun_prop
  have lim := ct.continuousAt (x:=0) |>.continuousWithinAt (s:=Ioi 0) |>.tendsto
  have value := ge_of_tendsto lim (Filter.mem_of_superset self_mem_nhdsWithin (fun r hr => low r hr))
  have org : foot t.spin (m.origin-q)=0 := by simpa using m.projection 0 0
  simpa [PhysicalMeridian.atCoord,speedSq,field_eq_on_axis t org] using value

/-- An angular target with a stationary axis cannot be matched to any source
generator with a strictly positive squared-speed floor on Euclidean space. -/
theorem one_pitch_exclusion {d} (iso : IsolatedBrackets d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : BasedFrame d) (s t : Generator 0) (q : V) (spin : t.spin≠0) (rest : t.field q=0)
    {p : ℝ} (pp : 0<p) (floor : ∀ x,p≤speedSq s x) : ¬forwardMatch g s t := by
  intro push
  let l := Finset.univ.inf' Finset.univ_nonempty d
  let h := Finset.univ.sup' Finset.univ_nonempty d
  have pl : 0<l := (Finset.lt_inf'_iff _).mpr fun i _ => pos i
  have bound (i) : d i∈Icc l h := ⟨Finset.inf'_le _ (Finset.mem_univ i),Finset.le_sup' _ (Finset.mem_univ i)⟩
  have e := angular_target_speed_floor iso pos inj pl.le bound g s t push q spin (by rw [rest,map_zero]) floor
  have bad : l*p≤0 := by simpa [speedSq,rest,dot] using e
  exact (not_lt_of_ge bad) (mul_pos pl pp)

end
end Ericksen.Plane
