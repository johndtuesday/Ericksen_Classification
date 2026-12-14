import Ericksen.PhysicalArcExclusion

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Meridian

/-- The material unit meridian in the centered Cartesian coordinates. -/
def cartesianMeridian (t : ℝ) : V := meridianEmbedding (unitMeridian t)

/-- Component derivatives of the placed Cartesian meridian, differentiated
with respect to the signed axial label on the unit source sphere. -/
def arcVelocity (X : ℝ → V) (t : ℝ) : V := fun i => deriv (fun z => X z i) t

/-- The Cartesian velocity of the source unit meridian at an interior
label. The cylindrical radius is strictly positive there. -/
theorem cartesian_meridian_derivative {t : ℝ} (ht : t∈Ioo (-1:ℝ) 1) :
    HasDerivAt cartesianMeridian (![-t/Real.sqrt (1-t^2),0,1]:V) t := by
  have w : 0<1-t^2 := by nlinarith only [mul_pos (sub_pos.mpr ht.2) (show 0<1+t by linarith only [ht.1])]
  apply hasDerivAt_pi.mpr; intro i; fin_cases i
  · change HasDerivAt (fun z : ℝ => Real.sqrt (1-z^2)) (-t/Real.sqrt (1-t^2)) t
    convert (Real.hasDerivAt_sqrt w.ne').comp t (((hasDerivAt_id' t).pow 2).const_sub 1) using 1
    dsimp; field_simp [(Real.sqrt_pos.mpr w).ne']; ring
  · exact hasDerivAt_const t 0
  · exact hasDerivAt_id' t

/-- The weighted trace of the three image columns in spherical
coordinates, after multiplication by the squared material radius. -/
def arcTrace (k η : ℝ) (X : ℝ → V) (t : ℝ) :=
  let K := (axisRotation k).field (X t)
  let A := X t+η • K
  (1-t^2)*dot A A + dot K K + (1-t^2)^2*dot (arcVelocity X t) (arcVelocity X t)

/-- The oriented Cartesian volume read along the unit meridian. The
contribution of Euler drift vanishes from this triple product. -/
def arcVolume (k : ℝ) (X : ℝ → V) (t : ℝ) :=
  dot (X t) (crossProduct ((axisRotation k).field (X t)) (arcVelocity X t))

private theorem meridian_trace_rows {s t : ℝ} (circle : s^2+t^2=1) (nz : s≠0) (M : Mat) :
    let x : V := ![s,0,t]
    let j : V := ![0,s,0]
    let v : V := ![-t/s,0,1]
    s^2*dot (M.mulVec x) (M.mulVec x)+dot (M.mulVec j) (M.mulVec j)+s^4*dot (M.mulVec v) (M.mulVec v)
      =s^2*(M.transpose*M).trace := by
  intro x j v
  have row (a b c : ℝ) :
      s^2*(a*s+c*t)^2+(b*s)^2+s^4*(a*(-t/s)+c)^2=s^2*(a^2+b^2+c^2) := by
    field_simp [nz]; linear_combination (s^4*(a^2+c^2))*circle
  simp only [x,j,v,dot,Fin.sum_univ_three,mulVec,dotProduct,cons_val_zero,cons_val_one,cons_val_two,head_cons,tail_cons,
    mul_zero,mul_one,add_zero,zero_add,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply]
  linear_combination row (M 0 0) (M 0 1) (M 0 2)+row (M 1 0) (M 1 1) (M 1 2)+row (M 2 0) (M 2 1) (M 2 2)

/-- Trace and signed volume on the actual placement germ produce
two scalar identities for any Cartesian curve agreeing with that germ.
Agreement is required only near the given interior label. -/
theorem physical_cartesian_arc_equations {d : V} {G : P → P} {k u : ℝ}
    (hu : u∈Ioo (-1:ℝ) 1) (m : RealizedMeridianMark d G k (unitMeridian u))
    {X : ℝ → V} (agree : X =ᶠ[𝓝 u] placed m.frame.chart ∘ cartesianMeridian) :
    ∀ᶠ t in 𝓝 u,arcTrace k m.drift X t=(1-t^2)*(diagonal d).trace ∧ arcVolume k X t=1 := by
  let f := placed m.frame.chart
  have atU : cartesianMeridian u=m.frame.chart.base.coords := m.mark.symm
  have lim := (cartesian_meridian_derivative hu).continuousAt.tendsto
  rw [atU] at lim
  obtain ⟨U,ou,xU,_,iso⟩ := m.frame.inc.1
  filter_upwards [isOpen_Ioo.mem_nhds hu,agree.eventuallyEq_nhds,lim.eventually m.rotation,lim.eventually m.dilation,
    lim.eventually (based_meridian_trace_pair m.frame),lim.eventually (ou.mem_nhds xU),
    lim.eventually (m.frame.chart.openSource.mem_nhds m.frame.chart.hasBase)] with t ht germ rot dil trace vol src
  let s := Real.sqrt (1-t^2)
  have w : 0<1-t^2 := by nlinarith only [mul_pos (sub_pos.mpr ht.2) (show 0<1+t by linarith only [ht.1])]
  have ps : 0<s := Real.sqrt_pos.mpr w
  have sqr : s^2=1-t^2 := Real.sq_sqrt w.le
  have circle : s^2+t^2=1 := by rw [sqr]; ring
  let x := cartesianMeridian t
  let j : V := ![0,s,0]
  let v : V := ![-t/s,0,1]
  let M := jac f x
  let K := (axisRotation k).field (X t)
  have gx : X t=f x := germ.self_of_nhds
  have vx : x=![s,0,t] := by ext i; fin_cases i <;> simp [x,cartesianMeridian,meridianEmbedding,unitMeridian,s]
  have rx : (axisRotation 1).field x=j := by rw [axis_rotation_field,vx]; ext i; fin_cases i <;> simp [j]
  have mx : M.mulVec x=X t+m.drift • K := by dsimp only [K]; rw [gx,mat_action]; exact dil
  have mj : M.mulVec j=K := by dsimp only [K]; rw [gx,←rx,mat_action]; exact rot
  have df : DifferentiableAt ℝ f x := (m.frame.chart.smooth.contDiffAt (m.frame.chart.openSource.mem_nhds src)).differentiableAt (by simp)
  have derivX : HasDerivAt X (M.mulVec v) t := by
    rw [mat_action]; exact (df.hasFDerivAt.comp_hasDerivAt t (cartesian_meridian_derivative ht)).congr_of_eventuallyEq germ
  have mv : M.mulVec v=arcVelocity X t := funext fun i => (hasDerivAt_pi.mp derivX i).deriv.symm
  have tr := congrFun trace 0
  change (pullMetric f x).trace=(diagonal d).trace at tr
  rw [pullMetric,chartJac_eq df] at tr
  have dt : M.det=1 := iso x vol
  constructor
  · have energy := meridian_trace_rows circle ps.ne' M
    rw [←vx] at energy
    change s^2*dot (M.mulVec x) (M.mulVec x)+dot (M.mulVec j) (M.mulVec j)+s^4*dot (M.mulVec v) (M.mulVec v)=s^2*(M.transpose*M).trace at energy
    rw [mx,mj,mv,show s^4=(s^2)^2 by ring,sqr,tr] at energy
    exact energy
  · have dvol := OrbitPair.triple_volume M x j v
    rw [mx,mj,mv,dt,one_mul] at dvol
    have unit : dot x (crossProduct j v)=1 := by
      rw [vx]; simp [j,v,dot,crossProduct,Fin.sum_univ_three]; field_simp [ps.ne']; linear_combination s*circle
    rw [unit] at dvol
    change dotProduct (X t+m.drift • K) (crossProduct K (arcVelocity X t))=1 at dvol
    simpa only [add_dotProduct,smul_dotProduct,dot_self_cross,smul_zero,add_zero] using dvol

end
end Ericksen.Plane
