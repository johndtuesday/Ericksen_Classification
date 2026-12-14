import Ericksen.DevelopedShellPoleBounds
import Ericksen.FullyTwistingRotatingPair

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes KillingFlow

/-- Target direction at target log-radius zero. Rotate the radial unit
vector backwards by its actual logarithmic radius in the target ruler. -/
def corotatingDirection (D : Generator 1) (p x : V) : V :=
  linearPart (sphereRotation 0 D.spin) (-Real.log (coneRadius p x)) (coneUnit p x)

/-- The quotient direction is a unit vector and a C² Cartesian observable
away from the target center. -/
theorem corotating_direction_regular (D : Generator 1) (p x : V) (away : x≠p) :
    dot (corotatingDirection D p x) (corotatingDirection D p x)=1 ∧ ContDiffAt ℝ 2 (corotatingDirection D p) x := by
  have hr : 0<coneRadius p x := Real.sqrt_pos.mpr (lt_of_le_of_ne (Finset.sum_nonneg fun _ _=>mul_self_nonneg _)
    (fun z=>away (sub_eq_zero.mp (dotProduct_self_eq_zero.mp z.symm))))
  obtain ⟨dr,du⟩:=cone_radial_regular p x hr
  exact ⟨(dot_preserved ..).trans (cone_radius_reconstruct p x hr).2,
    (((smooth (sphereRotation 0 D.spin) 2).contDiffAt.comp x (dr.log hr.ne').neg).clm_apply
      (du.prodMk (contDiffAt_const (c:=(0:ℝ))))).fst⟩

/-- On one material sphere all matched physical images lie in a compact
set avoiding the opposite center. Its bounds hold at every lifted label. -/
theorem physical_shell_image_compact {d : V} (pos : ∀ i,0<d i) (Y D : Generator 1)
    (q p : V) (cy : Y.field q=0) (cd : D.field p=0) (U : Mat) {r : ℝ} (ort : U.transpose*U=1) (hr : 0<r) :
    ∃ A : Set V,IsCompact A ∧ p∉A ∧ ∀ (z : shellStrip) (f : BasedFrame d),
      f.chart.base.coords=materialShellMark q U r z →
      fderiv ℝ (placed f.chart) f.chart.base.coords (Y.field f.chart.base.coords)=D.field f.point → f.point∈A := by
  obtain ⟨K,pK,rad⟩:=proper_matched_radius_bounds d pos Y D
  let A:=closedBall p (K*r) ∩ {y : V | r≤3*K*‖y-p‖}
  have closed : IsClosed {y : V | r≤3*K*‖y-p‖}:=isClosed_le continuous_const (by fun_prop)
  refine ⟨A,(isCompact_closedBall ..).inter_right closed,fun h=>(not_le_of_gt hr) (by simpa using h.2),?_⟩
  intro z f mark law
  let E:=U.mulVec (polarDirections z.val.1 z.val.2 0)
  have unit : dot E E=1:=by simpa [E] using sphere_row_dot (polar_directions_orthogonal U ort z.val.1 z.val.2) 0 0
  have le : ‖E‖≤1:=norm_le_of_squareSum_one (by simpa only [squareSum,pow_two] using unit)
  have low : 1≤3*‖E‖ := by
    have dotLe:=material_abs_dot_bound E E;rw [unit,abs_one] at dotLe
    nlinarith only [dotLe,mul_nonneg (norm_nonneg E) (sub_nonneg.mpr le)]
  have dx : ‖f.chart.base.coords-q‖=r*‖E‖:=by simp [mark,materialShellMark,shellPoint,E,norm_smul,abs_of_pos hr]
  have b:=rad f q p cy cd law;rw [dx] at b
  refine ⟨mem_closedBall.mpr (by rw [dist_eq_norm];exact b.1.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hr.le le) pK.le)),?_⟩
  change r≤3*K*‖f.point-p‖
  nlinarith only [mul_le_mul_of_nonneg_left low hr.le,b.2]

/-- A closed target condition shared at every latitude holds at both
uniform linear traces, including when the Lipschitz constant is zero. -/
theorem polar_traces_in_closed_set (G : shellStrip → V) (A : Set V) (closed : IsClosed A)
    (image : ∀ z,G z∈A) (N S : V) {C : ℝ} (pc : 0≤C)
    (est : ∀ z : shellStrip,dist (G z) N≤C*z.val.1 ∧ dist (G z) S≤C*(Real.pi-z.val.1)) :
    N∈A ∧ S∈A := by
  have close (v : V) (h : ∀ ε>0,∃ y∈A,dist v y<ε) : v∈A :=
    closed.closure_eq ▸ (Metric.mem_closure_iff.mpr h)
  have small (ε : ℝ) (he : 0<ε) : ∃ s∈Ioo 0 Real.pi,C*s<ε := by
    let s:=min (Real.pi/2) (ε/(C+1))
    have ps : 0<s:=lt_min (by positivity) (div_pos he (by positivity))
    have less : s<Real.pi := (min_le_left ..).trans_lt (by linarith [Real.pi_pos])
    have b : s*(C+1)≤ε:=(le_div_iff₀ (by positivity)).mp (min_le_right ..)
    exact ⟨s,⟨ps,less⟩,by linarith⟩
  constructor
  · apply close;intro ε he;obtain ⟨s,hs,b⟩:=small ε he
    let z : shellStrip := ⟨(s,0),hs,mem_univ _⟩
    exact ⟨G z,image z,dist_comm (G z) N ▸ (est z).1.trans_lt b⟩
  · apply close;intro ε he;obtain ⟨s,hs,b⟩:=small ε he
    let z : shellStrip := ⟨(Real.pi-s,0),⟨sub_pos.mpr hs.2,sub_lt_self _ hs.1⟩,mem_univ _⟩
    have d:= (est z).2
    change dist (G z) S ≤ C*(Real.pi-(Real.pi-s)) at d
    rw [sub_sub_cancel] at d
    exact ⟨G z,image z,dist_comm (G z) S ▸ d.trans_lt b⟩

/-- From one actual off-axis material germ obtain the target quotient
direction on the unwrapped sphere and its two unit polar traces. Their
linear error estimates are simultaneous over all real longitudes. -/
theorem physical_corotating_pole_limits {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (f : BasedFrame d) (Y D : Generator 1) (q p : V) (cy : Y.field q=0) (cd : D.field p=0)
    (off : Y.rotation (f.chart.base.coords-q)≠0)
    (push : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (Y.field y)=D.field (placed f.chart y)) :
    ∃ (U : Mat) (r ω : ℝ) (b : shellStrip),U.transpose*U=1 ∧ U.det=1 ∧ Y.spin=ω • U.mulVec (basisVector 2) ∧
      0<ω ∧ 0<r ∧ f.chart.base.coords=materialShellMark q U r b ∧ ∃ G : shellStrip → V,
      G =ᶠ[𝓝 b] placed f.chart ∘ materialShellMark q U r ∧
      (∀ z,∃ h : BasedFrame d,h.chart.base.coords=materialShellMark q U r z ∧ materialSlopePair h Y D=materialSlopePair f Y D ∧
        (∀ᶠ y in 𝓝 h.chart.base.coords,fderiv ℝ (placed h.chart) y (Y.field y)=D.field (placed h.chart y)) ∧
        G =ᶠ[𝓝 z] placed h.chart ∘ materialShellMark q U r) ∧
      ∃ C≥0,∃ N S : V,dot N N=1 ∧ dot S S=1 ∧ ∀ z : shellStrip,
        dist (corotatingDirection D p (G z)) N≤C*z.val.1 ∧ dist (corotatingDirection D p (G z)) S≤C*(Real.pi-z.val.1) := by
  obtain ⟨U,r,ω,b,ort,proper,spin,hw,hr,base,_,G,_,_,seed,localRep,_⟩:=material_physical_cover pos inj f Y D q cy off push
  obtain ⟨A,compact,away,member⟩:=physical_shell_image_compact pos Y D q p cy cd U ort hr
  have inside (z) : G z∈A := by
    obtain ⟨_,h,mark,_,law,_,val⟩:=localRep z
    rw [val.self_of_nhds];change placed h.chart _∈A
    rw [←mark];apply member z h mark;change fderiv ℝ _ h.chart.base.coords _=D.field (placed h.chart h.chart.base.coords);rw [mark];exact law.self_of_nhds
  let T:=corotatingDirection D p
  have smoothAt (y) (hy : y∈A) := (corotating_direction_regular D p y (fun e=>away (e ▸ hy))).2
  obtain ⟨M,mb⟩:=compact.exists_bound_of_continuousOn (f:=fun y=>fderiv ℝ T y)
    fun y hy=>((smoothAt y hy).fderiv_right (m:=1) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨C,pc,N,S,est⟩:=developed_observable_pole_traces pos q U ort hr G T (M:=max M 0) (le_max_right ..)
    (fun z=>by obtain ⟨_,h,mark,_,_,_,val⟩:=localRep z;exact ⟨h,mark,val⟩)
    (fun z=>⟨(smoothAt _ (inside z)).differentiableAt (by decide),(mb _ (inside z)).trans (le_max_left ..)⟩)
  have unit:=polar_traces_in_closed_set (fun z=>T (G z)) {x | dot x x=1}
    (isClosed_eq (by unfold dot;fun_prop) continuous_const)
    (fun z=>(corotating_direction_regular D p _ (fun e=>away (e ▸ inside z))).1) N S pc est
  refine ⟨U,r,ω,b,ort,proper,spin,hw,hr,base,G,seed,?_,C,pc,N,S,unit.1,unit.2,est⟩
  intro z;obtain ⟨_,h,mark,sl,law,_,val⟩:=localRep z
  exact ⟨h,mark,sl,mark.symm ▸ law,val⟩

end
end Ericksen.Plane.Dilation
