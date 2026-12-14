import Ericksen.InverseSphereCorrelation

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes MeasureTheory

/-- Cartesian position on a fixed co-rotating ray in an axis ruler. -/
theorem spin_shell_position (q : V) (U : Mat) (ω t : ℝ) (z : ℝ×ℝ) :
    spinShellChart q U ω ![t,z.1,z.2]=q+Real.exp t • U.mulVec (polarDirections z.1 (z.2+ω*t) 0) := by
  change q+U.mulVec _=_
  rw [←mulVec_smul];apply congrArg (fun v=>q+U.mulVec v)
  ext i;fin_cases i <;> simp [cyl,polarDirections,Pi.smul_apply,smul_eq_mul] <;> ring

/-- The time curve in this chart is an actual integral curve of the
centered common similarity, including its signed spin. -/
theorem spin_shell_time (Y : Generator 1) (q : V) (U : Mat) (ω t : ℝ) (z : ℝ×ℝ)
    (cy : Y.field q=0) (ou : U.transpose*U=1) (du : U.det=1) (sg : Y.spin=ω • U.mulVec (basisVector 2)) :
    let γ:=fun t : ℝ=>spinShellChart q U ω ![t,z.1,z.2]
    HasDerivAt γ (Y.field (γ t)) t := by
  intro γ
  let f:=fun t : ℝ=>z.2+ω*t
  have df : HasDerivAt f ω t:=by simpa only [f,id_eq,mul_one] using (((hasDerivAt_id t).const_mul ω).const_add z.2)
  have dr:=((polar_azimuth_jets z.1 (f t)).1.scomp t df)
  have d:=(((Real.hasDerivAt_exp t).smul ((Cartesian.linear U).hasFDerivAt.comp_hasDerivAt t dr)).const_add q)
  have rot:=shell_rotation_read Y U (Real.exp t) ω ou du sg (polarDirections z.1 (f t) 0)
  rw [(polar_spin_actions z.1 (f t)).1] at rot
  have eq : γ=fun t=>q+Real.exp t • U.mulVec (polarDirections z.1 (f t) 0):=funext fun a=>spin_shell_position q U ω a z
  rw [eq,proper_centered_velocity Y q _ cy]
  simp only [add_sub_cancel_left]
  apply d.congr_deriv
  simp only [ContinuousLinearMap.smul_apply,Cartesian.linear_apply] at rot
  rw [rot];simp only [Function.comp_apply,map_smul,Cartesian.linear_apply,mulVec_smul,smul_smul];dsimp only [f];module

/-- Off the poles the physical spin chart maps parameter neighborhoods
onto Cartesian neighborhoods. This is the three-dimensional inverse function theorem. -/
theorem spin_shell_neighborhood (q : V) (U : Mat) (ω : ℝ) (v : V) (du : U.det=1) (ns : Real.sin (v 1)≠0) :
    map (spinShellChart q U ω) (𝓝 v)=𝓝 (spinShellChart q U ω v) := by
  have c (i : Fin 3) : ContDiff ℝ 2 (fun x : V=>x i):=(ContinuousLinearMap.proj i : V→L[ℝ]ℝ).contDiff
  have r:=(Real.contDiff_exp.comp (c 0)).mul (Real.contDiff_sin.comp (c 1))
  have a:=(c 2).add ((contDiff_const (c:=ω)).mul (c 0))
  have h:=(Real.contDiff_exp.comp (c 0)).mul (Real.contDiff_cos.comp (c 1))
  have d : ContDiff ℝ 2 (fun x : V=>cyl (Real.exp (x 0)*Real.sin (x 1)) (x 2+ω*x 0) (Real.exp (x 0)*Real.cos (x 1))):=by
    apply contDiff_pi.mpr;intro i;fin_cases i
    · exact r.mul (Real.contDiff_cos.comp a)
    · exact r.mul (Real.contDiff_sin.comp a)
    · exact h
  have sm : ContDiff ℝ 2 (spinShellChart q U ω):=contDiff_const.add ((Cartesian.linear U).contDiff.comp d)
  obtain ⟨e,eq,mem,_⟩:=regular_parameters sm.contDiffAt ((spin_shell_volume q U ω v du).2.symm ▸ mul_ne_zero (Real.exp_pos _).ne' ns)
  simpa only [eq] using e.map_nhds_eq mem

/-- A differentiable field commuting with the common similarity propagates
zero along any finite regular integral curve. Its squared length times
exp(-2t) has zero derivative. -/
theorem commuting_zero_segment (Z : V→V) (Y : Generator 1) (γ : ℝ→V) (a : ℝ) (zero : Z (γ 0)=0)
    (path : ∀ t∈uIcc 0 a,HasDerivAt γ (Y.field (γ t)) t ∧ DifferentiableAt ℝ Z (γ t) ∧
      fderiv ℝ Z (γ t) (Y.field (γ t))=Z (γ t)+Y.rotation (Z (γ t))) : Z (γ a)=0 := by
  let E:=fun t=>Real.exp (-2*t)*dot (Z (γ t)) (Z (γ t))
  have de (t) (ht : t∈uIcc 0 a) : HasDerivAt E 0 t:=by
    obtain ⟨v,d,law⟩:=path t ht
    have j:=d.hasFDerivAt.comp_hasDerivAt t v
    rw [law] at j
    apply ((((hasDerivAt_id t).const_mul (-2)).exp).mul (sphere_pairing_jet j j)).congr_deriv
    simp only [Function.comp_apply,id_eq,mul_one]
    change _*dotProduct _ _+_*(dotProduct _ _+dotProduct _ _)=0
    simp only [add_dotProduct,dotProduct_add]
    have sk:=Y.skew (Z (γ t)) (Z (γ t));change dotProduct _ _+dotProduct _ _=0 at sk
    linear_combination Real.exp (-2*t)*sk
  have e:=intervalIntegral.integral_eq_sub_of_hasDerivAt de intervalIntegrable_const
  simp [E,zero,dot] at e
  exact dotProduct_self_eq_zero.mp e

/-- A commuting physical field vanishing on an open unit-section patch
vanishes in a three-dimensional neighborhood of each nonpolar patch mark. -/
theorem commuting_zero_angular_germ (Z : V→V) (Y : Generator 1) (q : V) (U : Mat) (ω : ℝ) (z : ℝ×ℝ)
    (cy : Y.field q=0) (ou : U.transpose*U=1) (du : U.det=1) (sg : Y.spin=ω • U.mulVec (basisVector 2))
    (ns : Real.sin z.1≠0) (zero : ∀ᶠ b in 𝓝 z,Z (regularShellMark q U b)=0)
    (law : ∀ᶠ y in 𝓝 (regularShellMark q U z),DifferentiableAt ℝ Z y ∧ fderiv ℝ Z y (Y.field y)=Z y+Y.rotation (Z y)) :
    ∀ᶠ y in 𝓝 (regularShellMark q U z),Z y=0 := by
  let v : V:=![0,z.1,z.2];let X:=spinShellChart q U ω
  have mp : map X (𝓝 v)=𝓝 (regularShellMark q U z):=(spin_shell_neighborhood q U ω v du ns).trans (congrArg nhds (spin_shell_zero q U ω z))
  have near : ∀ᶠ w : V in 𝓝 v,DifferentiableAt ℝ Z (X w) ∧ fderiv ℝ Z (X w) (Y.field (X w))=Z (X w)+Y.rotation (Z (X w)):=by rwa [←mp] at law
  obtain ⟨ε,pos,ball⟩:=Metric.eventually_nhds_iff.mp near
  have xy : Continuous (fun w : V=>(w 1,w 2)) := (continuous_apply 1).prodMk (continuous_apply 2)
  rw [←mp];change ∀ᶠ w in 𝓝 v,Z (X w)=0
  filter_upwards [Metric.ball_mem_nhds v pos,xy.continuousAt.tendsto.eventually zero] with w hw start
  let b : ℝ×ℝ:=(w 1,w 2);let γ:=fun t : ℝ=>X ![t,b.1,b.2]
  have endpt : γ (w 0)=X w:=by rfl
  rw [←endpt]
  apply commuting_zero_segment Z Y γ (w 0) (by change Z (spinShellChart q U ω ![0,b.1,b.2])=0;rw [spin_shell_zero];exact start)
  intro t ht
  have mem : (![t,b.1,b.2] : V)∈Metric.ball v ε:=by
    rw [ball_pi v pos] at hw ⊢
    intro i _;have hi:=hw i (Set.mem_univ i);fin_cases i
    · exact lt_of_le_of_lt (abs_sub_left_of_mem_uIcc ht) hi
    · exact hi
    · exact hi
  exact ⟨spin_shell_time Y q U ω t b cy ou du sg,ball mem⟩

end
end Ericksen.Plane.Dilation
