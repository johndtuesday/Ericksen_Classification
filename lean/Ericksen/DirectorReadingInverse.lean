import Ericksen.MarkedReadingInverse
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.OneTwist Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- Two dual tangent readings and the invariant as the last reading force
the physical coordinate change to preserve oriented Cartesian volume. -/
theorem director_reading_det {J : Mat} {g m : V} (reg : g≠0) (unit : dot m m=1) (perp : dot m g=0)
    (first : J.mulVec m=basisVector 0) (second : J.mulVec (crossProduct g m)=basisVector 1)
    (last : J.mulVec g 2=dot g g) : J.det=1 := by
  let w := crossProduct g m
  let N : Mat := Matrix.transpose (![m,w,g] : Mat)
  let k := J.mulVec g
  have act (i j : Fin 3) : (J*N) i j=J.mulVec ((![m,w,g] : Mat) j) i := rfl
  have prod : J*N=Matrix.transpose (![basisVector 0,basisVector 1,k] : Mat) := by
    ext i j; rw [act]; fin_cases j
    exact congrFun first i
    exact congrFun second i
    rfl
  have volume : N.det=dot g g := by
    rw [show N.det=Matrix.det (![m,w,g] : Mat) from det_transpose _]
    have tri (a b c : V) : Matrix.det (![a,b,c] : Mat)=dot (crossProduct a b) c := by
      simp [Matrix.det_fin_three,cross_apply,dot,Fin.sum_univ_three]; ring
    rw [tri,show crossProduct m w=g from (director_frame_metric unit perp).2.2.2]
  have dt := congrArg Matrix.det prod
  have rhs : Matrix.det (![basisVector 0,basisVector 1,k] : Mat)=dot g g := by
    rw [Matrix.det_fin_three]; simp [basisVector,k,last]
  rw [det_mul,volume,det_transpose,rhs] at dt
  exact (mul_right_cancel₀ (show dot g g≠0 from fun h => reg (dotProduct_self_eq_zero.mp h))) (by simpa using dt : J.det*dot g g=1*dot g g)

/-- Invert the actual scalar readings at the specified base point, recovering
the director columns, the invariant coordinate, and the unit Jacobian on a neighborhood. -/
theorem invert_director_readings {u T S : V → ℝ} {m : V → V} {z : V}
    (reg : invariantGradient u z≠0)
    (su : ContDiffAt ℝ ∞ u z) (st : ContDiffAt ℝ ∞ T z) (ss : ContDiffAt ℝ ∞ S z)
    (readings : ∀ᶠ y in 𝓝 z,
      dot (m y) (m y)=1 ∧ dot (m y) (invariantGradient u y)=0 ∧
      let w:=crossProduct (invariantGradient u y) (m y)
      fderiv ℝ T y (m y)=1 ∧ fderiv ℝ T y w=0 ∧ fderiv ℝ S y (m y)=0 ∧ fderiv ℝ S y w=1) :
    let b : V:=![0,0,u z]
    ∃ X : PartialHomeomorph V V,b∈X.source ∧ X b=z ∧ ContDiffAt ℝ ∞ X b ∧ ContDiffAt ℝ ∞ X.symm z ∧
      ∀ᶠ t in 𝓝 b,u (X t)=t 2 ∧ pd 0 X t=m (X t) ∧
      pd 1 X t=crossProduct (invariantGradient u (X t)) (m (X t)) ∧ (jac X t).det=1 := by
  intro b
  let f := fun y : V => (![T y-T z,S y-S z,u y] : V)
  let w := fun y => crossProduct (invariantGradient u y) (m y)
  have base : f z=b := by simp [f,b]
  have sm : ContDiffAt ℝ ∞ f z := by
    apply contDiffAt_pi.mpr; intro i; fin_cases i
    exact st.sub contDiffAt_const
    exact ss.sub contDiffAt_const
    exact su
  have near {h : V → ℝ} (sh : ContDiffAt ℝ ∞ h z) := (sh.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by decide)).eventually (by decide)
  have laws : ∀ᶠ y in 𝓝 z, fderiv ℝ f y (m y)=basisVector 0 ∧ fderiv ℝ f y (w y)=basisVector 1 ∧
      fderiv ℝ f y (invariantGradient u y) 2=dot (invariantGradient u y) (invariantGradient u y) := by
    filter_upwards [readings,near su,near st,near ss] with y ⟨unit,perp,t1,t2,s1,s2⟩ su st ss
    let L := ContinuousLinearMap.pi (![fderiv ℝ T y,fderiv ℝ S y,fderiv ℝ u y] : Fin 3 → V →L[ℝ] ℝ)
    have der : HasFDerivAt f L y := by
      apply hasFDerivAt_pi.mpr; intro i; fin_cases i
      exact (st.differentiableAt (by decide)).hasFDerivAt.sub_const _
      exact (ss.differentiableAt (by decide)).hasFDerivAt.sub_const _
      exact (su.differentiableAt (by decide)).hasFDerivAt
    rw [der.fderiv]
    have tg : dot (invariantGradient u y) (m y)=0 := by simpa only [dot,mul_comm] using perp
    have tw := (director_frame_metric unit perp).2.1
    refine ⟨?_,?_,invariant_differential ..⟩ <;> ext i <;> fin_cases i <;>
      simp [L,w,ContinuousLinearMap.pi_apply,basisVector,t1,t2,s1,s2,invariant_differential,tg,tw]
  have dm := laws.self_of_nhds
  have det := director_reading_det (J:=jac f z) reg readings.self_of_nhds.1 readings.self_of_nhds.2.1
    ((mat_action _ _ _).trans dm.1) ((mat_action _ _ _).trans dm.2.1) ((congrFun (mat_action _ _ _) 2).trans dm.2.2)
  obtain ⟨c,pc,hz,sc⟩ := marked_reading_inverse sm (det ▸ one_ne_zero)
  let X:=c.symm
  have cb : c z=b := by change (c : V → V) z=b; rw [pc,base]
  have hb : b∈X.source := cb ▸ c.map_source hz
  have Xb : X b=z := cb ▸ c.left_inv hz
  have sx : ContDiffAt ℝ ∞ X b := base ▸ sc
  have lim : Tendsto X (𝓝 b) (𝓝 z) := Xb ▸ sx.continuousAt.tendsto
  have label : ∀ᶠ t in 𝓝 b,u (X t)=t 2 := Filter.mem_of_superset (c.open_target.mem_nhds hb) fun t ht => by
    have e : (c : V → V) (X t)=t := c.right_inv ht
    rw [pc] at e; exact congrFun e 2
  have df := (sm.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by decide)).eventually (by decide)
  have dx := (sx.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by decide)).eventually (by decide)
  refine ⟨X,hb,Xb,sx,pc.symm ▸ sm,?_⟩
  filter_upwards [c.open_target.mem_nhds hb,lim.eventually laws,lim.eventually readings,eventually_eventually_nhds.mpr label,dx,lim.eventually df,lim.eventually (near su)] with t ht hl hr lab ds de du
  let y := X t
  have right : c y=t := c.right_inv ht
  have inv (v : V) : fderiv ℝ X t (fderiv ℝ f y v)=v := by
    have e := marked_derivative_cancel c (c.map_target ht) (pc.symm ▸ de.differentiableAt (by decide)) (right.symm ▸ ds.differentiableAt (by decide)) v
    change fderiv ℝ X (c y) (fderiv ℝ (c : V → V) y v)=v at e
    rwa [right,pc] at e
  have p0 := inv (m y); rw [show fderiv ℝ f y (m y)=_ from hl.1] at p0
  have p1 := inv (w y); rw [show fderiv ℝ f y (w y)=_ from hl.2.1] at p1
  exact ⟨lab.self_of_nhds,p0,p1,adapted_unit_jacobian (ds.differentiableAt (by decide)) (du.differentiableAt (by decide)) lab ⟨p0,p1⟩ hr.1 hr.2.1⟩
end
end Ericksen.Variable
