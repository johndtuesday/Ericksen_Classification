import Ericksen.DenseAxisParameters

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase
noncomputable section

/-- At a simultaneous F3 collapse, continuity of the placed height kills
axial drift, and the actual Cartesian derivative forces the two signed angular
frequencies. The Jacobian fixes the remaining axial scale. -/
theorem axis_rates_of_cartesian_germ (F : V→V) {A k δ a b z θ : ℝ} (pos : 0<A)
    (vol : A*(k*b-δ*a)=1) (df : DifferentiableAt ℝ F (![0,0,z] : V))
    (agree : let f:=Family.cylinderCylinder A 0 k δ a b vol
      ∀ᶠ t : ℝ in 𝓝 0,∀ᶠ r : ℝ in 𝓝[>] 0,F (f.source ![r,θ+t,z])=f.current ![r,θ+t,z]) :
    a=0 ∧ (k=1 ∨ k= -1) ∧ b=1/(A*k) ∧ ∀ r : ℝ,0≤r → ∀ t h : ℝ,
      twistedAxisMap A k δ b (cyl r t h)=(Family.cylinderCylinder A 0 k δ a b vol).current ![r,t,h] := by
  let u:V:=![0,0,z]
  let H:=F u 2
  have cont : ContinuousAt (fun x=>F x 2) u:=(continuous_apply (2:Fin 3)).continuousAt.comp df.continuousAt
  have heights : (fun t : ℝ=>a*(θ+t)+b*z) =ᶠ[𝓝 0] fun _=>H:=by
    filter_upwards [agree] with t rays
    have src : ContinuousAt (fun r : ℝ=>cyl r (θ+t) z) 0:=by
      apply continuousAt_pi.mpr;intro i;fin_cases i <;> simp [cyl] <;> fun_prop
    have hlim : Tendsto (fun r : ℝ=>cyl r (θ+t) z) (𝓝[>] 0) (𝓝 u):=by
      simpa [cyl,u] using (src.continuousWithinAt (s:=Ioi 0)).tendsto
    have eq : (fun r : ℝ=>F (cyl r (θ+t) z) 2) =ᶠ[𝓝[>] 0] fun _=>a*(θ+t)+b*z:=
      rays.mono fun r hr=>congrFun hr 2
    exact (tendsto_nhds_unique_of_eventuallyEq (cont.tendsto.comp hlim) tendsto_const_nhds eq).symm
  have drift : a=0:=by
    have jet : HasDerivAt (fun t : ℝ=>a*(θ+t)+b*z) a 0:=by simpa using ((((hasDerivAt_id (0:ℝ)).const_add θ).const_mul a).add_const (b*z))
    exact jet.unique ((hasDerivAt_const 0 H).congr_of_eventuallyEq heights)
  subst a
  have freq : k=1 ∨ k= -1:=by
    apply f3AxisFrequencyOfSector F _ u (![0,0,b*z] : V) θ (k*θ+δ*z) (Real.sqrt A) k (Real.sqrt_pos.mpr pos) df.hasFDerivAt
    filter_upwards [agree] with t ht
    filter_upwards [ht,self_mem_nhdsWithin] with r hr hpos
    have src : u+r • axisRay (θ+t)=cyl r (θ+t) z:=by ext i;fin_cases i <;> simp [u,axisRay,cyl]
    rw [src]
    change F (cyl r (θ+t) z)=_
    change F (cyl r (θ+t) z)=cyl (Real.sqrt (A*r^2+0)) (k*(θ+t)+δ*z) (0*(θ+t)+b*z) at hr
    rw [hr,add_zero,Real.sqrt_mul pos.le,Real.sqrt_sq (show 0<r from hpos).le,show k*(θ+t)+δ*z=(k*θ+δ*z)+k*t by ring]
    ext i;fin_cases i <;> simp [cyl,axisRay] <;> ring
  have prod : A*k*b=1:=by linear_combination vol
  have nz : A*k≠0:=by intro h;rw [h,zero_mul] at prod;norm_num at prod
  refine ⟨rfl,freq,(eq_div_iff nz).mpr ((mul_comm ..).trans prod),fun r hr t h=>?_⟩
  simpa [Family.current] using (twisted_axis_cartesian pos freq δ b).2 r hr t h

end
end Ericksen.Variable
