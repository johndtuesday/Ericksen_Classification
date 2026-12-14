import Ericksen.PhysicalProperPressures
import Ericksen.HomogeneousPhysicalQuotient

namespace Ericksen.Variable
open Set Filter Topology Ericksen.Plane Ericksen.Local Ericksen.Frame
noncomputable section

open Ericksen.Local.Cartesian Ericksen.Phase Meridian

/-- A material Euler field with arbitrary centered target angular drift forces
one constant Cartesian Laplacian for the squared norm of the actual inverse
placement, on a full target neighborhood. -/
theorem inverse_angular_norm_poisson {d : V} (f : BasedFrame d) (k η : ℝ)
    (law : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x x=
      placed f.chart x+η • (axisRotation k).field (placed f.chart x)) :
    ∃ C : ℝ,shearLaplacian (fun z=>dot (inverseCoord f.chart z) (inverseCoord f.chart z))
      =ᶠ[𝓝 f.point] fun _=>C := by
  let D : Generator 1:=⟨0,0,by simp [dot]⟩
  let Y : Generator 1:=⟨0,η • (axisRotation k).rotation,by
    intro v w
    have h:=(axisRotation k).skew v w
    simpa [dot,Finset.mul_sum,mul_add,mul_assoc,mul_left_comm,mul_comm] using congrArg (η*·) h⟩
  have sd : D.spin=0:=by ext i;fin_cases i <;> simp [D,Generator.spin]
  have ed (x : V) : D.field x=x:=by simp [D,Generator.field]
  have ey (x : V) : Y.field x=x+η • (axisRotation k).field x := by
    simp [Y,Generator.field,axisRotation]
  obtain ⟨p,q,P,dp,_,_,eq⟩:=Dilation.inverse_mixed_poisson f D Y sd (by simpa only [ed,ey] using law)
  rw [ed] at dp;subst p
  exact ⟨_,eq.mono fun z h=>by simpa only [sub_zero] using h.1⟩

/-- The Cartesian Laplacian respects equality on an open germ, including
equality at neighboring centers through both differentiations. -/
theorem cartesian_laplacian_germ {f g : V→ℝ} {x : V} (eq : f =ᶠ[𝓝 x] g) :
    shearLaplacian f =ᶠ[𝓝 x] shearLaplacian g := by
  filter_upwards [eq.eventually_nhds] with p hp
  apply Finset.sum_congr rfl;intro i _
  have dg : partialD i f =ᶠ[𝓝 p] partialD i g:=
    hp.eventually_nhds.mono fun z hz=>DFunLike.congr_fun (show f =ᶠ[𝓝 z] g from hz).fderiv_eq _
  exact DFunLike.congr_fun dg.fderiv_eq _

/-- A constant Cartesian Laplacian of a homogeneous squared norm gives
the scalar Legendre pressure equation about any regular marked spherical
point, with arbitrary radius and longitude. -/
theorem angular_pressure_at_target {M : ℝ→ℝ} {q : V} {C : ℝ} (hr : 0<q 0)
    (hu : q 2∈Ioo (-1:ℝ) 1) (sm : ContDiffAt ℝ 2 M (q 2))
    (lap : shearLaplacian (homogeneousNormField M) =ᶠ[𝓝 (angularSphere q)] fun _=>C) :
    angularNormOperator M =ᶠ[𝓝 (q 2)] fun _=>C := by
  let v:=fun t : ℝ=> (![q 0,q 1,t] : V)
  have cv : ContinuousAt v (q 2):=by
    apply continuousAt_pi.mpr;intro i;fin_cases i
    exact continuousAt_const
    exact continuousAt_const
    exact continuousAt_id
  have b : v (q 2)=q:=by ext i;fin_cases i <;> rfl
  have htend : Tendsto v (𝓝 (q 2)) (𝓝 q):=by simpa only [b] using cv.tendsto
  have ct:= (angular_sphere_smooth (q:=q) hu).continuousAt.tendsto.comp htend
  have applied:=ct.eventually lap
  filter_upwards [applied,sm.eventually (by norm_num),isOpen_Ioo.mem_nhds hu] with t eq reg ht
  have rd:=angular_sphere_readings (q:=v t) hr ht
  have z:=spherical_norm_laplacian M (by rw [rd.1];exact hr) (by rw [rd.2];exact reg)
  change shearLaplacian (homogeneousNormField M) (angularSphere (v t))=C at eq
  have hlat : axialCosine (angularSphere (v t))=t:=rd.2
  simpa only [angularNormOperator,hlat] using z.symm.trans eq

end
end Ericksen.Variable
