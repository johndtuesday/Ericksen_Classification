import Ericksen.AlignedAngularReadings

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- The six directional derivatives needed in the two rows of (B), in a
parallel angular frame which is gradient aligned only at parameter zero.
The last two terms include the rotation of the adapted frame. -/
def parallelRates (g : ℝ → Mat) (u v A M D du dx dy da dm dd : ℝ) : Prop :=
  deriv (fun t=>(g t).adjugate 0 1) 0= -(du*D*v+u*(dd*v+D*dx+M*dy))/2 ∧
  deriv (fun t=>(g t).adjugate 0 2) 0= (du*M*v+u*(dm*v+M*dx-D*dy))/2 ∧
  deriv (fun t=>angularMetricWork (g t) 0) 0=(du*A*v+u*(da*v+A*dx-M*dy))/2 ∧
  deriv (fun t=>angularMetricWork (g t) 1) 0=(du*M*v+u*(dm*v+M*dx+A*dy))/2 ∧
  deriv (fun t=>weightedShape (g t) 1 0) 0=du*M+u*(dm+(A-D)*dy/v) ∧
  deriv (fun t=>weightedShape (g t) 1 1) 0=du*D+u*(dd+2*M*dy/v)

/-- Differentiate the parallel-frame transport formulas using the actual
Gram curve, its fixed traces, and its gradient data at zero. -/
theorem parallel_shape_variation (g : ℝ → Mat) (L K v du dx dy : ℝ) (nv : v≠0)
    (sm : ∀ i j,DifferentiableAt ℝ (fun t=>g t i j) 0)
    (met : ∀ᶠ t in 𝓝 0,(g t).transpose=g t ∧ (g t).det=1 ∧ (g t).trace=L ∧ (g t).adjugate.trace=K)
    (nu : g 0 0 0≠0) (vx : angularCovector (g 0) 0=v) (vy : angularCovector (g 0) 1=0)
    (du' : HasDerivAt (fun t=>g t 0 0) du 0)
    (dx' : HasDerivAt (fun t=>angularCovector (g t) 0) dx 0)
    (dy' : HasDerivAt (fun t=>angularCovector (g t) 1) dy 0) (nm : signedAngularShear (g 0)≠0) :
    let u:=g 0 0 0
    let s:=v^2
    let A:=longitudinalShape L K u s
    let D:=transverseShape L K u s
    let M:=signedAngularShear (g 0)
    parallelRates g u v A M D du dx dy
      (longitudinalU L u s*du+longitudinalS L K u s*(2*v*dx))
      (shearU L u s A M D*du+shearS L K u s A M D*(2*v*dx))
      (transverseU L u s*du+transverseS L K u s*(2*v*dx)) := by
  intro u s A D M
  let U:=fun t=>g t 0 0
  let X:=fun t=>angularCovector (g t) 0
  let Y:=fun t=>angularCovector (g t) 1
  let S:=fun t=>gradientSquare (g t)
  let Af:=fun t=>longitudinalShape L K (U t) (S t)
  let Df:=fun t=>transverseShape L K (U t) (S t)
  let Mf:=fun t=>signedAngularShear (g t)
  change X 0=v at vx
  change Y 0=0 at vy
  change HasDerivAt X dx 0 at dx'
  change HasDerivAt Y dy 0 at dy'
  change HasDerivAt U du 0 at du'
  have ss (t : ℝ) : S t=X t^2+Y t^2:=by simp [S,X,Y,gradientSquare,Fin.sum_univ_two]
  have s0 : S 0=s:=by rw [ss,vx,vy];simp [s]
  have ns : S 0≠0:=s0 ▸ pow_ne_zero 2 nv
  have ds : HasDerivAt S (2*v*dx) 0 := by
    have h:=(dx'.pow 2).add (dy'.pow 2)
    rw [show S=fun t=>X t^2+Y t^2 from funext ss]
    simpa only [vx,vy,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_zero,zero_mul,add_zero] using h
  have hH (i j : Fin 2) : DifferentiableAt ℝ (fun t=>angularShape (g t) i j) 0 :=
    ((sm i.succ j.succ).sub (((sm i.succ 0).mul (sm j.succ 0)).div (sm 0 0) nu)).div (sm 0 0) nu
  have aa:=(dx'.differentiableAt.pow 2).sub (dy'.differentiableAt.pow 2)
  have bb:=(dx'.differentiableAt.mul dy'.differentiableAt).mul ((hH 1 1).sub (hH 0 0))
  have dm : DifferentiableAt ℝ Mf 0 := (((aa.mul (hH 0 1)).add bb).div ds.differentiableAt ns)
  have loc:=met.and ((du'.continuousAt.eventually_ne nu).and (ds.continuousAt.eventually_ne ns))
  have signed : ∀ᶠ t in 𝓝 0,Mf t^2=Af t*Df t-1/(U t)^3 := by
    filter_upwards [loc] with t h
    exact (regular_parallel_shape _ L K h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2 h.2.1 h.2.2).1
  obtain ⟨d,a⟩:=diagonal_shape_chain L K du' ds nu ns
  have m:=shear_shape_chain L K du' ds nu ns dm nm signed
  let da:=longitudinalU L u s*du+longitudinalS L K u s*(2*v*dx)
  let dd:=transverseU L u s*du+transverseS L K u s*(2*v*dx)
  let dm':=shearU L u s A M D*du+shearS L K u s A M D*(2*v*dx)
  have hd : HasDerivAt Df dd 0 := by simpa only [s0] using d
  have ha : HasDerivAt Af da 0 := by simpa only [s0] using a
  have hm : HasDerivAt Mf dm' 0 := by simpa only [s0] using m
  have a0 : Af 0=A:=by dsimp only [Af];rw [s0]
  have d0 : Df 0=D:=by dsimp only [Df];rw [s0]
  have u0 : U 0=u:=rfl
  have m0 : Mf 0=M:=rfl
  have near:=loc.mono fun t h=>regular_angular_readings (g t) L K h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2 h.2.1 h.2.2
  change parallelRates g u v A M D du dx dy da dm' dd
  unfold parallelRates
  have half:=du'.div_const 2
  have i0:=half.neg.mul ((hd.mul dx').add (hm.mul dy'))
  have i1:=half.neg.mul ((hd.mul dy').sub (hm.mul dx'))
  have y0:=half.mul ((ha.mul dx').sub (hm.mul dy'))
  have y1:=half.mul ((ha.mul dy').add (hm.mul dx'))
  have h10:=(du'.mul ((((ha.sub hd).mul dx').mul dy').add (hm.mul ((dx'.pow 2).sub (dy'.pow 2))))).div ds ns
  have h11:=(du'.mul (((ha.mul (dy'.pow 2)).add ((((hm.const_mul 2).mul dx').mul dy'))).add (hd.mul (dx'.pow 2)))).div ds ns
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [(i0.congr_of_eventuallyEq (near.mono fun _ h=>h.2.1)).deriv]
    simp only [vx,vy,s0,u0,a0,d0,m0,s];field_simp [nv];ring
  · rw [(i1.congr_of_eventuallyEq (near.mono fun _ h=>h.2.2.1)).deriv]
    simp only [vx,vy,s0,u0,a0,d0,m0,s];field_simp [nv];ring
  · rw [(y0.congr_of_eventuallyEq (near.mono fun _ h=>h.2.2.2.1)).deriv]
    simp only [vx,vy,s0,u0,a0,d0,m0,s];field_simp [nv];ring
  · rw [(y1.congr_of_eventuallyEq (near.mono fun _ h=>h.2.2.2.2.1)).deriv]
    simp only [vx,vy,s0,u0,a0,d0,m0,s];field_simp [nv];ring
  · rw [(h10.congr_of_eventuallyEq (near.mono fun _ h=>h.2.2.2.2.2.1)).deriv]
    simp only [vx,vy,s0,u0,a0,d0,m0,s];field_simp [nv];ring
  · rw [(h11.congr_of_eventuallyEq (near.mono fun _ h=>h.2.2.2.2.2.2)).deriv]
    simp only [vx,vy,s0,u0,a0,d0,m0,s];field_simp [nv];ring

end
end Ericksen.Plane.Dilation
