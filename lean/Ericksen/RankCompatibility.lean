import Ericksen.RankProfileCalculus

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes
open scoped ContDiff

/-- The two rational scalar tests on the open physical (u,s) image. In these
derivatives the Poisson constants are held fixed and P,Q vary with u. -/
def sphereRankCompatibility (L K S U u s : ℝ) : Prop :=
  let P:=S-6*u
  let H:=shearSquare L K
  let a:=fun x y=>rankSlopes L K x y (S-6*x) (U-6/x) 0
  let k:=fun x y=>rankSlopes L K x y (S-6*x) (U-6/x) 1
  let mu:=shearSquareU L K u s/(2*H u s)
  let eta:=shearSquareS L K u s/(2*H u s)
  let au:=deriv (fun x=>a x s) u
  let az:=deriv (a u) s
  let ku:=deriv (fun x=>k x s) u
  let kz:=deriv (k u) s
  let b2:=fun y=>k u y^2*H u y
  s*(ku+mu*k u s)+2*s*a u s*(kz+eta*k u s)-2*s*k u s*az+P*k u s=0 ∧
  s*au+2*s*a u s*az+s*deriv b2 s-P^2+3*P*a u s-2*(a u s^2+b2 s)+5*s=0

/-- Derivative of the squared signed shear in any material direction,
including points where the differentiable signed shear is zero. -/
theorem sphere_signed_chain (X : V → V) (L K : ℝ) {u s m : V → ℝ} {x : V}
    (du : DifferentiableAt ℝ u x) (ds : DifferentiableAt ℝ s x) (dm : DifferentiableAt ℝ m x)
    (nu : u x≠0) (ns : s x≠0) (sq : ∀ᶠ z in 𝓝 x,m z^2=shearSquare L K (u z) (s z)) :
    2*m x*along X m x=shearSquareU L K (u x) (s x)*along X u x+shearSquareS L K (u x) (s x)*along X s x := by
  let c:=fun t : ℝ=>x+t • X x
  have c0 : c 0=x:=by simp [c]
  have dc : HasDerivAt c (X x) 0 := by simpa [c] using ((hasDerivAt_id (0:ℝ)).smul_const (X x)).const_add x
  have h (f : V → ℝ) (d : DifferentiableAt ℝ f x) : HasDerivAt (fun t=>f (c t)) (along X f x) 0 := by
    simpa only [c0] using (c0 ▸ d : DifferentiableAt ℝ f (c 0)).hasFDerivAt.comp_hasDerivAt 0 dc
  have H:=shear_square_curve L K (h u du) (h s ds) (c0 ▸ nu) (c0 ▸ ns)
  have e:= (dc.continuousAt.tendsto (c0 ▸ sq))
  have eq:=((h m dm).pow 2).unique (H.congr_of_eventuallyEq e)
  simpa [c0] using eq

private theorem shear_slice (L K u s : ℝ) (nu : u≠0) (ns : s≠0) :
    HasDerivAt (shearSquare L K u) (shearSquareS L K u s) s := by
  have hs : HasDerivAt (fun t : ℝ=>t+s) 1 0:=(hasDerivAt_id _).add_const _
  have h:=shear_square_curve L K (hasDerivAt_const 0 u) hs nu (by simpa using ns)
  have sub : HasDerivAt (fun t : ℝ=>t-s) 1 s:=(hasDerivAt_id _).sub_const _
  have e:=HasDerivAt.comp (h:=fun t : ℝ=>t-s) s (show HasDerivAt (fun t=>shearSquare L K u (t+s)) (shearSquareS L K u s) ((fun t=>t-s) s) by simpa using h) sub
  simpa [Function.comp_def] using e

/-- Substitution of the signed Cramer slopes into the two physical speed
equations yields the paper's two rational differential identities. The pressure
constants remain fixed and the transverse derivative is allowed to vanish. -/
theorem rank_compatibility_of_speeds (T : V → Mat) (p x : V) (L K S U : ℝ) (M : V → ℝ)
    (hr : 0<coneRadius p x) (hv : 0<coneSpeed T p x) (reg : ∀ i j,ContDiffAt ℝ 2 (fun y=>T y i j) x)
    (dm : DifferentiableAt ℝ M x)
    (read : along (sphereField T p 0) (coneReading T p) x=coneSpeed T p x ∧ along (sphereField T p 1) (coneReading T p) x=0)
    (good : (coneReading T p x,(coneSpeed T p x)^2)∈regularRankValues L K)
    (laws : ∀ᶠ z in 𝓝 x,let u:=coneReading T p z;let v:=coneSpeed T p z;let w:=(u,v^2)
      M z^2=shearSquare L K u w.2 ∧ along (sphereField T p 0) (coneSpeed T p) z=pressureProfile L K S U 0 w ∧
      along (sphereField T p 1) (coneSpeed T p) z=M z*pressureProfile L K S U 1 w)
    (bal : physicalSphereIdentities T p S x) :
    sphereRankCompatibility L K S U (coneReading T p x) ((coneSpeed T p x)^2) := by
  let X:=sphereField T p 0;let Y:=sphereField T p 1
  let u:=coneReading T p;let v:=coneSpeed T p;let s:=fun z=>(v z)^2
  let w:=fun z=>(u z,s z)
  let A:=pressureProfile L K S U 0;let Kf:=pressureProfile L K S U 1
  let a:=along X v;let b:=along Y v
  let P:=S-6*u x
  let au:=deriv (fun t=>A (t,s x)) (u x);let az:=deriv (fun t=>A (u x,t)) (s x)
  let ku:=deriv (fun t=>Kf (t,s x)) (u x);let kz:=deriv (fun t=>Kf (u x,t)) (s x)
  let H:=shearSquare L K (u x) (s x);let hU:=shearSquareU L K (u x) (s x);let hS:=shearSquareS L K (u x) (s x)
  have R:=cone_frame_regular T p x hr hv reg
  have du:=R.1.differentiableAt (by decide); have dv:=R.2.2.1.differentiableAt (by decide)
  have ds : DifferentiableAt ℝ s x:=dv.pow 2
  have da : DifferentiableAt ℝ A (w x):=pressure_profiles_regular L K S U good 0
  have dk : DifferentiableAt ℝ Kf (w x):=pressure_profiles_regular L K S U good 1
  have dkw : DifferentiableAt ℝ (fun z=>Kf (w z)) x:=dk.comp x (du.prodMk ds)
  have aeq : a=ᶠ[𝓝 x] fun z=>A (w z):=laws.mono fun _ h=>h.2.1
  have beq : b=ᶠ[𝓝 x] fun z=>M z*Kf (w z):=laws.mono fun _ h=>h.2.2
  have sq : M x^2=H:=laws.self_of_nhds.1
  obtain ⟨nu,ps,nh,_⟩:=good
  have nm : M x≠0:=by intro z;apply nh;change H=0;rw [←sq,z];norm_num
  have rate (Z : V → V) : along Z s x=2*v x*along Z v x:=by
    change along Z (fun z=>v z^2) x=_
    simp only [pow_two]; rw [Tilt.along_product _ dv dv];ring
  have dM (Z : V → V) : 2*M x*along Z M x=hU*along Z u x+hS*along Z s x:=
    sphere_signed_chain Z L K du ds dm nu ps.ne' (laws.mono fun _ h=>h.1)
  have dA (Z : V → V) : along Z a x=au*along Z u x+az*along Z s x:=
    (Tilt.along_eq aeq).trans (sphere_profile_chain Z A du ds da)
  have dB (Z : V → V) : along Z b x=M x*(ku*along Z u x+kz*along Z s x)+Kf (w x)*along Z M x:=by
    rw [Tilt.along_eq beq,Tilt.along_product Z dm dkw,sphere_profile_chain Z Kf du ds dk]
  have bs:=shear_slice L K (u x) (s x) nu ps.ne'
  have dkz : HasDerivAt (fun t=>Kf (u x,t)) kz (s x):=by
    have ep : DifferentiableAt ℝ (fun t : ℝ=>(u x,t)) (s x):=(differentiableAt_const _).prodMk differentiableAt_id
    exact (dk.comp (s x) ep).hasDerivAt
  have bsq:=((dkz.pow 2).mul bs).deriv
  let K₀:=Kf (w x);let A₀:=A (w x)
  change deriv (fun t=>Kf (u x,t)^2*shearSquare L K (u x) t) (s x)=_ at bsq
  have bsq' : deriv (fun t=>Kf (u x,t)^2*shearSquare L K (u x) t) (s x)=2*K₀*kz*H+K₀^2*hS := by simpa [K₀,H,hS,w] using bsq
  have mx:=dM X;have my:=dM Y
  have b₁:=bal.1;have b₂:=bal.2
  change v x*(along X b x-along Y a x)= -P*b x at b₁
  change v x*(along X a x+along Y b x)=P^2-3*P*a x+2*((a x)^2+(b x)^2)-5*(v x)^2 at b₂
  rw [dB,dA] at b₁;rw [dA,dB] at b₂
  have xs : along X s x=2*v x*A₀:=(rate X).trans (congrArg (fun t=>2*v x*t) aeq.self_of_nhds)
  have ys : along Y s x=2*v x*(M x*K₀):=(rate Y).trans (congrArg (fun t=>2*v x*t) beq.self_of_nhds)
  rw [read.1,xs] at mx;rw [read.2,ys] at my
  rw [read.1,read.2,xs,ys,beq.self_of_nhds] at b₁
  rw [read.1,read.2,xs,ys,beq.self_of_nhds,aeq.self_of_nhds] at b₂
  change s x*(ku+hU/(2*H)*K₀)+2*s x*A₀*(kz+hS/(2*H)*K₀)-2*s x*K₀*az+P*K₀=0 ∧
    s x*au+2*s x*A₀*az+s x*deriv (fun t=>Kf (u x,t)^2*shearSquare L K (u x) t) (s x)-P^2+3*P*A₀-2*(A₀^2+K₀^2*H)+5*s x=0
  change v x*(M x*(ku*v x+kz*(2*v x*A₀))+K₀*along X M x-(au*0+az*(2*v x*(M x*K₀))))= -P*(M x*K₀) at b₁
  change v x*(au*v x+az*(2*v x*A₀)+(M x*(ku*0+kz*(2*v x*(M x*K₀)))+K₀*along Y M x))=_ at b₂
  change 2*M x*along X M x=hU*v x+hS*(2*v x*A₀) at mx
  constructor
  · dsimp only [s];rw [←sq];field_simp [nm]
    linear_combination (norm:=ring_nf) 2*M x*b₁-v x*K₀*mx
  · rw [bsq',←sq];dsimp only [s]
    change v x*_=P^2-3*P*A₀+2*(A₀^2+(M x*K₀)^2)-5*(v x)^2 at b₂
    apply (mul_left_cancel₀ nm)
    linear_combination (norm:=ring_nf) M x*b₂-v x*K₀/2*my

end
end Ericksen.Plane.Dilation
