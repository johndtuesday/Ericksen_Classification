import Ericksen.PressureQuotientJets

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology PressureExpr

set_option maxHeartbeats 1600000 in
/-- At every regular physical value satisfying the differential identities,
both cleared polynomial numerators vanish with z=1/s. -/
theorem pressure_cleared_at (L K p q u s : ℝ) (good : (u,s)∈regularRankValues L K)
    (eq : sphereRankCompatibility L K (2*L+p) (2*K+q) u s) :
    PressureExpr.read id u s⁻¹ (pressureComm L K p q)=0 ∧ PressureExpr.read id u s⁻¹ (pressureBochner L K p q)=0 := by
  let z:=s⁻¹;let E:=PressureExpr.read id u z
  let d:=E (pressureDen L K);let h:=E (pressureH L K)
  let a:=E (pressureA L K p q);let k:=E (pressureK L K p q)
  let au:=E (pressureQuotientD true (pressureA L K p q) (pressureDen L K))
  let az:=E (pressureQuotientD false (pressureA L K p q) (pressureDen L K))
  let ku:=E (pressureQuotientD true (pressureK L K p q) (pressureDen L K))
  let kz:=E (pressureQuotientD false (pressureK L K p q) (pressureDen L K))
  let hu:=E (formalD true (pressureH L K));let hz:=E (formalD false (pressureH L K))
  let P:=2*L+p-6*u
  let A:=pressureProfile L K (2*L+p) (2*K+q) 0
  let N:=pressureProfile L K (2*L+p) (2*K+q) 1
  have dn : d≠0:=(pressure_cramer_quotients L K p q u s good).1
  have atA:=pressure_profile_jet L K p q u s good 0
  have atK:=pressure_profile_jet L K p q u s good 1
  change A (u,s)=a/d ∧ HasDerivAt _ (au/d^2) u ∧ HasDerivAt _ (-z^2*az/d^2) s at atA
  change N (u,s)=k/d ∧ HasDerivAt _ (ku/d^2) u ∧ HasDerivAt _ (-z^2*kz/d^2) s at atK
  obtain ⟨nu,ps,nh,_⟩:=good
  have ns:=ps.ne';have nz : z≠0:=inv_ne_zero ns
  have si : s=z⁻¹:=by simp [z]
  have data:=pressure_shear_readings L K u s nu ns
  have he : h=4*u^2*z*shearSquare L K u s:=data.1
  have te : h-z*hz=4*u^2*shearSquareS L K u s:=data.2.1
  have ue : u*hu-2*h=4*u^3*z*shearSquareU L K u s:=data.2.2
  have hn : h≠0:=by rw [he];positivity
  have HH : shearSquare L K u s=h/(4*u^2*z):=by rw [he];field_simp [nu,nz]
  have HS : shearSquareS L K u s=(h-z*hz)/(4*u^2):=by rw [te];field_simp [nu]
  have mu : shearSquareU L K u s/(2*shearSquare L K u s)=(u*hu-2*h)/(2*u*h):=by rw [ue,he];field_simp [nu,nz,nh];ring
  have eta : shearSquareS L K u s/(2*shearSquare L K u s)=z*(h-z*hz)/(2*h):=by rw [te,he];field_simp [nu,nz,nh];ring
  have dH : HasDerivAt (shearSquare L K u) (shearSquareS L K u s) s := by
    have qt:=shear_square_curve L K (hasDerivAt_const 0 u) ((hasDerivAt_id (0:ℝ)).add_const s) nu (by simpa using ns)
    have de : HasDerivAt (fun t : ℝ=>t-s) 1 s:=(hasDerivAt_id _).sub_const _
    have e:=HasDerivAt.comp (h:=fun t : ℝ=>t-s) s (show HasDerivAt (fun t=>shearSquare L K u (t+s)) (shearSquareS L K u s) (s-s) by simpa using qt) de
    simpa [Function.comp_def] using e
  have bs:=((atK.2.2.pow 2).mul dH).deriv
  have bval : deriv (fun t=>N (u,t)^2*shearSquare L K u t) s=
      2*(k/d)*(-z^2*kz/d^2)*(h/(4*u^2*z))+(k/d)^2*((h-z*hz)/(4*u^2)) := by
    simpa [atK.1,HH,HS,N] using bs
  obtain ⟨c,b⟩:=eq
  change s*(deriv (fun t=>N (t,s)) u+_*N (u,s))+2*s*A (u,s)*(deriv (fun t=>N (u,t)) s+_*N (u,s))-
    2*s*N (u,s)*deriv (fun t=>A (u,t)) s+P*N (u,s)=0 at c
  change s*deriv (fun t=>A (t,s)) u+2*s*A (u,s)*deriv (fun t=>A (u,t)) s+
    s*deriv (fun t=>N (u,t)^2*shearSquare L K u t) s-P^2+3*P*A (u,s)-2*(A (u,s)^2+N (u,s)^2*shearSquare L K u s)+5*s=0 at b
  rw [atK.2.1.deriv,atK.2.2.deriv,atA.2.2.deriv,atA.1,atK.1,mu,eta,si] at c
  rw [bval,atA.2.1.deriv,atA.2.2.deriv,atA.1,atK.1,HH,si] at b
  constructor
  · change 2*u*h*d*ku+(u*hu-2*h)*k*d*d-4*u*h*a*z*z*kz+2*u*a*(z*h-z*z*hz)*k*d+4*u*h*z*z*k*az+2*u*h*z*P*k*d*d=0
    linear_combination (norm:=(field_simp [dn,hn,nu,nz];ring)) (2*u*h*d^3*z)*c
  · change 4*u*u*d*au-8*u*u*z*z*a*az-k*k*h*d-z*(2*k*kz*h+k*k*hz*d)-4*u*u*z*P*P*d*d*d+12*u*u*z*P*a*d*d-8*u*u*z*a*a*d+20*u*u*d*d*d=0
    linear_combination (norm:=(field_simp [dn,hn,nu,nz];ring)) (4*u^2*d^3*z)*b

/-- Both reciprocal-coordinate polynomials vanish identically when the
rational equations hold on a nonempty regular open image. -/
theorem pressure_polynomials_zero (L K p q : ℝ) {W : Set (ℝ × ℝ)}
    (op : IsOpen W) (ne : W.Nonempty) (reg : W⊆regularRankValues L K)
    (eq : ∀ z∈W,sphereRankCompatibility L K (2*L+p) (2*K+q) z.1 z.2) :
    polynomial (pressureComm L K p q)=0 ∧ polynomial (pressureBochner L K p q)=0 := by
  have nh : ∀ z∈W,z.2≠0:=fun z hz=>(reg hz).2.1.ne'
  have a (z) (hz : z∈W):=pressure_cleared_at L K p q z.1 z.2 (reg hz) (eq z hz)
  exact ⟨zero_of_reciprocal_patch _ op ne nh (fun z hz=>(a z hz).1),
    zero_of_reciprocal_patch _ op ne nh (fun z hz=>(a z hz).2)⟩

end
end Ericksen.Plane.Dilation
