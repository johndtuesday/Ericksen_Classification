import Ericksen.PhysicalTiltKilling
import Mathlib.Analysis.Calculus.Deriv.Polynomial
namespace Ericksen.Tilt
noncomputable section
open Set Filter Topology Local Polynomial

/-- The polynomial parameter is t=1/τ. Signs of the mixed entry are never chosen. -/
structure SpectralEnd where
  k : ℝ
  C₀ : ℝ
  E : ℝ

namespace SpectralEnd
def D (b : SpectralEnd) : ℝ[X] := C b.k+C (b.C₀/b.k)*X^2
def a (b : SpectralEnd) : ℝ[X] := X^2*(C b.E-b.D)-C b.k
def m (b : SpectralEnd) : ℝ[X] := b.a*b.D-X^2*C b.k⁻¹
def h (b : SpectralEnd) : ℝ[X] := b.m-C (2:ℝ)⁻¹*X*b.m.derivative
def d (b : SpectralEnd) : ℝ[X] := -(X^2)*b.D.derivative
def v (b : SpectralEnd) : ℝ[X] := b.d+b.a.derivative-2*X*b.D
def top (b : SpectralEnd) : ℝ[X] :=
  ((b.h^2-b.m*b.d^2)*(b.h-2*b.m)+b.m*b.d*b.h*b.v)^2
def bot (b : SpectralEnd) : ℝ[X] := b.m*(b.h^2+b.m*b.d^2)^2
def critical (b : SpectralEnd) : ℝ[X] :=
  X*(b.top.derivative*b.bot-b.top*b.bot.derivative)-2*b.top*b.bot

theorem end_values (b : SpectralEnd) (hk : b.k≠0) :
    b.top.eval 0≠0 ∧ b.bot.eval 0≠0 ∧ b.critical.eval 0≠0 := by
  have m0 : b.m.eval 0= -b.k*b.k := by simp [m,a,D]
  have h0 : b.h.eval 0= -b.k*b.k := by simp [h,m0]
  have d0 : b.d.eval 0=0 := by simp [d]
  have t : b.top.eval 0≠0 := by simp [top,h0,m0,d0,hk]; ring_nf; positivity
  have bot : b.bot.eval 0≠0 := by simp [SpectralEnd.bot,h0,m0,d0,hk]
  exact ⟨t,bot,by simp [critical,t,bot]⟩

def exceptional (b : SpectralEnd) : Set ℝ := (fun z : ℝ => z⁻¹) ⁻¹' {t | IsRoot b.critical t}

theorem exceptional_finite (b : SpectralEnd) (hk : b.k≠0) : b.exceptional.Finite := by
  have nz : b.critical≠0 := fun e => (b.end_values hk).2.2 (by rw [e]; simp)
  exact (finite_setOf_isRoot nz).preimage (inv_injective.injOn)

end SpectralEnd

/-- The three real trace and determinant identities on the chosen smooth branch.
Only identities on an open set of physical tilt levels enter the calculation. -/
structure SpectralBranch (s : Profiles) (b : SpectralEnd) (I : Set ℝ) : Prop where
  openSet : IsOpen I
  speed : b.k≠0
  regular : ∀ z∈I,s.Regular z
  diagonal : ∀ z∈I,s.D z=b.k+b.C₀/(b.k*z^2)
  trace : ∀ z∈I,s.A z=b.E-b.k*z^2-s.D z
  determinant : ∀ z∈I,s.M z^2=s.A z*s.D z-b.k⁻¹

def curlPrimitive (s : Profiles) (z : ℝ) := z*(s.g z-s.l z*s.f z)/(1+s.l z^2)

private theorem signed_clear {R m h d v l np : ℝ} (sq : R^2=m) (hp : R*np=h) (eq : l*h=R*d) :
    let G := (1-l^2)*(np-2*R)+l*v
    ((h^2-m*d^2)*(h-2*m)+m*d*h*v)^2=m*(h^2+m*d^2)^2*(G/(1+l^2))^2 := by
  have e1 : l^2*h^2=m*d^2 := by rw [← mul_pow,eq,mul_pow,sq]
  have e2 : R*h^2*l=m*d*h := by calc
    _ = R*(l*h)*h := by ring
    _ = _ := by rw [eq,← sq]; ring
  have e3 : h^2+m*d^2=h^2*(1+l^2) := by rw [← e1]; ring
  dsimp only
  have ev : (h^2-m*d^2)*(h-2*m)+m*d*h*v = R*h^2*((1-l^2)*(np-2*R)+l*v) := by
    rw [← e1,← e2,← hp,← sq]; ring
  rw [ev,e3,← sq]
  field_simp [show 1+l^2≠0 by positivity]; ring

namespace SpectralBranch
variable {s : Profiles} {b : SpectralEnd} {I : Set ℝ} (B : SpectralBranch s b I)
include B

private theorem values {z : ℝ} (hz : z∈I) :
    s.D z=b.D.eval z⁻¹ ∧ s.A z=z^2*b.a.eval z⁻¹ ∧ s.M z^2=z^2*b.m.eval z⁻¹ := by
  have nz := (B.regular z hz).nonzero; have nk := B.speed
  have D : s.D z=b.D.eval z⁻¹ := by
    rw [B.diagonal _ hz]; simp [SpectralEnd.D]; field_simp [nz,nk]
  have A : s.A z=z^2*b.a.eval z⁻¹ := by
    rw [B.trace _ hz,D]; simp [SpectralEnd.a]; field_simp [nz]; ring
  exact ⟨D,A,by rw [B.determinant _ hz,A,D]; simp [SpectralEnd.m]; field_simp [nz]; ring⟩

/-- Polynomial clearing of the squared primitive, on each real signed branch. -/
theorem squared_primitive {z : ℝ} (hz : z∈I) :
    b.top.eval z⁻¹=(curlPrimitive s z)^2*z⁻¹^2*b.bot.eval z⁻¹ := by
  let t := z⁻¹
  let R := t*s.M z
  have reg := B.regular z hz; have nz := reg.nonzero
  have dt : HasDerivAt (fun w : ℝ => w⁻¹) (-t^2) z := by simpa [t,inv_pow] using hasDerivAt_inv nz
  have chain (p : ℝ[X]) : HasDerivAt (fun w : ℝ => p.eval w⁻¹) (p.derivative.eval t*(-t^2)) z :=
    (p.hasDerivAt t).comp z dt
  have g := B.openSet.mem_nhds hz
  have ed : s.D =ᶠ[𝓝 z] fun w => b.D.eval w⁻¹ := Filter.mem_of_superset g fun w hw => (B.values hw).1
  have ea : s.A =ᶠ[𝓝 z] fun w => w^2*b.a.eval w⁻¹ := Filter.mem_of_superset g fun w hw => (B.values hw).2.1
  have em : (fun w => s.M w^2) =ᶠ[𝓝 z] fun w => w^2*b.m.eval w⁻¹ := Filter.mem_of_superset g fun w hw => (B.values hw).2.2
  have zd : HasDerivAt (fun w : ℝ => w^2) (2*z) z := by simpa using (hasDerivAt_id z).pow 2
  have dd : deriv s.D z=b.d.eval t := by rw [ed.deriv_eq,(chain b.D).deriv]; simp [SpectralEnd.d]; ring
  have da : deriv s.A z=2*z*b.a.eval t-b.a.derivative.eval t := by
    rw [ea.deriv_eq,(zd.mul (chain b.a)).deriv]; dsimp only [t]; field_simp [nz]; ring
  have mm := em.deriv_eq
  rw [((reg.M.differentiableAt (by norm_num)).hasDerivAt.pow 2).deriv,(zd.mul (chain b.m)).deriv] at mm
  have rs : R^2=b.m.eval t := by dsimp [R,t]; rw [mul_pow,(B.values hz).2.2]; field_simp [nz]
  have hh : R*deriv s.M z=b.h.eval t := by
    simp only [SpectralEnd.h,eval_sub,eval_mul,eval_C,eval_X,R,t] at *
    field_simp [nz] at mm ⊢
    apply mul_right_cancel₀ nz
    linear_combination mm
  have ld : s.l z*b.h.eval t=R*b.d.eval t := by
    rw [← hh,← dd]; unfold Profiles.l; field_simp [reg.branch]; ring
  have vv : deriv s.D z-deriv s.A z+2*(s.A z-s.D z)/z=b.v.eval t := by
    rw [da,dd,(B.values hz).2.1,(B.values hz).1]; simp [SpectralEnd.v,t]; field_simp [nz]; ring
  have fg : s.g z-s.l z*s.f z = (1-s.l z^2)*(deriv s.M z-2*R)+s.l z*b.v.eval t := by
    rw [← vv]; unfold Profiles.f Profiles.g Profiles.diagonalTerm Profiles.mixedTerm; dsimp [R,t]; ring
  have cert := signed_clear (v := b.v.eval t) rs hh ld
  change b.top.eval t=(curlPrimitive s z)^2*t^2*b.bot.eval t
  simp only [SpectralEnd.top,SpectralEnd.bot,eval_pow,eval_add,eval_mul,eval_sub,eval_ofNat]
  rw [cert]; unfold curlPrimitive; rw [fg]; dsimp only [t]
  field_simp [nz,show 1+s.l z^2≠0 by positivity]; ring

/-- Every regular real zero of the leading coefficient is in one explicit
finite set. This also covers double roots and either sign of the mixed entry. -/
theorem exceptional_of_zero {z : ℝ} (hz : z∈I) (zero : (s.jet z).leading=0) : z∈b.exceptional := by
  let t := z⁻¹; let F := curlPrimitive s
  have r := B.regular z hz
  obtain ⟨dl,_,df,dg,_,_⟩ := r.diff
  have nz := r.nonzero
  have coef := (s.jet z).derivative_leading nz s.l s.f s.g rfl rfl rfl dl.hasDerivAt df.hasDerivAt dg.hasDerivAt
  change (s.jet z).leading=(1+s.l z^2)/z*deriv F z at coef
  have dF : HasDerivAt F 0 z := by
    have dif : DifferentiableAt ℝ F z := (differentiableAt_id.mul (dg.sub (dl.mul df))).div
      (differentiableAt_const _ |>.add (dl.pow 2)) (by positivity)
    have e : deriv F z=0 := (mul_eq_zero.mp (coef.symm.trans zero)).resolve_left (div_ne_zero (by positivity) nz)
    exact e ▸ dif.hasDerivAt
  have nt : t≠0 := inv_ne_zero nz
  have dt : HasDerivAt (fun w : ℝ => w⁻¹) (-t^2) z := by simpa [t,inv_pow] using hasDerivAt_inv nz
  have ca (p : ℝ[X]) : HasDerivAt (fun w : ℝ => p.eval w⁻¹) (p.derivative.eval t*(-t^2)) z := (p.hasDerivAt t).comp z dt
  have e : (fun w : ℝ => b.top.eval w⁻¹) =ᶠ[𝓝 z] fun w => (F w)^2*(w⁻¹)^2*b.bot.eval w⁻¹ :=
    Filter.mem_of_superset (B.openSet.mem_nhds hz) fun w hw => B.squared_primitive hw
  have eq := e.deriv_eq
  have deriv := (((dF.pow 2).mul (dt.pow 2)).mul (ca b.bot)).deriv
  rw [(ca b.top).deriv,deriv] at eq
  have val : b.top.eval t=F z^2*t^2*b.bot.eval t := e.self_of_nhds
  have chain : b.top.derivative.eval t = F z^2*(2*t*b.bot.eval t+t^2*b.bot.derivative.eval t) := by
    apply mul_right_cancel₀ (show -t^2≠0 from neg_ne_zero.mpr (pow_ne_zero _ nt))
    change _ * (-t^2)=_ * (-t^2)
    simp only [Nat.reduceSub,pow_one,Nat.cast_ofNat,mul_zero,zero_mul,zero_add] at eq
    change b.top.derivative.eval t*(-t^2)=(F z^2*(2*t*(-t^2)))*b.bot.eval t+F z^2*t^2*(b.bot.derivative.eval t*(-t^2)) at eq
    change b.top.derivative.eval t*(-t^2)=_ at eq
    linear_combination eq
  change b.critical.eval t=0
  simp [SpectralEnd.critical,val,chain]; ring

end SpectralBranch
end
end Ericksen.Tilt
