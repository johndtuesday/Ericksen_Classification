import Ericksen.ProperLeafRadical
import Ericksen.ProperLeafClearing
namespace Ericksen.OneTwist
open Set Filter Topology
noncomputable section

/-- Trace of the raised homogeneous shape for the two diagonal signs. -/
def properLeafTrace (α ex ez : ℝ) (F : ℝ → ℝ) (x : ℝ) :=
  ex*(α+(x^2+ex*ez)*F x)

/-- The derivative of the actual trace of the homogeneous Hessian. -/
theorem proper_leaf_trace_jet {α ex ez x f' : ℝ} {F : ℝ → ℝ} (df : HasDerivAt F f' x) :
    HasDerivAt (properLeafTrace α ex ez F) (ex*(2*x*F x+(x^2+ex*ez)*f')) x := by
  convert ((((hasDerivAt_id x).pow 2).add_const (ex*ez)).mul df |>.const_add α |>.const_mul ex) using 1
  simp

/-- (N9) and the actual discriminant relation near x supply the
cleared contraction for any differentiable nonzero choice of the gap. -/
theorem proper_leaf_measured_contraction {α ex ez x f' Q m : ℝ} {F D : ℝ → ℝ}
    (sx : ex^2=1) (sz : ez^2=1) (df : HasDerivAt F f' x)
    (diff : DifferentiableAt ℝ D x) (nz : D x≠0)
    (gap : ∀ᶠ t in 𝓝 x,D t^2=properLeafTrace α ex ez F t^2-4*(ex*ez)*α*F t)
    (n9 : Q=m*(-α*deriv D x/(D x)^2-(ex+ez*x^2)/2*deriv (fun t=>properLeafTrace α ex ez F t/D t) x)) :
    Q*D x^3=2*m*α*x*(F x*((x^2+ex*ez)*F x-α)-α*x*f') := by
  let T:=properLeafTrace α ex ez F
  let dt:=ex*(2*x*F x+(x^2+ex*ez)*f')
  have trace : HasDerivAt T dt x := proper_leaf_trace_jet df
  have dD:=diff.hasDerivAt
  have relation : (2:ℕ)*D x^(2-1)*deriv D x =
      (2:ℕ)*T x^(2-1)*dt-4*(ex*ez)*α*f' :=
    (dD.pow 2).unique (((trace.pow 2).sub (df.const_mul (4*(ex*ez)*α))).congr_of_eventuallyEq gap)
  have quotient := (trace.div dD nz).deriv
  apply proper_leaf_contraction_cancellation sx sz nz gap.self_of_nhds
  · change D x*deriv D x=T x*dt-2*(ex*ez)*α*f'
    norm_num at relation
    linear_combination relation/2
  · change Q=m*(-α*deriv D x/(D x)^2-(ex+ez*x^2)/2*((dt*D x-T x*deriv D x)/D x^2))
    change Q=m*(-α*deriv D x/(D x)^2-(ex+ez*x^2)/2*deriv (fun t=>T t/D t) x) at n9
    rwa [quotient] at n9

/-- The local scalar equations in F.3.11 are inconsistent on every
nonempty fixed-sign interval with a nonzero shape product. The conclusion
includes both signatures, both real gap signs, and the constant-profile case. -/
theorem proper_leaf_n8_n9_impossible {a z α ex ez s k m : ℝ} {g F Q D : ℝ → ℝ}
    (width : a<z) (sx : ex^2=1) (sz : ez^2=1) (sign : s=1 ∨ s= -1)
    (pos : ∀ x∈Ioo a z,0<s*(x^2+ex*ez)) (nondeg : ∃ x∈Ioo a z,α*F x≠0)
    (reg : ∀ x∈Ioo a z,HasDerivAt g (F x) x)
    (balance : ∀ x∈Ioo a z,(x^2+ex*ez)*F x-x*g x=k)
    (gapReg : ∀ x∈Ioo a z,DifferentiableAt ℝ D x ∧ D x≠0)
    (gap : ∀ x∈Ioo a z,D x^2=properLeafTrace α ex ez F x^2-4*(ex*ez)*α*F x)
    (n8 : ∀ x∈Ioo a z,HasDerivAt Q (-2*α*F x) x)
    (n9 : ∀ x∈Ioo a z,Q x=m*(-α*deriv D x/(D x)^2-
      (ex+ez*x^2)/2*deriv (fun t=>properLeafTrace α ex ez F t/D t) x)) : False := by
  let d:=ex*ez
  have hd : d≠0 := by dsimp [d];apply mul_ne_zero <;> intro h <;> simp_all
  have ss : s^2=1 := by rcases sign with e|e <;> rw [e] <;> norm_num
  have hs : s≠0 := by intro e;simp [e] at ss
  obtain ⟨x₀,inside,nonzero⟩:=nondeg
  have ha : α≠0 := left_ne_zero_of_mul nonzero
  obtain ⟨A,B,profile⟩:=proper_leaf_balance_solution hd ss pos reg balance
  obtain ⟨c,constant⟩:=isOpen_Ioo.exists_is_const_of_deriv_eq_zero (f:=fun x=>Q x+2*α*g x) isPreconnected_Ioo
    (fun x hx=>((n8 x hx).add ((reg x hx).const_mul (2*α))).differentiableAt.differentiableWithinAt)
    (fun x hx=>by change deriv _ x=0;rw [((n8 x hx).add ((reg x hx).const_mul (2*α))).deriv];ring)
  have all (x) (hx : x∈Ioo a z) : properLeafResidual α d s A B m c (properLeafSlope d s x)=0 := by
    let r:=properLeafRoot d s x
    let v:=properLeafSlope d s x
    have rn : r≠0 := (Real.sqrt_pos.mpr (pos x hx)).ne'
    have rr : r^2=s*(x^2+d) := Real.sq_sqrt (pos x hx).le
    have xv : v*r=x := div_mul_cancel₀ _ rn
    have radius : r^2*(s-v^2)=d := by
      calc
        _ = s*r^2-(v*r)^2 := by ring
        _ = _ := by rw [rr,xv];linear_combination (x^2+d)*ss
    let fp:=B*(s*d/r^3)
    have df : HasDerivAt F fp x := by
      have eq : ∀ᶠ t in 𝓝 x,F t=A+B*properLeafSlope d s t := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht;exact (profile t ht).2
      exact (((proper_root_slope_jets (pos x hx)).2.const_mul B).const_add A).congr_of_eventuallyEq eq
    have gapNear : ∀ᶠ t in 𝓝 x,D t^2=properLeafTrace α ex ez F t^2-4*d*α*F t := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht;exact gap t ht
    have con:=proper_leaf_measured_contraction sx sz df (gapReg x hx).1 (gapReg x hx).2 gapNear (n9 x hx)
    apply proper_leaf_scaled_rows (r:=r) (f':=fp) (Q:=Q x) (D:=D x) rn radius
    · dsimp [fp];field_simp;ring
    · have pr:=constant x hx
      rw [(profile x hx).1] at pr
      change Q x+2*α*(A*x+s*B*r)=c at pr
      linear_combination pr + (2*α*A)*xv
    · rw [xv,←(profile x hx).2]
      unfold properLeafTrace at gapNear
      have h:=gapNear.self_of_nhds
      change D x^2=(α+(x^2+d)*F x)^2-4*d*α*F x
      rw [mul_pow,sx,one_mul] at h
      exact h
    · rw [xv,←(profile x hx).2]
      exact con
  have inf := (proper_slope_infinite width (mul_ne_zero hs hd) pos).mono
    (t:= {v : ℝ | properLeafResidual α d s A B m c v=0}) (by rintro v ⟨x,hx,rfl⟩;exact all x hx)
  obtain ⟨zeroA,zeroB⟩:=proper_leaf_polynomial_obstruction ha hd sign inf
  exact nonzero (by rw [(profile x₀ inside).2,zeroA,zeroB];ring)
end
end Ericksen.OneTwist
