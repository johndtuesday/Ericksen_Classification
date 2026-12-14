import Ericksen.PhysicalNetTable
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
  Ericksen.Plane.Dilation Ericksen.Plane.CylinderModes Ericksen.Compatibility
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1800000

/-- Constant divisors of the three direction fields in F.2.1. -/
def netDirectionScales (A C : ℝ) : V := ![A,C,1]

/-- Constant divisors of the six bend readings in F.2.1. -/
def netBendScales (A C : ℝ) : Vec 6 := ![1,C,1,A,C,A]

/-- Formula (F.1) in row order p,r,q,u,s,v. The slots of Z are the
three auxiliary derivatives a,b,c in the normalized physical frame. -/
def netNormalizedTable (B : Vec 6) (Z : V) : Fin 6 → V :=
  let p:=B 0;let r:=B 1;let q:=B 2;let u:=B 3;let s:=B 4;let v:=B 5
  let X:=u+v;let Y:=r+s;let T:=p+q
  ![![v*T,Z 1+3*p*r-T*Y,-p^2-u*v],
    ![-u*Y,r^2-u*v,Z 1],
    ![Z 2+(p-2*q)*X+3*q*v,-s*T,q^2-r*s],
    ![-u^2+r*s,r*X,Z 2],
    ![Z 0-3*r*v+3*v*Y-X*Y,-s^2+p*q,q*Y],
    ![v^2+p*q,Z 0,-p*X]]

/-- Exact change of units from the entire physical first-order table
to (F.1), including the three state derivatives rather than just the bends. -/
theorem net_table_change_of_units {A C ρ : ℝ} (na : A≠0) (nc : C≠0) (a2 : A^2=ρ) (c2 : C^2=ρ+1)
    (B : Vec 6) (Z : V) (i : Fin 3) (k : Fin 6) :
    netPhysicalTable ρ (fun b=>netBendScales A C b*B b) ![C*A*Z 0,C*Z 1,A*Z 2] k i=
      netDirectionScales A C i*netBendScales A C k*netNormalizedTable B Z k i := by
  have last (a b c : ℝ) : (![a,b,c] : V) 2=c:=rfl
  fin_cases k <;> fin_cases i <;>
    simp only [netPhysicalTable,netDirectionScales,netBendScales,netNormalizedTable,
      Matrix.cons_val_zero,Matrix.cons_val_one,last,Matrix.cons_val_succ,Matrix.cons_val_fin_one]
  all_goals try simp only [show (![1,C,1,A,C,A] : Vec 6) 0=1 from rfl, show (![1,C,1,A,C,A] : Vec 6) 1=C from rfl, show (![1,C,1,A,C,A] : Vec 6) 2=1 from rfl, show (![1,C,1,A,C,A] : Vec 6) 3=A from rfl, show (![1,C,1,A,C,A] : Vec 6) 4=C from rfl, show (![1,C,1,A,C,A] : Vec 6) 5=A from rfl]
  all_goals try rw [←c2]
  all_goals try rw [←a2]
  all_goals field_simp [na,nc] <;> ring

/-- Normalized direction and bend fields after division by the two
positive principal scale factors. -/
def normalizedNetField (L : Fin 3 → V → ℝ) (A C : ℝ) (i : Fin 3) (t : V) : V :=
  (netDirectionScales A C i)⁻¹ • netFrameField L i t

/-- The normalized six measured state variables in the physical chart. -/
def normalizedNetBends (L : Fin 3 → V → ℝ) (A C : ℝ) (k : Fin 6) (t : V) : ℝ :=
  netBends L t k/netBendScales A C k

/-- Directional derivatives of normalized bends acquire the product of
the direction and bend divisors. -/
theorem normalized_net_derivative (L : Fin 3 → V → ℝ) (A C : ℝ) (i : Fin 3) (k : Fin 6) (y : V)
    (reg : ∀ j,ContDiffAt ℝ ∞ (L j) y) :
    along (normalizedNetField L A C i) (normalizedNetBends L A C k) y=
    netD L i (fun t=>netBends L t k) y/(netDirectionScales A C i*netBendScales A C k) := by
  unfold normalizedNetField normalizedNetBends netD along
  simp only [div_eq_mul_inv,fderiv_mul_const ((net_bends_smooth reg k).differentiableAt (by decide)),map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,_root_.mul_inv_rev]
  ring

/-- Equation (F.1) for the physical derivative fields after constant
rescaling, for every frame labeled so that the reciprocal metric's ratio
is positive. The scales are the two actual positive square roots. -/
theorem physical_normalized_evolution {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (ord : 0<netRatio (fun i=>(d i)⁻¹)) :
    let ρ:=netRatio (fun i=>(d i)⁻¹)
    let A:=Real.sqrt ρ
    let C:=Real.sqrt (ρ+1)
    let e:=normalizedNetField L A C
    let B:=normalizedNetBends L A C
    ∀ᶠ y in 𝓝 F.base.coords,∀ i k,
      along (e i) (B k) y=netNormalizedTable (fun k=>B k y) ![along (e 1) (B 5) y,along (e 2) (B 1) y,along (e 2) (B 3) y] k i := by
  intro ρ A C e B
  have plus : 0<ρ+1:=by linarith
  have na : A≠0:=(Real.sqrt_pos.mpr ord).ne'
  have nc : C≠0:=(Real.sqrt_pos.mpr plus).ne'
  have ds (i : Fin 3) : netDirectionScales A C i≠0:=by fin_cases i;exact na;exact nc;exact one_ne_zero
  have bs (k : Fin 6) : netBendScales A C k≠0:=by fin_cases k;exact one_ne_zero;exact nc;exact one_ne_zero;exact na;exact nc;exact na
  filter_upwards [physical_net_first_order pos inj net,net.2.2.2] with y tab ny
  let D:=fun i k=>along (e i) (B k) y
  let Z : V:=![D 1 5,D 2 1,D 2 3]
  have recover (i : Fin 3) (k : Fin 6) : (netDirectionScales A C i*netBendScales A C k)*D i k=
      netD L i (fun t=>netBends L t k) y := by
    unfold D e B;rw [normalized_net_derivative L A C i k y ny.1];field_simp [ds i,bs k]
  have b : (fun k=>netBendScales A C k*B k y)=netBends L y := by
    funext k;dsimp only [B,normalizedNetBends];field_simp [bs k]
  have aux : (![C*A*Z 0,C*Z 1,A*Z 2] : V)=
      ![netD L 1 (fun t=>netBends L t 5) y,netD L 2 (fun t=>netBends L t 1) y,netD L 2 (fun t=>netBends L t 3) y] := by
    funext j;fin_cases j
    · exact recover 1 5
    · simpa only [show netDirectionScales A C 2=1 from rfl,one_mul] using recover 2 1
    · simpa only [show netDirectionScales A C 2=1 from rfl,one_mul] using recover 2 3
  intro i k
  have remap:=net_table_change_of_units na nc (Real.sq_sqrt ord.le) (Real.sq_sqrt plus.le) (fun k=>B k y) Z i k
  change netPhysicalTable ρ (fun k=>netBendScales A C k*B k y) _ k i=_ at remap
  rw [b,aux] at remap
  have t:=tab i k
  change netD L i (fun t=>netBends L t k) y=netPhysicalTable ρ _ _ k i at t
  rw [←t,←recover] at remap
  exact mul_left_cancel₀ (mul_ne_zero (ds i) (bs k)) remap
end
end Ericksen.OneTwist
