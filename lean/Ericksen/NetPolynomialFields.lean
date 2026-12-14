import Ericksen.PhysicalNetCubic
namespace Ericksen.OneTwist
open Set Filter Topology Matrix MvPolynomial Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame
  Ericksen.Phase Ericksen.Plane Ericksen.Plane.Dilation Ericksen.Plane.CylinderModes Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- The quadratic entries of (F.1) over a coefficient ring, in physical row order. -/
def netBendRule {R : Type*} [CommRing R] (B : Fin 6 → R) (Z : Fin 3 → R) :
    Fin 6 → Fin 3 → R :=
  let p := B 0; let r := B 1; let q := B 2; let u := B 3; let s := B 4; let v := B 5
  let a := Z 0; let b := Z 1; let c := Z 2
  let X' := u+v; let Y := r+s; let T := p+q
  ![![v*T,b+3*p*r-T*Y,-p^2-u*v],
    ![-u*Y,r^2-u*v,b],
    ![c+(p-2*q)*X'+3*q*v,-s*T,q^2-r*s],
    ![-u^2+r*s,r*X',c],
    ![a-3*r*v+3*v*Y-X'*Y,-s^2+p*q,q*Y],
    ![v^2+p*q,a,-p*X']]

/-- The nine auxiliary velocities isolated by the signed bracket array after (F.2).
Rows correspond to a, b, and c; columns are the three frame directions. -/
def netAuxRule {R : Type*} [CommRing R] (B : Fin 6 → R) (Z : Fin 3 → R) :
    Fin 3 → Fin 3 → R :=
  let p := B 0; let r := B 1; let q := B 2; let u := B 3; let s := B 4; let v := B 5
  let a := Z 0; let b := Z 1; let c := Z 2
  ![![3*a*v + b*q - p^2*s + 2*p*q*r - p*q*s - q^2*r - q^2*s + s*v^2, a*r - 5*a*s + c*p + p^2*u + p^2*v - p*q*u - p*q*v + q^2*v + 2*r^2*u + 2*r^2*v + 4*r*s*u + 4*r*s*v + 2*s^2*u - 3*s^2*v - u^2*v - u*v^2, -2*a*p - b*u - b*v - 2*p*r*u - 2*p*r*v + p*s*u + p*s*v + q*r*u + q*r*v + q*s*u + q*s*v],
    ![-2*b*u - c*r - c*s, 3*b*r - c*v + p*r^2 + p*u^2, -a*u - 5*b*p + b*q - 3*p^2*r + 2*p^2*s + 4*p*q*r + 4*p*q*s + 2*q^2*r + 2*q^2*s - r^2*s - r*s^2 + 2*r*u*v - r*v^2 - s*u*v],
    ![b*s - 3*c*u + q*r^2 + q*u^2, b*u + b*v + 2*c*r, -a*r - c*p + 5*c*q + 2*p^2*u + 2*p^2*v + 4*p*q*u + 4*p*q*v - 3*q^2*u + 2*q^2*v + r^2*u + r^2*v - r*s*u - r*s*v + s^2*u + u^2*v + u*v^2]]


/-- The coefficient-ring version of the bend rule specializes to the printed real table. -/
theorem net_bend_rule_real (B : Vec 6) (Z : V) (k : Fin 6) (i : Fin 3) :
    netBendRule B Z k i = netNormalizedTable B Z k i := by
  fin_cases k <;> fin_cases i <;> rfl

/-- Weights of the six bend readings followed by a,b,c. -/
def netStateWeight (k : Fin 9) : ℕ := if k.val < 6 then 1 else 2

/-- The 27 components of the three polynomial fields on nine-dimensional state space. -/
def netEvolutionFields : Fields 9 := fun i =>
  let B := fun k : Fin 6 => (X (Fin.castAdd 3 k) : Poly 9)
  let Z := fun k : Fin 3 => (X (Fin.natAdd 6 k) : Poly 9)
  Fin.append (fun k => netBendRule B Z k i) (fun k => netAuxRule B Z k i)

/-- Polynomial evaluation commutes with the six rows and three auxiliary rows. -/
theorem net_evolution_readout (B : Vec 6) (Z : V) (i : Fin 3) :
    (fun k => eval (Fin.append B Z) (netEvolutionFields i k)) =
      Fin.append (fun k => netBendRule B Z k i) (fun k => netAuxRule B Z k i) := by
  funext k
  induction k using @Fin.addCases 6 3 with
  | left k =>
    simp only [netEvolutionFields,Fin.append_left]
    fin_cases k <;> fin_cases i <;>
      simp [netBendRule, Fin.append_left, Fin.append_right, MvPolynomial.eval_X] <;> rfl
  | right k =>
    simp only [netEvolutionFields,Fin.append_right]
    fin_cases k <;> fin_cases i <;>
      simp [netAuxRule, Fin.append_left, Fin.append_right, MvPolynomial.eval_X] <;> rfl
end
end Ericksen.OneTwist
