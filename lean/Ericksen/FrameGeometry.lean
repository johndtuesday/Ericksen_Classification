import Ericksen.FramePivots
import Ericksen.FrameCalculus

namespace Ericksen.Frame
noncomputable section
open Local MvPolynomial Compatibility
variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- The three ordered bracket triples in the release are 01, 02, 12. -/
def coeff (v : Fin 9 → M) (i j k : Fin 3) : M :=
  match i.val, j.val with
  | 0,1 => v (idx (0 : Fin 3) k)
  | 0,2 => v (idx (1 : Fin 3) k)
  | 1,2 => v (idx (2 : Fin 3) k)
  | 1,0 => -v (idx (0 : Fin 3) k)
  | 2,0 => -v (idx (1 : Fin 3) k)
  | 2,1 => -v (idx (2 : Fin 3) k)
  | _,_ => 0

def gamma (w : Vec 3) (v : Fin 9 → M) (i j k : Fin 3) : M :=
  (2*w k)⁻¹ • (w k • coeff v i j k - w i • coeff v j k i + w j • coeff v k i j)

def force (v : Fin 9 → M) (a : Fin 2) : Fin 3 → M :=
  ![![-v 1-v 5,-v 0,-v 3], ![v 1,v 0-v 8,-v 7]] a

def curvatureSlots : Fin 6 → Fin 3 × Fin 3 × Fin 3 × Fin 3 :=
  ![(0,1,1,0),(0,2,2,0),(1,2,2,1),(0,1,2,0),(0,1,2,1),(0,2,1,2)]

def orderRows {T : Type*} (d : Vec 3) (J : Fin 3 → T)
    (Rm : Vec 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → T) (curl : Fin 2 → Fin 3 → Fin 3 → T) :
    Fin 21 → T :=
  let block := fun w (s : Fin 6) =>
    let (i,j,k,l) := curvatureSlots s
    Rm w i j k l
  let curls := fun (s : Fin 6) =>
    let (a,p) := unpack (m := 2) (n := 3) s
    curl a (lo p) (hi p)
  Fin.append J (Fin.append (block (fun _ => 1)) (Fin.append (block d) curls))

/-- Derivative terms of the 21 selected geometric equations. -/
def principal (d : Vec 3) (v : Vec 27) : Vec 21 :=
  let der := fun (i : Fin 3) (j : Fin 9) => v (idx i j)
  orderRows d (fun l => coeff (der 0) 1 2 l + coeff (der 1) 2 0 l + coeff (der 2) 0 1 l)
    (fun w i j k l => gamma w (der i) j k l - gamma w (der j) i k l)
    (fun a i j => force (der i) a j - force (der j) a i)

/-- Right-hand sides at a fixed spectrum, with geometric signs and ordering.
The basis variables X are the nine bracket readings. -/
def geometricRhs (d : Vec 3) : Fin 21 → Poly 9 :=
  let b := coeff (X : Fin 9 → Poly 9)
  let g := fun w => gamma w (X : Fin 9 → Poly 9)
  let f := force (X : Fin 9 → Poly 9)
  orderRows d (fun l => -∑ m, (b 1 2 m * b 0 m l + b 2 0 m * b 1 m l + b 0 1 m * b 2 m l))
    (fun w i j k l => -∑ m, (g w j k m * g w i m l - g w i k m * g w j m l - b i j m * g w m k l))
    (fun a i j => ∑ m, b i j m * f a m)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem principal_eq (d : Vec 3) (s : Spectrum d) (v : Vec 27) :
    principal d v = firstRows d v := by
  funext j
  fin_cases j
  case «15» => change -v 0 - (-v 10 - v 14) = _; simp [firstRows,aRow,row]; ring
  case «16» => change -v 3 - (-v 19 - v 23) = _; simp [firstRows,aRow,row]; ring
  case «17» => change -v 12 - (-v 18) = _; simp [firstRows,aRow,row]
  case «18» => change (v 0 - v 8) - v 10 = _; simp [firstRows,aRow,row]; ring
  case «19» => change -v 7 - v 19 = _; simp [firstRows,aRow,row]; ring
  case «20» => change -v 16 - (v 18 - v 26) = _; simp [firstRows,aRow,row]; ring
  all_goals simp +decide [principal,orderRows,curvatureSlots,coeff,gamma,firstRows,aRow,row,
    Fin.append,Fin.addCases,idx,unpack,finProdFinEquiv,Fin.divNat,Fin.modNat,smul_eq_mul]
  all_goals try field_simp [s.unit0,s.unit1,s.unit2]
  all_goals ring

end
end Ericksen.Frame
