import Ericksen.NetDefectReadings
namespace Ericksen.OneTwist
open Set Filter Topology Matrix MvPolynomial Ericksen.Local Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

set_option maxHeartbeats 3500000

/-- Four coordinates for each sparse plane. The first two are the surviving
bend and auxiliary at the marked point; the last two are transverse coordinates. -/
def netSparsePlane {R : Type*} [CommRing R] (s : Fin 3) (z : Fin 4 → R) : Fin 9 → R :=
  let t := z 0; let h := z 1; let j := z 2; let k := z 3
  ![![t,0,-t,0,j,k,h,0,0], ![0,t,j,k,-t,0,0,0,h], ![j,k,0,-t,0,t,0,h,0]] s

/-- One ambient principal field tangent to each of the three sparse planes. -/
def netSparseDir : Fin 3 → Fin 3 := ![0,0,1]

/-- The four components of the selected physical field in each plane. -/
def netSparseRate {R : Type*} [CommRing R] (s : Fin 3) (z : Fin 4 → R) : Fin 4 → R :=
  let t := z 0; let h := z 1; let j := z 2; let k := z 3
  ![![0,3*h*k-t^2*j+j*k^2,h+2*j*k,-t^2+k^2],
    ![0,-3*h*k+j*t^2+j*k^2,h-2*j*k,-t^2-k^2],
    ![0,3*h*k+j*k^2+j*t^2,h+2*j*k,k^2+t^2]] s

/-- A first jet in the coordinates of the selected plane. -/
def netSparseJet {R : Type*} [CommRing R] (s : Fin 3) (z : Fin 4 → R) (n : Fin 4) :
    TrivSqZeroExt R R := (z n,netSparseRate s z n)

/-- Substitution intertwines the ambient and restricted first jets over every
commutative ring. In particular the substitution can be differentiated again. -/
theorem net_sparse_jet {R : Type*} [CommRing R] (s : Fin 3) (z : Fin 4 → R) :
    netJet (netSparseDir s) (netSparsePlane s z) = netSparsePlane s (netSparseJet s z) := by
  funext k; apply TrivSqZeroExt.ext <;> fin_cases s <;> fin_cases k <;>
    simp [netJet,netSparseDir,netSparsePlane,netSparseJet,netSparseRate,net_velocity_vector,
      netBendRule,netAuxRule] <;> ring

/-- The diagonal auxiliary residual chosen for each surviving bend pair. -/
def netSparsePoly : Fin 3 → MvPolynomial (Fin 9) ℂ :=
  ![netBracketResidual 0 1 4 5 6,netBracketResidual 2 0 3 2 8,netBracketResidual 1 2 0 1 7]

/-- The three quartics obtained by restricting the selected residual, divided by minus four. -/
def netSparseConstraint {R : Type*} [CommRing R] (s : Fin 3) (z : Fin 4 → R) : R :=
  let t := z 0; let h := z 1; let j := z 2; let k := z 3
  ![2*(h+j*k)^2+2*(k^2-j^2)*t^2+t^4,
    2*(h-j*k)^2+2*(j^2+k^2)*t^2-t^4,
    2*(h+j*k)^2+2*(j^2-k^2)*t^2+t^4] s

/-- The selected ambient residual restricts to the displayed quartic on each
entire plane, for every complex-algebra coefficient evaluation. -/
theorem net_sparse_restriction {R : Type*} [CommRing R] (g : ℂ →+* R) (s : Fin 3) (z : Fin 4 → R) :
    eval₂Hom g (netSparsePlane s z) (netSparsePoly s) = -4*netSparseConstraint s z := by
  fin_cases s
  · change eval₂Hom g (netSparsePlane 0 z) (netBracketResidual 0 1 4 5 6) = _
    rw [net_residual_evaluation]
    simp [netResidualValue,netSparsePlane,netSparseConstraint,netJet,net_velocity_vector,
      netBendRule,netAuxRule,op_smul_eq_smul,smul_eq_mul,pow_two] <;>
    (try simp only [net_jet_numeral_value (R:=R) 2, net_jet_numeral_rate (R:=R) 2, net_jet_numeral_value (R:=R) 3, net_jet_numeral_rate (R:=R) 3, net_jet_numeral_value (R:=R) 4, net_jet_numeral_rate (R:=R) 4, net_jet_numeral_value (R:=R) 5, net_jet_numeral_rate (R:=R) 5]) <;> ring
  · change eval₂Hom g (netSparsePlane 1 z) (netBracketResidual 2 0 3 2 8) = _
    rw [net_residual_evaluation]
    simp [netResidualValue,netSparsePlane,netSparseConstraint,netJet,net_velocity_vector,
      netBendRule,netAuxRule,op_smul_eq_smul,smul_eq_mul,pow_two] <;>
    (try simp only [net_jet_numeral_value (R:=R) 2, net_jet_numeral_rate (R:=R) 2, net_jet_numeral_value (R:=R) 3, net_jet_numeral_rate (R:=R) 3, net_jet_numeral_value (R:=R) 4, net_jet_numeral_rate (R:=R) 4, net_jet_numeral_value (R:=R) 5, net_jet_numeral_rate (R:=R) 5]) <;> ring
  · change eval₂Hom g (netSparsePlane 2 z) (netBracketResidual 1 2 0 1 7) = _
    rw [net_residual_evaluation]
    simp [netResidualValue,netSparsePlane,netSparseConstraint,netJet,net_velocity_vector,
      netBendRule,netAuxRule,op_smul_eq_smul,smul_eq_mul,pow_two] <;>
    (try simp only [net_jet_numeral_value (R:=R) 2, net_jet_numeral_rate (R:=R) 2, net_jet_numeral_value (R:=R) 3, net_jet_numeral_rate (R:=R) 3, net_jet_numeral_value (R:=R) 4, net_jet_numeral_rate (R:=R) 4, net_jet_numeral_value (R:=R) 5, net_jet_numeral_rate (R:=R) 5]) <;> ring
end
end Ericksen.OneTwist
