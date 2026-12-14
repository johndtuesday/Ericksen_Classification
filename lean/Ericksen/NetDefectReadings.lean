import Ericksen.NetAmbientJets
namespace Ericksen.OneTwist
open Set Filter Topology Matrix MvPolynomial Ericksen.Local Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

set_option maxHeartbeats 3000000

/-- The value part of a numeral in a first jet is that numeral. -/
theorem net_jet_numeral_value {R : Type*} [CommRing R] (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : TrivSqZeroExt R R).fst = (OfNat.ofNat n : R) := TrivSqZeroExt.fst_natCast n

/-- The derivative part of a constant numeral in a first jet vanishes. -/
theorem net_jet_numeral_rate {R : Type*} [CommRing R] (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : TrivSqZeroExt R R).snd = 0 := TrivSqZeroExt.snd_natCast n

/-- The two blocks of the net velocity, displayed as a single indexed vector.
This identity exposes each finite slot when evaluating jets over any ring. -/
theorem net_velocity_vector {R : Type*} [CommRing R] (x : Fin 9 → R) (i : Fin 3) :
    netVelocity x i =
      let f := netBendRule (fun k => x (Fin.castAdd 3 k)) (fun k => x (Fin.natAdd 6 k))
      let g := netAuxRule (fun k => x (Fin.castAdd 3 k)) (fun k => x (Fin.natAdd 6 k))
      ![f 0 i,f 1 i,f 2 i,f 3 i,f 4 i,f 5 i,g 0 i,g 1 i,g 2 i] := by
  funext k; fin_cases k <;> rfl

/-- Coordinates on the linear subspace X=Y=Z=0, before selecting a vanishing pair. -/
def netDefectPoint {R : Type*} [CommRing R] (p r v a b c : R) : Fin 9 → R := ![p,r,-p,-v,-r,v,a,b,c]

/-- The three ambient cubic derivatives and the three diagonal auxiliary
bracket residuals, restricted to the defect subspace in this order. -/
def netDefectReadings {R : Type*} [CommRing R] (p r v a b c : R) : Fin 6 → R :=
  ![2*a*c - 6*a*p*v - b*p^2 - b*r^2 - 6*c*r*v - 3*p^3*r + 21*p*r*v^2,
    2*a*b + 6*a*p*r - c*p^2 + c*v^2 + 3*p^3*v + 3*p*r^2*v,
    a*r^2 + a*v^2 + 2*b*c - 3*p^2*r*v - 3*r^3*v,
    -2*(4*a^2 - 12*a*r*v + 2*b*p*r + 2*c*p*v + 2*p^4 + 3*p^2*r^2 - 3*p^2*v^2 + 11*r^2*v^2),
    -2*(2*a*r*v + 4*b^2 + 12*b*p*r - 2*c*p*v + 11*p^2*r^2 + 3*p^2*v^2 - 3*r^2*v^2 + 2*v^4),
    -2*(2*a*r*v + 2*b*p*r + 4*c^2 - 12*c*p*v + 3*p^2*r^2 + 11*p^2*v^2 - 2*r^4 - 3*r^2*v^2)]

/-- Direct ambient differentiation gives the three cubic readings on the
whole zero-defect subspace. The parameters may be complex. -/
theorem net_defect_cubic_readings {R : Type*} [CommRing R] (p r v a b c : R) (i : Fin 3) :
    (netConeCubic (netJet i (netDefectPoint p r v a b c))).snd =
      netDefectReadings p r v a b c (Fin.castAdd 3 i) := by
  fin_cases i <;>
    simp [netConeCubic,netJet,net_velocity_vector,netBendRule,netAuxRule,netDefectPoint,netDefectReadings,
      net_jet_numeral_value,net_jet_numeral_rate,op_smul_eq_smul,smul_eq_mul,pow_two] <;> simp only [net_jet_numeral_value (R:=R) 2,net_jet_numeral_rate (R:=R) 2,net_jet_numeral_value (R:=R) 3,net_jet_numeral_rate (R:=R) 3,net_jet_numeral_value (R:=R) 4,net_jet_numeral_rate (R:=R) 4,net_jet_numeral_value (R:=R) 5,net_jet_numeral_rate (R:=R) 5] <;> ring

/-- The three auxiliary residuals on X=Y=Z=0. Their Lie derivatives use the
ambient velocities, including directions transverse to the subspace. -/
theorem net_defect_bracket_readings {R : Type*} [CommRing R] (p r v a b c : R) :
    let x := netDefectPoint p r v a b c
    let h := netDefectReadings p r v a b c
    netResidualValue x 0 1 4 5 6 = h 3 ∧ netResidualValue x 1 2 0 1 7 = h 4 ∧
      netResidualValue x 2 0 3 2 8 = h 5 := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  all_goals
    simp [netResidualValue,netJet,net_velocity_vector,netBendRule,netAuxRule,netDefectPoint,netDefectReadings,
      net_jet_numeral_value,net_jet_numeral_rate,op_smul_eq_smul,smul_eq_mul,pow_two] <;> simp only [net_jet_numeral_value (R:=R) 2,net_jet_numeral_rate (R:=R) 2,net_jet_numeral_value (R:=R) 3,net_jet_numeral_rate (R:=R) 3,net_jet_numeral_value (R:=R) 4,net_jet_numeral_rate (R:=R) 4,net_jet_numeral_value (R:=R) 5,net_jet_numeral_rate (R:=R) 5] <;> ring
end
end Ericksen.OneTwist
