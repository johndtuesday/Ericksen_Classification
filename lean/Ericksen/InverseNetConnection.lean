import Ericksen.NetLogCommutators
import Ericksen.OrthogonalNetFlatness
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- The six off-diagonal logarithmic length rates, with zero assigned to the diagonal. -/
def netSlope (B : Vec 6) (i j : Fin 3) : ℝ := if i=j then 0 else netLogRows B i j

/-- A single orthogonal-frame connection entry before metric skew-symmetrization. -/
def netLeg (B : Vec 6) (i j k : Fin 3) : ℝ := if k=i then netSlope B j i else 0

/-- In an orthogonal net the bracket of two distinct directions has only
those two components. The formula also vanishes for equal directions. -/
theorem net_coeff_legs (B : Vec 6) (i j k : Fin 3) :
    coeff (netBracketSlots B) i j k=netLeg B i j k-netLeg B j i k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [coeff,netBracketSlots,idx,finProdFinEquiv,netLeg,netSlope,netLogRows]

/-- The Koszul coefficients for any nondegenerate real diagonal reweighting
of the orthogonal net, including indefinite signatures. -/
theorem net_inverse_gamma {t : V} (nz : ∀ i,t i≠0) (B : Vec 6) (i j k : Fin 3) :
    gamma (fun m => (t m)⁻¹) (netBracketSlots B) i j k =
      netLeg B i j k - t k/t j * netLeg B i k j := by
  rw [gamma]
  simp only [net_coeff_legs,smul_eq_mul]
  unfold netLeg netSlope
  split_ifs with h <;> subst_vars <;> simp_all <;> field_simp [nz] <;> ring

/-- Raising the input slot of a connection coefficient removes every denominator. -/
def netRaisedGamma (t : V) (B : Vec 6) (i j k : Fin 3) : ℝ :=
  t j * netLeg B i j k - t k * netLeg B i k j

/-- The polynomial extension of the raised connection agrees with the ordinary
coefficient whenever all three inverse weights are nonzero. -/
theorem net_raised_gamma_eq {t : V} (nz : ∀ i,t i≠0) (B : Vec 6) (i j k : Fin 3) :
    t j*gamma (fun m => (t m)⁻¹) (netBracketSlots B) i j k = netRaisedGamma t B i j k := by
  rw [net_inverse_gamma nz]; unfold netRaisedGamma; field_simp [nz]; ring

/-- For distinct curvature directions, raising one slot of the product of
connection coefficients leaves three terms linear in the inverse weights. -/
def netRaisedProduct (t : V) (B : Vec 6) (i j k l m : Fin 3) : ℝ :=
  t k*netLeg B j k m*netLeg B i m l - t m*netLeg B j m k*netLeg B i m l +
    t l*netLeg B j m k*netLeg B i l m

/-- The potentially nonlinear product contains simultaneous factors supported
at m=i and m=j. It therefore disappears for i≠j. -/
theorem net_raised_product_eq {t : V} (nz : ∀ m,t m≠0) (B : Vec 6) {i j : Fin 3}
    (ne : i≠j) (k l m : Fin 3) :
    t k*(gamma (fun q => (t q)⁻¹) (netBracketSlots B) j k m *
      gamma (fun q => (t q)⁻¹) (netBracketSlots B) i m l) = netRaisedProduct t B i j k l m := by
  simp only [net_inverse_gamma nz,netRaisedProduct]
  by_cases h : m=j
  · have z : netLeg B i l m=0 := if_neg (h ▸ Ne.symm ne)
    rw [z]; field_simp [nz]; ring
  · have z : netLeg B j k m=0 := if_neg h
    rw [z]; field_simp [nz]; ring
end
end Ericksen.OneTwist
