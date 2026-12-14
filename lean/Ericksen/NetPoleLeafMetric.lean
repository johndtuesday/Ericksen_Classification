import Ericksen.NetPoleCurvatureRows
import Ericksen.NetLapseDerivatives
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- Extend the two leaf inverse weights by a dummy unit normal. Tangential
Koszul coefficients use only the two actual leaf weights. -/
def netLeafWeight (t : V) (n i : Fin 3) : ℝ := if i=n then 1 else t i

/-- Tangential frame connection of the diagonal leaf metric. The normal index
is omitted from contractions of these coefficients. -/
def netLeafGamma (t : V) (B : Vec 6) (n i j k : Fin 3) : ℝ :=
  gamma (fun m=>(netLeafWeight t n m)⁻¹) (netBracketSlots B) i j k

/-- Koszul's expression in horizontal slots, requiring only horizontal
nondegeneracy. In particular this applies to the singular ambient pole. -/
theorem net_leaf_gamma_eq {t : V} {n : Fin 3} (nz : ∀ m,m≠n → t m≠0) (B : Vec 6)
    (i : Fin 3) {j k : Fin 3} (jn : j≠n) (kn : k≠n) :
    netLeafGamma t B n i j k=netLeg B i j k-t k/t j*netLeg B i k j := by
  have ok (m) : netLeafWeight t n m≠0 := by
    by_cases h : m=n <;> simp [netLeafWeight,h,nz]
  rw [netLeafGamma,net_inverse_gamma ok]; simp [netLeafWeight,jn,kn]

/-- Gaussian curvature in distinct leaf directions i,j. The frame curvature
uses the intrinsic two-index sum and is divided by the j-th squared length. -/
def netLeafGauss (t : V) (B : Vec 6) (D : Fin 3 → Vec 6) (n i j : Fin 3) : ℝ :=
  t j*(netLeafGamma t (D i) n j j i-netLeafGamma t (D j) n i j i+
    ∑ m,if m=n then 0 else
      netLeafGamma t B n j j m*netLeafGamma t B n i m i-
      netLeafGamma t B n i j m*netLeafGamma t B n j m i-
      coeff (netBracketSlots B) i j m*netLeafGamma t B n m j i)

/-- The intrinsic sectional curvature contains precisely the two horizontal
terms in the pencil row. This calculation is valid for either leaf signature. -/
theorem net_leaf_gauss_eq {t : V} (B : Vec 6) (D : Fin 3 → Vec 6) {i j n : Fin 3}
    (ij : i≠j) (ni : n≠i) (nj : n≠j) (nz : ∀ m,m≠n → t m≠0) :
    netLeafGauss t B D n i j =
      -(t i*(netSlope (D i) i j+(netSlope B i j)^2)+t j*(netSlope (D j) j i+(netSlope B j i)^2)) := by
  rw [netLeafGauss,net_sum_three_labels ij ni nj]
  simp only [if_neg ni.symm,if_neg nj.symm,if_pos rfl,add_zero]
  simp [net_leaf_gamma_eq nz,ni.symm,nj.symm,net_coeff_legs,netLeg,netSlope,ij,ij.symm]
  field_simp [nz i ni.symm,nz j nj.symm]; ring

/-- Covariant Hessian of the actual normal Lamé length in the leaf frame.
Its first term differentiates the varying tangential frame direction as well. -/
def netLeafHessian (L : Fin 3 → V → ℝ) (t : V) (n i j : Fin 3) (y : V) : ℝ :=
  netD L i (netD L j (netLapse L n)) y -
    ∑ m,if m=n then 0 else netLeafGamma t (netBends L y) n i j m*netD L m (netLapse L n) y

/-- The actual leaf covariant derivative of the diagonal shape endomorphism
in frame slots, including both connection terms. -/
def netLeafCodazziRate (L : Fin 3 → V → ℝ) (t : V) (n i j k : Fin 3) (y : V) : ℝ :=
  (if j=k then netD L i (netShapeRate L n j) y else 0)+
    netLeafGamma t (netBends L y) n i j k*(netShapeRate L n j y-netShapeRate L n k y)

/-- With two distinct horizontal directions, their scalar shape transport
is equivalent to equality of the two covariant derivatives for both output slots. -/
theorem net_leaf_codazzi_eq {L : Fin 3 → V → ℝ} {t : V} {n i j : Fin 3} {y : V}
    (ij : i≠j) (ni : n≠i) (nj : n≠j) (nz : ∀ m,m≠n → t m≠0)
    (hij : netD L i (netShapeRate L n j) y=netD L i (L j) y*(netShapeRate L n i y-netShapeRate L n j y))
    (hji : netD L j (netShapeRate L n i) y=netD L j (L i) y*(netShapeRate L n j y-netShapeRate L n i y)) :
    ∀ k,k≠n → netLeafCodazziRate L t n i j k y=netLeafCodazziRate L t n j i k y := by
  intro k kn
  by_cases hi : k=i
  · subst k; simp [netLeafCodazziRate,net_leaf_gamma_eq nz,netLeg,netSlope,net_log_offdiag,
      ni.symm,nj.symm,ij,ij.symm,hji]
  by_cases hj : k=j
  · subst k; simp [netLeafCodazziRate,net_leaf_gamma_eq nz,netLeg,netSlope,net_log_offdiag,
      ni.symm,nj.symm,ij,ij.symm,hij]
  simp [netLeafCodazziRate,net_leaf_gamma_eq nz,netLeg,ni.symm,nj.symm,kn,hi,hj,Ne.symm hi,Ne.symm hj,ij,ij.symm]
end
end Ericksen.OneTwist
