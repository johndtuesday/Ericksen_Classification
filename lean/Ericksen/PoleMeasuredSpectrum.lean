import Ericksen.PoleMeasuredCoframe
namespace Ericksen.OneTwist
open Matrix Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- The lowered shape entries on the developed Cartesian unit vectors. -/
def poleShapeEntry (L : Fin 3 → V → ℝ) (t : V) (n i j : Fin 3) (K : PartialHomeomorph V V)
    (k m : Fin 2) (z : V) := properShapePair L t n i j K z (basisVector k.succ) (basisVector m.succ)

/-- Spatial entries of the metric of the shifted physical pole pencil,
using the same inverse columns for every shift. -/
def poleShiftEntry (L : Fin 3 → V → ℝ) (t : V) (i j : Fin 3) (K : PartialHomeomorph V V)
    (k m : Fin 2) (z : V) (ε : ℝ) :=
  poleDyad (poleInverseRow L K i z) (poleInverseRow L K j z) (t i+ε)⁻¹ (t j+ε)⁻¹ k m

/-- First pencil variation in the chosen spatial coordinates. -/
def poleVariationEntry (L : Fin 3 → V → ℝ) (t : V) (i j : Fin 3) (K : PartialHomeomorph V V)
    (k m : Fin 2) (z : V) :=
  poleDyad (poleInverseRow L K i z) (poleInverseRow L K j z) (-(t i)⁻¹/t i) (-(t j)⁻¹/t j) k m

/-- Ordinary shift derivative at zero of each measured metric entry for
any pole and either spatial index. -/
theorem pole_variation_is_derivative (L : Fin 3 → V → ℝ) {t : V} {i j : Fin 3} (K : PartialHomeomorph V V)
    (ni : t i≠0) (nj : t j≠0) (k m : Fin 2) (z : V) :
    HasDerivAt (poleShiftEntry L t i j K k m z) (poleVariationEntry L t i j K k m z) 0 := by
  have row (s a b : ℝ) (ns : s≠0) : HasDerivAt (fun ε=>(s+ε)⁻¹*a*b) ((-s⁻¹/s)*a*b) 0 := by
    apply ((((hasDerivAt_id' (0:ℝ)).const_add s).inv (by simpa using ns)).mul_const a |>.mul_const b).congr_deriv
    simp;ring_nf;simp
  exact (row _ _ _ ni).add (row _ _ _ nj)

/-- Both tensors are read in the same principal axes using the Cartesian
inverse columns. Here the shape eigenvalues are the measured physical rates. -/
theorem pole_shape_dyad (L : Fin 3 → V → ℝ) (t : V) (n i j : Fin 3) (K : PartialHomeomorph V V)
    (z : V) (k m : Fin 2) :
    poleShapeEntry L t n i j K k m z = poleDyad (poleInverseRow L K i z) (poleInverseRow L K j z)
      (netShapeRate L n i (K.symm z)/t i) (netShapeRate L n j (K.symm z)/t j) k m := by
  dsimp [poleShapeEntry,properShapePair,poleDyad,poleInverseRow,nullInverseColumn];ring

/-- In the physical moving chart the pencil variation has fixed raised trace
and determinant, the raised shape and pencil commute, and the lowered shape
is nonsingular throughout a neighborhood of the selected nonnull point. -/
theorem pole_physical_spectrum {d t p : V} {L : Fin 3 → V → ℝ} {X : V → V} {n i j : Fin 3}
    {e f g : ℝ} {h T : ℝ → ℝ} {K : PartialHomeomorph V V} (ni : n≠i) (nj : n≠j)
    (si : t i≠0) (sj : t j≠0) (phys : properPhysicalPoleRows d L X n i j p)
    (chart : centeredPoleChart L t X n i j p e f g h T K) :
    let B:=poleShapeEntry L t n i j K
    let M:=poleVariationEntry L t i j K
    ∀ᶠ z in 𝓝 (K p),e*M 0 0 z+f*M 1 1 z= -(t i)⁻¹ + -(t j)⁻¹ ∧
      e*f*(M 0 0 z*M 1 1 z-(M 0 1 z)^2)= (-(t i)⁻¹)*(-(t j)⁻¹) ∧
      (e*B 0 0 z-f*B 1 1 z)*M 0 1 z=B 0 1 z*(e*M 0 0 z-f*M 1 1 z) ∧
      B 0 0 z*B 1 1 z-(B 0 1 z)^2≠0 := by
  intro B M
  have lim : Tendsto K.symm (𝓝 (K p)) (𝓝 p) := by
    simpa only [K.left_inv chart.2.1] using chart.2.2.2.1.continuousAt.tendsto
  filter_upwards [pole_measured_inverse_rows chart,lim.eventually phys.2.2] with z measured data
  obtain ⟨_,_,asq,bsq,cross⟩:=measured
  have sp:=pole_dyad_spectrum _ _ si sj asq bsq cross (netShapeRate L n i (K.symm z))
    (netShapeRate L n j (K.symm z)) (-(t i)⁻¹) (-(t j)⁻¹)
  have live:=mul_ne_zero (data.2.2.2.1 n i ni) (data.2.2.2.1 n j nj)
  dsimp only [B,M,poleVariationEntry]
  simp only [pole_shape_dyad]
  exact ⟨sp.1,sp.2.1,sp.2.2.1,right_ne_zero_of_mul (sp.2.2.2.trans_ne live)⟩

end
end Ericksen.OneTwist
