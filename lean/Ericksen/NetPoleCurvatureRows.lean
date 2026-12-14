import Ericksen.PhysicalInversePencil
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- A sum over the three physical labels in any specified order. -/
theorem net_sum_three_labels {i j n : Fin 3} (ij : i≠j) (ni : n≠i) (nj : n≠j) (f : Fin 3 → ℝ) :
    ∑ m,f m=f i+f j+f n := by
  fin_cases i <;> fin_cases j <;> fin_cases n <;> simp_all [Fin.sum_univ_three] <;> ring

/-- The sectional curvature row of the inverse pencil in logarithmic length
rates. Its coefficients make sense even when a weight is zero. -/
theorem net_pencil_section (t : V) (B : Vec 6) (D : Fin 3 → Vec 6) {i j n : Fin 3}
    (ij : i≠j) (ni : n≠i) (nj : n≠j) :
    netPencilRow t B D i j j i =
      -(t i*(netSlope (D i) i j+(netSlope B i j)^2)+t j*(netSlope (D j) j i+(netSlope B j i)^2)+
        t n*netSlope B n i*netSlope B n j) := by
  simp [netPencilRow,net_sum_three_labels ij ni nj,netRaisedGamma,netRaisedProduct,net_coeff_legs,
    netLeg,netSlope,ij,ij.symm,ni,ni.symm,nj,nj.symm]
  ring

/-- The mixed curvature row contains one inverse weight times the
Darboux compatibility relation on three distinct logarithmic lengths. -/
theorem net_pencil_mixed (t : V) (B : Vec 6) (D : Fin 3 → Vec 6) {i j k : Fin 3}
    (ij : i≠j) (ki : k≠i) (kj : k≠j) :
    netPencilRow t B D i j k j =
      t k*(netSlope (D i) k j+netSlope B i j*(netSlope B k j-netSlope B k i)) := by
  simp [netPencilRow,net_sum_three_labels ij ki kj,netRaisedGamma,netRaisedProduct,net_coeff_legs,
    netLeg,netSlope,ij,ij.symm,ki,ki.symm,kj,kj.symm]
  ring

/-- Both flat-ruler equations in a form that remains valid at a pole:
the sectional equation is linear in the inverse weights, and the mixed
equation already follows from the first ruler. -/
theorem physical_net_darboux {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (net : physicalPrincipalNet f F J L) :
    ∀ᶠ y in 𝓝 F.base.coords,
      let B:=netBends L y
      let D:=fun n m=>netD L n (fun z=>netBends L z m) y
      ∀ i j k : Fin 3,i≠j → k≠i → k≠j →
        netSlope (D i) k j = netSlope B i j*(netSlope B k i-netSlope B k j) ∧
        ∀ a b : ℝ, let t:=fun n=>a+b*d n
          t i*(netSlope (D i) i j+(netSlope B i j)^2)+t j*(netSlope (D j) j i+(netSlope B j i)^2)+
            t k*netSlope B k i*netSlope B k j=0 := by
  filter_upwards [physical_pencil_rows pos net] with y flat
  intro B D i j k ij ki kj
  have mixed := flat 1 0 i j k j
  rw [net_pencil_mixed _ _ _ ij ki kj] at mixed
  refine ⟨by dsimp only [B,D]; linear_combination mixed,?_⟩
  intro a b t
  have h := flat a b i j j i
  rw [net_pencil_section _ _ _ ij ki kj] at h
  exact neg_eq_zero.mp h
end
end Ericksen.OneTwist
