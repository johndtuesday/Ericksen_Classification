import Ericksen.InverseNetConnection
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- The raised curvature extended polynomially to all inverse weights,
including the poles where the three-dimensional metric itself is singular. -/
def netPencilRow (t : V) (B : Vec 6) (D : Fin 3 → Vec 6) (i j k l : Fin 3) : ℝ :=
  netRaisedGamma t (D i) j k l-netRaisedGamma t (D j) i k l+
    ∑ m,(netRaisedProduct t B i j k l m-netRaisedProduct t B j i k l m-
      coeff (netBracketSlots B) i j m*netRaisedGamma t B m k l)

/-- At a nondegenerate parameter the polynomial row is the actual mixed
curvature component multiplied by the inverse metric weight of its input. -/
theorem net_pencil_row_eq {t : V} (nz : ∀ m,t m≠0) (B : Vec 6) (D : Fin 3 → Vec 6) (i j k l : Fin 3) :
    t k*netCurvature (fun m => (t m)⁻¹) B D i j k l=netPencilRow t B D i j k l := by
  by_cases ne : i=j
  · subst j; simp [netCurvature,netPencilRow,net_coeff_legs]
  · simp only [netCurvature,netPencilRow,mul_add,Finset.mul_sum,mul_sub,net_raised_gamma_eq nz,
      net_raised_product_eq nz B ne,net_raised_product_eq nz B (Ne.symm ne)]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    rw [mul_left_comm,net_raised_gamma_eq nz]

/-- Each of the full 81 raised curvature components is linear in the inverse
weights. This polynomial identity permits zero weights. -/
theorem net_pencil_row_linear (s t : V) (a b : ℝ) (B : Vec 6) (D : Fin 3 → Vec 6) (i j k l : Fin 3) :
    netPencilRow (fun m => a*s m+b*t m) B D i j k l =
      a*netPencilRow s B D i j k l+b*netPencilRow t B D i j k l := by
  simp only [netPencilRow,netRaisedGamma,netRaisedProduct,Fin.sum_univ_three]
  ring

/-- The actual bend jets of the two flat physical rulers annihilate every
row of the extended pencil on one neighborhood, simultaneously in a,b.
No simplicity or ordering is needed for this part. -/
theorem physical_pencil_rows {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (net : physicalPrincipalNet f F J L) :
    ∀ᶠ y in 𝓝 F.base.coords,∀ a b : ℝ,∀ i j k l,
      netPencilRow (fun n => a+b*d n) (netBends L y)
        (fun n m => netD L n (fun z=>netBends L z m) y) i j k l=0 := by
  filter_upwards [physical_net_flatness pos net] with y flat
  intro a b i j k l
  obtain ⟨hg,hh⟩ := flat i j k l
  let B := netBends L y
  let D := fun n m => netD L n (fun z=>netBends L z m) y
  have g := net_pencil_row_eq (t:=fun _=>1) (fun _=>one_ne_zero) B D i j k l
  have h := net_pencil_row_eq (t:=d) (fun i=>(pos i).ne') B D i j k l
  have lin := net_pencil_row_linear (fun _=>1) d a b B D i j k l
  simpa only [mul_one,←g,←h,inv_one,hg,hh,mul_zero,add_zero,B,D] using lin

/-- Every nondegenerate inverse-metric pencil member of a physical chart
is flat, including mixed signatures. This concludes the archived Stage 18 obligation. -/
theorem physical_inverse_net_pencil {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (net : physicalPrincipalNet f F J L) :
    ∀ᶠ y in 𝓝 F.base.coords,∀ a b : ℝ,(∀ k,a+b*d k≠0) → ∀ i j k l,
      netCurvature (fun n=>(a+b*d n)⁻¹) (netBends L y)
        (fun n m=>netD L n (fun z=>netBends L z m) y) i j k l=0 := by
  filter_upwards [physical_pencil_rows pos net] with y h
  intro a b nz i j k l
  exact (mul_eq_zero.mp ((net_pencil_row_eq nz _ _ i j k l).trans (h a b i j k l))).resolve_left (nz k)
end
end Ericksen.OneTwist
