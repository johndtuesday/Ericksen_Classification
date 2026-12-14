import Ericksen.PolarPhysicalJetTransfer
namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Topology Local Cartesian Phase Frame Matrix

/-- Orthogonality and the aligned director's unit length eliminate the axial
component of a transverse director without any division or orientation convention. -/
theorem pole_transverse_axial_polynomial {d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (f : BasedFrame d) {i j : Fin 3} (ne : j≠i) :
    ∀ᶠ y in 𝓝 f.chart.base.coords,
      let A := poleDirector f i y
      let B := poleDirector f j y
      B 2 = (A 0*A 0+A 1*A 1)*B 2 - (A 0*B 0+A 1*B 1)*A 2 := by
  filter_upwards [pole_director_germ pos inj f] with y g A B
  have u : A 0*A 0+A 1*A 1+A 2*A 2=1 := by simpa [Fin.sum_univ_three,dotProduct,A] using g.1 i i
  have o : A 0*B 0+A 1*B 1+A 2*B 2=0 := by simpa [Fin.sum_univ_three,dotProduct,A,B,ne.symm] using g.1 i j
  linear_combination -(B 2)*u+(A 2)*o

/-- The raw bounds for all directors and the sharper bounds for the two aligned
horizontal components imply all transverse axial two-jet bounds automatically. -/
theorem pole_director_orders_of_aligned {T : Type*} {d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {f : T → BasedFrame d} {r : T → ℝ} {i : Fin 3}
    (raw : ∀ j a, PoleJetOrder r (fun t => (f t).chart.base.coords) 0 (fun t y => poleDirector (f t) j y a))
    (tilt : ∀ a : Fin 2, PoleJetOrder r (fun t => (f t).chart.base.coords) 1 (fun t y => poleDirector (f t) i y a.castSucc)) :
    PoleDirectorOrders f r i := by
  refine ⟨raw,tilt,?_⟩
  intro j ne
  have length := pole_order_add (pole_order_mul (tilt 0) (raw i 0)) (pole_order_mul (tilt 1) (raw i 1))
  have dot := pole_order_add (pole_order_mul (tilt 0) (raw j 0)) (pole_order_mul (tilt 1) (raw j 1))
  have h := pole_order_add (pole_order_mul length (raw j 2)) (pole_order_scale (pole_order_mul dot (raw i 2)) (-1))
  apply pole_order_congr h
  intro t; filter_upwards [pole_transverse_axial_polynomial pos inj (f t) ne] with y he
  simpa only [neg_one_mul,sub_eq_add_neg] using he.symm

end
end Ericksen.Plane.Dilation
