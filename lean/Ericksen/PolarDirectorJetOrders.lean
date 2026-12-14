import Ericksen.PolarAxialRemainder

namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Topology Local Cartesian Phase Frame Matrix CylinderModes
variable {T : Type*} {r : T → ℝ} {x : T → V} {p : ℕ} {F : T → V → ℝ}

/-- A fixed spectral coefficient preserves the order of a family of marked germs. -/
theorem pole_order_scale (h : PoleJetOrder r x p F) (c : ℝ) :
    PoleJetOrder r x p (fun t y => c*F t y) := by
  simpa only [Nat.zero_add] using pole_order_mul
    (pole_order_coeff r x (fun _ => c) (abs_nonneg c) (fun _ => le_rfl)) h

/-- Every director component has a bounded scaled two-jet. The horizontal
components of the aligned label and the axial components of transverse labels
have a two-jet of order one. The index set may be a full unwrapped subcap. -/
def PoleDirectorOrders {T : Type*} {d : V} (f : T → BasedFrame d) (r : T → ℝ) (i : Fin 3) : Prop :=
  (∀ j a, PoleJetOrder r (fun t => (f t).chart.base.coords) 0 (fun t y => poleDirector (f t) j y a)) ∧
  (∀ a : Fin 2, PoleJetOrder r (fun t => (f t).chart.base.coords) 1 (fun t y => poleDirector (f t) i y a.castSucc)) ∧
  ∀ j, j≠i → PoleJetOrder r (fun t => (f t).chart.base.coords) 1 (fun t y => poleDirector (f t) j y 2)

/-- At a fixed simple positive spectrum, mixed residual entries and their first
two scaled derivatives vanish to order one. Both off-diagonal blocks are covered. -/
theorem pole_mixed_jet_orders {d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {f : T → BasedFrame d} {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (h : PoleDirectorOrders f r i) (a : Fin 2) :
    PoleJetOrder r (fun t => (f t).chart.base.coords) 1 (fun t y => poleAngleRemainder (f t) i j k y a.castSucc 2) ∧
    PoleJetOrder r (fun t => (f t).chart.base.coords) 1 (fun t y => poleAngleRemainder (f t) i j k y 2 a.castSucc) := by
  have v := pole_order_add (pole_order_scale (pole_order_mul (h.2.1 a) (h.1 i 2)) ((d i)⁻¹-(d k)⁻¹))
    (pole_order_scale (pole_order_mul (h.1 j a.castSucc) (h.2.2 j ij.symm)) ((d j)⁻¹-(d k)⁻¹))
  constructor
  · exact pole_order_congr v fun t => (pole_mixed_residual_germ pos inj (f t) i j k ij ik jk a).mono fun y e => e.1.symm
  · exact pole_order_congr v fun t => (pole_mixed_residual_germ pos inj (f t) i j k ij ik jk a).mono fun y e => e.2.symm

/-- The axial residual and its scaled derivatives through second order retain
two factors of the radius. -/
theorem pole_axial_jet_order {d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {f : T → BasedFrame d} {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (h : PoleDirectorOrders f r i) :
    PoleJetOrder r (fun t => (f t).chart.base.coords) 2 (fun t y => poleAngleRemainder (f t) i j k y 2 2) := by
  have v := pole_order_add (pole_order_scale (pole_order_mul (h.2.2 j ij.symm) (h.2.2 j ij.symm)) ((d j)⁻¹-(d i)⁻¹))
    (pole_order_scale (pole_order_mul (h.2.2 k ik.symm) (h.2.2 k ik.symm)) ((d k)⁻¹-(d i)⁻¹))
  apply pole_order_congr v; intro t
  filter_upwards [pole_axial_residual_germ pos inj (f t) i j k ij ik jk] with y eq
  simpa only [pow_two] using eq.symm

/-- Horizontal stress errors, including their two scaled derivatives, are
quadratic. The lower bound on the horizontal projection is used when
differentiating its normalized dyad. -/
theorem pole_horizontal_jet_order {d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {f : T → BasedFrame d} {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (h : PoleDirectorOrders f r i) (floor : ∀ t, 1/2 ≤ horizontalLengthSq (poleDirector (f t) j (f t).chart.base.coords))
    (a b : Fin 2) :
    PoleJetOrder r (fun t => (f t).chart.base.coords) 2 (fun t y => poleAngleRemainder (f t) i j k y a.castSucc b.castSucc) := by
  let H := fun t y => horizontalLengthSq (poleDirector (f t) j y)
  have den : PoleJetOrder r (fun t => (f t).chart.base.coords) 0 H := by
    simpa only [H,horizontalLengthSq,pow_two] using pole_order_add
      (pole_order_mul (h.1 j 0) (h.1 j 0)) (pole_order_mul (h.1 j 1) (h.1 j 1))
  have tilts := pole_order_mul (h.2.1 a) (h.2.1 b)
  have sq := pole_order_mul (h.2.2 j ij.symm) (h.2.2 j ij.symm)
  have dy := pole_order_mul (h.1 j a.castSucc) (h.1 j b.castSucc)
  have v := pole_order_add (pole_order_scale tilts ((d i)⁻¹-(d k)⁻¹))
    (pole_order_scale (pole_order_div (pole_order_mul sq dy) den floor) (-((d j)⁻¹-(d k)⁻¹)))
  apply pole_order_congr v
  intro t
  have nz : 0 < H t (f t).chart.base.coords := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (floor t)
  have reg := pole_director_two pos inj (f t) j
  have ct : ContinuousAt (H t) (f t).chart.base.coords :=
    (((contDiffAt_pi.mp reg 0).pow 2).add ((contDiffAt_pi.mp reg 1).pow 2)).continuousAt
  filter_upwards [ct.eventually (lt_mem_nhds nz),pole_horizontal_remainder_entry (f t) pos inj i j k ij ik jk] with y hy eq
  rw [eq hy a b]; dsimp only [H]; ring

end
end Ericksen.Plane.Dilation
