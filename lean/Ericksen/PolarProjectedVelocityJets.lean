import Ericksen.PolarLineJetScales

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

open Asymptotics

/-- Applying a matrix with bounded rescaled derivatives to a small vector
preserves linear smallness and bounded physical derivatives. -/
theorem pole_matrix_small_jet {I : Type*} {r : I→ℝ} (P : Fin 3→I→ℝ→ℝ) (v : Fin 3→I→ℝ→ℝ)
    (raw : ∀ j,PoleLineJet r 1 (P j)) (small : ∀ j,PoleLineJet r r (v j)) :
    PoleLineJet r r (fun z t=>∑ j,P j z t*v j z t) := by
  have sum:=pole_line_jet_sum Finset.univ (fun j=>P j*v j) (fun j _=>pole_line_jet_mul_small (raw j) (small j))
  simpa only [Finset.sum_apply,Pi.mul_apply] using sum

/-- At a spectrally separated complementary line the projected velocity
has bounded first derivative. The denominator and both raw stresses
can vary at inverse-radius speed. -/
theorem pole_complement_velocity_jet {I : Type*} {r : I→ℝ}
    {P l : Fin 3→I→ℝ→ℝ} {Q R b : I→ℝ→ℝ} (d : ℝ)
    (raw : ∀ j,PoleLineJet r 1 (P j)) (small : ∀ j,PoleLineJet r r (l j))
    (energy : PoleLineJet r 1 Q) (ratio : PoleLineJet r 1 R) {δ : ℝ}
    (pd : 0<δ) (gap : ∀ z,δ≤|d-R z 0|)
    (law : ∀ z,b z =ᶠ[𝓝 0] fun t=>(d-R z t)⁻¹*(Q z t*(∑ j,P j z t*l j z t))) :
    PoleLineJet r r b := by
  have sep:=pole_line_jet_add (pole_line_jet_const r d) (pole_line_jet_neg ratio)
  have inv:=pole_line_jet_inv sep pd (fun z=>by simpa only [Pi.add_apply,Pi.neg_apply,←sub_eq_add_neg] using gap z)
  have h:=pole_line_jet_mul_small inv (pole_line_jet_mul_small energy (pole_matrix_small_jet P l raw small))
  exact pole_line_jet_congr h fun z=>by simpa only [Pi.inv_apply,Pi.add_apply,Pi.neg_apply,Pi.mul_apply,←sub_eq_add_neg] using (law z).symm

/-- Completeness reconstructs a bounded-derivative selected velocity
component from the original velocity and the two small complementary projections. -/
theorem pole_selected_velocity_jet {I : Type*} {r : I→ℝ} (rad : ∀ z,r z∈Ioc (0:ℝ) 1)
    (i : Fin 3) {v : I→ℝ→ℝ} (p : Fin 3→I→ℝ→ℝ) (vel : PoleLineJet 1 1 v)
    (rest : ∀ j,j≠i → PoleLineJet r r (p j))
    (law : ∀ z,(fun t=>∑ j,p j z t) =ᶠ[𝓝 0] v z) : PoleLineJet 1 1 (p i) := by
  let s:=Finset.univ.erase i
  have h:=pole_line_jet_sum s p (fun j hj=>pole_small_to_regular rad (rest j (Finset.ne_of_mem_erase hj)))
  apply pole_line_jet_congr (pole_line_jet_add vel (pole_line_jet_neg h));intro z
  filter_upwards [law z] with t eq
  have total:=Finset.sum_erase_add Finset.univ (fun j=>p j z t) (Finset.mem_univ i)
  change ∑ j,p j z t=v z t at eq
  simp only [Pi.add_apply,Pi.neg_apply,Finset.sum_apply]
  dsimp only at total;rw [eq] at total;dsimp only [s];linarith only [total]

/-- If the selected projected velocity has positive uniform pairing
with its anchor, its dyadic reconstruction preserves the ordinary
first derivative bound. -/
theorem pole_selected_stress_jet {I : Type*} {v p : Fin 3→I→ℝ→ℝ} {T : I→ℝ→ℝ}
    (vel : ∀ a,PoleLineJet 1 1 (v a)) (proj : ∀ a,PoleLineJet 1 1 (p a))
    (a b : Fin 3) {c : ℝ} (pc : 0<c) (sep : ∀ z,c≤|∑ j,v j z 0*p j z 0|)
    (law : ∀ z,T z =ᶠ[𝓝 0] fun t=>p a z t*p b z t*(∑ j,v j z t*p j z t)⁻¹) :
    PoleLineJet 1 1 T := by
  have den:=pole_line_jet_sum Finset.univ (fun j=>v j*p j) (fun j _=>pole_line_jet_mul_unit (vel j) (proj j))
  have inv:=pole_line_jet_inv den pc fun z=>by simpa only [Finset.sum_apply,Pi.mul_apply] using sep z
  apply pole_line_jet_congr (pole_line_jet_mul_unit (pole_line_jet_mul_unit (proj a) (proj b)) inv)
  intro z;simpa only [Finset.sum_apply,Pi.mul_apply,Pi.inv_apply] using (law z).symm

end
end Ericksen.Plane.Dilation
