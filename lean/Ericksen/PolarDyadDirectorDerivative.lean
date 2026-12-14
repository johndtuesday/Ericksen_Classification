import Ericksen.PolarSignedMaterialGerm

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

/-- The derivative of the physical dyad of a signed director in an arbitrary
Cartesian direction. Both terms refer to the same local representative. -/
theorem pole_director_dyad_derivative {d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (f : BasedFrame d) (i a b : Fin 3) (v : V) :
    let p:=f.chart.base.coords
    let u:=poleDirector f i p
    let du:=fderiv ℝ (poleDirector f i) p v
    fderiv ℝ (fun x=>materialProjectorStress d (placed f.chart) i x a b) p v=du a*u b+u a*du b := by
  intro p u du
  have germ : (fun x=>materialProjectorStress d (placed f.chart) i x a b) =ᶠ[𝓝 p]
      fun x=>poleDirector f i x a*poleDirector f i x b:=(pole_director_germ pos inj f).mono fun x h=>congrArg (fun A : Mat=>A a b) (h.2 i)
  rw [germ.fderiv_eq]
  have reg:=pole_director_differentiable pos inj f i
  have comp (j):=Tilt.dir_comp (fun _=>v) _ reg j
  have prod:=Tilt.along_product (fun _=>v) (differentiableAt_pi.mp reg a) (differentiableAt_pi.mp reg b)
  rw [←comp a,←comp b] at prod
  simpa only [Tilt.dir,Compatibility.along,du,u,p,mul_comm,add_comm] using prod

/-- Contracting the derivative of a unit director's dyad against that
director recovers its signed derivative. There is no choice of sign across charts. -/
theorem pole_director_derivative_recovery {d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (f : BasedFrame d) (i a : Fin 3) (v : V) :
    let p:=f.chart.base.coords
    fderiv ℝ (poleDirector f i) p v a=∑ b,
      fderiv ℝ (fun x=>materialProjectorStress d (placed f.chart) i x a b) p v*poleDirector f i p b := by
  intro p
  let u:=poleDirector f i p
  let du:=fderiv ℝ (poleDirector f i) p v
  have orth:=pole_director_connection_skew pos inj f i i v
  change dotProduct du u+dotProduct u du=0 at orth
  rw [dotProduct_comm u du] at orth
  have cross : dotProduct du u=0:=by linarith only [orth]
  have sq : dotProduct u u=1:=by simpa only [if_pos rfl] using (pole_director_germ pos inj f).self_of_nhds.1 i i
  have entry (b) : fderiv ℝ (fun x=>materialProjectorStress d (placed f.chart) i x a b) p v=du a*u b+u a*du b:=pole_director_dyad_derivative pos inj f i a b v
  simp_rw [entry]
  change du a=∑ b,(du a*u b+u a*du b)*u b
  simp only [add_mul,mul_assoc,Finset.sum_add_distrib,←Finset.mul_sum]
  change du a=du a*dotProduct u u+u a*dotProduct du u
  rw [sq,cross,mul_one,mul_zero,add_zero]

/-- A componentwise physical stress derivative bound with nonnegative
weight gives the same scale for the signed director, with factor three. -/
theorem pole_director_rate_bound {d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (f : BasedFrame d) (i : Fin 3) (v : V) {r K : ℝ} (pr : 0≤r)
    (h : ∀ a b,r*|fderiv ℝ (fun x=>materialProjectorStress d (placed f.chart) i x a b) f.chart.base.coords v|≤K) (a : Fin 3) :
    r*|fderiv ℝ (poleDirector f i) f.chart.base.coords v a|≤3*K := by
  rw [pole_director_derivative_recovery pos inj f]
  let p:=f.chart.base.coords
  let D:=fun b=>fderiv ℝ (fun x=>materialProjectorStress d (placed f.chart) i x a b) p v
  let u:=poleDirector f i p
  have row (b) : |u b|≤1:=pole_ruler_entry_le_one (pole_director_germ pos inj f).self_of_nhds.1 i b
  calc
    r*|∑ b,D b*u b| ≤ r*∑ b,|D b*u b|:=mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) pr
    _ ≤ ∑ _ : Fin 3,K:=by
      rw [Finset.mul_sum];apply Finset.sum_le_sum;intro b _
      rw [abs_mul,←mul_assoc];exact (mul_le_of_le_one_right (mul_nonneg pr (abs_nonneg _)) (row b)).trans (h a b)
    _ = _:=by simp

end
end Ericksen.Plane.Dilation
