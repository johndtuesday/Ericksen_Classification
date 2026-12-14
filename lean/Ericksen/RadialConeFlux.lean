import Ericksen.InverseRadialTransport

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes
open scoped ContDiff

/-- Normal-frame derivative of a radial-angular stress entry along its great circle. -/
theorem mixed_radial_angular_derivative (T : V → Mat) (p : V) (r : ℝ) (E : Mat) (a : Fin 2)
    (reg : ∀ i j,DifferentiableAt ℝ (fun z=>T z i j) (p+r • E 0)) :
    deriv (fun t=>circleGram T p r E a t 0 a.succ) 0=
    r*readTensor (tensorDirection T (p+r • E 0) (E a.succ)) (E 0) (E a.succ)+
    readTensor (T (p+r • E 0)) (E a.succ) (E a.succ)-readTensor (T (p+r • E 0)) (E 0) (E 0) := by
  let N:=fun t : ℝ=>Real.cos t • E 0+Real.sin t • E a.succ
  have ns : HasDerivAt N (E a.succ) 0 := by simpa [N] using
    (((Real.hasDerivAt_cos 0).smul_const (E 0)).add ((Real.hasDerivAt_sin 0).smul_const (E a.succ)))
  have h:=curve_tensor_derivative (T:=T) (by simpa [coneCircle] using reg)
    (cone_circle_velocity p r E a.succ) ns (circle_parallel_velocity E a.succ a.succ)
  simp only [circleGram,conjugate_reading]
  have h' := h.deriv
  change deriv (fun t=>readTensor (T (coneCircle p r E a.succ t)) (N t) (circleParallel E a.succ a.succ t)) 0=_ at h' ⊢
  rw [h'];simp [N,coneCircle,circleParallel,readTensor,tensorDirection,Finset.mul_sum,sub_eq_add_neg]
  congr 2;congr 1;ext i;congr 1;ext j;ring

/-- For degree-zero Cartesian stress the radial work plus its trace equals
three times the radial entry plus the spherical divergence of the mixed row. -/
theorem radial_cone_flux (T : V → Mat) (p : V) (r : ℝ) (E : Mat) (ort : E.transpose*E=1)
    (reg : ∀ i j,DifferentiableAt ℝ (fun z=>T z i j) (p+r • E 0))
    (rad : tensorDirection T (p+r • E 0) (E 0)=0) :
    dot (divergence T (p+r • E 0)) (r • E 0)+(T (p+r • E 0)).trace=
      3*sphereGram T p r E 0 0+∑ i : Fin 2,deriv (fun t=>circleGram T p r E i t 0 i.succ) 0 := by
  let x:=p+r • E 0
  have cor:=frame_divergence T x (E 0) E ort
  rw [Fin.sum_univ_three,rad,show readTensor 0 (E 0) (E 0)=0 by simp [readTensor]] at cor
  have tr : (BlockStress.conjugate E (T x)).trace=(T x).trace:=OrbitPair.trace_orthogonal E (T x) ort
  change dotProduct (divergence T x) (r • E 0)+_=_
  rw [dotProduct_smul,dotProduct_comm (divergence T x)]
  change r*dot (E 0) (divergence T x)+(T x).trace=_
  rw [←cor,Fin.sum_univ_two,mixed_radial_angular_derivative T p r E 0 reg,mixed_radial_angular_derivative T p r E 1 reg]
  simp only [mixed_radial_angular_derivative T p r E _ reg,sphereGram,conjugate_reading,Fin.succ_zero_eq_one,Fin.succ_one_eq_two]
  change _+ (T x).trace = _
  rw [←tr]
  simp only [Matrix.trace,Fin.sum_univ_three,Matrix.diag_apply,conjugate_reading]
  dsimp only [x]
  ring

/-- Material expression for the inverse spherical Poisson constant. It uses
the radial row of the moving adjugate in both angular directions. -/
def inverseConeFlux (T : V → Mat) (p : V) (r : ℝ) (E : Mat) : ℝ :=
  6*(sphereGram T p r E).adjugate 0 0+
    2*∑ i : Fin 2,deriv (fun t=>(circleGram T p r E i t).adjugate 0 i.succ) 0

/-- The adjugate cone flux is twice the Cartesian radial work plus twice
the second trace. All differentiated stresses are those of the given tensor. -/
theorem inverse_cone_flux_value (T : V → Mat) (p : V) (r : ℝ) (E : Mat) (ort : E.transpose*E=1)
    (reg : ∀ i j,DifferentiableAt ℝ (fun z=>T z i j) (p+r • E 0))
    (rad : tensorDirection T (p+r • E 0) (E 0)=0) :
    inverseConeFlux T p r E=2*(dot (divergence (fun z=>(T z).adjugate) (p+r • E 0)) (r • E 0)+
      (T (p+r • E 0)).adjugate.trace) := by
  let x:=p+r • E 0
  have df : DifferentiableAt ℝ T x:=differentiableAt_pi.mpr fun i=>differentiableAt_pi.mpr (reg i)
  have h:=radial_cone_flux (fun z=>(T z).adjugate) p r E ort
    (fun i j=>(jet_stress_analytic true i j _).differentiableAt.comp _ df) (adjugate_radial_degree_zero T x _ reg rad)
  rw [h]
  simp only [inverseConeFlux,sphereGram,←BlockStress.adjugate_conj _ _ ort,circle_gram_adjugate _ _ _ _ _ _ ort]
  ring

end
end Ericksen.Plane.Dilation
