import Ericksen.PolarDirectorGradientBounds

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

/-- A covector with bounded Cartesian entries tested on an entrywise unit vector. -/
theorem pole_dot_component_bound (u v : V) {K : ℝ} (h : ∀ j,|u j|≤1) (k : ∀ j,|v j|≤K) :
    |dot u v|≤3*K := by
  calc
    _ ≤ ∑ j,|u j*v j|:=Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 3,K:=Finset.sum_le_sum fun j _=>by
      rw [abs_mul];exact (mul_le_mul_of_nonneg_right (h j) (abs_nonneg _)).trans (by simpa using k j)
    _ = _:=by simp

/-- Bounded motion of the selected director in any physical principal direction. -/
theorem pole_derivative_of_selected {d} {f : BasedFrame d} {i r K} (D : PoleDirectorDerivativeData f i r K) (j a : Fin 3) :
    let p:=f.chart.base.coords
    |fderiv ℝ (poleDirector f i) p (poleDirector f j p) a|≤3*K := by
  intro p
  let u:=poleDirector f j p
  rw [←mat_action]
  change |dotProduct (jac (poleDirector f i) p a) u|≤_
  rw [dotProduct_comm];exact pole_dot_component_bound _ _ (D.unit j) (fun b=>D.selected b a)

/-- In the selected direction the horizontal coefficients of the directional
derivative cost one radius, cancelling the raw inverse-radius derivative. -/
theorem pole_derivative_along_selected {d} {f : BasedFrame d} {i r K} (pK : 0≤K) (D : PoleDirectorDerivativeData f i r K)
    (j a : Fin 3) :
    let p:=f.chart.base.coords
    |fderiv ℝ (poleDirector f j) p (poleDirector f i p) a|≤2*K^2+K := by
  intro p
  let u:=poleDirector f i p
  let b:=jac (poleDirector f j) p a
  have hor (k : Fin 2) : |u k.castSucc*b k.castSucc|≤K*K:=by
    rw [abs_mul]
    calc
      _ ≤ (K*r)*|b k.castSucc|:=mul_le_mul_of_nonneg_right (D.tilt k) (abs_nonneg _)
      _ ≤ K*K:=by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (D.raw j k.castSucc a) pK
  have ax : |u 2*b 2|≤K:=by rw [abs_mul];exact (mul_le_mul_of_nonneg_right (D.unit i 2) (abs_nonneg _)).trans (by simpa using D.axial j a)
  rw [←mat_action]
  change |dotProduct b u|≤_
  rw [dotProduct_comm,dotProduct,Fin.sum_univ_three]
  have sum:=(abs_add_le (u 0*b 0+u 1*b 1) (u 2*b 2)).trans (add_le_add_right (abs_add_le ..) _)
  have h0 : |u 0*b 0|≤K*K:=hor 0
  have h1 : |u 1*b 1|≤K*K:=hor 1
  exact sum.trans (by nlinarith only [h0,h1,ax])

/-- Every connection coefficient with the selected index in at least one
of its three positions stays bounded. Orthogonality exchanges the tested
and differentiated lines when the selected index is in the first position. -/
theorem pole_connection_touching_selected {d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {f : BasedFrame d} {i r K} (pK : 0≤K) (D : PoleDirectorDerivativeData f i r K)
    (a b c : Fin 3) (touch : a=i ∨ b=i ∨ c=i) :
    let p:=f.chart.base.coords
    |dot (poleDirector f a p) (fderiv ℝ (poleDirector f b) p (poleDirector f c p))|≤3*(2*K^2+3*K) := by
  intro p
  have sel (x y) : |dot (poleDirector f x p) (fderiv ℝ (poleDirector f i) p (poleDirector f y p))|≤3*(3*K):=
    pole_dot_component_bound _ _ (D.unit x) (pole_derivative_of_selected D y)
  have along (x y) : |dot (poleDirector f x p) (fderiv ℝ (poleDirector f y) p (poleDirector f i p))|≤3*(2*K^2+K):=
    pole_dot_component_bound _ _ (D.unit x) (pole_derivative_along_selected pK D y)
  rcases touch with rfl|rfl|rfl
  · have skew:=pole_director_connection_skew pos inj f a b (poleDirector f c p)
    change dotProduct _ _+dotProduct _ _=0 at skew
    rw [dotProduct_comm ((fderiv ℝ (poleDirector f a) p) (poleDirector f c p))] at skew
    have eq:=eq_neg_of_add_eq_zero_right skew
    change |dotProduct _ _|≤_
    rw [eq,abs_neg];exact (sel b c).trans (by nlinarith only [sq_nonneg K])
  · exact (sel a c).trans (by nlinarith only [sq_nonneg K])
  · exact (along a b).trans (by linarith only [pK])

/-- The Frobenius bracket uses every principal index in each of its two
connection readings, so both readings are bounded even for transverse labels. -/
theorem pole_frame_twist_bound {d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {f : BasedFrame d} {i r K} (pK : 0≤K) (D : PoleDirectorDerivativeData f i r K) (j : Fin 3) :
    |principalTwist (fun x=>(materialColumns f (placed f.chart x)).transpose) j f.chart.base.coords|≤
      6*(2*K^2+3*K) := by
  let A:=fun x=>(materialColumns f (placed f.chart x)).transpose
  have col (k) : principalColumn A k=poleDirector f k:=by funext x a;rw [principalColumn_apply];rfl
  have all : j=i ∨ Spectrum.lastIndex j=i ∨ Spectrum.nextIndex j=i:=by fin_cases j <;> fin_cases i <;> decide
  have two : j=i ∨ Spectrum.nextIndex j=i ∨ Spectrum.lastIndex j=i:=all.imp_right Or.symm
  have h:=pole_connection_touching_selected pos inj pK D j (Spectrum.lastIndex j) (Spectrum.nextIndex j) all
  have l:=pole_connection_touching_selected pos inj pK D j (Spectrum.nextIndex j) (Spectrum.lastIndex j) two
  change |principalTwist A j _|≤_
  simp only [principalTwist,col,Compatibility.bracket,dot,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  exact (abs_sub ..).trans ((add_le_add h l).trans (by linarith only [sq_nonneg K, pK] : 3*(2*K^2+3*K)+3*(2*K^2+3*K)≤6*(2*K^2+3*K)))

end
end Ericksen.Plane.Dilation
