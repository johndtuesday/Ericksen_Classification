import Ericksen.PoleLogMetricPullback

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

open Meridian

/-- The transverse inverse strain in the orthonormal spatial polar frame.
Unit volume allows the coefficients to be written as polynomials. -/
def poleMetricBlock (a m k e : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (e^2*a^2) • !![k^2+m^2,-k;-k,1]

/-- This constant matrix is precisely the transverse adjugate of the forward spatial strain. -/
theorem pole_metric_block_eq (a m k e : ℝ) :
    let A:=logShearBlock a m k e
    (fun i j : Fin 2=>(A*A.transpose).adjugate i.castSucc j.castSucc)=poleMetricBlock a m k e := by
  intro A
  have gram : A*A.transpose=!![a^2,a^2*k,0;a^2*k,a^2*(k^2+m^2),0;0,0,e^2]:=by
    ext i j;simp only [Matrix.mul_apply,Fin.sum_univ_three,Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [A,logShearBlock,Matrix.cons_val_two] <;> ring
  rw [gram,adjugate_fin_three];ext i j;fin_cases i <;> fin_cases j <;> simp [poleMetricBlock,Matrix.cons_val_two] <;> ring

/-- The transverse metric has a strictly positive quadratic form for every nonzero covector pair. -/
theorem pole_metric_positive (a m k e : ℝ) (pa : 0<a) (volume : a^2*m*e=1)
    (v : Fin 2→ℝ) (nv : v≠0) : 0<dotProduct v ((poleMetricBlock a m k e).mulVec v) := by
  have nm : m≠0:=by intro eq;rw [eq,mul_zero,zero_mul] at volume;norm_num at volume
  have ne : e≠0:=by intro eq;rw [eq,mul_zero] at volume;norm_num at volume
  have value : dotProduct v ((poleMetricBlock a m k e).mulVec v)=
      e^2*a^2*((m*v 0)^2+(k*v 0-v 1)^2):=by
    simp [poleMetricBlock,dotProduct,mulVec,Fin.sum_univ_two];ring
  rw [value];apply mul_pos (mul_pos (sq_pos_of_ne_zero ne) (sq_pos_of_pos pa))
  by_contra! h
  have z : m*v 0=0:=by nlinarith only [h,sq_nonneg (k*v 0-v 1),sq_nonneg (m*v 0)]
  have w : v 0=0:=(mul_eq_zero.mp z).resolve_left nm
  have q : v 1=0:=by rw [w,mul_zero,mul_zero,zero_sub] at h;nlinarith only [h,sq_nonneg (v 1)]
  exact nv (funext fun i=>by fin_cases i <;> assumption)

/-- A nonscalar symmetric two-dimensional metric with positive trace and determinant
has two strictly positive, distinct relative eigenvalues against the identity. -/
theorem pole_positive_distinct_roots (A B D : ℝ) (tr : 0<A+D) (det : 0<A*D-B^2)
    (anis : ¬(A=D ∧ B=0)) :
    ∃ u v : ℝ,0<u ∧ u<v ∧ ∀ s : ℝ,(!![A,B;B,D] - s • (1:Matrix (Fin 2) (Fin 2) ℝ)).det=0 ↔ s=u ∨ s=v := by
  let Δ:=(A-D)^2+4*B^2
  have pd : 0<Δ:=by
    by_contra! h;apply anis;dsimp [Δ] at h
    constructor <;> nlinarith only [h,sq_nonneg (A-D),sq_nonneg B]
  let r:=Real.sqrt Δ
  have pr : 0<r:=Real.sqrt_pos.mpr pd
  have sq : r^2=Δ:=Real.sq_sqrt pd.le
  have sm : r<A+D:=by dsimp [Δ] at sq;nlinarith only [sq,tr,pr,det]
  refine ⟨(A+D-r)/2,(A+D+r)/2,by linarith,by linarith,?_⟩
  intro s
  have eq : (!![A,B;B,D]-s • (1:Matrix (Fin 2) (Fin 2) ℝ)).det=(s-(A+D-r)/2)*(s-(A+D+r)/2):=by
    simp [det_fin_two,one_apply];dsimp [Δ] at sq;linear_combination sq/4
  rw [eq,mul_eq_zero,sub_eq_zero,sub_eq_zero]

/-- The classified nonaffine spiral realizes distinct positive relative eigenvalues,
including the pure diagonal anisotropy case with zero logarithmic shear. -/
theorem pole_metric_parameter_spectrum (A M K E : ℝ) (pos : 0<A) (volume : A^2*M*E=1) (nonaffine : K≠0 ∨ M^2≠1) :
    let T:=poleMetricBlock A M K E
    ∃ s t : ℝ,0<s ∧ s<t ∧ ∀ slope : ℝ,(T-slope • (1:Matrix (Fin 2) (Fin 2) ℝ)).det=0 ↔ slope=s ∨ slope=t := by
  intro T
  have nm : M≠0:=by intro e;have v:=volume;rw [e,mul_zero,zero_mul] at v;norm_num at v
  have ne : E≠0:=by intro e;have v:=volume;rw [e,mul_zero] at v;norm_num at v
  let b:=E^2*A^2
  have pb : 0<b:=mul_pos (sq_pos_of_ne_zero ne) (sq_pos_of_pos pos)
  have pd : 0<b*(K^2+M^2)+b:=by positivity
  have dt : 0<(b*(K^2+M^2))*b-(-b*K)^2:=by
    convert mul_pos (sq_pos_of_pos pb) (sq_pos_of_ne_zero nm) using 1;ring
  have an : ¬(b*(K^2+M^2)=b ∧ -b*K=0):=by
    rintro ⟨h,k⟩;have k0:=(mul_eq_zero.mp k).resolve_left (neg_ne_zero.mpr pb.ne')
    rw [k0] at h
    have eq : M^2=1:=by apply mul_left_cancel₀ pb.ne';simpa using h
    exact nonaffine.elim (fun a=>a k0) (fun a=>a eq)
  have id : T=!![b*(K^2+M^2),-b*K;-b*K,b]:=by
    ext i j;fin_cases i <;> fin_cases j <;> simp [T,poleMetricBlock,b]
  rw [id];exact pole_positive_distinct_roots _ _ _ pd dt an

end
end Ericksen.Plane.Dilation
