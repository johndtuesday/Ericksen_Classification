import Ericksen.VaryingDilationGerm

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- Unit target direction of the physical point along a material great circle. -/
def imageDirection (F : V → V) (p q : V) (r : ℝ) (E : Mat) (a : Fin 2) (t : ℝ) : V :=
  let v:=F (coneCircle p r E a.succ t)-q
  (Real.sqrt (dot v v))⁻¹ • v

private theorem unit_curve_derivative {Y : ℝ → V} {v : V} (dy : HasDerivAt Y v 0)
    (nz : 0<dot (Y 0) (Y 0)) :
    let R:=Real.sqrt (dot (Y 0) (Y 0))
    HasDerivAt (fun t=>(Real.sqrt (dot (Y t) (Y t)))⁻¹ • Y t)
      (R⁻¹ • v-(dot (Y 0) v/R^3) • Y 0) 0 := by
  intro R
  have en (i : Fin 3):=(ContinuousLinearMap.proj i : V →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 dy
  have d : HasDerivAt (fun t=>dot (Y t) (Y t)) (2*dot (Y 0) v) 0 := by
    convert HasDerivAt.sum (u:=Finset.univ) (fun i _=>(en i).mul (en i)) using 1
    simp [dot,Function.comp_apply,Fin.sum_univ_three];ring
  have sqrt:=(Real.hasDerivAt_sqrt nz.ne').comp 0 d
  have inv:=(hasDerivAt_inv (Real.sqrt_pos.mpr nz).ne').comp 0 sqrt
  convert inv.smul dy using 1
  change R⁻¹ • v- _ • Y 0=R⁻¹ • v+_ • Y 0
  rw [sub_eq_add_neg,←neg_smul];congr 2
  dsimp only [R];field_simp [(Real.sqrt_pos.mpr nz).ne'];ring_nf
  linear_combination (norm := ring) -2*(dot (Y 0) v)*Real.sqrt (dot (Y 0) (Y 0))*(Real.sq_sqrt nz.le)

/-- The regular physical shape metric is the actual Gram of the two derivatives
of the normalized target direction. In particular its determinant N⁻³ is the
squared area density of this angular map. -/
theorem normalized_direction_metric {F : V → V} (p q : V) (r : ℝ) (hr : 0<r) (E : Mat)
    (ort : E.transpose*E=1) (reg : DifferentiableAt ℝ F (p+r • E 0))
    (vol : (chartJac F (p+r • E 0)).det=1)
    (eu : fderiv ℝ F (p+r • E 0) (r • E 0)=F (p+r • E 0)-q) :
    let G:=sphereGram (pullMetric F) p r E
    let m:=fun a=>deriv (imageDirection F p q r E a) 0
    (∀ a,DifferentiableAt ℝ (imageDirection F p q r E a) 0) ∧
    (∀ a b,angularShape G a b=dot (m a) (m b)) ∧
    (Matrix.of (fun a b : Fin 2=>dot (m a) (m b))).det=1/(G 0 0)^3 := by
  intro G m
  let x:=p+r • E 0
  let c:=fun i=>fderiv ℝ F x (E i)
  let Y:=F x-q
  let R:=Real.sqrt (dot Y Y)
  have y : Y=r • c 0 := by simpa [c,Y,x,map_smul] using eu.symm
  have read (i j : Fin 3) : G i j=dotProduct (c i) (c j) :=
    (conjugate_reading _ E i j).trans (read_pull_metric reg _ _)
  have nz : G 0 0≠0:=radial_gram_ne_zero reg vol ort
  have pn : 0<G 0 0:=lt_of_le_of_ne (read 0 0 ▸ Finset.sum_nonneg fun i _=>mul_self_nonneg _) nz.symm
  have len : dot Y Y=r^2*G 0 0 := by rw [y,read];change dotProduct _ _=_;simp [smul_dotProduct,dotProduct_smul,pow_two,mul_assoc]
  have pos : 0<dot Y Y:=len ▸ mul_pos (sq_pos_of_pos hr) pn
  have sq : R^2=r^2*G 0 0 := (Real.sq_sqrt pos.le).trans len
  have nr : R≠0:=(Real.sqrt_pos.mpr pos).ne'
  have row (a : Fin 2) : HasDerivAt (imageDirection F p q r E a)
      ((r/R) • c a.succ-(r^2*G a.succ 0/R^3) • Y) 0 := by
    let path:=fun t=>F (coneCircle p r E a.succ t)-q
    have loc : coneCircle p r E a.succ 0=x:=by simp [x,coneCircle]
    have base : path 0=Y := by simp only [path,loc,Y]
    have d : HasDerivAt path (r • c a.succ) 0 := by
      have atx : DifferentiableAt ℝ F x:=reg
      have h:=((loc ▸ atx).hasFDerivAt.comp_hasDerivAt 0 (cone_circle_velocity p r E a.succ)).sub_const q
      simpa only [loc,map_smul] using h
    have h:=unit_curve_derivative d (base ▸ pos)
    dsimp only at h
    rw [base] at h
    change HasDerivAt (imageDirection F p q r E a) _ 0 at h
    convert h using 1
    change _=R⁻¹ • r • c a.succ-(_/R^3) • Y
    rw [smul_smul,show dot Y (r • c a.succ)=r^2*G a.succ 0 by
      rw [y,read];change dotProduct _ _=_;simp [smul_dotProduct,dotProduct_smul,pow_two,dotProduct_comm (c 0),mul_assoc]]
    rw [div_eq_mul_inv,mul_comm r]
  have inner (i j : Fin 2) : angularShape G i j=dot (m i) (m j) := by
    change _=dotProduct _ _
    rw [show m i=_ from (row i).deriv,show m j=_ from (row j).deriv]
    simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    have a (i : Fin 3) : dotProduct (c i) Y=r*G i 0 := by rw [y,read,dotProduct_smul,smul_eq_mul]
    have b (i : Fin 3) : dotProduct Y (c i)=r*G i 0 := (dotProduct_comm ..).trans (a i)
    rw [a,b,show dotProduct Y Y=r^2*G 0 0 from len,←read]
    unfold angularShape
    field_simp [nz,nr]
    ring_nf
    simp only [show R^12=(R^2)^6 by ring,show R^10=(R^2)^5 by ring,show R^6=(R^2)^3 by ring,show R^4=(R^2)^2 by ring,show R^8=(R^2)^4 by ring,sq]
    ring
  refine ⟨fun a=>(row a).differentiableAt,inner,?_⟩
  have eq : Matrix.of (fun a b : Fin 2=>dot (m a) (m b))=angularShape G := by ext i j;exact (inner i j).symm
  have data:=orthogonal_gram_data (T:=pullMetric F x) (by ext;exact pullMetric_symmetric ..) (by simp [pullMetric,det_mul,vol,x]) ort
  rw [eq];exact (spherical_shape_blocks G data.1 data.2 nz).1

end
end Ericksen.Plane.Dilation
