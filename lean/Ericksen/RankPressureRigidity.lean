import Ericksen.OpenRankCompatibility

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes Polynomial

/-- A bivariate real polynomial which vanishes on a nonempty open joint
image is zero. The outer variable is s and the coefficient variable is u. -/
theorem rank_open_polynomial_zero (P : Polynomial (Polynomial ℝ)) {W : Set (ℝ × ℝ)}
    (op : IsOpen W) (ne : W.Nonempty)
    (van : ∀ z∈W,(P.map (Polynomial.evalRingHom z.1)).eval z.2=0) : P=0 := by
  obtain ⟨⟨u,s⟩,hs⟩:=ne
  obtain ⟨A,ha,B,hb,sub⟩:=mem_nhds_prod_iff.mp (op.mem_nhds hs)
  have col (t : ℝ) (ht : t∈A) : P.map (Polynomial.evalRingHom t)=0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    exact (infinite_of_mem_nhds s hb).mono fun y hy=>van (t,y) (sub ⟨ht,hy⟩)
  apply Polynomial.ext;intro i;rw [Polynomial.coeff_zero]
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply (infinite_of_mem_nhds u ha).mono
  intro t ht
  simpa [Polynomial.IsRoot] using congrArg (fun p : Polynomial ℝ=>p.coeff i) (col t ht)

/-- Cubic discriminant and strict spectral positivity in the pressure
elimination for three positive roots of product one, with the first two unequal. -/
theorem pressure_discriminant {x y z : ℝ} (px : 0<x) (py : 0<y) (pz : 0<z) (xy : x≠y) (vol : x*y*z=1) :
    let L:=x+y+z;let K:=x*y+x*z+y*z
    let J:=L*K-9;let I:=L^2-3*K
    0<J ∧ 4*K*I^2-4*L*I*J+3*J^2= -9*(x-y)^2*(x-z)^2*(y-z)^2 := by
  intro L K J I
  have eq : J=L*K-9*(x*y*z):=by rw [vol];simp [J]
  rw [eq]
  have split : L*K-9*(x*y*z)=z*(x-y)^2+y*(x-z)^2+x*(y-z)^2:=by dsimp [L,K];ring
  constructor
  · rw [split];have h:=sq_pos_of_ne_zero (sub_ne_zero.mpr xy);positivity
  · dsimp [I,L,K];ring

/-- If the two displayed Laurent coefficient consequences hold, the
pressure constants are forced to be affine at a simple positive spectrum. -/
theorem affine_pressure_of_coefficient_tests (d : V) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (vol : ∏ i,d i=1) (S U : ℝ) :
    let L:=(diagonal d).trace;let K:=(diagonal d).adjugate.trace
    let p:=S-2*L;let q:=U-2*K
    K*p^2+2*L*p*q+3*q^2=0 → (L*K-9)*p+2*(L^2-3*K)*q=0 → S=2*L ∧ U=2*K := by
  intro L K p q quad lin
  let x:=d 0;let y:=d 1;let z:=d 2
  have xy : x≠y:=inj.ne (by decide : (0:Fin 3)≠1)
  have xz : x≠z:=inj.ne (by decide : (0:Fin 3)≠2)
  have yz : y≠z:=inj.ne (by decide : (1:Fin 3)≠2)
  have l : L=x+y+z:=by simp [L,Matrix.trace,Fin.sum_univ_three,x,y,z]
  have k : K=x*y+x*z+y*z:=by
    dsimp only [K,Matrix.trace];rw [Fin.sum_univ_three,adjugate_fin_three];simp [Matrix.diagonal_apply,x,y,z];ring
  obtain ⟨pj,dis⟩:=pressure_discriminant (pos 0) (pos 1) (pos 2) xy (by simpa [Fin.prod_univ_three,x,y,z] using vol : x*y*z=1)
  rw [←l,←k] at pj dis
  let J:=L*K-9;let I:=L^2-3*K
  change 0<J at pj
  change 4*K*I^2-4*L*I*J+3*J^2=_ at dis
  change J*p+2*I*q=0 at lin
  have elim : q^2*(4*K*I^2-4*L*I*J+3*J^2)=0:=by
    linear_combination J^2*quad-(K*(J*p-2*I*q)+2*L*J*q)*lin
  rw [dis] at elim
  have d0 : -9*(x-y)^2*(x-z)^2*(y-z)^2≠0:=by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (sub_ne_zero.mpr xy))) (pow_ne_zero 2 (sub_ne_zero.mpr xz))) (pow_ne_zero 2 (sub_ne_zero.mpr yz))
  have q0 : q=0:=by have h:=(mul_eq_zero.mp elim).resolve_right d0;exact pow_eq_zero h
  rw [q0,mul_zero,add_zero] at lin
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp lin).resolve_left pj.ne'),sub_eq_zero.mp q0⟩

end
end Ericksen.Plane.Dilation
