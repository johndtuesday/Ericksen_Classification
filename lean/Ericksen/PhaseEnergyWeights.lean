import Ericksen.SharpRotationMobilities

namespace Ericksen.Plane.Meridian
open Local Phase Frame RadialLift Cartesian Matrix
noncomputable section

/-- The contribution of one unordered pair to the variance of the
principal value in the material orbit direction. -/
def phasePair (d w : V) (i j : Fin 3) := w i*w j*(d i-d j)^2

/-- Spectral variance and its complementary-eigenvalue analogue, for
three weights of total mass one and eigenvalues of product one. -/
theorem phase_pair_sums (d w : V) (mass : w 0+w 1+w 2=1) (vol : d 0*d 1*d 2=1) :
    let β := ∑ i,w i*d i
    (∑ i,w i*(d i)^2)-β^2=phasePair d w 0 1+phasePair d w 1 2+phasePair d w 2 0 ∧
    β*(w 0*(d 1*d 2)+w 1*(d 0*d 2)+w 2*(d 0*d 1))-1=
      d 2*phasePair d w 0 1+d 0*phasePair d w 1 2+d 1*phasePair d w 2 0 := by
  dsimp only
  simp only [Fin.sum_univ_three,phasePair]
  constructor
  · linear_combination -(w 0*d 0^2+w 1*d 1^2+w 2*d 2^2)*mass
  · have unit : d 0*d 1*d 2*(w 0+w 1+w 2)^2=1 := by rw [mass,vol]; norm_num
    linear_combination unit

/-- A positive pair variance makes the complementary weighted mean
well defined. Its lower and upper equality cases are precisely absence
of the respective extreme orbit component. -/
theorem phase_weighted_endpoints (d w : V) (nonneg : ∀ i,0≤w i)
    (lo : d 0<d 1) (hi : d 1<d 2)
    (pos : 0<phasePair d w 0 1+phasePair d w 1 2+phasePair d w 2 0) :
    let A := phasePair d w 0 1
    let B := phasePair d w 1 2
    let C := phasePair d w 2 0
    let u := (d 2*A+d 0*B+d 1*C)/(A+B+C)
    (u=d 0 ↔ w 0=0) ∧ (u=d 2 ↔ w 2=0) := by
  let A := phasePair d w 0 1
  let B := phasePair d w 1 2
  let C := phasePair d w 2 0
  have nn (i j : Fin 3) : 0≤phasePair d w i j := mul_nonneg (mul_nonneg (nonneg _) (nonneg _)) (sq_nonneg _)
  have pA : 0≤A := nn 0 1
  have pB : 0≤B := nn 1 2
  have pC : 0≤C := nn 2 0
  have zero (i j : Fin 3) (ne : d i≠d j) : phasePair d w i j=0 ↔ w i=0 ∨ w j=0 := by
    simp [phasePair,mul_eq_zero,sub_ne_zero.mpr ne]
  change 0<A+B+C at pos
  change (_/(A+B+C)=d 0 ↔ _) ∧ (_/(A+B+C)=d 2 ↔ _)
  rw [div_eq_iff pos.ne',div_eq_iff pos.ne']
  constructor
  · constructor
    · intro eq
      have sum : (d 2-d 0)*A+(d 1-d 0)*C=0 := by linear_combination eq
      obtain ⟨za,zc⟩ := (add_eq_zero_iff_of_nonneg
        (mul_nonneg (sub_nonneg.mpr (lo.trans hi).le) pA) (mul_nonneg (sub_nonneg.mpr lo.le) pC)).mp sum
      have ab := (zero 0 1 lo.ne).mp ((mul_eq_zero.mp za).resolve_left (sub_ne_zero.mpr (lo.trans hi).ne'))
      have ca := (zero 2 0 (lo.trans hi).ne').mp ((mul_eq_zero.mp zc).resolve_left (sub_ne_zero.mpr lo.ne'))
      by_contra h
      have b := ab.resolve_left h
      have c := ca.resolve_right h
      simp [A,B,C,phasePair,b,c] at pos
    · intro h
      simp [A,B,C,phasePair,h]
  · constructor
    · intro eq
      have sum : (d 2-d 0)*B+(d 2-d 1)*C=0 := by linear_combination -eq
      obtain ⟨zb,zc⟩ := (add_eq_zero_iff_of_nonneg
        (mul_nonneg (sub_nonneg.mpr (lo.trans hi).le) pB) (mul_nonneg (sub_nonneg.mpr hi.le) pC)).mp sum
      have bc := (zero 1 2 hi.ne).mp ((mul_eq_zero.mp zb).resolve_left (sub_ne_zero.mpr (lo.trans hi).ne'))
      have ca := (zero 2 0 (lo.trans hi).ne').mp ((mul_eq_zero.mp zc).resolve_left (sub_ne_zero.mpr hi.ne'))
      by_contra h
      have b := bc.resolve_right h
      have a := ca.resolve_left h
      simp [A,B,C,phasePair,b,a] at pos
    · intro h
      simp [A,B,C,phasePair,h]

/-- In any material principal frame the angular diagonal of C, C²
and adj C gives respectively the first, second and complementary
spectral moments of the squared orbit components. -/
theorem material_orbit_moments {C Q : Mat} {d : V} (orth : Q.transpose*Q=1)
    (spec : C=BlockStress.conjugate Q (diagonal d)) :
    let w := fun i => (Q 1 i)^2
    w 0+w 1+w 2=1 ∧ C 1 1=∑ i,w i*d i ∧ (C*C) 1 1=∑ i,w i*(d i)^2 ∧
    C.adjugate 1 1=w 0*(d 1*d 2)+w 1*(d 0*d 2)+w 2*(d 0*d 1) := by
  have entry (v : V) : BlockStress.conjugate Q (diagonal v) 1 1=∑ i,(Q 1 i)^2*v i := by
    simp [BlockStress.conjugate,mul_apply,Fin.sum_univ_three,diagonal_apply]; ring
  have square : C*C=BlockStress.conjugate Q (diagonal (fun i => (d i)^2)) := by
    rw [spec]
    unfold BlockStress.conjugate
    calc
      _=Q*(diagonal d*(Q.transpose*Q)*diagonal d)*Q.transpose := by simp only [Matrix.mul_assoc]
      _=_ := by rw [orth,mul_one,diagonal_mul_diagonal]; simp [pow_two,Matrix.mul_assoc]
  have adj : (diagonal d).adjugate=diagonal ![d 1*d 2,d 0*d 2,d 0*d 1] := by
    rw [adjugate_fin_three]
    ext i j; fin_cases i <;> fin_cases j <;> simp [diagonal_apply]
  refine ⟨?_,spec ▸ entry d,by rw [square,entry],?_⟩
  · have row := congrArg (fun M : Mat => M 1 1) (mul_eq_one_comm.mp orth)
    simpa [mul_apply,Fin.sum_univ_three,pow_two] using row
  · rw [spec,BlockStress.adjugate_conj _ _ orth,adj,entry,Fin.sum_univ_three]
    rfl

end
end Ericksen.Plane.Meridian
