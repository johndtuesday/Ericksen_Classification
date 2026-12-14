import Ericksen.PhaseEnergyBlock
import Ericksen.PhaseEnergyWeights

namespace Ericksen.Plane.Meridian
open Local Phase Frame RadialLift Cartesian Matrix
noncomputable section

/-- The pointwise conclusion of §H.6.4, using the actual normalized
physical mobilities, phase differential and squared angular components
of the ordered material frame. -/
def phaseEnergyReading (R Z ψ : P → ℝ) (y : P) (v : ℝ) (Q : Mat) (d : V) : Prop :=
  let g : P := fun i => partial₂ i ψ y
  let A := scalarQuotientMobility (fun z : P => v^2*(R z)^2/(z 0)^2)
  let u := quotientForm (inverseRotationMobility R Z v) y g / quotientForm A y g
  let w := fun i : Fin 3 => (Q 1 i)^2
  let den := phasePair d w 0 1+phasePair d w 1 2+phasePair d w 2 0
  0<den ∧ u=(d 2*phasePair d w 0 1+d 0*phasePair d w 1 2+d 1*phasePair d w 2 0)/den ∧
    (u=d 0 ↔ w 0=0) ∧ (u=d 2 ↔ w 2=0)

/-- Exact energy of the phase differential, including both endpoint
equivalences. Only the pointwise polar block and its ordered material
spectrum are required; no pressure or continuation hypothesis enters. -/
theorem exact_rotation_phase_energy {R Z ψ : P → ℝ} {y : P} {κ v : ℝ} {Q : Mat} {d : V}
    (hr : 0<y 0) (rad : 0<R y) (hκ : κ≠0) (hv : v≠0)
    (lo : d 0<d 1) (hi : d 1<d 2)
    (vol : (unitMeridianGradient R Z ψ κ v y).det=1) (orth : Q.transpose*Q=1)
    (spec : let L:=unitMeridianGradient R Z ψ κ v y; L.transpose*L=BlockStress.conjugate Q (diagonal d))
    (ng : (fun i => partial₂ i ψ y)≠(0:P)) :
    phaseEnergyReading R Z ψ y v Q d := by
  let L := unitMeridianGradient R Z ψ κ v y
  let C := L.transpose*L
  let w := fun i : Fin 3 => (Q 1 i)^2
  let g : P := fun i => partial₂ i ψ y
  let k := R y*κ/y 0
  let m := R y*v
  let normSq := (g 0)^2+(g 1)^2
  let ener := (partial₂ 0 R y*g 1-partial₂ 1 R y*g 0)^2+(partial₂ 0 Z y*g 1-partial₂ 1 Z y*g 0)^2
  let T := (k*m)^2
  let α := v^2*(R y)^2/(y 0)^2
  have volD : d 0*d 1*d 2=1 := by
    have e := frame_pencil_det Q d orth 0
    simp only [zero_smul,sub_zero,Fin.prod_univ_three,←spec,det_mul,det_transpose,vol,one_mul] at e
    exact e.symm
  obtain ⟨mass,first,second,comp⟩ := material_orbit_moments orth spec
  obtain ⟨var,cov⟩ := phase_pair_sums d w mass volD
  have area : (partial₂ 0 R y*partial₂ 1 Z y-partial₂ 1 R y*partial₂ 0 Z y)*k=1 := by
    simp [unitMeridianGradient,det_fin_three,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] at vol
    dsimp only [k]; linear_combination vol
  have block := orbit_block_energy_readings _ _ _ _ (g 0) (g 1) m k area
  change (C*C) 1 1-(C 1 1)^2=T*normSq ∧ C 1 1*C.adjugate 1 1-1=T*ener at block
  let den := phasePair d w 0 1+phasePair d w 1 2+phasePair d w 2 0
  let num := d 2*phasePair d w 0 1+d 0*phasePair d w 1 2+d 1*phasePair d w 2 0
  have denEq : den=T*normSq := var.symm.trans (by rw [←second,←first]; exact block.1)
  have numEq : num=T*ener := cov.symm.trans (by rw [←first,←comp]; exact block.2)
  have hT : 0<T := sq_pos_of_ne_zero (mul_ne_zero
    (div_ne_zero (mul_ne_zero rad.ne' hκ) hr.ne') (mul_ne_zero rad.ne' hv))
  have hn : 0<normSq := by
    by_contra! h
    apply ng
    have z : g 0=0 ∧ g 1=0 := by
      dsimp only [normSq] at h
      constructor <;> nlinarith only [h,sq_nonneg (g 0),sq_nonneg (g 1)]
    funext i; fin_cases i <;> first | exact z.1 | exact z.2
  have ha : 0<α := div_pos (mul_pos (sq_pos_of_ne_zero hv) (sq_pos_of_pos rad)) (sq_pos_of_pos hr)
  have hd : 0<den := denEq ▸ mul_pos hT hn
  obtain ⟨f,e⟩ := quotient_phase_forms R Z ψ y v
  have ratio : quotientForm (inverseRotationMobility R Z v) y g /
      quotientForm (scalarQuotientMobility (fun z => v^2*(R z)^2/(z 0)^2)) y g=num/den := by
    rw [e,f]; change α*ener/(α*normSq)=num/den
    rw [numEq,denEq]; field_simp [ha.ne',hn.ne',hT.ne']; ring
  refine ⟨hd,ratio,?_⟩
  rw [ratio]
  exact phase_weighted_endpoints d w (fun _ => sq_nonneg _) lo hi hd

end
end Ericksen.Plane.Meridian
