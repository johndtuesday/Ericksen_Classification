import Ericksen.DiagonalCylinderPhaseModes
import Ericksen.CylinderTangentWeights

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Matrix

/-- For a simple diagonal cylinder the linearized volume and two stretch
invariants separately annihilate all three diagonal variations. -/
theorem diagonal_invariant_elimination {α β d A F D : ℝ} (ab : α≠β) (ad : α≠d) (bd : β≠d)
    (vol : A+F+D=0) (one : α*A+β*F+d*D=0)
    (two : α*β*(A+F)+α*d*(A+D)+β*d*(F+D)=0) : A=0 ∧ F=0 ∧ D=0 := by
  have h : ((α-β)*(α-d))*A=0 := by linear_combination α*one+β*d*vol-two
  have z := (mul_eq_zero.mp h).resolve_left (mul_ne_zero (sub_ne_zero.mpr ab) (sub_ne_zero.mpr ad))
  have t : (β-d)*F=0 := by rw [z] at vol one; linear_combination one-d*vol
  have f := (mul_eq_zero.mp t).resolve_left (sub_ne_zero.mpr bd)
  exact ⟨z,f,by linarith⟩

/-- Differentiating the actual determinant and both stretch traces in
the zero-shear block supplies the three diagonal constraints. -/
theorem diagonal_fixed_invariants {A F J U Q V₀ D α β d : ℝ}
    {x u y h v k l : ℝ → ℝ} (jet : BlockJet 0 A F J U Q V₀ D x u y h v k l)
    (ab : α≠β) (ad : α≠d) (bd : β≠d)
    (volume : ∀ᶠ t in 𝓝 (0:ℝ),h t*(x t*l t-u t*k t)=1)
    (first : ∀ᶠ t in 𝓝 (0:ℝ),firstTrace α β d (x t) (u t) (y t) (h t) (v t) (k t) (l t)=α+β+d)
    (second : ∀ᶠ t in 𝓝 (0:ℝ),secondTrace α β d (x t) (u t) (y t) (h t) (v t) (k t) (l t)=α*β+α*d+β*d) :
    A=0 ∧ F=0 ∧ D=0 := by
  have vol := (volume_jet jet).unique ((hasDerivAt_const 0 (1:ℝ)).congr_of_eventuallyEq volume)
  have a := (first_trace_jet jet α β d).unique ((hasDerivAt_const 0 _).congr_of_eventuallyEq first)
  have b := (second_trace_jet jet α β d).unique ((hasDerivAt_const 0 _).congr_of_eventuallyEq second)
  simp only [zero_pow (by decide : 2≠0),add_zero,mul_zero,zero_mul,one_mul] at a b
  exact diagonal_invariant_elimination ab ad bd (by linarith) (by linarith) (by linarith)

/-- The diagonal phase profile, with its additive target-angle gauge removed.
The five slots retain the same weight ordering as the mixed-cylinder modes. -/
def diagonalAngle (m : Modes) : Field := fun r z=>m 2*z+(m 0+m 1*z)/r^2

/-- The zero-shear linearized physical equations on a positive rectangle
force five modes after allowing the angular and axial target origins. -/
theorem diagonal_equilibrium_profiles (b : Box) {α β d : ℝ} (na : α≠0) (nd : d≠0) (gap : α≠d)
    (f g η : Field)
    (diags : ∀ r∈b.R,∀ z∈b.Z,f r z/r=0 ∧ dz g r z=0)
    (curr : FixedCurrents b α d 0 f g η)
    (closed : Agrees b (dr (axialForce (transverse α β d 0 f g η)))
      (dz (radialForce (transverse α β d 0 f g η))))
    (axG : ∀ r∈b.R,∀ z∈b.Z,DifferentiableAt ℝ (g r) z)
    (height : ∀ r∈b.R,AnalyticAt ℝ (fun x=>g x b.z₀) r)
    (rad : ∀ r∈b.R,∀ z∈b.Z,DifferentiableAt ℝ (fun s=>η s z) r ∧ DifferentiableAt ℝ (fun s=>dr η s z) r)
    (ax : ∀ r∈b.R,∀ z∈b.Z,DifferentiableAt ℝ (η r) z ∧ DifferentiableAt ℝ (dz η r) z) :
    ∃ (m : Modes) (c h : ℝ),Agrees b f (fun _ _=>0) ∧
      Agrees b η (fun r z=>c+diagonalAngle m r z) ∧ Agrees b g (fun r _=>h+heightMode m r) := by
  obtain ⟨c,v,A,B,phase⟩ := diagonal_phase_profiles b na nd gap f g η curr rad ax
  let G := fun r=>g r b.z₀
  let S := transverse α β d 0 f g η
  have hf : Agrees b f (fun _ _=>0) := fun r hr z hz=>
    (div_eq_zero_iff.mp (diags r hr z hz).1).resolve_right (b.positive r hr).ne'
  have hg : Agrees b g (fun r _=>G r) := by
    intro r hr z hz
    exact constant_slice b.axialOpen b.axialConnected hz b.axialMark fun y hy=>
      (diags r hr y hy).2 ▸ (axG r hr y hy).hasDerivAt
  have ff (r) (hr : r∈b.R) (z) (hz : z∈b.Z) : dr f r z=0 ∧ dz f r z=0 := by
    constructor
    · simpa [dr] using agrees_dr hf r hr z hz
    · simpa [dz] using agrees_dz hf r hr z hz
  have rr : Agrees b S.rr (fun _ _=>0) := fun r hr z hz=>by simp [S,transverse,(ff r hr z hz).1]
  have tt : Agrees b S.tt (fun _ _=>0) := fun r hr z hz=>by simp [S,transverse,hf r hr z hz]
  have zz : Agrees b S.zz (fun _ _=>0) := fun r hr z hz=>by simp [S,transverse,(diags r hr z hz).2]
  have rz : Agrees b S.rz (fun r _=>d*deriv G r) := fun r hr z hz=>by
    have e : dr g r z=deriv G r := agrees_dr hg r hr z hz
    simp [S,transverse,(ff r hr z hz).2,e]
  have fr : Agrees b (radialForce S) (fun _ _=>0) := by
    intro r hr z hz
    rw [radialForce,agrees_dr rr r hr z hz,rr r hr z hz,tt r hr z hz,agrees_dz rz r hr z hz]; simp [dr,dz]
  have fz : Agrees b (axialForce S) (fun r _=>d*radialLap G r+0) := by
    intro r hr z hz
    rw [axialForce,agrees_dr rz r hr z hz,rz r hr z hz,agrees_dz zz r hr z hz]
    simp only [dr,dz,deriv_const,add_zero,radialLap]
    rw [((height r hr).deriv.differentiableAt.hasDerivAt.const_mul d).deriv]
    ring
  obtain ⟨L,E,h,law⟩ := closed_force_profile b S d 0 nd G fr fz closed (fun r hr=>
    ⟨(height r hr).differentiableAt,(height r hr).deriv.differentiableAt,(height r hr).deriv.deriv.differentiableAt⟩)
  refine ⟨![A,B,v,L,E],c,h,hf,fun r hr z hz=>?_,fun r hr z hz=>?_⟩
  · rw [phase r hr z hz]; simp [diagonalAngle,add_assoc]
  · exact (hg r hr z hz).trans ((law r hr).trans (by simp [heightMode,add_assoc]))

/-- Based dilation of the diagonal phase is carried by the same five-slot
weight action, after the angle origin has been chosen. -/
theorem diagonal_angle_under_dilation (m : Modes) {ρ r : ℝ} (pρ : 0<ρ) (pr : 0<r) (z : ℝ) :
    diagonalAngle m (ρ*r) (ρ*z)=diagonalAngle (scaleModes ρ m) r z := by
  simp [diagonalAngle,scaleModes]
  field_simp [pρ.ne',pr.ne']; ring

end
end Ericksen.Plane.CylinderModes
