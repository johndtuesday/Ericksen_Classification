import Ericksen.CapturedPressureStrip
import Ericksen.PressureStrainPencil

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix

/-- On every growing vector the four block-preserving first variations vanish.
The two axial shear variations are the specified physical strain modes. -/
theorem pressure_growing_entries {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l α β δ p : ℝ} {o} (mem : o∈actualLocus d G H k l)
    (block : cylindricalMatrix d G o=mixedStrainBlock (α+β*p^2) β (β*p) δ) (mix : β*p≠0)
    (rf : stateField d G 0 o=0) (zf : stateField d G 1 o=0)
    (C : IdealTangentChart (actualLocus d G H k l) o)
    (u : growingSpace (fderiv ℝ (chartField C (stateField d G 0)) 0)) :
    let M := matrixVariation (tensorValue d G) o u.val.val
    let m := inwardModePair C β δ p u
    M 0 0=0 ∧ M 1 1=0 ∧ M 0 1=0 ∧ M 2 2=0 ∧ M 0 2=δ*m.1+p*β*m.2 ∧ M 1 2=β*m.2 := by
  intro M m
  have diag (i : Fin 3) : 0<mixedStrainBlock (α+β*p^2) β (β*p) δ i i := block ▸ physical_strain_diagonal_pos pos inj mem i
  have nb : β≠0 := (diag 1).ne'
  have nd : δ≠0 := (diag 2).ne'
  have radial := (physical_chart_field_laws pos inj C 0 rf).2.2.1 u.val
  have idn : physicalOperator pos inj G H k l o 0 rf u.val=u.val := radial.symm.trans (sub_eq_zero.mp u.property)
  have weight := (angular_reading_weights pos inj mem block rf zf nb nd u.val).1
  rw [idn] at weight
  change M 1 1= -2*(M 1 1) at weight
  have zero : M 1 1=0 := by linarith
  obtain ⟨K,sk,comm⟩ := physical_strain_commutator pos inj mem u.val.property
  rw [block] at comm
  obtain ⟨_,zz,rr,rt⟩ := block_commutator_entries (α+β*p^2) β (β*p) δ K sk
  change M=_ at comm
  rw [←comm] at zz rr rt
  rw [zero,mul_zero] at rt
  have two : M 1 2=β*m.2 := by
    change M 1 2=β*(β⁻¹*M 1 2)
    field_simp
  refine ⟨by simpa [zero] using rr,zero,(mul_eq_zero.mp rt).resolve_left (mul_ne_zero (by norm_num) mix),zz,?_,two⟩
  change M 0 2=δ*(δ⁻¹*(M 0 2-p*M 1 2))+p*β*(β⁻¹*M 1 2)
  field_simp; ring

variable {d : V} {G H k l : ℝ} {o : AugmentedIndex → ℝ}

/-- Composing an analytic growing chart tangent to inclusion with the graph
embedding preserves the ambient differential of every analytic scalar reading. -/
theorem pressure_embedding_differential (C : IdealTangentChart (actualLocus d G H k l) o)
    {A : idealTangent (actualLocus d G H k l) o →L[ℝ] idealTangent (actualLocus d G H k l) o}
    {U : growingSpace A → idealTangent (actualLocus d G H k l) o} (au : AnalyticAt ℝ U 0) (um : U 0=0)
    (tan : fderiv ℝ U 0=(growingSpace A).subtypeL) {g : (AugmentedIndex → ℝ) → ℝ} (ag : AnalyticAt ℝ g o)
    (u : growingSpace A) : fderiv ℝ (g ∘ (chartParam C ∘ U)) 0 u=fderiv ℝ g o u.val.val := by
  have du := au.differentiableAt.hasFDerivAt
  rw [tan] at du
  have chart := (chart_param_jet C).2
  rw [←um] at chart
  have ep := chart.comp 0 du
  have mark : (chartParam C ∘ U) 0=o := by simp only [Function.comp_apply,um]; exact tangent_chart_origin C
  have dg := ag.differentiableAt.hasFDerivAt
  rw [←mark] at dg
  simpa only [ContinuousLinearMap.comp_apply,mark] using DFunLike.congr_fun (dg.comp 0 ep).fderiv u

/-- The captured strain has six measured ordinary radial jets with exactly
the linear terms used by the manuscript. The four visible second coefficients
are extracted from the actual analytic ray. -/
theorem measured_pressure_gram_jet (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {α β δ p : ℝ} (mem : o∈actualLocus d G H k l)
    (block : cylindricalMatrix d G o=mixedStrainBlock (α+β*p^2) β (β*p) δ) (mix : β*p≠0)
    (rf : stateField d G 0 o=0) (zf : stateField d G 1 o=0)
    (C : IdealTangentChart (actualLocus d G H k l) o)
    {U : growingSpace (fderiv ℝ (chartField C (stateField d G 0)) 0) → idealTangent (actualLocus d G H k l) o}
    (au : AnalyticAt ℝ U 0) (um : U 0=0) (tan : fderiv ℝ U 0=(growingSpace _).subtypeL)
    {v : ℝ → growingSpace (fderiv ℝ (chartField C (stateField d G 0)) 0)} {I : Set ℝ}
    (s : CapturedPressureStrip d G H k l o (chartParam C ∘ U) v I) (u : growingSpace (fderiv ℝ (chartField C (stateField d G 0)) 0)) :
    let F := chartParam C ∘ U
    let m := inwardModePair C β δ p u
    ∃ X Y T Z : ℝ,PressureGramJet (fun r => cylindricalMatrix d G (F (r • u))) (α+β*p^2) β (β*p) δ
      (δ*m.1+p*β*m.2) (β*m.2) X Y T Z := by
  intro F m
  let M := matrixVariation (tensorValue d G) o u.val.val
  have entry (i j : Fin 3) : ∃ q : ℝ,PressureRadialJet (pressureRay F u (stateStrain d G i j))
      (mixedStrainBlock (α+β*p^2) β (β*p) δ i j) (M i j) q := by
    have a : AnalyticAt ℝ (stateStrain d G i j) o := scalar_poly_analytic _ _
    obtain ⟨q,jet⟩ := pressure_ray_jet s u a
    rw [pressure_embedding_differential C au um tan a] at jet
    rw [←block]
    exact ⟨q,jet⟩
  obtain ⟨xx,tt,xy,zz,xz,yz⟩ := pressure_growing_entries pos inj mem block mix rf zf C u
  obtain ⟨X,x⟩ := entry 0 0
  obtain ⟨Y,y⟩ := entry 1 1
  obtain ⟨T,t⟩ := entry 0 1
  obtain ⟨Z,z⟩ := entry 2 2
  obtain ⟨B,b⟩ := entry 0 2
  obtain ⟨A,a⟩ := entry 1 2
  change M 0 0=0 at xx; change M 1 1=0 at tt; change M 0 1=0 at xy; change M 2 2=0 at zz
  change M 0 2=_ at xz; change M 1 2=_ at yz
  rw [xx] at x; rw [tt] at y; rw [xy] at t; rw [zz] at z; rw [xz] at b; rw [yz] at a
  exact ⟨X,Y,T,Z,fun r => meridian_stress_symmetric d G false _,x,y,t,z,⟨B,b⟩,⟨A,a⟩⟩

end
end Ericksen.Plane.CylinderModes
