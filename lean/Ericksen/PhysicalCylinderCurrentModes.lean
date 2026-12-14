import Ericksen.ThreeCylinderCurvatures

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility

/-- Every physical tangent value at a block has a symmetric four-entry representation and the mixed-block coupling between its two in-plane entries. -/
theorem screw_block_tangent_shape {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {v} (mem : v∈actualLocus d G H k l)
    (block : cylindricalMatrix d G v=mixedStrainBlock a b h c)
    (u : idealTangent (screwLocus d G H k l) (pureCoreInclusion v)) :
    let X := matrixVariation (screwTensorReading d G 1) (pureCoreInclusion v) u.val
    X=shearVariationMatrix (X 1 1) (X 0 1) (X 0 2) (X 1 2) ∧ 2*h*X 0 1=(a-b)*X 1 1 ∧ (h=0 → X 1 1=0) := by
  intro X
  have member : pureCoreInclusion v∈screwLocus d G H k l := (pure_core_inclusion_apply v) ▸ pure_state_in_screw_locus mem
  obtain ⟨M,sk,eq⟩ := screw_strain_commutator pos inj member u.property
  change X=_ at eq;rw [pure_screw_tensor,block] at eq
  obtain ⟨sym,zz,rr,mix⟩ := block_commutator_entries a b h c M sk
  rw [←eq] at sym zz rr mix
  have mirror (i j : Fin 3) : X j i=X i j := congrArg (fun N : Mat=>N i j) sym
  refine ⟨?_,mix,?_⟩
  · ext i j;fin_cases i <;> fin_cases j <;> simp [shearVariationMatrix,zz,rr,mirror 0 1,mirror 0 2,mirror 1 2]
  · rintro rfl;rw [eq];simp [mixedStrainBlock,mul_apply,vecMul,dotProduct,Fin.sum_univ_three,mul_comm]

/-- The three polarized curvature rows, for both pressure branches, kill the remaining axial derivatives and force each radial-axial and angular-axial shear to satisfy the radial square equation on the whole physical ideal tangent. -/
theorem stationary_cylinder_current_modes {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {v} (mem : v∈actualLocus d G H k l) (i : Fin 3)
    (cal : readCartesianState d G v=unitScrewThirdJet (screwLimitBlock d G H k i))
    (block : cylindricalMatrix d G v=mixedStrainBlock a b h c)
    (rf : screwStateField d G 0 (pureCoreInclusion v)=0) (zf : screwStateField d G 1 (pureCoreInclusion v)=0)
    (u : idealTangent (screwLocus d G H k l) (pureCoreInclusion v)) :
    let o := pureCoreInclusion v
    let A := pitchedOperator pos inj G H k l o 0 rf
    let B := pitchedOperator pos inj G H k l o 1 zf
    let X := fun (w : idealTangent (screwLocus d G H k l) o)=>matrixVariation (screwTensorReading d G 1) o w.val
    X (B u) 0 2=0 ∧ X (B u) 1 2=0 ∧ X (B (B u)) 1 1=0 ∧ X (B (B u)) 0 1=0 ∧
    X (A (A u)) 0 2=X u 0 2 ∧ X (A (A u)) 1 2=X u 1 2 := by
  intro o A B X
  let E := idealTangent (screwLocus d G H k l) o
  let F := fun (w : E)=>X w 1 1
  let S := fun (w : E)=>X w 0 1
  let R := fun (w : E)=>X w 0 2
  let T := fun (w : E)=>X w 1 2
  have shape (w : E) := screw_block_tangent_shape pos inj mem block w
  have mat (w : E) : X w=shearVariationMatrix (F w) (S w) (R w) (T w) := (shape w).1
  let det := a*b-h^2
  have nd : c*det≠0 := by
    have eq := actual_strain_determinant pos inj mem
    rw [block] at eq
    have nz : (∏ j,d j)≠0 := Finset.prod_ne_zero_iff.mpr fun j _=>(pos j).ne'
    intro z; apply nz; rw [←eq]
    simpa [det,mixedStrainBlock,det_fin_three] using (show a*b*c-h*h*c=0 by dsimp [det] at z;linear_combination z)
  have nc : 2*c≠0 := mul_ne_zero (by norm_num) (left_ne_zero_of_mul nd)
  have ndet : det≠0 := right_ne_zero_of_mul nd
  have nb : b≠0 := by simpa only [←show cylindricalMatrix d G v 1 1=b from congrArg (fun N : Mat=>N 1 1) block] using (physical_strain_diagonal_pos pos inj mem 1).ne'
  have pressures (w : E) : S (A w)= -2*S w ∧ T (B w)=0 ∧ (h≠0 → R (B w)=0) := pitched_shear_modes pos inj mem i cal block rf zf w
  have equations (w : E) : (det*F (B (B w))-2*b^2*R (B w)+2*b*h*T (B w)=0) ∧
      (det*S (B (B w))-2*b*h*R (B w)+2*a*b*T (B w)-det*T (B (A w))=0) ∧
      (det*(T (A (A w))-T w)+h*(a-b)*F (B w)-(a*b+h^2)*S (B w)-det*S (B (A w))=0) := by
    obtain ⟨V,curv⟩ := cylinder_curvature_components_zero pos inj mem rf zf w
    have eq (i j k l : Fin 3) : channelCurvature a b h c F S R T A B w V i j k l=0 := by
      have q := curv i j k l
      change cylinderCurvatureComponent (cylinderFirstColumns (cylindricalMatrix d G v) 0 0)
        (cylinderFirstColumns (X w) (X (A w)) (X (B w)))
        (cylinderFirstColumns (X (A w)) (X (A (A w))) (X (B (A w))))
        (cylinderFirstColumns (X (B w)) (X (A (B w))) (X (B (B w)))) V i j k l=0 at q
      rw [block,mat w,mat (A w),mat (B w),mat (A (A w)),mat (B (A w)),mat (A (B w)),mat (B (B w))] at q
      exact q
    have q1 := eq 1 2 1 2;rw [cylinder_angular_axial_curvature] at q1
    have q2 := eq 0 2 1 2;rw [cylinder_two_axial_curvature] at q2
    have q3 := eq 0 1 0 2;rw [cylinder_two_radial_curvature] at q3
    exact ⟨(mul_eq_zero.mp q1).resolve_left nc,(mul_eq_zero.mp q2).resolve_left nc,(mul_eq_zero.mp q3).resolve_left nc⟩
  have axial (w : E) : R (B w)=0 ∧ F (B (B w))=0 := by
    have e := (equations w).1;rw [(pressures w).2.1,mul_zero,add_zero] at e
    by_cases z : h=0
    · have f0 : F (B (B w))=0 := (shape (B (B w))).2.2 z
      rw [f0,mul_zero,zero_sub,neg_eq_zero] at e
      exact ⟨(mul_eq_zero.mp e).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 nb)),f0⟩
    · have rz := (pressures w).2.2 z
      rw [rz,mul_zero,sub_zero] at e
      exact ⟨rz,(mul_eq_zero.mp e).resolve_left ndet⟩
  obtain ⟨rz,fz⟩ := axial u
  have sz := (equations u).2.1
  simp only [rz,(pressures u).2.1,(pressures (A u)).2.1,mul_zero,sub_zero,add_zero] at sz
  have wave := pitched_radial_shear_wave pos inj mem i cal block rf zf u
  change R (A (A u))=R u+R (B (B u)) at wave
  rw [(axial (B u)).1,add_zero] at wave
  have br := pitched_operator_bracket pos inj G H k l o rf zf u
  change B (A u)-A (B u)=B u at br
  have bs : S (B (A u))= -S (B u) := by
    let L := (fderiv ℝ (fun z=>screwTensorReading d G 1 z 0 1) o).comp E.subtypeL
    have q := congrArg L br
    change L (_-_)=_ at q; rw [map_sub] at q
    change S (B (A u))-S (A (B u))=S (B u) at q;rw [(pressures (B u)).1] at q;linarith
  have mix : 2*h*S (B u)=(a-b)*F (B u) := (shape (B u)).2.1
  have e := (equations u).2.2;rw [bs] at e
  have zero : det*(T (A (A u))-T u)=0 := by dsimp only [det] at e ⊢;linear_combination e+h*mix
  exact ⟨rz,(pressures u).2.1,fz,(mul_eq_zero.mp sz).resolve_left ndet,wave,sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left ndet)⟩
end
end Ericksen.Plane.CylinderModes
