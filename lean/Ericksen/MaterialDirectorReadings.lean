import Ericksen.MaterialRulerGerm
import Ericksen.StrainJetDecoder

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix ScrewExterior

/-- Cartesian data and derivatives along the physical principal directors at one point. -/
structure MaterialDirectorLaw (d : V) (M : V → MaterialFrameData) (e : Fin 3 → V → V) (y : V) : Prop where
  diff : DifferentiableAt ℝ M y
  principal : ∀ i,fderiv ℝ M y (e i y)=materialDirectorRate d i (M y)
  metric : gram (M y).2 (fun _ => 1)
  selected : selectedRotationJets d (M y).1

/-- The normalized physical ruler satisfies the director law on a neighborhood
for every constant orthonormal choice of material Cartesian frame. -/
theorem actual_director_law {d : V} (f : BasedFrame d) {r : ℝ} (hr : 0<r)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (D : Mat) (ort : gram D (fun _ => 1)) :
    let T := radiusRulers f r
    ∀ᶠ y in 𝓝 (0:V),MaterialDirectorLaw d (inMaterialRuler D ∘ T) (fun i y => (T y).2.1 i) y := by
  intro T
  filter_upwards [physical_ruler_laws f hr pos inj] with y hy
  obtain ⟨law,g,h,sel⟩ := hy
  refine ⟨(inMaterialRuler D).differentiableAt.comp y law.1,?_,material_ruler_orthogonal ort _ h,sel⟩
  intro i
  rw [((inMaterialRuler D).hasFDerivAt.comp y (derivative_of_spatialLaw law)).fderiv,
    ContinuousLinearMap.comp_apply,cartesianDifferential_director d (fun j => (pos j).ne') _ g,
    material_ruler_rate]
  rfl

/-- The orthogonal principal coefficients invert the change from principal
to fixed Cartesian differentiation on the finite-state fields. -/
theorem material_rate_expansion (d : V) (X : MaterialFrameData) (gr : gram X.2 (fun _ => 1)) (i : Fin 3) :
    ∑ a,X.2 i a • materialRate d a X=materialDirectorRate d i X := by
  simp only [materialRate,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_smul,gr i _]
  simp [ite_smul]

/-- A principal derivative computed from one more Cartesian jet agrees with
the derivative of the decoded physical germ. The equality only needs the
reconstructed principal components at this one point. -/
theorem read_principal_derivative {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {d : V} {M : V → MaterialFrameData} {e : Fin 3 → V → V} {y : V}
    (law : MaterialDirectorLaw d M e y) (J : MaterialFrameData → E) (f : E → F) (v : E → V) (i : Fin 3)
    (aj : DifferentiableAt ℝ J (M y)) (af : DifferentiableAt ℝ f (J (M y))) (value : v (J (M y))=(M y).2 i) :
    jetDirectional v f (extendJet (materialRate d) J (M y))=
      fderiv ℝ ((f ∘ J) ∘ M) y (e i y) := by
  rw [directional_chain _ _ _ _ aj af,value,material_rate_expansion _ _ law.metric,
    fderiv_comp _ (af.comp _ aj) law.diff,ContinuousLinearMap.comp_apply,law.principal]

/-- The fixed anchor recovers every column near a true point while the three
inner products at the marked point are positive. -/
theorem signed_columns_near {d : V} (inj : Function.Injective d) {M : V → MaterialFrameData}
    {e : Fin 3 → V → V} {x : V} (laws : ∀ᶠ y in 𝓝 x, MaterialDirectorLaw d M e y)
    (v : RulerColumns) (hemi : ∀ i,0<dotProduct ((M x).2 i) (v i)) :
    ∀ᶠ y in 𝓝 x,anchorPositive d v (fixedStrain d (M y)) ∧
      ∀ i,recoverColumn d (fixedStrain d (M y)) i (v i)=(M y).2 i := by
  have cont := laws.self_of_nhds.diff.continuousAt
  have allpos : ∀ᶠ y in 𝓝 x,∀ i,0<dotProduct ((M y).2 i) (v i) := by
    apply Filter.eventually_all.mpr; intro i
    have c : ContinuousAt (fun y => dotProduct ((M y).2 i) (v i)) x :=
      (show Continuous (fun X : MaterialFrameData => dotProduct (X.2 i) (v i)) from
        continuous_finset_sum _ fun a _ => ((continuous_apply a).comp ((continuous_apply i).comp continuous_snd)).mul continuous_const).continuousAt.comp cont
    exact c.eventually (Ioi_mem_nhds (hemi i))
  filter_upwards [laws,allpos] with y h hy
  let Q : Mat := transpose (M y).2
  have unit : Q.transpose*Q=1 := (gram_unit_matrix _).1 h.metric
  refine ⟨fun i => ?_,fun i => recover_on_hemisphere d inj Q unit i _ (hy i)⟩
  unfold fixedStrain
  rw [filtered_anchor d inj _ unit,dotProduct_smul,smul_eq_mul,dotProduct_comm (v i)]
  exact mul_pos (hy i) (hy i)

/-- Along a principal direction the three recovered column derivatives
give the material Levi-Civita connection in the signed fixed basis. -/
theorem first_column_rate {d : V} {M : V → MaterialFrameData} {e : Fin 3 → V → V} {y : V}
    (law : MaterialDirectorLaw d M e y) (v : RulerColumns) (pos : anchorPositive d v (fixedStrain d (M y)))
    (cols : ∀ᶠ z in 𝓝 y,∀ i,recoverColumn d (fixedStrain d (M z)) i (v i)=(M z).2 i) (i j : Fin 3) :
    jetDirectional (fun C : RulerColumns => recoverColumn d C i (v i)) (fun C : RulerColumns => recoverColumn d C j (v j))
        (extendJet (materialRate d) (fixedStrain d) (M y))=frameRate (fun _ => 1) (brackets (M y).1) (M y).2 i j := by
  let π := (ContinuousLinearMap.proj j : RulerColumns →L[ℝ] V).comp
    (ContinuousLinearMap.snd ℝ (Vec 17) RulerColumns)
  rw [read_principal_derivative law _ _ _ i (fixed_strain_analytic _ _).differentiableAt
    (recover_column_analytic d j (v j) _ (pos j)).differentiableAt (cols.self_of_nhds i)]
  have eq : ((fun C : RulerColumns => recoverColumn d C j (v j)) ∘ fixedStrain d) ∘ M =ᶠ[𝓝 y] π ∘ M :=
    cols.mono fun _ h => h j
  rw [eq.fderiv_eq,((π.hasFDerivAt).comp y law.diff.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,law.principal]
  rfl

/-- Antisymmetrizing the material connection and reading a principal
component gives the stored bracket coefficient. -/
theorem material_torsion (X : MaterialFrameData) (unit : gram X.2 (fun _ => 1)) (i j k : Fin 3) :
    dotProduct (frameRate (fun _ => 1) (brackets X.1) X.2 i j-
      frameRate (fun _ => 1) (brackets X.1) X.2 j i) (X.2 k)=coeff (brackets X.1) i j k := by
  let s := brackets X.1
  have skew (a b c : Fin 3) : coeff s a b c= -coeff s b a c := by fin_cases a <;> fin_cases b <;> simp [coeff]
  rw [sub_dotProduct]
  have read (a b : Fin 3) : dotProduct (frameRate (fun _ => 1) s X.2 a b) (X.2 k)=gamma (fun _ => 1) s a b k :=
    (dot_combination unit (gamma (fun _ => 1) s a b) k).trans (mul_one _)
  change dotProduct (frameRate _ s _ i j) _-dotProduct (frameRate _ s _ j i) _=_
  rw [read,read]; change gamma _ s i j k-gamma _ s j i k=coeff s i j k
  simp only [gamma,smul_eq_mul,one_mul,mul_one]
  rw [skew j i k,skew j k i,skew k i j]; ring

end
end Ericksen.Plane.CylinderModes
