import Ericksen.MaterialDirectorReadings

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix
set_option maxHeartbeats 800000

/-- Physical Cartesian strain through order one in the fixed material basis. -/
def strainFirst (d : V) := extendJet (materialRate d) (fixedStrain d)

/-- Physical Cartesian strain through order two in the fixed material basis. -/
def strainSecond (d : V) := extendJet (materialRate d) (strainFirst d)

/-- All components of the first and second observations are analytic ambient functions. -/
theorem lower_strain_analytic (d : V) (X : MaterialFrameData) :
    AnalyticAt ℝ (strainFirst d) X ∧ AnalyticAt ℝ (strainSecond d) X := by
  have a := extend_analytic _ _ (fun i => material_rate_analytic d i X) (fixed_strain_analytic d X)
  exact ⟨a,extend_analytic _ _ (fun i => material_rate_analytic d i X) a⟩

/-- The first nine normalized bracket coordinates are recovered throughout a
physical germ from the first derivatives of the fixed-basis strain. -/
theorem recover_first_block {d : V} (inj : Function.Injective d) {M : V → MaterialFrameData}
    {e : Fin 3 → V → V} {x : V} (laws : ∀ᶠ y in 𝓝 x,MaterialDirectorLaw d M e y)
    (v : RulerColumns) (hemi : ∀ i,0<dotProduct ((M x).2 i) (v i)) :
    ∀ᶠ y in 𝓝 x,∀ s,firstDecoder d v s (strainFirst d (M y))=brackets (M y).1 s := by
  have signs := signed_columns_near inj laws v hemi
  filter_upwards [laws,signs,(eventually_eventually_nhds.mpr signs)] with y law sign near
  intro s
  let ij := unpack (m:=3) (n:=3) s
  have b := first_column_rate law v sign.1 (near.mono fun _ h => h.2)
  unfold firstDecoder strainFirst; dsimp only
  rw [b,b]; change dotProduct (_-_) (recoverColumn d (fixedStrain d (M y)) _ _)=_
  rw [sign.2,material_torsion _ law.metric]
  have slots (a k : Fin 3) : coeff (brackets (M y).1) (lo a) (hi a) k=brackets (M y).1 (idx a k) := by
    fin_cases a <;> rfl
  rw [slots,idx_unpack]

/-- The derivative of an ambient state slot along the true principal direction
is the corresponding determining polynomial. -/
theorem physical_state_slot {d : V} {M : V → MaterialFrameData} {e : Fin 3 → V → V} {y : V}
    (law : MaterialDirectorLaw d M e y) (i : Fin 3) (s : Fin 17) :
    fderiv ℝ (fun z => (M z).1 s) y (e i y)=determining d i (M y).1 s := by
  let π := (ContinuousLinearMap.proj s : Vec 17 →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ _ RulerColumns)
  change fderiv ℝ (π ∘ M) y _=_
  rw [(π.hasFDerivAt.comp y law.diff.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,law.principal]; rfl

/-- The six selected derivatives of the bracket block recover all six
second state entries on the same germ, using the physical selected-slot equations. -/
theorem recover_second_block {d : V} (inj : Function.Injective d) {M : V → MaterialFrameData}
    {e : Fin 3 → V → V} {x : V} (laws : ∀ᶠ y in 𝓝 x,MaterialDirectorLaw d M e y)
    (v : RulerColumns) (hemi : ∀ i,0<dotProduct ((M x).2 i) (v i)) :
    ∀ᶠ y in 𝓝 x,∀ s,secondDecoder d v s (strainSecond d (M y))=secondBlock (M y).1 s := by
  have prev := recover_first_block inj laws v hemi
  filter_upwards [laws,signed_columns_near inj laws v hemi,eventually_eventually_nhds.mpr prev] with y law sign germ
  intro s
  let ij := unpack (m:=3) (n:=9) (qSlot s)
  let J := strainFirst d
  let F := firstDecoder d v ij.2
  let Vdir := fun P : StrainOne => recoverColumn d P.1 ij.1 (v ij.1)
  have aj : DifferentiableAt ℝ J (M y) := (lower_strain_analytic d (M y)).1.differentiableAt
  have af : DifferentiableAt ℝ F (J (M y)) :=
    (first_decoder_analytic d v ij.2 (J (M y)) sign.1).differentiableAt
  have value : Vdir (J (M y))=(M y).2 ij.1 := sign.2 ij.1
  have eq : (F ∘ J) ∘ M =ᶠ[𝓝 y] fun z => (M z).1 (into17 (into15 ij.2)) := germ.mono fun _ h => h ij.2
  exact (read_principal_derivative law J F Vdir ij.1 aj af value).trans
    ((DFunLike.congr_fun (eq.fderiv_eq (𝕜:=ℝ)) (e ij.1 y)).trans
      ((physical_state_slot law ij.1 (into17 (into15 ij.2))).trans (law.selected.1 s)))

/-- The two third-order readings recover the final selected derivative entries
on the physical germ. -/
theorem recover_third_block {d : V} (inj : Function.Injective d) {M : V → MaterialFrameData}
    {e : Fin 3 → V → V} {x : V} (laws : ∀ᶠ y in 𝓝 x,MaterialDirectorLaw d M e y)
    (v : RulerColumns) (hemi : ∀ i,0<dotProduct ((M x).2 i) (v i)) :
    ∀ᶠ y in 𝓝 x,∀ s,thirdDecoder d v s (cartesianStrainJet d (M y))=thirdBlock (M y).1 s := by
  have prev := recover_second_block inj laws v hemi
  filter_upwards [laws,signed_columns_near inj laws v hemi,eventually_eventually_nhds.mpr prev] with y law sign germ
  intro s
  let ij := unpack (m:=3) (n:=6) (tSlot s)
  let J := strainSecond d
  let F := secondDecoder d v ij.2
  let Vdir := fun P : StrainTwo => recoverColumn d P.1.1 ij.1 (v ij.1)
  have aj : DifferentiableAt ℝ J (M y) := (lower_strain_analytic d (M y)).2.differentiableAt
  have af : DifferentiableAt ℝ F (J (M y)) :=
    (second_decoder_analytic d v ij.2 (J (M y)) sign.1).differentiableAt
  have value : Vdir (J (M y))=(M y).2 ij.1 := sign.2 ij.1
  have eq : (F ∘ J) ∘ M =ᶠ[𝓝 y] fun z => (M z).1 (into17 (qIndex ij.2)) := germ.mono fun _ h => h ij.2
  exact (read_principal_derivative law J F Vdir ij.1 aj af value).trans
    ((DFunLike.congr_fun (eq.fderiv_eq (𝕜:=ℝ)) (e ij.1 y)).trans
      ((physical_state_slot law ij.1 (into17 (qIndex ij.2))).trans (law.selected.2 s)))

/-- The third-order tensor decoder recovers the entire seventeen-slot frame
state at a physical point, with one triple of admissible fixed sign anchors. -/
theorem recover_seventeen {d : V} (inj : Function.Injective d) {M : V → MaterialFrameData}
    {e : Fin 3 → V → V} {x : V} (laws : ∀ᶠ y in 𝓝 x,MaterialDirectorLaw d M e y)
    (G : ℝ) (v : RulerColumns) (hemi : ∀ i,0<dotProduct ((M x).2 i) (v i)) (n : Fin 17) :
    decodeCartesianState d G v (cartesianStrainJet d (M x)) (.inl n)=(M x).1 n := by
  induction n using @Fin.addCases 15 2 with
  | left k =>
    induction k using @Fin.addCases 9 6 with
    | left s => simpa only [decodeCartesianState,Sum.elim_inl,Fin.append_left] using
        (recover_first_block inj laws v hemi).self_of_nhds s
    | right s => simpa only [decodeCartesianState,Sum.elim_inl,Fin.append_left,Fin.append_right] using
        (recover_second_block inj laws v hemi).self_of_nhds s
  | right s => simpa only [decodeCartesianState,Sum.elim_inl,Fin.append_right] using
      (recover_third_block inj laws v hemi).self_of_nhds s

end
end Ericksen.Plane.CylinderModes
