import Ericksen.MaterialCartesianRates

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix ScrewExterior

/-- Tensor jet spaces, in increasing order. -/
abbrev StrainOne := MaterialJet RulerColumns
abbrev StrainTwo := MaterialJet StrainOne
abbrev StrainThree := MaterialJet StrainTwo

/-- The nine normalized Lie-bracket coefficients from the first Cartesian
strain jet in a signed spectral chart. The material metric is the identity. -/
def firstDecoder (d : V) (v : RulerColumns) (s : Fin 9) (j : StrainOne) : ℝ :=
  let col := fun i (C : RulerColumns) => recoverColumn d C i (v i)
  let ij := unpack (m:=3) (n:=3) s
  let a := lo ij.1
  let b := hi ij.1
  dotProduct (jetDirectional (col a) (col b) j-jetDirectional (col b) (col a) j) (col ij.2 j.1)

/-- The six selected derivatives of bracket entries, computed on the second jet. -/
def secondDecoder (d : V) (v : RulerColumns) (s : Fin 6) (j : StrainTwo) : ℝ :=
  let ij := unpack (m:=3) (n:=9) (qSlot s)
  jetDirectional (fun p : StrainOne => recoverColumn d p.1 ij.1 (v ij.1)) (firstDecoder d v ij.2) j

/-- The two selected derivatives of the six second entries, on the third jet. -/
def thirdDecoder (d : V) (v : RulerColumns) (s : Fin 2) (j : StrainThree) : ℝ :=
  let ij := unpack (m:=3) (n:=6) (tSlot s)
  jetDirectional (fun p : StrainTwo => recoverColumn d p.1.1 ij.1 (v ij.1)) (secondDecoder d v ij.2) j

/-- Exactly the base-point inequalities needed to choose the three signed eigenlines. -/
def anchorPositive (d : V) (v C : RulerColumns) : Prop :=
  ∀ i,0<dotProduct (v i) ((principalProjector d C i).mulVec (v i))

/-- First-order bracket decoding is analytic at each admissible tensor jet. -/
theorem first_decoder_analytic (d : V) (v : RulerColumns) (s : Fin 9) (j : StrainOne)
    (pos : anchorPositive d v j.1) : AnalyticAt ℝ (firstDecoder d v s) j := by
  let col := fun i (C : RulerColumns) => recoverColumn d C i (v i)
  have ac (i) : AnalyticAt ℝ (col i) j.1 := recover_column_analytic _ _ _ _ (pos i)
  let ik := unpack (m:=3) (n:=3) s
  have ab (a b : Fin 3) := directional_analytic (col a) (col b) j (ac a) (ac b)
  have sub := (ab (lo ik.1) (hi ik.1)).sub (ab (hi ik.1) (lo ik.1))
  have rhs := (ac ik.2).comp (analyticAt_fst : AnalyticAt ℝ (Prod.fst : StrainOne → RulerColumns) j)
  unfold firstDecoder dotProduct; dsimp only
  apply Finset.univ.analyticAt_sum; intro k _
  let π := (ContinuousLinearMap.proj k : V →L[ℝ] ℝ)
  exact ((π.analyticAt _).comp sub).mul ((π.analyticAt _).comp rhs)

/-- Second-order decoding is analytic under the same order-zero sign conditions. -/
theorem second_decoder_analytic (d : V) (v : RulerColumns) (s : Fin 6) (j : StrainTwo)
    (pos : anchorPositive d v j.1.1) : AnalyticAt ℝ (secondDecoder d v s) j := by
  unfold secondDecoder; dsimp only
  apply directional_analytic
  · exact (recover_column_analytic _ _ _ _ (pos _)).comp analyticAt_fst
  · exact first_decoder_analytic _ _ _ _ pos

/-- Third-order decoding is analytic under the same order-zero sign conditions. -/
theorem third_decoder_analytic (d : V) (v : RulerColumns) (s : Fin 2) (j : StrainThree)
    (pos : anchorPositive d v j.1.1.1) : AnalyticAt ℝ (thirdDecoder d v s) j := by
  unfold thirdDecoder; dsimp only
  apply directional_analytic
  · exact ((recover_column_analytic _ _ _ _ (pos _)).comp analyticAt_fst).comp analyticAt_fst
  · exact second_decoder_analytic _ _ _ _ pos

/-- Assemble all seventeen graded state entries and three normalized velocity
entries from one third-order strain jet and the fixed signed anchors. -/
def decodeCartesianState (d : V) (G : ℝ) (v : RulerColumns) (j : StrainThree) : AugmentedIndex → ℝ :=
  Sum.elim (Fin.append (Fin.append (fun s => firstDecoder d v s j.1.1)
    (fun s => secondDecoder d v s j.1)) (fun s => thirdDecoder d v s j))
    (fun i => Real.sqrt G * recoverColumn d j.1.1.1 i (v i) 1)

/-- The full twenty-coordinate decoder is an analytic ambient map locally
where all three anchor projections are positive. -/
theorem cartesian_decoder_analytic (d : V) (G : ℝ) (v : RulerColumns) (j : StrainThree)
    (pos : anchorPositive d v j.1.1.1) : AnalyticAt ℝ (decodeCartesianState d G v) j := by
  apply AnalyticAt.pi; rintro (n|i)
  · induction n using @Fin.addCases 15 2 with
    | left k =>
      induction k using @Fin.addCases 9 6 with
      | left s =>
        simpa only [decodeCartesianState,Sum.elim_inl,Fin.append_left] using
          (((first_decoder_analytic d v s _ pos).comp analyticAt_fst).comp
            (analyticAt_fst : AnalyticAt ℝ (Prod.fst : StrainThree → StrainTwo) j))
      | right s =>
        simpa only [decodeCartesianState,Sum.elim_inl,Fin.append_left,Fin.append_right] using
          ((second_decoder_analytic d v s _ pos).comp
            (analyticAt_fst : AnalyticAt ℝ (Prod.fst : StrainThree → StrainTwo) j))
    | right s => simpa only [decodeCartesianState,Sum.elim_inl,Fin.append_right] using third_decoder_analytic d v s j pos
  · have c := (((recover_column_analytic d i (v i) j.1.1.1 (pos i)).comp analyticAt_fst).comp analyticAt_fst).comp
        (analyticAt_fst : AnalyticAt ℝ (Prod.fst : StrainThree → StrainTwo) j)
    exact analyticAt_const.mul (((ContinuousLinearMap.proj (1 : Fin 3) : V →L[ℝ] ℝ).analyticAt _).comp c)

end
end Ericksen.Plane.CylinderModes
