import Ericksen.UniformSignedSourceBand

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility
local notation "E₂₂" => (AugmentedIndex ⊕ Fin 2 → ℝ)

/-- On either fixed orientation branch the corrected director coordinates
are analytic functions of the full signed state. -/
theorem screw_director_entry_analytic (G σ : ℝ) (a b : Fin 3) (x : E₂₂) :
    AnalyticAt ℝ (fun z=>screwDirectorReading G σ z a b) x := by
  have core : AnalyticAt ℝ (fun z : E₂₂=>fun i : AugmentedIndex=>z (.inl i)) x :=
    AnalyticAt.pi fun i=>(ContinuousLinearMap.proj (Sum.inl i : AugmentedIndex ⊕ Fin 2) : E₂₂ →L[ℝ] ℝ).analyticAt _
  have raw (i j : Fin 3) := (scalar_poly_analytic (basisPoly G i j) _).comp core
  have pitch := (ContinuousLinearMap.proj (Sum.inr 0 : AugmentedIndex ⊕ Fin 2) : E₂₂ →L[ℝ] ℝ).analyticAt x
  fin_cases a
  · exact raw 0 b
  · simpa only [div_eq_mul_inv] using (raw 1 b).sub ((pitch.mul (analyticAt_const (v:=(Real.sqrt G)⁻¹))).mul (analyticAt_const.mul (raw 2 b)))
  · exact analyticAt_const.mul (raw 2 b)

/-- The third Cartesian strain jet and both normalized pitch coordinates
form a joint analytic observation on the enlarged ambient state space. -/
def pitchedJetReading (d : V) (G : ℝ) (x : E₂₂) : StrainThree × (Fin 2 → ℝ) :=
  (screwCartesianJet d G 1 x,fun i=>x (.inr i))

/-- Analyticity of the joint signed-ruler observation includes pitch zero. -/
theorem pitched_jet_reading_analytic (d : V) (G : ℝ) (x : E₂₂) : AnalyticAt ℝ (pitchedJetReading d G) x := by
  have initial : AnalyticAt ℝ (screwMaterialInitial G 1) x :=
    (AnalyticAt.pi fun i=>(ContinuousLinearMap.proj (Sum.inl (.inl i) : AugmentedIndex ⊕ Fin 2) : E₂₂ →L[ℝ] ℝ).analyticAt x).prod
      (AnalyticAt.pi fun i=>AnalyticAt.pi fun a=>screw_director_entry_analytic G 1 a i x)
  exact ((cartesian_strain_analytic d _).comp initial).prod (AnalyticAt.pi fun i=>
    (ContinuousLinearMap.proj (Sum.inr i : AugmentedIndex ⊕ Fin 2) : E₂₂ →L[ℝ] ℝ).analyticAt x)

/-- Reattach the two measured pitches after decoding the signed twenty-entry core. -/
def decodePitchedJet (d : V) (G : ℝ) (v : RulerColumns) (y : StrainThree × (Fin 2 → ℝ)) : E₂₂ :=
  Sum.elim (decodeScrewCore d G v (y.2 0) y.1) y.2

/-- The full inverse is analytic on each admissible director hemisphere. -/
theorem decode_pitched_jet_analytic (d : V) (G : ℝ) (v : RulerColumns) (y : StrainThree × (Fin 2 → ℝ))
    (ok : anchorPositive d v y.1.1.1.1) : AnalyticAt ℝ (decodePitchedJet d G v) y := by
  have old := (cartesian_decoder_analytic d G v y.1 ok).comp (analyticAt_fst : AnalyticAt ℝ Prod.fst y)
  have eval (i : Fin 2) := ((ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ).analyticAt y.2).comp (analyticAt_snd : AnalyticAt ℝ Prod.snd y)
  apply AnalyticAt.pi; intro i
  cases i with
  | inr j => exact eval j
  | inl a =>
    have val (i : AugmentedIndex) := ((ContinuousLinearMap.proj i : (AugmentedIndex → ℝ) →L[ℝ] ℝ).analyticAt _).comp old
    cases a with
    | inl i => exact val (.inl i)
    | inr i =>
      have j3 : AnalyticAt ℝ (fun z : StrainThree × (Fin 2 → ℝ)=>z.1) y := analyticAt_fst
      have j2 : AnalyticAt ℝ (fun z : StrainThree × (Fin 2 → ℝ)=>z.1.1) y :=
        (analyticAt_fst : AnalyticAt ℝ (Prod.fst : StrainThree → StrainTwo) y.1).comp j3
      have j1 : AnalyticAt ℝ (fun z : StrainThree × (Fin 2 → ℝ)=>z.1.1.1) y :=
        (analyticAt_fst : AnalyticAt ℝ (Prod.fst : StrainTwo → StrainOne) y.1.1).comp (x:=y) j2
      have tensor : AnalyticAt ℝ (fun z : StrainThree × (Fin 2 → ℝ)=>z.1.1.1.1) y :=
        (analyticAt_fst : AnalyticAt ℝ (Prod.fst : StrainOne → RulerColumns) y.1.1.1).comp (x:=y) j1
      have col : AnalyticAt ℝ (fun z : StrainThree × (Fin 2 → ℝ)=>recoverColumn d z.1.1.1.1 i (v i)) y :=
        AnalyticAt.comp (g:=fun M : RulerColumns=>recoverColumn d M i (v i)) (f:=fun z : StrainThree × (Fin 2 → ℝ)=>z.1.1.1.1) (x:=y) (recover_column_analytic d i (v i) _ (ok i)) tensor
      exact (val (.inr i)).add ((eval 0).mul (((ContinuousLinearMap.proj 2 : V →L[ℝ] ℝ).analyticAt _).comp col))

/-- At every actual state in the enlarged fixed-data locus the observation
has an exact inverse with any compatible signed director anchors. -/
theorem pitched_jet_recovery_at_actual {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) {G H k l : ℝ}
    {x : E₂₂} (mem : x∈screwLocus d G H k l) (v : RulerColumns)
    (sign : ∀ i,0<dotProduct ((screwDirectorReading G 1 x).transpose i) (v i)) :
    decodePitchedJet d G v (pitchedJetReading d G x)=x := by
  obtain ⟨f,s,t,c,r,pr,ss,_,hg,_,axis,rad,push,_,_,rfl⟩ := mem
  subst G
  have rec := screw_cartesian_core_recovery f pos inj s t ss push axis pr rad v
  rw [physical_material_orientation f pos inj pr] at rec
  funext j
  cases j with
  | inl a => exact congrFun (rec sign) a
  | inr a => rfl

/-- At each pure actual state the differential of the joint observation
has a left inverse on the entire pitch-varying ideal tangent. This also
covers tangent vectors for which no integrating physical curve is given. -/
theorem pitched_tangent_jet_left_inverse {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {v} (mem : v∈actualLocus d G H k l) :
    let o : E₂₂ := Sum.elim v (fun _=>0)
    let E := (directionMatrix G v).transpose
    let J := pitchedJetReading d G
    ∀ ξ : idealTangent (screwLocus d G H k l) o,
      fderiv ℝ (decodePitchedJet d G E) (J o) (fderiv ℝ J o ξ.val)=ξ.val := by
  intro o E J ξ
  have D : screwDirectorReading G 1 o=directionMatrix G v := by
    ext i j; fin_cases i <;> simp [o,screwDirectorReading,correctPitchRows,directionMatrix]
  have core : screwMaterialInitial G 1 o=materialInitial G v := Prod.ext rfl (congrArg Matrix.transpose D)
  have ok := (realized_pure_anchor_decode pos inj mem).1
  have ar := pitched_jet_reading_analytic d G o
  have aj : AnalyticAt ℝ (decodePitchedJet d G E) (J o) := by
    apply decode_pitched_jet_analytic
    change anchorPositive d E (cartesianStrainJet d (screwMaterialInitial G 1 o)).1.1.1
    rwa [core]
  apply recovery_differential ξ.property J _ ar aj
  have hemi (i) : ∀ᶠ x in 𝓝 o,0<dotProduct ((screwDirectorReading G 1 x).transpose i) (E i) := by
    have reg : ContinuousAt (fun x : E₂₂=>dotProduct ((screwDirectorReading G 1 x).transpose i) (E i)) o :=
      (Finset.univ.analyticAt_sum fun a _=>(screw_director_entry_analytic G 1 a i o).mul (analyticAt_const (v:=E i a))).continuousAt
    apply reg.eventually (lt_mem_nhds ?_)
    change 0<dotProduct ((screwDirectorReading G 1 o).transpose i) (E i)
    rw [D]; exact (local_spectral_sign pos inj mem i).2.self_of_nhds
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Filter.eventually_all.mpr hemi)] with x hx he
  exact pitched_jet_recovery_at_actual pos inj hx E he

end
end Ericksen.Plane.CylinderModes
