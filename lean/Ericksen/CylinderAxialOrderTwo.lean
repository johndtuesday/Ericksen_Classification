import Ericksen.CylinderMomentChannels

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The three radial weights and the physical bracket force B squared to vanish and BA to equal minus B, in every multiplicity. -/
theorem split_axial_order_two (A B : E →L[ℝ] E) (split : radialSplit A) (br : ∀ u,B (A u)-A (B u)=B u) (u : E) :
    B (B u)=0 ∧ B (A u)= -B u := by
  have kill (s : ℝ) (a : s+2≠0) (b : s+1≠0) (c : s-1≠0) (x : E) (e : A x=s • x) : x=0 := by
    have h := (radial_resolvent_unique A split a b c 0 x).mp (by rw [e,sub_self])
    simpa using h
  have down {s : ℝ} {x : E} (e : A x=s • x) : A (B x)=(s-1) • B x := axial_lowers A.toLinearMap B.toLinearMap br e
  have low {x : E} (h : A x=(-2:ℝ) • x) : B x=0 := kill _ (by norm_num) (by norm_num) (by norm_num) _ (down h)
  obtain ⟨x,y,z,rfl,hx,hy,hz⟩ := split u
  have bx := low hx
  have mid : A (B y)=(-2:ℝ) • B y := by convert down hy using 1 <;> norm_num
  have hz' : A z=(1:ℝ) • z := by simpa using hz
  have bz := kill _ (by norm_num) (by norm_num) (by norm_num) _ (down hz')
  simp only [map_add,hx,hy,hz,map_smul,bx,bz,low mid,map_zero,smul_zero,zero_add,add_zero,neg_one_smul,map_neg,and_self]

/-- Three scalar observations suffice for all four moments through axial order three. The last observation is the plain second axial derivative of the value. -/
theorem three_scalar_moments (A B : E →L[ℝ] E) (F : E →L[ℝ] ℝ)
    (rad : ∀ u,F (radialCubicResidual A u)=0)
    (one : ∀ u,F (B (A u))= -F (B u)) (two : ∀ u,F (B (B u))=0)
    (u : E) (n : ℕ) (hn : n≤3) : F (axialMoment B n (radialCubicResidual A u))=0 := by
  interval_cases n
  · exact rad u
  · let K := F.comp B
    have h (v : E) : K (A v)= -K v := one v
    change K (radialCubicResidual A u)=0
    simp only [radialCubicResidual,map_sub,map_add,map_smul,smul_eq_mul]
    rw [h (A (A u)),h (A u),h u];ring
  · exact two _
  · exact two _

/-- Per-component radial cubic, first axial weight, and second axial vanishing at a stationary calibrated physical cylinder. The mixed angular component only needs its second axial value. -/
def cylinderChannelTest : Prop :=
  ∀ {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d), DimensionBound d →
    ∀ {G H k l : ℝ} {v},cylinderWitnessMark d G H k l v →
      (∃ i : Fin 3,l= -(d i*k) ∧ readCartesianState d G v=unitScrewThirdJet (screwLimitBlock d G H k i)) →
      let o := pureCoreInclusion v
      ∀ zf : screwStateField d G 1 o=0, ∀ rf : screwStateField d G 0 o=0,
      let A := (pitchedOperator pos inj G H k l o 0 rf).toContinuousLinearMap
      let B := (pitchedOperator pos inj G H k l o 1 zf).toContinuousLinearMap
      let h := cylindricalMatrix d G v 0 1
      ∀ (i j : Fin 3), ((i,j)=(0,2) ∨ (i,j)=(1,2) ∨ (i,j)=(if h=0 then 0 else 1,1)) →
        let F := (fderiv ℝ (fun x=>screwTensorReading d G 1 x i j) o).comp (idealTangent (screwLocus d G H k l) o).subtypeL
        (∀ u,F (B (B u))=0) ∧ ((i,j)≠(1,1) →
          (∀ u,F (radialCubicResidual A u)=0) ∧ ∀ u,F (B (A u))= -F (B u))

/-- The seven scalar identities at a mixed cylinder or nine at a diagonal one are equivalent to the entire archived Cartesian-jet test. -/
theorem cylinder_channels_iff_jet : cylinderChannelTest ↔ stationaryCylinderJetTest := by
  constructor
  · intro test d pos inj bound G H k l v w cal o zf rf A
    let B := (pitchedOperator pos inj G H k l o 1 zf).toContinuousLinearMap
    let C := cylindricalMatrix d G v
    have block := (witnessed_cylinder_pressure_data pos inj w).1
    have mem := witnessedMark_actual w
    apply tensor_moments_give_cubic_jet pos inj mem rf zf
    intro u m hm i j
    let y := axialMoment B m (radialCubicResidual A u)
    have flat (i j : Fin 3) (ij : (i,j)=(0,2) ∨ (i,j)=(1,2) ∨ (i,j)=(if C 0 1=0 then 0 else 1,1)) :
        matrixVariation (screwTensorReading d G 1) o y.val i j=0 := by
      obtain ⟨two,rest⟩ := test pos inj bound w cal zf rf i j ij
      by_cases pole : (i,j)=(1,1)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj pole
        by_cases h : m=2
        · subst m; exact two _
        · exact speed_cubic_moments pos inj mem block rf zf m (by omega) u
      · obtain ⟨rad,one⟩ := rest pole
        exact three_scalar_moments A B _ rad one two u m hm
    have zero := pitched_block_value_kernel pos inj mem block y (flat 0 2 (.inl rfl)) (flat 1 2 (.inr (.inl rfl))) (flat _ 1 (.inr (.inr rfl)))
    unfold screwWordVariation
    rw [screw_empty_word_tensor]
    exact congrArg (fun M : Mat=>M i j) zero
  · intro test d pos inj bound G H k l v w cal o zf rf A B h i j ij F
    have split := (pitched_split_iff_cartesian_jet_test pos inj (witnessedMark_actual w) rf).mpr (test pos inj bound w cal zf rf)
    have br : ∀ u,B (A u)-A (B u)=B u := pitched_operator_bracket pos inj G H k l o rf zf
    have laws := split_axial_order_two A B split br
    refine ⟨fun u=>by rw [(laws u).1,map_zero],fun _=>⟨?_,fun u=>by rw [(laws u).2,map_neg]⟩⟩
    intro u; simp [radialCubicResidual,(radial_split_iff_cubic A).mp split u]
end
end Ericksen.Plane.CylinderModes
