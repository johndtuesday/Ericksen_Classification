import Ericksen.StationaryCylinderShearModes

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility

/-- Cartesian forward divergence on first jets is a fixed linear sum of three derivative slots. -/
theorem forward_force_map (i : Fin 3) : forceReading false i=⇑(∑ a : Fin 3,(componentMap i a).comp (jetSlot (some a))) := by
  funext j
  change (∑ a,fderiv ℝ (componentMap i a) j.1 (j.2 a))=_
  simp only [ContinuousLinearMap.fderiv,ContinuousLinearMap.sum_apply];rfl

/-- The actual transverse curl equation is a signed sum of six measured second Cartesian word variations. -/
theorem pitched_transverse_curl_words {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {v} (i : Fin 3) (cal : readCartesianState d G v=unitScrewThirdJet (screwLimitBlock d G H k i))
    (u : idealTangent (screwLocus d G H k l) (pureCoreInclusion v)) :
    let W := screwWordVariation d G (pureCoreInclusion v) u.val
    (∑ a,W [0,a] 2 a)-(∑ a,W [2,a] 0 a)=0 := by
  intro W
  let L : StrainThree →L[ℝ] ℝ := (∑ a : Fin 3,wordProbe none (some 0) (some a) 2 a)-(∑ a : Fin 3,wordProbe none (some 2) (some a) 0 a)
  have eq : pressureJetRow G (.curl 0 2)=L := by
    funext j
    simp only [pressureJetRow,curlReading,jetPartial,forward_force_map,ContinuousLinearMap.fderiv,L,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sum_apply]; rfl
  have z := calibrated_pitched_pressure_kernel pos inj i cal u (.curl 0 2)
  dsimp only at z
  rw [eq,L.fderiv] at z
  simpa only [L,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sum_apply,screw_probe_variation] using z

/-- Linearized transverse equilibrium gives the radial square equation for the radial-axial shear with its exact second axial source, at both mixed and diagonal cylinders. -/
theorem pitched_radial_shear_wave {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {v} (mem : v∈actualLocus d G H k l) (i : Fin 3)
    (cal : readCartesianState d G v=unitScrewThirdJet (screwLimitBlock d G H k i))
    (block : cylindricalMatrix d G v=mixedStrainBlock a b h c)
    (rf : screwStateField d G 0 (pureCoreInclusion v)=0) (zf : screwStateField d G 1 (pureCoreInclusion v)=0)
    (u : idealTangent (screwLocus d G H k l) (pureCoreInclusion v)) :
    let o := pureCoreInclusion v
    let A := pitchedOperator pos inj G H k l o 0 rf
    let B := pitchedOperator pos inj G H k l o 1 zf
    let X := fun (w : idealTangent (screwLocus d G H k l) o)=>matrixVariation (screwTensorReading d G 1) o w.val
    X (A (A u)) 0 2=X u 0 2+X (B (B u)) 0 2 := by
  intro o A B X
  let T := idealTangent (screwLocus d G H k l) o
  let W := fun (w : T)=>screwWordVariation d G o w.val
  have val (w : T) (i j : Fin 3) : W w [] i j=X w i j := by unfold W screwWordVariation;rw [screw_empty_word_tensor];rfl
  have r (w : T) (q : List (Fin 3)) (i j : Fin 3) : W w (0::q) i j=W (A w) q i j-(q.length:ℝ)*W w q i j :=
    tangent_screw_word_meridian pos inj w 0 rf q i j
  have z (w : T) (q : List (Fin 3)) (i j : Fin 3) : W w (2::q) i j=W (B w) q i j := by
    have eq := tangent_screw_word_meridian pos inj w 1 zf q i j;change _=_-(0:ℝ)*_ at eq;simpa only [zero_mul,sub_zero] using eq
  have ang (w : T) (q : List (Fin 3)) (i j : Fin 3) : W w (1::q) i j=turnWord q i j (W w) := stationary_screw_angular_variation pos inj mem zf w q i j
  have member : o∈screwLocus d G H k l := by change pureCoreInclusion v∈_;rw [pure_core_inclusion_apply];exact pure_state_in_screw_locus mem
  have spec (w : T) : X w 2 0=X w 0 2 ∧ X w 2 2=0 ∧ X w 0 0= -X w 1 1 := by
    obtain ⟨M,sk,eq⟩ := screw_strain_commutator pos inj member w.property
    change X w=_ at eq;rw [show screwTensorReading d G 1 o=_ from (pure_screw_tensor d G v).trans block] at eq
    obtain ⟨sym,zz,rr,_⟩ := block_commutator_entries a b h c M sk
    rw [eq];exact ⟨congrArg (fun N : Mat=>N 0 2) sym,zz,rr⟩
  have ne (i : Fin 3) : mixedStrainBlock a b h c i i≠0 := by simpa only [←block] using (physical_strain_diagonal_pos pos inj mem i).ne'
  have speed (w : T) : X (A w) 1 1= -2*X w 1 1 := by
    rw [show X (A w) 1 1=_ from cylinder_angular_shear_flat d G block _,show X w 1 1=_ from cylinder_angular_shear_flat d G block _]
    exact pitched_speed_weight pos inj mem block rf zf (ne 1) (ne 2) w
  have law := pitched_transverse_curl_words pos inj i cal u
  change (∑ j,W u [0,j] 2 j)-(∑ j,W u [2,j] 0 j)=0 at law
  simp only [Fin.sum_univ_three,r,z,ang,turnWord,List.length_cons,List.length_nil,Nat.cast_one,Nat.cast_zero,
    zero_mul,one_mul,sub_zero,val,rotatedIndex,slotSign] at law
  simp [rotatedIndex,slotSign,(spec _).1,(spec _).2.1,(spec _).2.2,speed] at law
  linarith
end
end Ericksen.Plane.CylinderModes
