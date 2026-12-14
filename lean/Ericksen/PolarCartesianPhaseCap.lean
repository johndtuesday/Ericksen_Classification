import Ericksen.PolarPhaseWordAtMark
namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Uniform Cartesian ordered partials of one physical phase component.
Multiplication by r to the word length, followed by division by r, also
includes the linear value estimate when the word is empty. -/
def PolePhaseWordBound {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S)
    (e : ℝ) (w : List (Fin 2)) (v : Fin 2) (z : poleSide e) (B : ℝ) : Prop :=
  let F := poleShellHorizontalComponent g z.val v
  let x := poleShellPlanarPoint z.val
  let r := poleSideRadius z
  ContDiffAt ℝ w.length F x ∧ (r⁻¹*r^w.length)*|polePlaneWord w F x| ≤ B

/-- Every fixed ordered horizontal Cartesian derivative of the true phase has
the scale r to the power one minus its order on a full lifted cap at either
genuine endpoint. Annular control alone suffices for the coherent family. -/
theorem pole_physical_phase_word_cap {d c q U spinRate S e} (g : DevelopedPolarFamily d c q U spinRate S)
    (pole : e=0 ∨ e=Real.pi) (jet : PoleAnnularControl g e) (w : List (Fin 2)) (v : Fin 2) :
    ∃ u>0, ∃ B : ℝ,0≤B ∧ ∀ z : poleSide e,poleSideRadius z≤u → PolePhaseWordBound g e w v z B := by
  by_contra fail
  have bad (n : ℕ) : ∃ z : poleSide e, poleSideRadius z≤poleDyadic n ∧ ¬PolePhaseWordBound g e w v z n := by
    by_contra! no; exact fail ⟨poleDyadic n,pow_pos (by norm_num) _,n,Nat.cast_nonneg _,no⟩
  choose u rad large using bad
  let z := fun n => (u n).val
  have small : Tendsto (fun n => poleSideRadius (u n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => (Real.sin_pos_of_pos_of_lt_pi (z n).property.1.1 (z n).property.1.2).le) rad
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num))
  obtain ⟨σ,θ,k,a,mono,ct,wind,full⟩ := jet z (pole_side_toward pole u small)
  let p : P := ![0,a]
  have hp : p∈poleLogDisk (Real.log (3/2)) := Real.log_pos (by norm_num)
  obtain ⟨R,pr,_,J,jets⟩ := full p hp
  let r := fun n => Real.sin (z (σ (n+J))).val.1
  let A := fun n y => (r n)⁻¹ * poleDevelopedCartesian g
    (poleZoomLabel (r n) (Real.cos (z (σ (n+J))).val.1) (k (n+J)) (sliceMap y)) v
  have reg : UniformJets w.length (ball p R) A :=
    (jets w.length).map isOpen_ball (ContinuousLinearMap.proj v)
  obtain ⟨B,_,bd⟩ := (pole_log_word_jets w 0 (by simpa using reg)).values
  have loc : Tendsto (fun n => (![0,θ (n+J)]:P)) atTop (𝓝 p) := by
    apply tendsto_pi_nhds.mpr;intro i;fin_cases i
    · exact tendsto_const_nhds
    · exact ct.comp (tendsto_add_atTop_nat J)
  obtain ⟨N,high⟩ := exists_nat_gt B
  obtain ⟨n,inside,late⟩ := ((loc.eventually (ball_mem_nhds p pr)).and (eventually_ge_atTop N)).exists
  let j := n+J
  obtain ⟨smooth,eq⟩ := pole_phase_word_at_mark g (z (σ j)) (θ j) (k j) (wind j) w v (reg.regular n _ inside)
  have h := bd n _ inside
  change ‖poleLogWord w (A n) (![0,θ j]:P)‖≤B at h
  change poleLogWord w (A n) _ = _ at eq
  rw [Real.norm_eq_abs,eq,abs_mul,abs_of_nonneg (by
    have : 0 < Real.sin (z (σ j)).val.1 := Real.sin_pos_of_pos_of_lt_pi (z _).property.1.1 (z _).property.1.2
    positivity)] at h
  have hi : N≤σ j := late.trans ((Nat.le_add_right n J).trans (mono.id_le j))
  exact large (σ j) ⟨smooth,h.trans (high.le.trans (by exact_mod_cast hi))⟩

/-- At every fixed derivative order one cap and one constant suffice for
both components, all ordered coordinate words, and every real lifted longitude. -/
theorem pole_physical_phase_order_cap {d c q U spinRate S e} (g : DevelopedPolarFamily d c q U spinRate S)
    (pole : e=0 ∨ e=Real.pi) (jet : PoleAnnularControl g e) (m : ℕ) :
    ∃ u>0, ∃ B : ℝ,0≤B ∧ ∀ z : poleSide e,poleSideRadius z≤u →
      ∀ (w : Fin m → Fin 2) v, PolePhaseWordBound g e (List.ofFn w) v z B := by
  classical
  let I := (Fin m → Fin 2) × Fin 2
  have each (i : I) := pole_physical_phase_word_cap g pole jet (List.ofFn i.1) i.2
  choose u pu C _ h using each
  obtain ⟨B,pB,major⟩ := pole_finite_majorant C
  let t : ℝ := Finset.univ.inf' Finset.univ_nonempty u
  have pos : 0<t := (Finset.lt_inf'_iff _).mpr fun i _ => pu i
  refine ⟨t,pos,B,pB,?_⟩
  intro z hz w v
  let i : I := (w,v)
  have le : t≤u i := Finset.inf'_le _ (Finset.mem_univ i)
  exact ⟨(h i z (hz.trans le)).1, (h i z (hz.trans le)).2.trans (major i)⟩

/-- The actual horizontal phase Hessians have precisely one radius factor.
The cap is shared by both output components and all four ordered input pairs. -/
theorem pole_physical_phase_hessians {d c q U spinRate S e} (g : DevelopedPolarFamily d c q U spinRate S)
    (pole : e=0 ∨ e=Real.pi) (jet : PoleAnnularControl g e) :
    ∃ u>0, ∃ B : ℝ,0≤B ∧ ∀ z : poleSide e,poleSideRadius z≤u → ∀ v a b : Fin 2,
      let F := poleShellHorizontalComponent g z.val v
      let x := poleShellPlanarPoint z.val
      ContDiffAt ℝ 2 F x ∧ poleSideRadius z * |dir (basisVector a) (dir (basisVector b) F) x| ≤ B := by
  obtain ⟨u,pu,B,pB,h⟩ := pole_physical_phase_order_cap g pole jet 2
  refine ⟨u,pu,B,pB,?_⟩
  intro z hz v a b
  have h2 := h z hz ![a,b] v
  have pr : poleSideRadius z≠0 := (Real.sin_pos_of_pos_of_lt_pi z.val.property.1.1 z.val.property.1.2).ne'
  simpa [PolePhaseWordBound,List.ofFn_succ,polePlaneWord,pow_two,←mul_assoc,pr] using h2
end
end Ericksen.Plane.Dilation
