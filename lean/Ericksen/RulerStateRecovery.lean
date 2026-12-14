import Ericksen.RadiusRulerData
import Ericksen.NonaffineTangent

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Compatibility

/-- The selected directional derivatives in the 9+6+2 state, evaluated
by the manuscript's polynomial determining fields. -/
def selectedRotationJets (d : V) (s : Vec 17) : Prop :=
  (∀ j, let p := unpack (m:=3) (n:=9) (qSlot j)
    determining d p.1 s (into17 (into15 p.2))=secondBlock s j) ∧
  (∀ j, let p := unpack (m:=3) (n:=6) (tSlot j)
    determining d p.1 s (into17 (qIndex p.2))=thirdBlock s j)

theorem actual_selected_rotation_jets {d : V} {P : Set V} {e : Fin 3 → V → V}
    {x : V → Vec 9} (h : SmoothSystem P e x d) {z} (hz : z∈P) (r : ℝ) :
    selectedRotationJets d (dilation r (state17 e x z)) := by
  rw [←state_scale h hz]
  have H := h.scale r
  constructor
  · intro j
    let p := unpack (m:=3) (n:=9) (qSlot j)
    simpa only [p,determining,readout,secondBlock,thirdBlock,state17,state15,into17,into15,qIndex,tIndex,
      Fin.append_left,Fin.append_right,qValue,tauValue,jet] using (H.follows_circuit z hz p.1 (into17 (into15 p.2))).symm
  · intro j
    let p := unpack (m:=3) (n:=6) (tSlot j)
    simpa only [p,determining,readout,secondBlock,thirdBlock,state17,state15,into17,into15,qIndex,tIndex,
      Fin.append_left,Fin.append_right,qValue,tauValue,jet] using (H.follows_circuit z hz p.1 (into17 (qIndex p.2))).symm

private def spatialDir (i : Fin 3) : RulerData →L[ℝ] V :=
  (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

private def stateSlot (k : Fin 17) : RulerData →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℝ _ _)

/-- At any Cartesian ruler solution with the measured spatial Gram, the
nine actual Lie bracket components are the first nine state entries. -/
theorem ruler_measured_brackets {d : V} (unit : ∀ i,d i≠0) {T : V → RulerData} {x : V}
    (law : spatialLaw (cartesianRate d) T x) (metric : gram (T x).2.1 d) :
    measured (fun i y => (T y).2.1 i) d x=brackets (T x).1 := by
  let X := T x
  let e := fun i y => spatialDir i (T y)
  have der (i j : Fin 3) : fderiv ℝ (e j) x (e i x)=frameRate d (brackets X.1) X.2.1 i j := by
    have a := ((spatialDir j).hasFDerivAt.comp x (derivative_of_spatialLaw law)).fderiv
    change fderiv ℝ ((spatialDir j) ∘ T) x (X.2.1 i)=_
    rw [a,ContinuousLinearMap.comp_apply,cartesianDifferential_director d unit X metric]; rfl
  have skew (s : Vec 9) (i j k : Fin 3) : coeff s i j k= -coeff s j i k := by
    fin_cases i <;> fin_cases j <;> simp [coeff]
  have tors (s : Vec 9) (i j k : Fin 3) :
      gamma d s i j k-gamma d s j i k=coeff s i j k := by
    simp only [gamma,smul_eq_mul]
    rw [skew s j i k,skew s j k i,skew s k i j]
    field_simp [unit k]; ring
  have b (i j : Fin 3) : bracket (e i) (e j) x = ∑ k,coeff (brackets X.1) i j k • e k x := by
    funext a; simp only [bracket,der,Pi.sub_apply,frameRate,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [←Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro k _
    rw [←sub_mul,tors]; rfl
  have comp (i j : Fin 3) := (basis_tests metric unit).1
    (fun k => coeff (measured e d x) i j k-coeff (brackets X.1) i j k)
  have equal (i j k : Fin 3) : coeff (measured e d x) i j k=coeff (brackets X.1) i j k := by
    apply sub_eq_zero.mp
    apply congrFun (comp i j ?_) k
    intro a
    have sum := congrFun ((measured_brackets e d unit x metric i j).symm.trans (b i j)) a
    simpa only [sub_mul,Finset.sum_sub_distrib,sub_eq_zero,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using sum
  funext n
  obtain ⟨⟨p,k⟩,rfl⟩ := (finProdFinEquiv (m:=3) (n:=3)).surjective n
  fin_cases p
  · exact equal 0 1 k
  · exact equal 0 2 k
  · exact equal 1 2 k

/-- Remeasuring the recovered directors gives the entire original state.
The first and second selected derivative equations hold on an actual germ. -/
theorem ruler_measured_state {d : V} (unit : ∀ i,d i≠0) {T : V → RulerData} {x : V}
    (near : ∀ᶠ y in 𝓝 x,spatialLaw (cartesianRate d) T y ∧ gram (T y).2.1 d ∧
      selectedRotationJets d (T y).1) :
    let e := fun i y => (T y).2.1 i
    state17 e (measured e d) x=(T x).1 := by
  let e := fun i y => (T y).2.1 i
  let b := measured e d
  have first : b =ᶠ[𝓝 x] fun y => brackets (T y).1 :=
    near.mono fun _ h => ruler_measured_brackets unit h.1 h.2.1
  have der {y : V} (law : spatialLaw (cartesianRate d) T y) (metric : gram (T y).2.1 d) (i k) :
      along (e i) (fun z => (T z).1 k) y=determining d i (T y).1 k := by
    change fderiv ℝ ((stateSlot k) ∘ T) y ((T y).2.1 i)=_
    rw [((stateSlot k).hasFDerivAt.comp y (derivative_of_spatialLaw law)).fderiv,
      ContinuousLinearMap.comp_apply,cartesianDifferential_director d unit _ metric]; rfl
  have second : qValue e b =ᶠ[𝓝 x] fun y => secondBlock (T y).1 := by
    filter_upwards [first.eventuallyEq_nhds,near] with y eq h
    funext j
    let p := unpack (m:=3) (n:=9) (qSlot j)
    have eqj : (fun z => b z p.2) =ᶠ[𝓝 y] fun z => brackets (T z).1 p.2 := eq.mono fun _ a => congrFun a p.2
    change fderiv ℝ (fun z => b z p.2) y (e p.1 y)=_
    rw [eqj.fderiv_eq]
    exact (der h.1 h.2.1 p.1 _).trans (h.2.2.1 j)
  have third (j) : tauValue e b x j=thirdBlock (T x).1 j := by
    let p := unpack (m:=3) (n:=6) (tSlot j)
    have eqj : (fun z => qValue e b z p.2) =ᶠ[𝓝 x] fun z => secondBlock (T z).1 p.2 := second.mono fun _ a => congrFun a p.2
    change fderiv ℝ (fun z => qValue e b z p.2) x (e p.1 x)=_
    rw [eqj.fderiv_eq]
    have h := near.self_of_nhds
    exact (der h.1 h.2.1 p.1 _).trans (h.2.2.2 j)
  funext j
  induction j using @Fin.addCases 15 2 with
  | left i =>
    induction i using @Fin.addCases 9 6 with
    | left k => simpa only [state17,state15,Fin.append_left] using congrFun first.self_of_nhds k
    | right k => simpa only [state17,state15,Fin.append_left,Fin.append_right] using congrFun second.self_of_nhds k
  | right k => simpa only [state17,Fin.append_right] using third k

end
end Ericksen.Plane
