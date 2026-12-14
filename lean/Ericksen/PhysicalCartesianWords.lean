import Ericksen.CartesianWordCalculus

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix
open scoped ContDiff

/-- In the based ruler the state reading at every finite order is precisely
the corresponding ordered derivative of the actual normalized placement strain. -/
theorem marked_word_measured {d : V} (f : BasedFrame d) (s t : Generator 0) {r : ℝ} (hr : 0<r)
    (ss : s.spin≠0) (pure : dot s.spin s.translation=0) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (push : forwardMatch f s t) (rad : speedSq s f.chart.base.coords=r^2*dot s.spin s.spin)
    (w : List (Fin 3)) (i j : Fin 3) :
    let D := physicalDirections f s r
    let C := placementStrain (cartesianPlacement f r D)
    markedWord d (dot s.spin s.spin) w i j (normMark f t r)=rulerWord basisVector (fun z => C z i j) w 0 := by
  intro D C
  let P := cartesianPlacement f r D
  let M := (inMaterialRuler D ∘ radiusRulers f r) ∘ P
  let F := fun Y => fixedStrain d Y i j
  have data := actual_material_coordinates f hr pos inj D (physical_directions_gram f s hr ss pure pos inj rad)
  have patch : ∀ᶠ z in 𝓝 (0:V), DifferentiableAt ℝ M z ∧ ∀ a, fderiv ℝ M z (basisVector a)=(1:ℝ) • materialRate d a (M z) := by
    simpa only [one_smul] using data.mono (fun _ h => And.intro h.1 h.2.1)
  have reg (v) : ∀ᶠ z in 𝓝 (0:V), DifferentiableAt ℝ (cartWord (materialRate d) F v) (M z) :=
    Eventually.of_forall fun z => (cart_word_analytic (fun a => material_rate_analytic d a _) (((componentMap i j).analyticAt _).comp (fixed_strain_analytic d _)) v).differentiableAt
  have eq : (fun z => C z i j) =ᶠ[𝓝 (0:V)] F ∘ M := data.mono fun z h => congrArg (fun N : Mat => N i j) h.2.2
  have val := ((cart_word_congr (fun a _ => basisVector a) eq w).trans (scaled_word_transport _ _ M 1 patch F reg w)).self_of_nhds
  simpa only [M,Function.comp_apply,one_pow,one_mul,cartesian_placement_zero,physical_material_initial f s t hr pos inj push,markedWord,rulerWord,P,D] using val.symm

/-- Replacing the normalized Cartesian ruler by the original ruler multiplies
an order-n derivative by radius to the power n. -/
theorem marked_word_original {d : V} (f : BasedFrame d) (s t : Generator 0) {r : ℝ} (hr : 0<r)
    (ss : s.spin≠0) (pure : dot s.spin s.translation=0) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (push : forwardMatch f s t) (rad : speedSq s f.chart.base.coords=r^2*dot s.spin s.spin)
    (w : List (Fin 3)) (i j : Fin 3) :
    let D := physicalDirections f s r
    markedWord d (dot s.spin s.spin) w i j (normMark f t r)=
      r^w.length*rulerWord D (fun y => sourceGram f D y i j) w f.chart.base.coords := by
  intro D
  let X := rulerPoint f.chart.base.coords r D
  let T := fun y => sourceGram f D y i j
  have deriv (z : V) := ruler_point_derivative f.chart.base.coords r D z
  have patch : ∀ᶠ z in 𝓝 (0:V), DifferentiableAt ℝ X z ∧ ∀ a,fderiv ℝ X z (basisVector a)=r • D a := by
    apply Eventually.of_forall; intro z
    refine ⟨(deriv z).differentiableAt,fun a => ?_⟩
    change fderiv ℝ (rulerPoint _ _ _) z _=_
    rw [(deriv z).fderiv,ContinuousLinearMap.smul_apply]; congr 1
    ext k; simp [Cartesian.linear_apply,mulVec,dotProduct,basisVector]
  have near := (deriv 0).continuousAt.tendsto
  rw [ruler_point_zero] at near
  have reg (v) : ∀ᶠ z in 𝓝 (0:V), DifferentiableAt ℝ (rulerWord D T v) (X z) :=
    (near.eventually (f.chart.openSource.mem_nhds f.chart.hasBase)).mono fun z hz =>
      (source_word_smooth f D hz v i j).differentiableAt (by simp)
  have law := ((cart_word_congr (fun a _ => basisVector a) (normalized_source_gram f hr.ne' D i j) w).trans
    (scaled_word_transport (fun a _ => basisVector a) (fun a _ => D a) X r patch T reg w)).self_of_nhds
  rw [marked_word_measured f s t hr ss pure pos inj push rad]
  simpa only [X,ruler_point_zero] using law

end
end Ericksen.Plane.CylinderModes
