import Ericksen.PhysicalCartesianWords

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix
open scoped ContDiff

/-- Pulling a smooth scalar germ back through a based affine ruler multiplies
each ordered derivative by one power of its length unit. The row vectors of
the ruler are held constant while differentiating. -/
theorem ruler_word_rescale (x : V) (r : ℝ) (D : Mat) (T : V → ℝ)
    (smooth : ∀ᶠ y in 𝓝 x,ContDiffAt ℝ ∞ T y) (w : List (Fin 3)) :
    rulerWord basisVector (T ∘ rulerPoint x r D) w 0=r^w.length*rulerWord D T w x := by
  let X := rulerPoint x r D
  have deriv (z : V) := ruler_point_derivative x r D z
  have patch : ∀ᶠ z in 𝓝 (0:V),DifferentiableAt ℝ X z ∧
      ∀ a,fderiv ℝ X z (basisVector a)=r • D a := by
    apply Eventually.of_forall
    intro z
    refine ⟨(deriv z).differentiableAt,fun a => ?_⟩
    change fderiv ℝ (rulerPoint _ _ _) z _=_
    rw [(deriv z).fderiv,ContinuousLinearMap.smul_apply]; congr 1
    ext k; simp [Cartesian.linear_apply,mulVec,dotProduct,basisVector]
  have near := (deriv 0).continuousAt.tendsto
  rw [ruler_point_zero] at near
  have reg (v) : ∀ᶠ z in 𝓝 (0:V),DifferentiableAt ℝ (rulerWord D T v) (X z) :=
    (near.eventually smooth).mono fun _ h => (ruler_word_smooth D h v).differentiableAt (by simp)
  have eq := (scaled_word_transport (fun a _ => basisVector a) (fun a _ => D a) X r patch T reg w).self_of_nhds
  simpa only [X,ruler_point_zero] using eq

/-- In any fixed orthonormal material ruler, each ordered derivative of the
normalized Cartesian strain is the word in the material state fields,
evaluated at the actual material reading of the based frame. -/
theorem fixed_triad_word_measured {d : V} (f : BasedFrame d) {r : ℝ} (hr : 0<r)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (D : Mat) (ort : gram D (fun _=>1))
    (w : List (Fin 3)) (i j : Fin 3) :
    cartWord (materialRate d) (fun Y=>fixedStrain d Y i j) w (inMaterialRuler D (radiusRulers f r 0)) =
      rulerWord basisVector (fun z=>placementStrain (cartesianPlacement f r D) z i j) w 0 := by
  let P := cartesianPlacement f r D
  let M := (inMaterialRuler D ∘ radiusRulers f r) ∘ P
  let F := fun Y => fixedStrain d Y i j
  have data := actual_material_coordinates f hr pos inj D ort
  have patch : ∀ᶠ z in 𝓝 (0:V),DifferentiableAt ℝ M z ∧
      ∀ a,fderiv ℝ M z (basisVector a)=(1:ℝ) • materialRate d a (M z) := by
    simpa only [one_smul] using data.mono (fun _ h => And.intro h.1 h.2.1)
  have reg (v) : ∀ᶠ z in 𝓝 (0:V),DifferentiableAt ℝ (cartWord (materialRate d) F v) (M z) :=
    Eventually.of_forall fun z => (cart_word_analytic (fun a=>material_rate_analytic d a _)
      (((componentMap i j).analyticAt _).comp (fixed_strain_analytic d _)) v).differentiableAt
  have eq : (fun z=>placementStrain P z i j) =ᶠ[𝓝 (0:V)] F ∘ M :=
    data.mono fun _ h => congrArg (fun N : Mat=>N i j) h.2.2
  have val := ((cart_word_congr (fun a _=>basisVector a) eq w).trans
    (scaled_word_transport _ _ M 1 patch F reg w)).self_of_nhds
  simpa only [M,P,F,Function.comp_apply,one_pow,one_mul,cartesian_placement_zero] using val.symm

/-- For every positive normalization radius and every orthonormal material
triad, the word evaluated on the normalized state is exactly the scaled
Cartesian derivative of the original material strain at the specified mark. -/
theorem fixed_triad_word_original {d : V} (f : BasedFrame d) {r : ℝ} (hr : 0<r)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (D : Mat) (ort : gram D (fun _=>1))
    (w : List (Fin 3)) (i j : Fin 3) :
    cartWord (materialRate d) (fun Y=>fixedStrain d Y i j) w (inMaterialRuler D (radiusRulers f r 0)) =
      r^w.length*rulerWord D (fun y=>sourceGram f D y i j) w f.chart.base.coords := by
  have smooth : ∀ᶠ y in 𝓝 f.chart.base.coords,ContDiffAt ℝ ∞ (fun y=>sourceGram f D y i j) y := by
    filter_upwards [f.chart.openSource.mem_nhds f.chart.hasBase] with y hy
    exact source_word_smooth f D hy [] i j
  rw [fixed_triad_word_measured f hr pos inj D ort]
  exact ((cart_word_congr (fun a _=>basisVector a) (normalized_source_gram f hr.ne' D i j) w).self_of_nhds).trans
    (ruler_word_rescale _ _ _ _ smooth w)

end
end Ericksen.Plane.CylinderModes
