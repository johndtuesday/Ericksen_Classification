import Ericksen.FixedTriadWords
import Ericksen.ScrewVelocityLimit

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix ScrewExterior

/-- Changing the triad and the entire based ruler reading simultaneously
changes the material coordinate reading continuously. -/
theorem joint_material_ruler_continuous :
    Continuous (fun p : Mat × RulerData => inMaterialRuler p.1 p.2) := by
  refine Continuous.prodMk ?_ ?_
  · exact continuous_snd.fst
  · apply continuous_pi; intro i
    apply continuous_pi; intro j
    change Continuous (fun p : Mat × RulerData => ∑ k,p.1 j k*p.2.2.2.1 i k)
    fun_prop

/-- The limit of a convergent sequence of eventually orthonormal row triads
is again orthonormal, with the row convention used by material coordinates. -/
theorem limit_material_triad_gram {D : ℕ → Mat} {D₀ : Mat} (cv : Tendsto D atTop (𝓝 D₀))
    (ort : ∀ᶠ n in atTop,gram (D n) (fun _=>1)) : gram D₀ (fun _=>1) := by
  intro i j
  let f := fun A : Mat => ∑ k,A i k*A j k
  have ct : Continuous f := by dsimp [f]; fun_prop
  exact tendsto_nhds_unique (ct.continuousAt.tendsto.comp cv)
    (tendsto_const_nhds.congr' (ort.mono fun n h => (h i j).symm))

/-- Along a joint screw limit, the entire sequence of actual scaled
Cartesian derivatives in any converging sequence of eventually orthonormal
material triads converges, word by word, to the same based Cartesian
derivative of the realized rotation. Each triad stays fixed when forming
the derivatives of its own local germ. -/
theorem screw_limit_strain_word_converges {d : V} {h : ℕ → BasedFrame d} {δ : ℕ → ℝ}
    {s t : Generator 0} {k l ρ : ℝ} (L : ScrewVelocityLimit h δ s t k l ρ)
    (pr : 0<ρ) (far : Tendsto δ atTop atTop) (D : ℕ → Mat) {D₀ : Mat}
    (cv : Tendsto (D ∘ L.index) atTop (𝓝 D₀))
    (ort : ∀ᶠ n in atTop,gram (D (L.index n)) (fun _=>1))
    (w : List (Fin 3)) (i j : Fin 3) :
    Tendsto (fun n => (δ (L.index n))^w.length*rulerWord (D (L.index n))
      (fun y=>sourceGram (h (L.index n)) (D (L.index n)) y i j) w (h (L.index n)).chart.base.coords)
      atTop (𝓝 (rulerWord D₀ (fun y=>sourceGram L.mark.frame D₀ y i j) w L.mark.frame.chart.base.coords)) := by
  let F := cartWord (materialRate d) (fun Y=>fixedStrain d Y i j) w
  have reg : AnalyticAt ℝ F (inMaterialRuler D₀ (L.rulers 0)) :=
    cart_word_analytic (fun a=>material_rate_analytic d a _) (((componentMap i j).analyticAt _).comp
      (fixed_strain_analytic d _)) w
  have input := joint_material_ruler_continuous.continuousAt.tendsto.comp
    (cv.prodMk_nhds (L.jets.at_mark pr))
  have lim := reg.continuousAt.tendsto.comp input
  have large := (far.comp L.subsequence.tendsto_atTop).eventually (eventually_gt_atTop (0:ℝ))
  have real := fixed_triad_word_original L.mark.frame one_pos L.mark.positive L.mark.simple
    D₀ (limit_material_triad_gram cv ort) w i j
  rw [one_pow,one_mul,L.unitRulers] at real
  rw [←real]
  apply lim.congr'
  filter_upwards [ort,large] with n hn hp
  exact fixed_triad_word_original (h (L.index n)) hp L.mark.positive L.mark.simple (D (L.index n)) hn w i j

/-- All Cartesian strain words of all finite orders converge together in
the topology of coordinatewise convergence on the jet entries. -/
theorem screw_limit_cartesian_jets {d : V} {h : ℕ → BasedFrame d} {δ : ℕ → ℝ}
    {s t : Generator 0} {k l ρ : ℝ} (L : ScrewVelocityLimit h δ s t k l ρ)
    (pr : 0<ρ) (far : Tendsto δ atTop atTop) (D : ℕ → Mat) {D₀ : Mat}
    (cv : Tendsto (D ∘ L.index) atTop (𝓝 D₀))
    (ort : ∀ᶠ n in atTop,gram (D (L.index n)) (fun _=>1)) :
    Tendsto (fun n (w : List (Fin 3)) (i j : Fin 3) => (δ (L.index n))^w.length*
      rulerWord (D (L.index n)) (fun y=>sourceGram (h (L.index n)) (D (L.index n)) y i j) w
        (h (L.index n)).chart.base.coords) atTop
      (𝓝 (fun w i j=>rulerWord D₀ (fun y=>sourceGram L.mark.frame D₀ y i j) w L.mark.frame.chart.base.coords)) := by
  exact tendsto_pi_nhds.mpr fun w => tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
    screw_limit_strain_word_converges L pr far D cv ort w i j

end
end Ericksen.Plane.CylinderModes
