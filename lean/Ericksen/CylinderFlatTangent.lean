import Ericksen.CartesianMetricGaussRow
import Ericksen.TangentCartesianWords

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix
open scoped ContDiff

/-- The extraction of the full first jet from the Cartesian third-jet reading. -/
def firstJetProjection : StrainThree →L[ℝ] StrainOne := (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)

/-- If the whole first Cartesian jet variation vanishes, the linearized angular–axial
metric row has zero right-hand side. Its leading coefficient is the positive spectral determinant. -/
theorem tangent_metric_plane_row {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {o} (u : idealTangent (actualLocus d G H k l) o)
    (first : (tangentStrainJet d G H k l o u).1.1=0) :
    let W := wordVariation d G o u.val
    W [1,1] 2 2+W [2,2] 1 1-2*W [1,2] 1 2=0 := by
  intro W
  let J := readCartesianState d G
  let f := markedWord d G
  let c : ℝ := 2*∏ i,d i
  let π := firstJetProjection
  have af := marked_word_analytic d G
  have ar := read_cartesian_analytic d G o
  have ag := gauss_first_analytic (π (J o))
  have front : AnalyticAt ℝ (π ∘ J) o := (π.analyticAt _).comp ar
  have right : AnalyticAt ℝ (gaussFirstJet ∘ (π ∘ J)) o := ag.comp (f:=π ∘ J) (x:=o) front
  have eq : (fun x => c*(f [1,1] 2 2 x+f [2,2] 1 1 x-2*f [1,2] 1 2 x)) =ᶠ[𝓝[actualLocus d G H k l] o] gaussFirstJet ∘ (π ∘ J) := by
    filter_upwards [self_mem_nhdsWithin] with x hx; exact actual_word_gauss pos inj hx
  have z := scalar_tangent_identity u.property (analyticAt_const.mul (((af [1,1] 2 2 o).add (af [2,2] 1 1 o)).sub (analyticAt_const.mul (af [1,2] 1 2 o)))) right eq
  have hf (v i j) := (af v i j o).differentiableAt.hasFDerivAt
  change fderiv ℝ (fun x => c*(f [1,1] 2 2 x+f [2,2] 1 1 x-2*f [1,2] 1 2 x)) o u.val=fderiv ℝ (gaussFirstJet ∘ (π ∘ J)) o u.val at z
  rw [((((hf [1,1] 2 2).add (hf [2,2] 1 1)).sub ((hf [1,2] 1 2).const_mul 2)).const_mul c).fderiv,
    fderiv_comp (f:=π ∘ J) o ag.differentiableAt front.differentiableAt,
    fderiv_comp _ π.differentiableAt ar.differentiableAt,π.fderiv] at z
  change c*(W [1,1] 2 2+W [2,2] 1 1-2*W [1,2] 1 2)=fderiv ℝ gaussFirstJet _ ((tangentStrainJet d G H k l o u).1.1) at z
  rw [first,map_zero] at z
  exact (mul_eq_zero.mp z).resolve_left (mul_ne_zero (by norm_num) (Finset.prod_ne_zero_iff.mpr fun i _ => (pos i).ne'))

/-- The pure axial second derivative of angular strain has zero variation
whenever the first jet vanishes. The two other entries in the metric row
have an outer angular letter and are determined by first-order entries. -/
theorem invisible_axial_curvature {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {o} (u : idealTangent (actualLocus d G H k l) o)
    (first : (tangentStrainJet d G H k l o u).1.1=0) : wordVariation d G o u.val [2,2] 1 1=0 := by
  let W := wordVariation d G o u.val
  have single (a i j : Fin 3) : W [a] i j=0 := (word_variations_of_first_zero d G H k l o u first i j a).2
  have ang (a i j : Fin 3) : W [1,a] i j=0 := by
    exact (tangent_word_angular pos inj u [a] i j).trans (by simp [turnWord,single,W])
  have z := tangent_metric_plane_row pos inj u first
  change W [1,1] 2 2+W [2,2] 1 1-2*W [1,2] 1 2=0 at z
  simpa [ang] using z

/-- The unchecked entry of the axial response at K=0 is precisely the axial
second Cartesian derivative of angular strain. -/
theorem axial_second_observation {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {o} (zf : stateField d G 1 o=0) (u : idealTangent (actualLocus d G H k l) o) :
    let B := physicalOperator pos inj G H k l o 1 zf
    observedDifferential d G H k l o (B u) 1=wordVariation d G o u.val [2,2] 1 1 := by
  intro B
  have p := (word_probe_variation d G H k l o (B u) none none (some 2) 1 1)
  have e := congrFun (tangent_jet_samples pos inj G H k l o (B u)) 1
  have z := tangent_word_meridian pos inj u 1 zf [2] 1 1
  change wordVariation d G o u.val [2,2] 1 1=wordVariation d G o (B u).val [2] 1 1-0*_ at z
  rw [zero_mul,sub_zero] at z
  exact e.trans (p.trans z.symm)

/-- The full observation kernel is invariant under both stationary meridian
operators at every actual mixed block, including zero calibrated phase coefficient. -/
theorem mixed_kernel_invariant {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o} (mem : o∈actualLocus d G H k l) (block : cylindricalMatrix d G o=mixedStrainBlock a b h c)
    (mix : h≠0) (rf : stateField d G 0 o=0) (zf : stateField d G 1 o=0)
    (u : idealTangent (actualLocus d G H k l) o) (flat : observedDifferential d G H k l o u=0)
    (n : Fin 2) (fixed : stateField d G n o=0) :
    observedDifferential d G H k l o (physicalOperator pos inj G H k l o n fixed u)=0 := by
  let V := observedDifferential d G H k l o
  fin_cases n
  · have law := mixed_observed_radial pos inj mem block mix rf zf u
    change V _=responseGenerator _ (V u) at law
    rw [show V u=0 from flat] at law; exact law.trans (by simp [responseGenerator])
  · let B := physicalOperator pos inj G H k l o 1 zf
    have first := invisible_first_cartesian_jet pos inj mem block mix rf zf ⟨u,rfl⟩ ((tangent_jet_samples pos inj G H k l o u).symm.trans flat)
    obtain ⟨v0,_,v2,v3,v4⟩ := mixed_observed_axial pos inj mem block mix rf zf u
    have v1 : V (B u) 1=0 := (axial_second_observation pos inj zf u).trans (invisible_axial_curvature pos inj u first)
    funext i; fin_cases i
    exacts [v0.trans (congrFun flat 1),v1,v2,v3,v4]

end
end Ericksen.Plane.CylinderModes
