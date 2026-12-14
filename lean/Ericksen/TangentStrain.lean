import Ericksen.AnalyticRulerTangent
import Ericksen.PhysicalZoomChart
namespace Ericksen.Frame
noncomputable section
open Set Filter Topology Local Phase Cartesian Matrix
open scoped ContDiff

def inverseMatrix (d : Vec 3) (X : RulerData) : Mat := fun i j => inverseDifferential d X (basisVector j) i
def stateStrain (d : Vec 3) (X : RulerData) : Mat :=
  let F := (inverseMatrix d X).adjugate
  F*F.transpose

theorem det_analytic_of_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → Mat} {x : E} (h : ∀ i j, AnalyticAt ℝ (fun z => M z i j) x) :
    AnalyticAt ℝ (fun z => (M z).det) x := by
  simp only [Matrix.det_fin_three]; fun_prop (disch := exact h _ _)

private theorem adj_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → Mat} {x : E} (h : ∀ i j, AnalyticAt ℝ (fun z => M z i j) x) (i j : Fin 3) :
    AnalyticAt ℝ (fun z => (M z).adjugate i j) x := by
  simp only [Matrix.adjugate_fin_succ_eq_det_submatrix,Matrix.det_fin_two,Matrix.submatrix_apply]
  fun_prop (disch := exact h _ _)

private theorem im_entry (d : Vec 3) (X : RulerData) (i j : Fin 3) :
    AnalyticAt ℝ (fun z => inverseMatrix d z i j) X :=
  ((ContinuousLinearMap.proj i : V →L[ℝ] ℝ).analyticAt _).comp (inverseDifferential_analytic d (basisVector j) X trivial)

theorem inverse_matrix_det_analytic (d : Vec 3) :
    AnalyticOnNhd ℝ (fun X => (inverseMatrix d X).det) univ :=
  fun x _ => det_analytic_of_entries (im_entry d x)

theorem strain_entries_analytic (d : Vec 3) (i j : Fin 3) :
    AnalyticOnNhd ℝ (fun X => stateStrain d X i j) univ ∧
      AnalyticOnNhd ℝ (fun X => (stateStrain d X).adjugate i j) univ := by
  have h (X : RulerData) (k l : Fin 3) : AnalyticAt ℝ (fun z => stateStrain d z k l) X :=
    Finset.univ.analyticAt_sum fun a _ => (adj_analytic (im_entry d X) k a).mul (adj_analytic (im_entry d X) l a)
  exact ⟨fun x _ => h x i j,fun x _ => adj_analytic (h x) i j⟩

theorem state_trace_analytic (d : Vec 3) :
    AnalyticOnNhd ℝ (fun X => tracePair (stateStrain d X)) univ := by
  intro x _; apply AnalyticAt.pi; intro i; fin_cases i
  · exact Finset.univ.analyticAt_sum fun j _ => (strain_entries_analytic d j j).1 x trivial
  · exact Finset.univ.analyticAt_sum fun j _ => (strain_entries_analytic d j j).2 x trivial

theorem measured_inverse_matrix {d S} {x : V} (law : spatialLaw (cartesianRate d) S x) :
    inverseMatrix d (S x)=jac (inverseProjection ∘ S) x := by
  have der := (inverseProjection.hasFDerivAt.comp x (derivative_of_spatialLaw law)).fderiv
  ext i j; change _=fderiv ℝ (inverseProjection ∘ S) x (basisVector j) i
  rw [der]; rfl

theorem jac_mul_of_inverse_germ (p q : V → V) {y : V} (dp : DifferentiableAt ℝ p (q y))
    (dq : DifferentiableAt ℝ q y) (eq : p ∘ q =ᶠ[𝓝 y] id) : jac p (q y)*jac q y=1 := by
  rw [← jac_comp _ _ _ dp dq]; ext a i
  simp [jac,eq.fderiv_eq,basisVector,Matrix.one_apply,eq_comm]

theorem forward_eq_adjugate {F J : Mat} (eq : F*J=1) (vol : J.det=1) : F=J.adjugate := by
  have e := congrArg (fun A : Mat => A*J.adjugate) eq
  simpa only [Matrix.mul_assoc,mul_adjugate,vol,one_smul,mul_one,one_mul] using e

theorem BasedFrame.strain_germ {d} (g : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (nz : brackets g.state≠0) : ∀ᶠ x in 𝓝 (0:V), (inverseMatrix d (g.readings x)).det=1 ∧
    stateStrain d (g.readings x)=spatialB g.chart (undilate g.point g.scale x) ∧
    tracePair (stateStrain d (g.readings x))=tracePair (diagonal d) := by
  let c := g.chart
  let D := undilate g.point g.scale
  let ψ := inverseCoord c
  have pull : Tendsto D (𝓝 0) (𝓝 g.point) := by
    have ct : Continuous D := continuous_const.add (continuous_const.smul continuous_id)
    simpa [D,undilate] using (ct.continuousAt (x := (0:V))).tendsto
  have base : ψ g.point=c.base.coords := congrArg Material.coords (c.leftInv _ c.hasBase)
  have ht := c.openTarget.mem_nhds (c.mapsTo _ c.hasBase)
  have dinv (y) (hy : y∈c.target) : DifferentiableAt ℝ ψ y :=
    (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hy)).differentiableAt (by simp)
  obtain ⟨O,op,bo,_,hvol⟩ := g.inc.1
  have back : Tendsto ψ (𝓝 g.point) (𝓝 c.base.coords) := base ▸ (dinv _ (c.mapsTo _ c.hasBase)).continuousAt.tendsto
  have snz : g.scale≠0 := inv_ne_zero (norm_ne_zero_iff.mpr nz)
  filter_upwards [g.scaled_cartesian_germ pos inj nz,pull.eventually ht,pull.eventually g.frame,
    (back.comp pull).eventually (op.mem_nhds bo)] with x law target spec hv
  let F := jac (placed c) (ψ (D x))
  let J := jac ψ (D x)
  have dp := (c.smooth.contDiffAt (c.openSource.mem_nhds (c.inverseMapsTo _ target))).differentiableAt (by simp)
  have eq : placed c ∘ ψ =ᶠ[𝓝 (D x)] id :=
    Filter.mem_of_superset (c.openTarget.mem_nhds target) (fun z hz => congrArg Current.coords (c.rightInv z hz))
  have inv : F*J=1 := jac_mul_of_inverse_germ _ _ dp (dinv _ target) eq
  have vol : F.det=1 := hvol _ hv
  have ji : J.det=1 := by simpa [Matrix.det_mul,vol] using congrArg Matrix.det inv
  have jm : inverseMatrix d (g.readings x)=J := by
    rw [measured_inverse_matrix law]
    have e := zoomMap_derivative (f := ψ) g.point (ψ g.point) snz (dinv _ target)
    exact congrArg (fun L : V →L[ℝ] V => fun i j => L (basisVector j) i) e
  have str : stateStrain d (g.readings x)=spatialB c (D x) := by
    change (inverseMatrix d (g.readings x)).adjugate * _ = F*F.transpose
    rw [jm,← forward_eq_adjugate inv ji]
  exact ⟨jm ▸ ji,str,str ▸ spec.2.2.1 ▸ BlockStress.pair_conj _ _ spec.2.1⟩

theorem AnalyticTranslationTangent.volume_strain {d box g s t} (q : AnalyticTranslationTangent (d := d) box g s t)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (nz : ∀ n, brackets (g n).state≠0) :
    ∀ y∈box.domain, (jac (inverseProjection ∘ rayEndpoint box.flow q.base) y).det=1 ∧
      tracePair (stateStrain d (rayEndpoint box.flow q.base y))=tracePair (diagonal d) := by
  let f := fun n => g (q.index n)
  have pass := analytic_identity_limit (F := ℝ) box pos inj f (fun n => nz _) q.extension q.normalized q.initial_limit
  have vol := pass _ (inverse_matrix_det_analytic d) 1 (fun n => ((f n).strain_germ pos inj (nz _)).mono fun _ h => h.1)
  have pair := analytic_identity_limit box pos inj f (fun n => nz _) q.extension q.normalized q.initial_limit
    _ (state_trace_analytic d) _ (fun n => ((f n).strain_germ pos inj (nz _)).mono fun _ h => h.2.2)
  intro y hy; rw [← measured_inverse_matrix (q.law y hy)]
  exact ⟨vol y hy,pair y hy⟩
end
end Ericksen.Frame
