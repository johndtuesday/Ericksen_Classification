import Ericksen.SectionPhase
import Ericksen.CartesianFlux
import Ericksen.HorizontalFlux

namespace Ericksen.Phase
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame
noncomputable section

def sliceMap : P →L[ℝ] V := ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0,ContinuousLinearMap.proj 1,0]
def orbitProjection : V →L[ℝ] P := ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0,ContinuousLinearMap.proj 1]

def OrbitSection.zoomGenerator (s : OrbitSection) : Generator 0 :=
  ⟨s.generator.field s.origin,s.scale • s.generator.rotation,fun v w => by
    simp only [ContinuousLinearMap.smul_apply,dot,Pi.smul_apply,smul_eq_mul]
    simpa only [dot,mul_add,Finset.mul_sum,mul_assoc,mul_left_comm,mul_zero] using
      congrArg (fun a : ℝ => s.scale*a) (s.generator.skew v w)⟩

theorem section_generator (s : OrbitSection) (x : P) : s.zoomGenerator.field (s.position x)=s.velocity x := by
  simp [OrbitSection.zoomGenerator,Generator.field,s.velocity_eq,add_comm]

/-- Cartesian pressure equilibrium and geometric coordinate data on one side
of a matched orbit. The vertical cofactor flux is locally independent of the
orbit coordinate. The stress is tested against the other ruler on the slice. -/
structure AdaptedStress (S : Set P) (s t : OrbitSection) (slope : ℝ) where
  chart : V → V
  stress : V → Mat
  pressure : V → ℝ
  on_slice : ∀ x∈S, chart (sliceMap x)=s.position x
  basis : ∀ x∈S, chartJac chart (sliceMap x)=s.axes x
  chart_reg : ∀ x∈S, ContDiffAt ℝ 2 chart (sliceMap x)
  stress_reg : ∀ x∈S, ∀ i j, DifferentiableAt ℝ (fun z => stress z i j) (s.position x)
  symmetric : ∀ x∈S, ∀ᶠ z in 𝓝 (s.position x), ∀ i j, stress z i j=stress z j i
  metric_test : ∀ x∈S, (s.axes x).transpose.mulVec ((stress (s.position x)).mulVec (s.velocity x)) =
    (t.axes x).transpose.mulVec (t.velocity x)
  pressure_reg : ∀ x∈S, DifferentiableAt ℝ pressure (s.position x)
  equilibrium : ∀ x∈S, ∀ i, divergence stress (s.position x) i = partialD i pressure (s.position x)
  pressure_slope : ∀ x∈S, fderiv ℝ pressure (s.position x) (s.velocity x)=slope
  stationary : ∀ x∈S, ∃ v : P → ℝ, DifferentiableAt ℝ v x ∧
    (fun z => piolaFlux chart (killingFlux stress s.zoomGenerator) z 2) =ᶠ[𝓝 (sliceMap x)] v ∘ orbitProjection

private lemma proj_slice (x : P) : orbitProjection (sliceMap x)=x := by funext i; fin_cases i <;> rfl
private lemma slice_basis (i : Fin 2) : sliceMap (basisVector i)=basisVector i.castSucc := by
  funext j; fin_cases i <;> fin_cases j <;> simp [sliceMap,basisVector,Matrix.cons_val,Fin.succ]
private lemma proj_orbit : orbitProjection (basisVector 2)=0 := by funext i; fin_cases i <;> rfl

/-- Both horizontal entries and their divergence are calculated from the
Cartesian pressure and metric. The choice of ordering fixes the signed
connection appearing in this formula. -/
theorem adapted_conservation {S : Set P} (op : IsOpen S) (s t : OrbitSection) (κ : ℝ) (d : AdaptedStress S s t κ)
    (hs : ∀ x∈S, s.speed x≠0) (ht : ∀ x∈S, t.speed x≠0) (det : ∀ x∈S, discr (s.metric x)≠0)
    {x : P} (hx : x∈S) :
    fluxDiv (fun z => fluxSymbol (s.density z) (t.speed z) (s.metric z))
      (fun z => t.connection z-s.connection z) x=s.density x*κ := by
  let F := d.chart
  let v := killingFlux d.stress s.zoomGenerator
  let W := piolaFlux F v
  let A := fun z => fluxSymbol (s.density z) (t.speed z) (s.metric z)
  let b := fun z => t.connection z-s.connection z
  have y := d.on_slice x hx
  have dr := d.chart_reg x hx
  have vd : DifferentiableAt ℝ v (F (sliceMap x)) := by
    rw [show F (sliceMap x)=s.position x from y]
    have dg : DifferentiableAt ℝ s.zoomGenerator.field (s.position x) := by
      have deriv : HasFDerivAt s.zoomGenerator.field s.zoomGenerator.rotation (s.position x) := by
        simpa [Generator.field] using s.zoomGenerator.rotation.hasFDerivAt.add_const s.zoomGenerator.translation
      exact deriv.differentiableAt
    apply differentiableAt_pi.mpr; intro i
    change DifferentiableAt ℝ (fun z => ∑ j : Fin 3, d.stress z i j*s.zoomGenerator.field z j) _
    exact DifferentiableAt.sum (fun j _ => (d.stress_reg x hx i j).mul (differentiableAt_pi.mp dg j))
  have div := piola_divergence dr vd
  have press : dot (divergence d.stress (s.position x)) (s.velocity x)=κ := by
    apply Eq.trans _ (d.pressure_slope x hx)
    conv_rhs => rw [← Cartesian.basis_sum (s.velocity x),map_sum]
    simp [dot,d.equilibrium x hx,partialD,mul_comm]
  change vectorDiv W (sliceMap x)=(chartJac F (sliceMap x)).det* vectorDiv v (F (sliceMap x)) at div
  rw [show chartJac F (sliceMap x)=s.axes x from d.basis x hx,axes_det,show F (sliceMap x)=s.position x from y,
    killing_flux_div _ _ (d.stress_reg x hx) (d.symmetric x hx),section_generator,press] at div
  have horizontal (i : Fin 2) : (fun z => W (sliceMap z) i.castSucc) =ᶠ[𝓝 x] fluxComponent A b i := by
    filter_upwards [op.mem_nhds hx] with z hz
    have val := section_horizontal_flux s t z ((d.stress (s.position z)).mulVec (s.velocity z))
      (hs z hz) (ht z hz) (det z hz) (d.metric_test z hz) i
    simpa only [W,F,v,piolaFlux,killingFlux,d.basis z hz,d.on_slice z hz,section_generator,fluxComponent,A,b,Pi.sub_apply] using val
  have diff (i : Fin 3) : DifferentiableAt ℝ (fun z => W z i) (sliceMap x) := by
    change DifferentiableAt ℝ (fun z => ∑ j : Fin 3, (chartJac F z).adjugate i j * v (F z) j) _
    apply DifferentiableAt.sum; intro j _
    exact (cofactor_entry_diff dr i j).mul ((differentiableAt_pi.mp vd j).comp _ (dr.differentiableAt (by norm_num)))
  have read (i : Fin 2) : partial₂ i (fluxComponent A b i) x = partialD i.castSucc (fun z => W z i.castSucc) (sliceMap x) := by
    unfold partial₂ partialD; rw [← (horizontal i).fderiv_eq]
    change (fderiv ℝ ((fun z => W z i.castSucc) ∘ sliceMap) x) _=_
    rw [fderiv_comp x (diff _) sliceMap.differentiableAt,sliceMap.hasFDerivAt.fderiv,ContinuousLinearMap.comp_apply,slice_basis]
  obtain ⟨g,dg,eq⟩ := d.stationary x hx
  have dg' : DifferentiableAt ℝ g (orbitProjection (sliceMap x)) := by rwa [proj_slice]
  have zero : partialD 2 (fun z => W z 2) (sliceMap x)=0 := by
    unfold partialD; rw [eq.fderiv_eq,fderiv_comp _ dg' orbitProjection.differentiableAt,orbitProjection.hasFDerivAt.fderiv,
      ContinuousLinearMap.comp_apply,proj_orbit,map_zero]
  change partial₂ 0 (fluxComponent A b 0) x + partial₂ 1 (fluxComponent A b 1) x=_
  rw [read,read]
  simpa [vectorDiv,Fin.sum_univ_three,zero] using div

theorem phase_of_cartesian_equilibrium (c : Cylinder) (q : ℕ → Zoom) (shape : c.ShapeRegular)
    (d : DevelopedReadings c q) (g : SectionGeometry d)
    (iso : ∀ n x, x∈c.patch → (d.target.sectionAt n).density x=(d.source.sectionAt n).density x)
    (forward : ∀ n, AdaptedStress c.patch (d.source.sectionAt n) (d.target.sectionAt n) ((q n).δ*g.plus))
    (reverse : ∀ n, AdaptedStress c.patch (d.target.sectionAt n) (d.source.sectionAt n) ((q n).δ*g.minus)) :
    Tendsto (fun n => (q n).m c.base^2/(q n).δ) atTop atTop ∧ c.lo<c.axial ∧ c.axial<c.hi ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ e : P, ‖e‖=1 ∧ quad (inverseForm c.pencil) e=0 ∧
        C2Converges (fun n => (q (φ n)).phase c.base) (fun _ => e) c.inner.patch := by
  apply phase_of_orbit_sections _ _ shape d
  have op : IsOpen c.patch := Metric.isOpen_ball
  have ne {f : ℕ → P → ℝ} (s : Separated c.patch f) (n x) (hx : x∈c.patch) : f n x≠0 := by
    obtain ⟨a,pa,ha⟩ := s; exact abs_pos.mp (pa.trans_le (ha n x hx))
  refine ⟨g,?_,?_⟩
  · intro n x hx
    have eq := adapted_conservation op _ _ _ (forward n) (ne g.source.speed_floor n) (ne g.target.speed_floor n)
      (ne g.source.metric_floor n) hx
    let A := fun z => fluxSymbol ((d.source.sectionAt n).density z) ((d.target.sectionAt n).speed z) ((d.source.sectionAt n).metric z)
    let b := fun z => (d.target.sectionAt n).connection z-(d.source.sectionAt n).connection z
    change fluxDiv A b x=_ at eq
    have val (i) : fluxComponent (q n).a (q n).b i =ᶠ[𝓝 x] fluxComponent A b i := by
      filter_upwards [op.mem_nhds hx] with z hz
      simp only [A,b,fluxComponent,g.first n z hz,g.phase n z hz]
    unfold fluxDiv partial₂ at eq ⊢
    rw [(val 0).fderiv_eq,(val 1).fderiv_eq,eq]; ring
  · intro n x hx
    let A := fun z => fluxSymbol ((d.target.sectionAt n).density z) ((d.source.sectionAt n).speed z) ((d.target.sectionAt n).metric z)
    let b := fun z => (d.source.sectionAt n).connection z-(d.target.sectionAt n).connection z
    have eq := adapted_conservation op _ _ _ (reverse n) (ne g.target.speed_floor n) (ne g.source.speed_floor n)
      (ne g.target.metric_floor n) hx
    have val (i) : fluxComponent (q n).c (q n).b i =ᶠ[𝓝 x] fun z => -fluxComponent A b i z := by
      filter_upwards [op.mem_nhds hx] with z hz
      simp only [A,b,fluxComponent,g.second n z hz,g.phase n z hz,iso n z hz,Pi.sub_apply]; ring
    change fluxDiv A b x=_ at eq
    unfold fluxDiv partial₂ at eq ⊢
    rw [(val 0).fderiv_eq,(val 1).fderiv_eq,fderiv_neg,fderiv_neg]
    simp only [ContinuousLinearMap.neg_apply]; rw [iso n x hx] at eq; linarith only [eq]

end
end Ericksen.Phase
