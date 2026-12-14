import Ericksen.MatchedFlow

namespace Ericksen.Phase
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame KillingFlow
noncomputable section

/-- Cancellation of a volume-preserving change of ambient frame in a Piola flux.
The section matrix may be singular. -/
theorem cofactor_transport (Q J : Mat) (v : V) (det : Q.det=1) :
    (Q*J).adjugate.mulVec (Q.mulVec v)=J.adjugate.mulVec v := by
  rw [adjugate_mul_distrib,mulVec_mulVec,Matrix.mul_assoc,adjugate_mul,det,one_smul,mul_one]

/-- On a genuine neighborhood, a vector field transported by the orbit
rotations has cofactor flux equal in all three entries to its section trace. -/
theorem orbit_flux_trace (s : OrbitSection) (v : V → V) {x : P}
    (reg : ∀ᶠ p in 𝓝 x, DifferentiableAt ℝ s.position p)
    (transport : ∀ᶠ z in 𝓝 (sliceMap x), v (s.flowChart z)=
      (rotationMatrix s.zoomGenerator (z 2)).mulVec (v (s.position (orbitProjection z)))) :
    piolaFlux s.flowChart v =ᶠ[𝓝 (sliceMap x)]
      (fun z => piolaFlux s.flowChart v (sliceMap (orbitProjection z))) := by
  have proj : Tendsto orbitProjection (𝓝 (sliceMap x)) (𝓝 x) := by
    simpa only [labels_slice] using (orbitProjection.continuous.continuousAt (x := sliceMap x)).tendsto
  filter_upwards [transport,proj.eventually reg] with z eq dz
  simp only [piolaFlux,flow_chart_jac s z dz,flow_chart_basis s _ dz,flow_slice,eq,
    cofactor_transport _ _ _ (rotation_det _ _)]

theorem flux_stationary (s : OrbitSection) (T : V → Mat) {x : P}
    (reg : ∀ᶠ p in 𝓝 x, ContDiffAt ℝ 2 s.position p)
    (dt : ∀ i j, DifferentiableAt ℝ (fun y => T y i j) (s.position x))
    (cov : ∀ᶠ z in 𝓝 (sliceMap x),
      T (s.flowChart z)*rotationMatrix s.zoomGenerator (z 2)=
        rotationMatrix s.zoomGenerator (z 2)*T (s.position (orbitProjection z))) :
    ∃ a : P → ℝ, DifferentiableAt ℝ a x ∧
      (fun z => piolaFlux s.flowChart (killingFlux T s.zoomGenerator) z 2) =ᶠ[𝓝 (sliceMap x)] a ∘ orbitProjection := by
  let v := killingFlux T s.zoomGenerator
  have ht : ∀ᶠ z in 𝓝 (sliceMap x), v (s.flowChart z)=
      (rotationMatrix s.zoomGenerator (z 2)).mulVec (v (s.position (orbitProjection z))) := by
    filter_upwards [cov] with z law
    change (T _).mulVec (s.zoomGenerator.field (act _ _ _))=_
    rw [velocity_transport,← matrix_action,mulVec_mulVec,law,← mulVec_mulVec]; rfl
  have trace := orbit_flux_trace s v (reg.mono fun _ h => h.differentiableAt (by norm_num)) ht
  let a := fun p => piolaFlux s.flowChart v (sliceMap p) 2
  refine ⟨a,?_,trace.mono fun z hz => congrFun hz 2⟩
  have chart := flow_chart_regular s (sliceMap x) 2 (by rw [labels_slice]; exact reg.self_of_nhds)
  have dv : DifferentiableAt ℝ v (s.flowChart (sliceMap x)) := by
    rw [flow_slice]
    have dy : HasFDerivAt s.zoomGenerator.field s.zoomGenerator.rotation (s.position x) := by
      simpa [Generator.field] using s.zoomGenerator.rotation.hasFDerivAt.add_const s.zoomGenerator.translation
    apply differentiableAt_pi.mpr; intro i
    change DifferentiableAt ℝ (fun y => ∑ j, T y i j*s.zoomGenerator.field y j) _
    exact DifferentiableAt.sum (fun j _ => (dt i j).mul (differentiableAt_pi.mp dy.differentiableAt j))
  change DifferentiableAt ℝ ((fun z => piolaFlux s.flowChart v z 2) ∘ sliceMap) x
  apply DifferentiableAt.comp x _ sliceMap.differentiableAt
  change DifferentiableAt ℝ (fun z => ∑ j, (chartJac s.flowChart z).adjugate 2 j*v (s.flowChart z) j) _
  exact DifferentiableAt.sum (fun j _ => (cofactor_entry_diff chart 2 j).mul
    ((differentiableAt_pi.mp dv j).comp _ (chart.differentiableAt (by norm_num))))

/-- Cartesian placement data in one direction. All requirements on the
placement concern section values and ordinary physical neighborhoods. -/
structure SectionPlacement (S : Set P) (s t : OrbitSection) where
  map : V → V
  section_map : ∀ x∈S, map (s.position x)=t.position x
  regular : ∀ x∈S, ContDiffAt ℝ 2 map (s.position x)
  intertwines : ∀ x∈S, ∀ᶠ y in 𝓝 (s.position x), DifferentiableAt ℝ map y ∧
    fderiv ℝ map y (s.zoomGenerator.field y)=t.zoomGenerator.field (map y)

def pullMetric (f : V → V) (y : V) : Mat := (chartJac f y).transpose*chartJac f y

theorem pullMetric_diff (f : V → V) {y : V} (h : ContDiffAt ℝ 2 f y) (i j : Fin 3) :
    DifferentiableAt ℝ (fun z => pullMetric f z i j) y := by
  have e (a b : Fin 3) : DifferentiableAt ℝ (fun z => chartJac f z a b) y :=
    (((contDiffAt_pi.mp h a).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt le_rfl
  change DifferentiableAt ℝ (fun z => ∑ k, chartJac f z k i*chartJac f z k j) y
  exact DifferentiableAt.sum (fun k _ => (e k i).mul (e k j))

theorem pullMetric_symmetric (f : V → V) (y : V) (i j : Fin 3) : pullMetric f y i j=pullMetric f y j i := by
  simp [pullMetric,Matrix.mul_apply,mul_comm]

private lemma compJac {f g k : V → V} {z : V} (eq : f ∘ g =ᶠ[𝓝 z] k)
    (df : DifferentiableAt ℝ f (g z)) (dg : DifferentiableAt ℝ g z) :
    chartJac f (g z)*chartJac g z=chartJac k z := by
  rw [chartJac_eq df,chartJac_eq dg,← Cartesian.jac_comp _ _ _ df dg,← chartJac_eq (df.comp z dg)]
  ext i j
  have row : (fun w => (f ∘ g) w i) =ᶠ[𝓝 z] fun w => k w i := eq.mono fun _ h => congrFun h i
  exact DFunLike.congr_fun (row.fderiv_eq (𝕜 := ℝ)) _

theorem placement_axes {S : Set P} (op : IsOpen S) {s t : OrbitSection} (m : SectionPlacement S s t)
    {x : P} (hx : x∈S) (ds : ContDiffAt ℝ 2 s.position x) (dt : DifferentiableAt ℝ t.position x) :
    chartJac m.map (s.position x)*s.axes x=t.axes x := by
  have eq := match_flow_charts s t m.map ds.continuousAt (Filter.mem_of_superset (op.mem_nhds hx) (m.section_map · ·)) (m.intertwines x hx)
  have reg := flow_chart_regular s (sliceMap x) 2 (by rwa [labels_slice])
  have comp := compJac eq (by rw [flow_slice]; exact (m.regular x hx).differentiableAt (by norm_num))
    (reg.differentiableAt (by norm_num))
  simpa only [flow_slice,flow_chart_basis s x (ds.differentiableAt (by norm_num)),flow_chart_basis t x dt] using comp

theorem placement_jac_transport {S : Set P} (op : IsOpen S) {s t : OrbitSection} (m : SectionPlacement S s t)
    (ds : ∀ x∈S, ContDiffAt ℝ 2 s.position x) (dt : ∀ x∈S, ContDiffAt ℝ 2 t.position x)
    (nz : ∀ x∈S, s.density x≠0) {x : P} (hx : x∈S) :
    ∀ᶠ z in 𝓝 (sliceMap x), chartJac m.map (s.flowChart z)*rotationMatrix s.zoomGenerator (z 2)=
      rotationMatrix t.zoomGenerator (z 2)*chartJac m.map (s.position (orbitProjection z)) := by
  have eq := match_flow_charts s t m.map (ds x hx).continuousAt
    (Filter.mem_of_superset (op.mem_nhds hx) (m.section_map · ·)) (m.intertwines x hx)
  have proj : Tendsto orbitProjection (𝓝 (sliceMap x)) (𝓝 x) := by
    simpa only [labels_slice] using (orbitProjection.continuous.continuousAt (x := sliceMap x)).tendsto
  have cont := (flow_chart_regular s (sliceMap x) 2 (by rw [labels_slice]; exact ds x hx)).continuousAt
  have phys : Tendsto s.flowChart (𝓝 (sliceMap x)) (𝓝 (s.position x)) := by rwa [← flow_slice s x]
  filter_upwards [eq.eventuallyEq_nhds,proj.eventually (op.mem_nhds hx),phys.eventually (m.intertwines x hx)] with z germ hS law
  let p := orbitProjection z
  have src := ds p hS; have tgt := dt p hS
  have comp := compJac germ law.1 ((flow_chart_regular s z 2 src).differentiableAt (by norm_num))
  have base := placement_axes op m hS src (tgt.differentiableAt (by norm_num))
  rw [flow_chart_jac s z (src.differentiableAt (by norm_num)),flow_chart_jac t z (tgt.differentiableAt (by norm_num))] at comp
  have unit : IsUnit (s.axes p) := (isUnit_iff_isUnit_det _).mpr ((axes_det s p).symm ▸ isUnit_iff_ne_zero.mpr (nz p hS))
  apply unit.mul_left_inj.mp
  dsimp only [p] at base ⊢
  simpa only [Matrix.mul_assoc,base] using comp

theorem placement_stress_transport {S : Set P} (op : IsOpen S) {s t : OrbitSection} (m : SectionPlacement S s t)
    (ds : ∀ x∈S, ContDiffAt ℝ 2 s.position x) (dt : ∀ x∈S, ContDiffAt ℝ 2 t.position x)
    (nz : ∀ x∈S, s.density x≠0) {x : P} (hx : x∈S) :
    ∀ᶠ z in 𝓝 (sliceMap x), pullMetric m.map (s.flowChart z)*rotationMatrix s.zoomGenerator (z 2)=
      rotationMatrix s.zoomGenerator (z 2)*pullMetric m.map (s.position (orbitProjection z)) := by
  filter_upwards [placement_jac_transport op m ds dt nz hx] with z law
  let Q := rotationMatrix s.zoomGenerator (z 2)
  let R := rotationMatrix t.zoomGenerator (z 2)
  let A := chartJac m.map (s.flowChart z)
  let B := chartJac m.map (s.position (orbitProjection z))
  change A*Q=R*B at law
  have back : A=R*B*Q.transpose := by rw [← law,Matrix.mul_assoc,mul_eq_one_comm.mpr (orthogonal _ _),mul_one]
  change (A.transpose*A)*Q=Q*(B.transpose*B)
  calc
    _ = A.transpose*(R*B) := by rw [Matrix.mul_assoc,law]
    _ = _ := by rw [back,transpose_mul,transpose_mul,transpose_transpose]; simp only [Matrix.mul_assoc,← Matrix.mul_assoc R.transpose R,orthogonal,one_mul,R]

end
end Ericksen.Phase
