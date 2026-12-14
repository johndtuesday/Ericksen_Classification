import Ericksen.TangentPhase

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix

/-- The Cartesian derivative is a linear equivalence at a unit-volume point. -/
theorem inverse_derivative_equiv {F : V → V} {x : V} (vol : (jac F x).det=1) :
    ∃ L : V ≃L[ℝ] V,(L : V →L[ℝ] V)=fderiv ℝ F x := by
  have dm : IsUnit (jac F x) := (isUnit_iff_isUnit_det _).mpr (vol.symm ▸ isUnit_one)
  let J:=fderiv ℝ F x
  have act : (jac F x).mulVec=J := funext (mat_action _ _)
  exact ⟨(LinearEquiv.ofBijective J.toLinearMap ⟨act ▸ Matrix.mulVec_injective_iff_isUnit.mpr dm,
    act ▸ Matrix.mulVec_surjective_iff_isUnit.mpr dm⟩).toContinuousLinearEquiv,rfl⟩

/-- If the derivatives are uniformly close to one invertible map near zero
for the tail, and each individual map is locally invertible there, all maps
are partial homeomorphisms on one positive ball. The first finitely many
domains may be arbitrarily small. -/
theorem common_inverse_ball {F : ℕ → V → V} {J : ℕ → V → V →L[ℝ] V} {U : Set V}
    (op : IsOpen U) (zero : (0:V)∈U) (der : ∀ n x,x∈U → HasFDerivAt (F n) (J n x) x)
    (L : V ≃L[ℝ] V)
    (close : ∀ ε : ℝ,0<ε → ∃ A∈𝓝 (0:V),∀ᶠ n in atTop,∀ x∈A,‖J n x-(L : V →L[ℝ] V)‖≤ε)
    (germs : ∀ n,∃ e : PartialHomeomorph V V,(e : V → V)=F n ∧ (0:V)∈e.source) :
    ∃ R : ℝ,0<R ∧ ball (0:V) R⊆U ∧ ∀ n,∃ e : PartialHomeomorph V V,
      (e : V → V)=F n ∧ e.source=ball 0 R := by
  let k:=‖(L.symm : V →L[ℝ] V)‖₊⁻¹
  have pk : 0<k:=inv_pos.mpr (L.subsingleton_or_nnnorm_symm_pos.resolve_left (not_subsingleton _))
  let c:=k/2
  have pc : 0<(c:ℝ) := by exact_mod_cast half_pos pk
  obtain ⟨A,na,h⟩:=close c pc
  obtain ⟨N,bound⟩:=eventually_atTop.mp h
  choose e maps mem using germs
  have early : ∀ᶠ x in 𝓝 (0:V),∀ i : Fin N,x∈(e i).source :=
    Filter.eventually_all.mpr fun i => (e i).open_source.mem_nhds (mem i)
  obtain ⟨R,p,sub⟩:=Metric.mem_nhds_iff.mp (inter_mem (inter_mem na (op.mem_nhds zero)) early)
  refine ⟨R,p,fun x hx => (sub hx).1.2,?_⟩
  intro n
  by_cases hn : n<N
  · refine ⟨(e n).restrOpen (ball 0 R) isOpen_ball,maps n,?_⟩
    exact inter_eq_right.mpr fun x hx => (sub hx).2 ⟨n,hn⟩
  · have approx : ApproximatesLinearOn (F n) (L : V →L[ℝ] V) (ball 0 R) c :=
      fun _ hx _ hy => (convex_ball _ _).norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (fun x h => (der n x (sub h).1.2).hasFDerivWithinAt)
        (fun x h => bound n (le_of_not_gt hn) x (sub h).1.1) hy hx
    exact ⟨approx.toPartialHomeomorph _ _ (Or.inr (half_lt_self pk)) isOpen_ball,rfl,rfl⟩

/-- Every finite analytic ruler inverse has determinant one throughout the
connected ruler ball, by the actual finite strain germ and analytic identity. -/
theorem finite_inverse_volume {d box} {g : BasedFrame d} (e : AnalyticRulerExtension box g)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (nz : brackets g.state≠0) {x} (hx : x∈box.domain) :
    (jac (inverseProjection ∘ e.map) x).det=1 := by
  rw [←measured_inverse_matrix (e.law pos inj nz x hx)]
  have near : ∀ᶠ z in 𝓝 (0:V),(inverseMatrix d (e.map z)).det=1 := by
    filter_upwards [e.agrees,g.strain_germ pos inj nz] with z same h
    rw [same]; exact h.1
  exact ((inverse_matrix_det_analytic d).comp e.analytic (mapsTo_univ _ _)).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const (convex_ball _ _).isPreconnected (mem_ball_self box.flow.time_pos) near hx

/-- One fixed open spatial ball serves as the full inverse parameter domain
for all retained finite deformations in normalized Cartesian coordinates. -/
theorem finite_inverse_ball {d box g s t} (q : AnalyticTranslationTangent (d:=d) box g s t)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (nz : ∀ n,brackets (g n).state≠0) :
    ∃ R : ℝ,0<R ∧ ball (0:V) R⊆box.domain ∧ ∀ n,∃ e : PartialHomeomorph V V,
      (e : V → V)=inverseProjection ∘ (q.extension n).map ∧ e.source=ball 0 R := by
  let X n:=(q.extension n).map
  let T:=rayEndpoint box.flow q.base
  let F n:=inverseProjection ∘ X n
  let D (z : RulerData):=inverseProjection.comp (cartesianDifferential d z)
  have zero : (0:V)∈box.domain:=mem_ball_self box.flow.time_pos
  have df (n x) (hx : x∈box.domain) : HasFDerivAt (F n) (D (X n x)) x :=
    inverseProjection.hasFDerivAt.comp x (derivative_of_spatialLaw ((q.extension n).law pos inj (nz _) x hx))
  have dt:=inverseProjection.hasFDerivAt.comp 0 (derivative_of_spatialLaw (q.law 0 zero))
  obtain ⟨L,l⟩:=inverse_derivative_equiv ((q.volume_strain pos inj nz 0 zero).1)
  have eq : (L : V →L[ℝ] V)=D (T 0) := l.trans dt.fderiv
  apply common_inverse_ball isOpen_ball zero df L
  · intro ε pe
    have cd : Continuous (cartesianDifferential d) := by
      apply continuous_finset_sum; intro i _
      exact ((ContinuousLinearMap.smulRightL ℝ V RulerData (ContinuousLinearMap.proj i)).continuous).comp
        (continuous_iff_continuousAt.mpr fun z => (cartesianRate_analytic d i z trivial).continuousAt)
    have cont : Continuous D:=continuous_const.clm_comp cd
    obtain ⟨η,pη,within⟩:=Metric.continuousAt_iff.mp (cont.continuousAt (x:=T 0)) ε pe
    have near:=((q.analytic 0 zero).continuousAt.tendsto.eventually (ball_mem_nhds (T 0) (half_pos pη))).and (isOpen_ball.mem_nhds zero)
    refine ⟨_,near,?_⟩
    have cv:=Metric.tendstoUniformlyOn_iff.mp (q.all_jets []) (η/2) (half_pos pη)
    filter_upwards [cv] with n bound x hx
    have aa : dist (X n x) (T x)<η/2:=by rw [dist_comm]; exact bound x hx.2
    rw [eq,←dist_eq_norm]
    exact (within ((dist_triangle _ _ _).trans_lt ((add_lt_add aa hx.1).trans_eq (add_halves η)))).le
  · intro n
    obtain ⟨B,b⟩:=inverse_derivative_equiv (finite_inverse_volume (q.extension n) pos inj (nz _) zero)
    have an : AnalyticAt ℝ (F n) 0:=(inverseProjection.analyticAt _).comp ((q.extension n).analytic _ zero)
    have strict : HasStrictFDerivAt (F n) (B : V →L[ℝ] V) 0:=b.symm ▸ an.hasStrictFDerivAt
    exact ⟨strict.toPartialHomeomorph _,rfl,strict.mem_toPartialHomeomorph_source⟩

end
end Ericksen.Plane
