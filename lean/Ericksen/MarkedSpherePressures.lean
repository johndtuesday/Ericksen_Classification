import Ericksen.PhysicalSphereReduction

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes
open scoped ContDiff

/-- The elementary first-order reduction of both angular pressures holds on a
single neighborhood of the original marked germ with one Poisson constant and
one pair of twice differentiable material pressure potentials. -/
theorem marked_reduced_pressures {d : V} (f : BasedFrame d) {k : ℝ} (nk : k≠0)
    (D K : Generator k) (sd : D.spin=0) (sk : K.spin=0)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (D.field x)=K.field (placed f.chart x)) :
    ∃ p q P Q S,D.field p=0 ∧ K.field q=0 ∧
      (∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (x-p)=placed f.chart x-q) ∧
      ∀ᶠ x in 𝓝 f.chart.base.coords,ContDiffAt ℝ 2 P x ∧ ContDiffAt ℝ 2 Q x ∧
        (∀ r : ℝ,0<r → ∀ E : Mat,E.transpose*E=1 → x=p+r • E 0 →
          reducedPressureLaws (placed f.chart) p P Q S (diagonal d).trace r E) := by
  obtain ⟨p,q,P,Q,hp,hq,fP,fQ,raw⟩:=matched_dilations_angular_pressures f nk D K sd sk push
  obtain ⟨p',q',p0,q0,euler⟩:=pure_dilation_euler_germ f nk D K sd sk push
  obtain ⟨_,_,ud,_⟩:=D.unique_center nk
  obtain ⟨_,_,uk,_⟩:=K.unique_center nk
  have pe:p'=p:=(ud _ p0).trans (ud _ hp).symm
  have qe:q'=q:=(uk _ q0).trans (uk _ hq).symm
  subst p';subst q'
  let L:=(diagonal d).trace
  have tr : ∀ᶠ z in 𝓝 f.chart.base.coords,(pullMetric (placed f.chart) z).trace=L :=
    (based_material_trace_pair f).mono fun z e=>congrArg (fun v : Pair=>v 0) e
  obtain ⟨S,po⟩:=chart_sphere_poisson f.chart p q euler fP tr
  obtain ⟨N,op,mem,sub,vol⟩:=f.inc.1
  let T:=pullMetric (placed f.chart)
  have loc : ∀ᶠ z in 𝓝 f.chart.base.coords,(chartJac (placed f.chart) z).det=1 ∧ (T z).trace=L := by
    filter_upwards [op.mem_nhds mem,tr] with z hz h
    rw [chartJac_eq (F:=placed f.chart) ((f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds (sub hz))).differentiableAt (by simp))]
    exact ⟨vol z hz,h⟩
  refine ⟨p,q,P,Q,S,hp,hq,euler,?_⟩
  filter_upwards [op.mem_nhds mem,eventually_eventually_nhds.mpr fP,eventually_eventually_nhds.mpr fQ,
    eventually_eventually_nhds.mpr euler,eventually_eventually_nhds.mpr loc,raw,po] with x hx bp bq e v a b
  refine ⟨smooth_material_pressure _ (sub hx) bp,?_,?_⟩
  · have pr:=(pressure_iff_primitive _ _ _).mp bq
    apply contDiffAt_succ_iff_hasFDerivAt.mpr
    refine ⟨_,⟨_,pr,fun _ h=>h⟩,?_⟩
    apply ContDiffAt.sum;intro i _
    apply ContDiffAt.smul _ contDiffAt_const
    apply ContDiffAt.sum;intro j _
    let C : V → RulerColumns := fun y i j=>T y i j
    have sm : ContDiffAt ℝ 2 C x := contDiffAt_pi.mpr fun l=>contDiffAt_pi.mpr fun n=>(material_gram_smooth _ (sub hx) l n).of_le (by decide)
    have aj : ContDiffAt ℝ 2 (fun z=>(T z).adjugate i j) x :=
      (jet_stress_analytic true i j _).contDiffAt.comp x sm
    exact (aj.fderiv_right (m:=1) (by decide)).clm_apply contDiffAt_const
  · rintro r hr E ort eq
    subst x
    exact physical_sphere_pressure_reduction p q P Q S L r hr E ort
      ((f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds (sub hx))).of_le (by decide))
      e v (a r hr E ort rfl) (b r hr E ort rfl)

end
end Ericksen.Plane.Dilation
