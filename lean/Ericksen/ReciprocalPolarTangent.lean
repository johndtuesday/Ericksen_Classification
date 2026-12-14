import Ericksen.AxialBracketTangent

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- When the physical slab is in the spatial coordinates of the inverse chart,
compactness away from the target similarity center yields both nonzero velocities. -/
theorem polar_target_velocity_limits {d : V} (pos : ∀ i,0<d i) (g : ℕ → BasedFrame d)
    (Y D : Generator 1) (q : V) (cen : D.field q=0) (B : Set V) (cp : IsCompact B)
    (away : (0:V)∉B) (band : ∀ n,(g n).point-q∈B)
    (pm : ∀ n,fderiv ℝ (placed (g n).chart) (g n).chart.base.coords (Y.field (g n).chart.base.coords)=D.field (g n).point) :
    ∃ φ : ℕ → ℕ,StrictMono φ ∧ ∃ u v : V,u≠0 ∧ v≠0 ∧
      Tendsto (fun n=>Y.field (g (φ n)).chart.base.coords) atTop (𝓝 u) ∧
      Tendsto (fun n=>D.field (g (φ n)).point) atTop (𝓝 v) := by
  obtain ⟨k,pk,speed⟩:=proper_matched_speed_bounds d pos
  obtain ⟨M,upper⟩:=cp.exists_bound_of_continuousOn (properIncrement D).continuous.continuousOn
  let x:=fun n=>(g n).point-q
  let v:=fun n=>Y.field (g n).chart.base.coords
  have val (n) : D.field (g n).point=properIncrement D (x n):=proper_center_increment D q _ cen
  have mem (n) : (x n,v n)∈B ×ˢ closedBall (0:V) (k*M):=by
    refine ⟨band n,?_⟩;rw [mem_closedBall,dist_zero_right]
    exact (speed _ Y D (pm n)).2.trans (mul_le_mul_of_nonneg_left (by rw [val n];exact upper _ (band n)) pk.le)
  obtain ⟨⟨z,b⟩,hb,φ,mono,lim⟩:=(cp.prod (isCompact_closedBall (0:V) (k*M))).tendsto_subseq mem
  have cz : Tendsto (fun n=>x (φ n)) atTop (𝓝 z):=continuous_fst.continuousAt.tendsto.comp lim
  have cv : Tendsto (fun n=>v (φ n)) atTop (𝓝 b):=continuous_snd.continuousAt.tendsto.comp lim
  let a:=properIncrement D z
  have ca : Tendsto (fun n=>D.field (g (φ n)).point) atTop (𝓝 a):=by
    simp only [val];exact (properIncrement D).continuous.continuousAt.tendsto.comp cz
  have na : a≠0:=by
    intro eq
    have zz : z=0:=proper_increment_injective D (eq.trans (map_zero (properIncrement D)).symm)
    exact away (zz ▸ hb.1)
  have lower : ‖a‖≤k*‖b‖:=le_of_tendsto_of_tendsto ca.norm (cv.norm.const_mul k) (Eventually.of_forall fun n=>(speed _ Y D (pm (φ n))).1)
  have nb : b≠0:=by intro h;rw [h,norm_zero,mul_zero] at lower;exact (not_lt_of_ge lower) (norm_pos_iff.mpr na)
  exact ⟨φ,mono,b,a,nb,na,cv,ca⟩
/-- Target-ruler version of polar tangent extraction. Its fixed box uses the
original physical source coordinates when its based frames are reciprocal charts. -/
theorem polar_target_translation_tangent {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) :
    ∃ box : RulerBox d, ∀ (g : ℕ → BasedFrame d) (Y D : Generator 1) (q : V) (B : Set V),
    D.field q=0 → IsCompact B → ((0:V)∉B) →
    (∀ n,(g n).point-q∈B) → (∀ n,brackets (g n).state≠0) →
    Tendsto (fun n=>‖brackets (g n).state‖) atTop atTop →
    (∀ n,∀ᶠ x in 𝓝 (g n).chart.base.coords,
      fderiv ℝ (placed (g n).chart) x (Y.field x)=D.field (placed (g n).chart x)) →
    ∃ φ : ℕ → ℕ,StrictMono φ ∧ ∃ u v : V,u≠0 ∧ v≠0 ∧
      Tendsto (fun n=>Y.field (g (φ n)).chart.base.coords) atTop (𝓝 u) ∧
      Tendsto (fun n=>D.field (g (φ n)).point) atTop (𝓝 v) ∧
      ∃ Q : AnalyticTranslationTangent box (g ∘ φ) (KillingData.generator (0,u)) (KillingData.generator (0,v)),
        Q.u=u ∧ Q.v=v ∧ ∀ y∈box.domain,
        ∃ a : TranslationChartAt d (rayEndpoint box.flow Q.base) box.domain Q.u Q.v y,
          Nonempty (AlignedCylinder a.frame.chart Q.u Q.v) := by
  obtain ⟨box,tangent⟩:=proper_analytic_tangent (isolated_both_rulers pos inj).1 pos inj
  refine ⟨box,?_⟩
  intro g Y D q B cen compact off band nz high phys
  obtain ⟨φ,mono,u,v,nu,nv,cu,cv⟩:=polar_target_velocity_limits pos g Y D q cen B compact off band
    (fun n=>(phys n).self_of_nhds)
  have base (f : BasedFrame d) : inverseCoord f.chart f.point=f.chart.base.coords:=
    congrArg Material.coords (f.chart.leftInv _ f.chart.hasBase)
  obtain ⟨Q,qu,qv⟩:=tangent (g ∘ φ) Y D u v nu nv (fun n=>nz _) (high.comp mono.tendsto_atTop)
    (by simpa only [base,Function.comp_apply] using cu) cv (fun n=>phys _)
  exact ⟨φ,mono,u,v,nu,nv,cu,cv,Q,qu,qv,analytic_aligned_cylinder Q pos inj (fun n=>nz _)⟩

end
end Ericksen.Plane.Dilation
