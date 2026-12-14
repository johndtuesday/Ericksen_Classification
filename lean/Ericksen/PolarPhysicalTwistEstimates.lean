import Ericksen.PolarDirectorAxialComponent

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

/-- The actual material Frobenius twist and the paper's Cartesian helicity have
equal absolute value for either signed orthonormal orientation. -/
theorem pole_twist_eq_abs_helicity {d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (f : BasedFrame d) (i : Fin 3) :
    |principalTwist (fun x=>(materialColumns f (placed f.chart x)).transpose) i f.chart.base.coords|=
      |directorHelicity (poleDirector f i) f.chart.base.coords| := by
  let A:=fun x=>(materialColumns f (placed f.chart x)).transpose
  let p:=f.chart.base.coords
  have col (k) : principalColumn A k=poleDirector f k:=by funext x a;rw [principalColumn_apply];rfl
  have orth : ∀ᶠ x in 𝓝 p,(A x).transpose*A x=1:=by
    filter_upwards [pole_director_germ pos inj f] with x h
    simpa [A] using (gram_unit_matrix _).mp h.1
  have vol:=signed_ruler_volume_sq _ (pole_director_germ pos inj f).self_of_nhds.1
  let V₀:=signedRulerVolume (fun k=>poleDirector f k p)
  have one : |V₀|=1:=by
    apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs,one_pow];exact vol
  change |principalTwist A i p|=_
  rw [principal_twist_helicity orth (fun k=>col k ▸ pole_director_differentiable pos inj f k),abs_neg,abs_mul]
  simp only [col];change |V₀| * _=_
  rw [one,one_mul]

/-- On a positive subcap of the same isolated label all three Cartesian
helicities, all three Frobenius twists, and all first Cartesian derivatives
of the axial director components have one bound over the angular cover. -/
theorem pole_developed_physical_twists {d c q U spinRate S e s δ B i} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : DevelopedPolarFamily d c q U spinRate S) (H : PoleMatchedDevelopment g) (E : PoleVerifiedPhaseBounds g e)
    (L : PoleIsolatedLabel g e i s δ B) :
    ∃ t : ℝ,0<t ∧ t≤s ∧ ∃ M : ℝ,0≤M ∧ ∀ z : poleSide e,poleSideRadius z≤t →
      let y:=poleUnitLabel z.val;let f:=g.frame y;let p:=tubeLogPosition y
      ∀ b,|principalTwist (fun x=>(materialColumns f (placed f.chart x)).transpose) b p|≤M ∧
        |directorHelicity (poleDirector f b) p|≤M ∧ ∀ j : Fin 3,|fderiv ℝ (poleDirector f b) p (basisVector j) 2|≤M := by
  obtain ⟨t,pt,ts,K,pK,rates⟩:=pole_developed_director_rates pos inj g H E L
  obtain ⟨C,pC,other⟩:=pole_other_director_axial pos inj g H L
  let M:=max (6*(2*K^2+3*K)) (3*(3*K+C*(3*K)))
  have m : 0≤6*(2*K^2+3*K):=by positivity
  refine ⟨t,pt,ts,M,m.trans (le_max_left ..),?_⟩;intro z sm y f p b
  have mk : f.chart.base.coords=p:=g.mark y
  rw [←mk]
  have tw:=(pole_frame_twist_bound pos inj pK (rates z sm) b).trans (le_max_left (b:=3*(3*K+C*(3*K))) ..)
  have pr : 0≤poleSideRadius z:=(Real.sin_pos_of_pos_of_lt_pi z.val.property.1.1 z.val.property.1.2).le
  exact ⟨tw,(pole_twist_eq_abs_helicity pos inj f b) ▸ tw,fun j=>(pole_director_axial_component_bound pos inj pr pK pC
    (rates z sm) (other z (sm.trans ts)) b j).trans (le_max_right ..)⟩

end
end Ericksen.Plane.Dilation
