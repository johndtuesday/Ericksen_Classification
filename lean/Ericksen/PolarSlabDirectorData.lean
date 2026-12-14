import Ericksen.PolarSignedAngleDerivative
namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Set Topology Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Unit length of the actual local director splits into the horizontal
trace and the square of the axial component throughout its germ. -/
theorem pole_director_split_germ {d} (pos : ∀ i,0<d i) (inj : Function.Injective d) (f : BasedFrame d) (j : Fin 3) :
    ∀ᶠ x in 𝓝 f.chart.base.coords,horizontalLengthSq (poleDirector f j x)+(poleDirector f j x 2)^2=1 := by
  filter_upwards [pole_director_germ pos inj f] with x hx
  simpa [horizontalLengthSq,Fin.sum_univ_three,pow_two] using hx.1 j j

/-- The shell bound for the axial tilt holds in relative radius at any height
on the selected side, even though separately based charts may pick opposite signs. -/
theorem pole_relative_axial_tilt {d c q U w S e i s δ B} (g : DevelopedPolarFamily d c q U w S)
    (pos : ∀ j,0<d j) (inj : Function.Injective d) (H : PoleMatchedDevelopment g) (iso : PoleIsolatedLabel g e i s δ B) :
    ∃ C : ℝ,0≤C ∧ ∀ h : ℝ,0<Real.cos e*h → ∀ p : P,Real.exp (p 0)/|h|≤s → ∀ j,j≠i →
      let f:=g.frame ![p 0,p 1,h]
      |poleDirector f j f.chart.base.coords 2|≤C*(Real.exp (p 0)/|h|) := by
  obtain ⟨C,pc,small⟩:=pole_other_director_axial pos inj g H iso
  refine ⟨C,pc,?_⟩
  intro h side p cap j hj
  have nh : 0 < |h| := abs_pos.mpr (right_ne_zero_of_mul side.ne')
  obtain ⟨t,z,mk,rad,bd⟩:=pole_log_shell_representative w e h |h| side nh le_rfl p
  have orbit : poleLiftOrbit w ![p 0,p 1,h] t=poleUnitLabel z.val := by convert mk using 1
  let f:=g.frame ![p 0,p 1,h]
  let f':=g.frame (poleUnitLabel z.val)
  have same:=pole_horizontal_length_orbit g pos inj H j ![p 0,p 1,h] t
  dsimp only at same;rw [orbit] at same
  have sq : (poleDirector f j f.chart.base.coords 2)^2=(poleDirector f' j f'.chart.base.coords 2)^2 := by
    linarith only [(pole_director_split_germ pos inj f j).self_of_nhds,
      (pole_director_split_germ pos inj f' j).self_of_nhds,same]
  rw [←sq_abs,←sq_abs (poleDirector f' j f'.chart.base.coords 2)] at sq
  have eq:=(sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp sq
  have smallrad:=rad.le.trans bd
  exact eq.le.trans ((small z (smallrad.trans cap) j hj).trans (mul_le_mul_of_nonneg_left smallrad pc))

/-- A separated absolute-height slab controls every scaled Cartesian director
column and every unscaled axial column, uniformly on the lifted cover. -/
theorem pole_separated_director_rates {d c q U w S} (g : DevelopedPolarFamily d c q U w S)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (H : PoleMatchedDevelopment g)
    (m M : ℝ) (pm : 0<m) (ord : m≤M) :
    ∃ K : ℝ,0≤K ∧ ∀ h : ℝ,|h|∈Icc m M → ∀ p : P,Real.exp (p 0)≤min 1 m →
      let f:=g.frame ![p 0,p 1,h]
      let x:=f.chart.base.coords
      ∀ j a : Fin 3,(∀ k : Fin 3,Real.exp (p 0)*|fderiv ℝ (poleDirector f j) x (basisVector k) a|≤K) ∧
        |fderiv ℝ (poleDirector f j) x (basisVector 2) a|≤K := by
  have raw (i a b k : Fin 3):=pole_tube_projector_words pos inj g H m M pm ord [k] i a b
  have axial (i a b : Fin 3):=pole_tube_longitudinal_projector_bound pos inj g H m M pm ord i a b
  choose D _ hd using raw
  choose Z _ hz using axial
  obtain ⟨K,pK,bd⟩:=pole_finite_majorant (fun t : Fin 3 × Fin 3 × Fin 3 × Fin 3 =>
    max (D t.1 t.2.1 t.2.2.1 t.2.2.2) (Z t.1 t.2.1 t.2.2.1))
  refine ⟨3*K,by positivity,?_⟩
  intro h slab p cap f x j a
  let r:=Real.exp (p 0)
  have mk : x=tubeLogPosition ![p 0,p 1,h]:=g.mark _
  constructor
  · intro k
    apply pole_director_rate_bound pos inj f j (basisVector k) (Real.exp_pos _).le
    intro u v
    rw [show f.chart.base.coords=tubeLogPosition ![p 0,p 1,h] from mk]
    apply le_trans _ ((le_max_left ..).trans (bd (j,u,v,k)))
    simpa only [r,Real.log_exp,List.length_cons,List.length_nil,zero_add,pow_one] using
      hd j u v k r (p 1) h (Real.exp_pos _) cap slab
  · have col:=pole_director_rate_bound pos inj f j (basisVector 2) (r:=1) (K:=K) zero_le_one (by
      intro u v
      rw [one_mul,show f.chart.base.coords=tubeLogPosition ![p 0,p 1,h] from mk]
      apply le_trans _ ((le_max_right ..).trans (bd (j,u,v,2)))
      simpa only [r,Real.log_exp] using (hz j u v r (p 1) h (Real.exp_pos _) cap slab).2) a
    simpa using col
end
end Ericksen.Plane.Dilation
