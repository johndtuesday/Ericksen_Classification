import Ericksen.PolarDyadDirectorDerivative

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

/-- A single nonnegative bound for a finite family of real constants. -/
theorem pole_finite_majorant {I : Type*} [Fintype I] (K : I→ℝ) : ∃ M : ℝ,0≤M ∧ ∀ k,K k≤M := by
  classical
  refine ⟨∑ k,|K k|,Finset.sum_nonneg (fun _ _=>abs_nonneg _),fun k=>(le_abs_self _).trans ?_⟩
  exact Finset.single_le_sum (fun j _=>abs_nonneg (K j)) (Finset.mem_univ k)

/-- Raw radius-scaled and unscaled axial stress derivatives of all nine
entries of all three projectors at every half-cap mark, with one constant. -/
theorem pole_all_shell_stress_partials {d c q U spinRate S e} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : DevelopedPolarFamily d c q U spinRate S) (H : PoleMatchedDevelopment g) :
    ∃ K : ℝ,0≤K ∧ ∀ z : poleSide e,poleSideRadius z≤1/2 → let y:=poleUnitLabel z.val
      ∀ i a b,let T:=fun x=>materialProjectorStress d (placed (g.frame y).chart) i x a b
        (∀ j,poleSideRadius z*|partialD j T (tubeLogPosition y)|≤K) ∧ |partialD 2 T (tubeLogPosition y)|≤K := by
  have raw (i a b j : Fin 3):=pole_tube_projector_words pos inj g H (1/2) 1 (by norm_num) (by norm_num) [j] i a b
  have axial (i a b : Fin 3):=pole_tube_longitudinal_projector_bound pos inj g H (1/2) 1 (by norm_num) (by norm_num) i a b
  choose D _ hd using raw
  choose Z _ hz using axial
  obtain ⟨K,pK,bound⟩:=pole_finite_majorant (fun v : Fin 3 × Fin 3 × Fin 3 × Fin 3=>
    max (D v.1 v.2.1 v.2.2.1 v.2.2.2) (Z v.1 v.2.1 v.2.2.1))
  refine ⟨K,pK,?_⟩;intro z sm y i a b T
  let r:=poleSideRadius z
  let φ:=z.val.val.2
  let h:=Real.cos z.val.val.1
  have pr : 0<r:=Real.sin_pos_of_pos_of_lt_pi z.val.property.1.1 z.val.property.1.2
  have nr : r≤min 1 (1/2):=le_min (Real.sin_le_one _) sm
  have slab : |h|∈Icc (1/2) 1:=⟨pole_half_cap_height _ sm,Real.abs_cos_le_one _⟩
  refine ⟨fun j=>?_ ,(hz i a b r φ h pr nr slab).2.trans ((le_max_right ..).trans (bound (i,a,b,0)))⟩
  exact (show r*|partialD j T (tubeLogPosition y)|≤D i a b j by
    simpa only [List.length_cons,List.length_nil,zero_add,pow_one] using hd i a b j r φ h pr nr slab).trans
      ((le_max_left ..).trans (bound (i,a,b,j)))

/-- A bound for the Cartesian director rates from the actual physical
stress estimates, all at a single unit-shell cap mark. -/
structure PoleDirectorDerivativeData {d} (f : BasedFrame d) (i : Fin 3) (r K : ℝ) : Prop where
  unit : ∀ k a,|poleDirector f k f.chart.base.coords a|≤1
  tilt : ∀ a : Fin 2,|poleDirector f i f.chart.base.coords a.castSucc|≤K*r
  raw : ∀ k j a,r*|fderiv ℝ (poleDirector f k) f.chart.base.coords (basisVector j) a|≤K
  axial : ∀ k a,|fderiv ℝ (poleDirector f k) f.chart.base.coords (basisVector 2) a|≤K
  selected : ∀ j a,|fderiv ℝ (poleDirector f i) f.chart.base.coords (basisVector j) a|≤K

/-- The axial component estimates of the complementary lines make the
horizontal entries of the selected signed unit director uniformly linear in radius. -/
theorem pole_selected_director_tilt {d c q U spinRate S e s δ B i} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : DevelopedPolarFamily d c q U spinRate S) (H : PoleMatchedDevelopment g) (L : PoleIsolatedLabel g e i s δ B) :
    ∃ K : ℝ,0≤K ∧ ∀ z : poleSide e,poleSideRadius z≤s → let f:=g.frame (poleUnitLabel z.val)
      ∀ a : Fin 2,|poleDirector f i f.chart.base.coords a.castSucc|≤K*poleSideRadius z := by
  obtain ⟨K,pK,others⟩:=pole_other_director_axial pos inj g H L
  refine ⟨2*K,by positivity,?_⟩;intro z sm f a
  let r:=poleSideRadius z
  have pr : 0≤r:=(Real.sin_pos_of_pos_of_lt_pi z.val.property.1.1 z.val.property.1.2).le
  let A:=materialColumns f f.point
  have bound:=(pole_ruler_projector_blocks (marked_director_grams f pos inj).1 (i:=i) (mul_nonneg pK pr) (others z sm)).1 a a
  change |A i a.castSucc|≤2*K*r
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0≤2*K*r)).mp
  rw [sq_abs]
  change |A i a.castSucc*A i a.castSucc|≤2*(K*r)^2 at bound
  rw [abs_of_nonneg (mul_self_nonneg _)] at bound
  nlinarith only [bound,sq_nonneg (K*r)]

/-- The selected, axial, and raw director estimates share one constant
over all longitudes of one positive subcap of the original isolated label. -/
theorem pole_developed_director_rates {d c q U spinRate S e s δ B i} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : DevelopedPolarFamily d c q U spinRate S) (H : PoleMatchedDevelopment g) (E : PoleVerifiedPhaseBounds g e)
    (L : PoleIsolatedLabel g e i s δ B) :
    ∃ t : ℝ,0<t ∧ t≤s ∧ ∃ M : ℝ,0≤M ∧ ∀ z : poleSide e,poleSideRadius z≤t →
      PoleDirectorDerivativeData (g.frame (poleUnitLabel z.val)) i (poleSideRadius z) M := by
  obtain ⟨t,pt,ts,K,pK,sel⟩:=pole_cartesian_projector_bound pos inj g H E L
  obtain ⟨J,pJ,raw⟩:=pole_all_shell_stress_partials (e:=e) pos inj g H
  obtain ⟨C,pC,tilt⟩:=pole_selected_director_tilt pos inj g H L
  let M:=C+3*J+3*K
  have cM : C≤M:=by dsimp [M];linarith
  have jM : 3*J≤M:=by dsimp [M];linarith
  have kM : 3*K≤M:=by dsimp [M];linarith
  refine ⟨t,pt,ts,M,pC.trans cM,?_⟩;intro z small
  let y:=poleUnitLabel z.val
  let f:=g.frame y
  let r:=poleSideRadius z
  have pr : 0≤r:=(Real.sin_pos_of_pos_of_lt_pi z.val.property.1.1 z.val.property.1.2).le
  have sg:=sel z small
  have all:=raw z (small.trans (ts.trans L.small))
  have mk : f.chart.base.coords=tubeLogPosition y:=g.mark y
  refine ⟨fun j a=>pole_ruler_entry_le_one (pole_director_germ pos inj f).self_of_nhds.1 j a,
    fun a=>(tilt z (small.trans ts) a).trans (mul_le_mul_of_nonneg_right cM pr),?_,?_,?_⟩
  · intro k j a
    exact (pole_director_rate_bound pos inj f k (basisVector j) pr (fun a b=>by rw [mk];exact (all k a b).1 j) a).trans jM
  · intro k a
    have h:=pole_director_rate_bound pos inj f k (basisVector 2) (by norm_num : (0:ℝ)≤1)
      (fun a b=>by rw [one_mul,mk];exact (all k a b).2) a
    simp only [one_mul] at h;exact h.trans jM
  · intro j a
    have h:=pole_director_rate_bound pos inj f i (basisVector j) (by norm_num : (0:ℝ)≤1)
      (fun a b=>by rw [one_mul,mk];exact (sg a b).2 j) a
    simp only [one_mul] at h;exact h.trans kM

end
end Ericksen.Plane.Dilation
