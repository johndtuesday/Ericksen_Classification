import Ericksen.PolarAlignedPressureSection

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

/-- On a one-sided interval the meridional and angular derivative bounds yield
one real trace shared by every longitude, with uniform linear meridional error. -/
theorem pole_interval_pressure_trace (F : ℝ→ℝ→ℝ) {a b e : ℝ} (ab : a<b)
    (endpt : e∈Icc a b) (zero : Real.sin e=0) (K : NNReal)
    (r : ∀ u∈Ioo a b,0<Real.sin u)
    (rate : ∀ u∈Ioo a b,∀ φ,DifferentiableAt ℝ (fun v=>F v φ) u ∧ DifferentiableAt ℝ (F u) φ ∧
      |deriv (fun v=>F v φ) u|≤K.val ∧ |deriv (F u) φ|≤K.val*Real.sin u) :
    ∃ p : ℝ,∀ u∈Ioo a b,∀ φ,|F u φ-p|≤K.val*|u-e| := by
  have mer (φ) : LipschitzOnWith K (fun u=>F u φ) (Ioo a b):=
    (convex_Ioo ..).lipschitzOnWith_of_nnnorm_deriv_le (fun u hu=>(rate u hu φ).1)
      (fun u hu=>by exact_mod_cast (show ‖deriv (fun v=>F v φ) u‖≤K.val from (rate u hu φ).2.2.1))
  have ang (u) (hu : u∈Ioo a b) : LipschitzWith (⟨K.val*Real.sin u,mul_nonneg K.2 (r u hu).le⟩ : NNReal) (F u):=
    lipschitzWith_of_nnnorm_deriv_le (fun φ=>(rate u hu φ).2.1)
      (fun φ=>by exact_mod_cast (show ‖deriv (F u) φ‖≤K.val*Real.sin u from (rate u hu φ).2.2.2))
  choose G lip agree using fun φ=>(mer φ).extend_real
  have same (φ : ℝ) : G φ e=G 0 e:=by
    have closed : IsClosed {v : ℝ | dist (G φ v) (G 0 v)≤K.val*Real.sin v*|φ-0|}:=
      isClosed_le ((lip φ).continuous.dist (lip 0).continuous) (by fun_prop)
    have sub : Ioo a b ⊆ {v : ℝ | dist (G φ v) (G 0 v)≤K.val*Real.sin v*|φ-0|}:=by
      intro u hu;change dist (G φ u) (G 0 u)≤_
      rw [←agree φ hu,←agree 0 hu];exact (ang u hu).dist_le_mul φ 0
    have inc:=closure_minimal sub closed
    rw [closure_Ioo ab.ne] at inc
    have h:=inc endpt;change dist (G φ e) (G 0 e)≤_ at h;simpa [zero] using h
  refine ⟨G 0 e,fun u hu φ=>?_⟩
  rw [←same φ,show F u φ=G φ u from agree φ hu]
  exact (lip φ).dist_le_mul u e

/-- Uniform convergence in cylindrical radius to a finite aligned pressure on the
same selected polar end. This is the actual global anchored primitive; the estimate
allows a different, arbitrarily large lifted longitude at every mark. -/
theorem pole_developed_aligned_pressure_trace {d c q U spinRate S e s δ B i} (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (g : DevelopedPolarFamily d c q U spinRate S) (H : PoleMatchedDevelopment g)
    (pole : e=0 ∨ e=Real.pi) (E : PoleVerifiedPhaseBounds g e) (L : PoleIsolatedLabel g e i s δ B) (o : V) :
    ∃ t : ℝ,0<t ∧ t≤s ∧ ∃ P : V→ℝ,P o=0 ∧ (∀ x,HasFDerivAt P
       ((forceForm (materialProjectorStress d (placed (g.frame x).chart) i) (tubeLogPosition x)).comp
         (fderiv ℝ tubeLogPosition x)) x) ∧ ∃ p C : ℝ,0≤C ∧ ∀ z : poleSide e,poleSideRadius z≤t →
          |P (poleUnitLabel z.val)-p|≤C*poleSideRadius z := by
  obtain ⟨t,pt,ts,K,pK,_,force⟩:=pole_developed_aligned_force pos inj g H E L
  obtain ⟨P,zer,dp,rates⟩:=pole_aligned_pressure_section_rates force o
  let η:=min t (1/4:ℝ)
  have pη : 0<η:=lt_min pt (by norm_num)
  have ηπ : η<Real.pi:=lt_trans (lt_of_le_of_lt (min_le_right ..) (by norm_num : (1/4:ℝ)<3)) Real.pi_gt_three
  let A : NNReal:=⟨3*(3*K),by positivity⟩
  have trace (a b : ℝ) (ab : a<b) (endpoint : e∈Icc a b)
      (inside : ∀ u∈Ioo a b,u∈Ioo 0 Real.pi ∧ |u-e|≤η) :
      ∃ p : ℝ,∀ u∈Ioo a b,∀ φ,|poleSectionPressure P u φ-p|≤A.val*|u-e|:=by
    apply pole_interval_pressure_trace _ ab endpoint (by rcases pole with rfl|rfl <;> simp) A
    · intro u hu;exact Real.sin_pos_of_pos_of_lt_pi (inside u hu).1.1 (inside u hu).1.2
    · intro u hu φ
      let z : shellStrip:=⟨(u,φ),(inside u hu).1,mem_univ _⟩
      have side:=pole_short_cap_coordinates pole z ((inside u hu).2.trans (min_le_right ..))
      exact rates ⟨z,side.1⟩ (side.2.trans ((inside u hu).2.trans (min_le_left ..)))
  let τ:=min t (η/Real.pi)
  have pτ : 0<τ:=lt_min pt (div_pos pη Real.pi_pos)
  have close (z : poleSide e) (sm : poleSideRadius z≤τ) : |z.val.val.1-e|<η:=by
    have h:=(le_div_iff₀ Real.pi_pos).mp (sm.trans (min_le_right ..))
    nlinarith only [pole_side_angle_bound pole z,h,pη]
  have finish (p : ℝ) (bd : ∀ z : poleSide e,poleSideRadius z≤τ →
      |P (poleUnitLabel z.val)-p|≤A.val*|z.val.val.1-e|) :
      ∀ z : poleSide e,poleSideRadius z≤τ → |P (poleUnitLabel z.val)-p|≤(A.val*(Real.pi/2))*poleSideRadius z:=by
    intro z sm;rw [mul_assoc];exact (bd z sm).trans (mul_le_mul_of_nonneg_left (pole_side_angle_bound pole z) A.2)
  refine ⟨τ,pτ,(min_le_left ..).trans ts,P,zer,dp,?_⟩
  have Cpos : 0≤A.val*(Real.pi/2):=by positivity
  rcases pole with rfl|rfl
  · obtain ⟨p,bd⟩:=trace 0 η pη ⟨le_rfl,pη.le⟩ (fun u hu=>⟨⟨hu.1,hu.2.trans ηπ⟩,by simpa [abs_of_pos hu.1] using hu.2.le⟩)
    exact ⟨p,_,Cpos,finish p fun z sm=>bd _ ⟨z.val.property.1.1,by simpa [abs_of_pos z.val.property.1.1] using close z sm⟩ _⟩
  · obtain ⟨p,bd⟩:=trace (Real.pi-η) Real.pi (by linarith) ⟨by linarith,le_rfl⟩ (fun u hu=>by
      refine ⟨⟨by linarith [hu.1],hu.2⟩,?_⟩;rw [abs_of_neg (sub_neg.mpr hu.2)];linarith [hu.1])
    refine ⟨p,_,Cpos,finish p fun z sm=>bd _ ⟨?_,z.val.property.1.2⟩ _⟩
    have h:=close z sm;rw [abs_of_neg (sub_neg.mpr z.val.property.1.2)] at h;linarith

end
end Ericksen.Plane.Dilation
