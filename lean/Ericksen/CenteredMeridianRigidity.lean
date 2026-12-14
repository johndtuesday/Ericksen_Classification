import Ericksen.PhysicalAngularSection

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Frame Phase Cartesian

/-- The unit semicircle in radius-height coordinates, including both poles. -/
def unitMeridian (u : ℝ) : P := ![Real.sqrt (1-u^2),u]

/-- Squared distance to the target center measured on the unit semicircle. -/
def meridianNormProfile (G : P → P) (u : ℝ) :=
  (G (unitMeridian u) 0)^2+(G (unitMeridian u) 1)^2

/-- Target axial cosine on the same semicircle. -/
def meridianLatitude (G : P → P) (u : ℝ) :=
  G (unitMeridian u) 1 / Real.sqrt (meridianNormProfile G u)

private theorem unit_square {u : ℝ} (hu : u∈Icc (-1:ℝ) 1) :
    (unitMeridian u 0)^2+u^2=1 := by
  have h : 0≤1-u^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hu.2) (show 0≤1+u by linarith only [hu.1])]
  change Real.sqrt (1-u^2)^2+u^2=1
  rw [Real.sq_sqrt h]; ring

/-- Continuity and injectivity of a centered meridian on the closed
half-plane give positive uniform norm bounds on the compact unit arc.
Axis preservation gives unit absolute latitude at the two poles. -/
theorem centered_meridian_boundary (G : P → P)
    (ct : ContinuousOn G {p | 0≤p 0}) (inj : InjOn G {p | 0≤p 0}) (center : G 0=0)
    (axis : ∀ z : ℝ,G ![0,z] 0=0) :
    (∃ m B : ℝ,0<m ∧ ∀ u ∈ Icc (-1:ℝ) 1,m≤meridianNormProfile G u ∧ |meridianNormProfile G u|≤B) ∧
      ContinuousOn (meridianLatitude G) (Icc (-1) 1) ∧ |meridianLatitude G (-1)|=1 ∧ |meridianLatitude G 1|=1 := by
  have path : Continuous unitMeridian := by
    apply continuous_pi; intro i; fin_cases i
    exact Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))
    exact continuous_id
  have inside (u : ℝ) : unitMeridian u∈{p : P | 0≤p 0} := Real.sqrt_nonneg _
  have cont : ContinuousOn (G ∘ unitMeridian) (Icc (-1:ℝ) 1) := ct.comp path.continuousOn (fun u _ => inside u)
  have c (i : Fin 2) : ContinuousOn (fun u => G (unitMeridian u) i) (Icc (-1:ℝ) 1) :=
    (continuous_apply i).comp_continuousOn cont
  have cn : ContinuousOn (meridianNormProfile G) (Icc (-1) 1) := ((c 0).pow 2).add ((c 1).pow 2)
  have pos (u : ℝ) (hu : u∈Icc (-1:ℝ) 1) : 0<meridianNormProfile G u := by
    by_contra! bad
    unfold meridianNormProfile at bad
    have zero : G (unitMeridian u)=0 := by
      ext i; fin_cases i
      · change G (unitMeridian u) 0=0
        apply sq_eq_zero_iff.mp
        linarith only [bad,sq_nonneg (G (unitMeridian u) 0),sq_nonneg (G (unitMeridian u) 1)]
      · change G (unitMeridian u) 1=0
        apply sq_eq_zero_iff.mp
        linarith only [bad,sq_nonneg (G (unitMeridian u) 0),sq_nonneg (G (unitMeridian u) 1)]
    have h := inj (inside u) (show (0:P)∈{p : P | 0≤p 0} by change (0:ℝ)≤0; exact le_rfl) (zero.trans center.symm)
    have u0 := congrFun h 1
    change u=0 at u0
    have h0 := unit_square hu
    rw [h,u0] at h0
    norm_num at h0
  have ne : (Icc (-1:ℝ) 1).Nonempty := nonempty_Icc.mpr (by norm_num)
  obtain ⟨a,ha,lo⟩ := isCompact_Icc.exists_isMinOn ne cn
  obtain ⟨b,_,hi⟩ := isCompact_Icc.exists_isMaxOn ne cn
  have pole {u : ℝ} (hu : u∈Icc (-1:ℝ) 1) (atPole : unitMeridian u=![0,u]) :
      |meridianLatitude G u|=1 := by
    have val : meridianNormProfile G u=(G ![0,u] 1)^2 := by simp [meridianNormProfile,atPole,axis]
    have pu := pos u hu
    rw [val] at pu
    have nz : G ![0,u] 1≠0 := by intro h; rw [h] at pu; norm_num at pu
    simp [meridianLatitude,val,atPole,Real.sqrt_sq_eq_abs,abs_div,nz]
  exact ⟨⟨_,_,pos a ha,fun u hu => ⟨lo hu,by rw [abs_of_pos (pos u hu)]; exact hi hu⟩⟩,
    (c 1).div cn.sqrt (fun u hu => (Real.sqrt_pos.mpr (pos u hu)).ne'),
    pole (by constructor <;> norm_num) (by norm_num [unitMeridian]),
    pole (by constructor <;> norm_num) (by norm_num [unitMeridian])⟩

/-- Positive interior angular derivative and continuity orient the two
absolute pole readings. No order of the physical axis map is assumed. -/
theorem angular_volume_orients_poles (y : ℝ → ℝ) (ct : ContinuousOn y (Icc (-1:ℝ) 1))
    (positive : ∀ u ∈ Ioo (-1:ℝ) 1,0<deriv y u) (s : |y (-1)|=1) (n : |y 1|=1) :
    y (-1)= -1 ∧ y 1=1 := by
  have mono := strictMonoOn_of_deriv_pos (convex_Icc (-1:ℝ) 1) ct
    (fun u hu => positive u (by rwa [interior_Icc] at hu))
  have ord := mono (show (-1:ℝ)∈Icc (-1:ℝ) 1 by constructor <;> norm_num)
    (show (1:ℝ)∈Icc (-1:ℝ) 1 by constructor <;> norm_num) (by norm_num : (-1:ℝ)<1)
  rcases le_total 0 (y (-1)) with hs|hs <;> rcases le_total 0 (y 1) with hn|hn
  all_goals first | rw [abs_of_nonneg hs] at s | rw [abs_of_nonpos hs] at s
  all_goals first | rw [abs_of_nonneg hn] at n | rw [abs_of_nonpos hn] at n
  all_goals constructor <;> linarith only [s,n,ord]

/-- For a continued centered meridian, the physical realizations of its
unit-arc readings determine the calibrated quadratic norm and latitude.
Compactness, axis preservation and the volume law give all boundary data. -/
theorem centered_physical_meridian_rigidity {d : V} (G : P → P) (κ : ℝ) (hk : 0<κ)
    (ct : ContinuousOn G {p | 0≤p 0}) (inj : InjOn G {p | 0≤p 0}) (center : G 0=0)
    (axis : ∀ z : ℝ,G ![0,z] 0=0)
    (marks : ∀ u ∈ Ioo (-1:ℝ) 1,Nonempty (PhysicalAngularMark d (meridianNormProfile G) (meridianLatitude G) κ u)) :
    ∃ α γ : ℝ,0<α ∧ (∀ u ∈ Ioo (-1:ℝ) 1,meridianNormProfile G u=α+γ*u^2) ∧
      (∀ u ∈ Icc (-1:ℝ) 1,meridianLatitude G u=u/(κ*α*Real.sqrt (α+γ*u^2))) ∧ (κ*α)^2*(α+γ)=1 := by
  obtain ⟨⟨m,B,hm,b⟩,cy,s,n⟩ := centered_meridian_boundary G ct inj center axis
  have positive (u : ℝ) (hu : u∈Ioo (-1:ℝ) 1) : 0<deriv (meridianLatitude G) u := by
    obtain ⟨dn,dy,pos,ht,⟨a⟩⟩ := physical_mark_produces_chart (marks u hu).some hu
    have v := (physical_angular_equations a hu ht pos dn (dy.differentiableAt (by norm_num))).2
    rw [v.deriv]
    exact one_div_pos.mpr (mul_pos hk (pow_pos (Real.sqrt_pos.mpr pos) 3))
  obtain ⟨south,north⟩ := angular_volume_orients_poles _ cy positive s n
  exact physical_meridian_profile_rigidity _ _ κ hk marks ⟨m,B,hm,fun u hu => b u (Ioo_subset_Icc_self hu)⟩ cy south north

/-- Every noncentral point of the closed half-plane has a positive
radius and a unit-semicircle representative, including points on the axis. -/
theorem unit_meridian_ray {p : P} (half : 0≤p 0) (ne : p≠0) :
    ∃ ρ : ℝ,0<ρ ∧ ∃ u ∈ Icc (-1:ℝ) 1,p=ρ • unitMeridian u := by
  let ρ := Real.sqrt ((p 0)^2+(p 1)^2)
  have pos : 0<(p 0)^2+(p 1)^2 := by
    by_contra! h
    apply ne
    have a : (p 0)^2=0 := by linarith only [h,sq_nonneg (p 0),sq_nonneg (p 1)]
    have b : (p 1)^2=0 := by linarith only [h,sq_nonneg (p 0),sq_nonneg (p 1)]
    ext i; fin_cases i
    exact sq_eq_zero_iff.mp a
    exact sq_eq_zero_iff.mp b
  have hr : 0<ρ := Real.sqrt_pos.mpr pos
  have sq : ρ^2=(p 0)^2+(p 1)^2 := Real.sq_sqrt pos.le
  have bound : |p 1|≤ρ := Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith only [sq_nonneg (p 0)])
  let u := p 1/ρ
  have hu : u∈Icc (-1:ℝ) 1 := by
    obtain ⟨a,b⟩ := abs_le.mp bound
    exact ⟨(le_div_iff₀ hr).mpr (by linarith),(div_le_iff₀ hr).mpr (by linarith)⟩
  have z : u*ρ=p 1 := div_mul_cancel₀ _ hr.ne'
  have ray : (ρ*unitMeridian u 0)^2=(p 0)^2 := by
    rw [mul_pow]
    linear_combination (norm := ring_nf) ρ^2*unit_square hu + sq - (u*ρ+p 1)*z
  refine ⟨ρ,hr,u,hu,?_⟩
  ext i; fin_cases i
  · change p 0=ρ*unitMeridian u 0
    exact ((sq_eq_sq₀ (mul_nonneg hr.le (show 0≤unitMeridian u 0 from Real.sqrt_nonneg _)) half).mp ray).symm
  · change p 1=ρ*u
    rw [mul_comm,z]

/-- A centered, positively homogeneous closed-half-plane quotient with
the given physical unit-section realizations has constant radial and
axial scales everywhere, including both boundary rays and the center. -/
theorem centered_homogeneous_meridian_scales {d : V} (G : P → P) (κ : ℝ) (hk : 0<κ)
    (ct : ContinuousOn G {p | 0≤p 0}) (inj : InjOn G {p | 0≤p 0}) (center : G 0=0)
    (half : MapsTo G {p | 0≤p 0} {p | 0≤p 0})
    (axis : ∀ z : ℝ,G ![0,z] 0=0)
    (hom : ∀ p : P,0≤p 0 → ∀ ρ : ℝ,0<ρ → G (ρ • p)=ρ • G p)
    (marks : ∀ u ∈ Ioo (-1:ℝ) 1,Nonempty (PhysicalAngularMark d (meridianNormProfile G) (meridianLatitude G) κ u)) :
    ∃ α : ℝ,0<α ∧ ∀ p : P,0≤p 0 → G p=![Real.sqrt α*p 0,p 1/(κ*α)] := by
  obtain ⟨α,γ,ha,n,y,cal⟩ := centered_physical_meridian_rigidity G κ hk ct inj center axis marks
  have path : Continuous unitMeridian := by
    apply continuous_pi; intro i; fin_cases i
    exact Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))
    exact continuous_id
  let A := fun p : P => (![Real.sqrt α*p 0,p 1/(κ*α)] : P)
  have ca : Continuous A := by
    apply continuous_pi; intro i; fin_cases i
    exact continuous_const.mul (continuous_apply 0)
    exact (continuous_apply 1).div_const _
  have inside (u : ℝ) : 0≤unitMeridian u 0 := Real.sqrt_nonneg _
  obtain ⟨⟨m,_,hm,lo⟩,_,_,_⟩ := centered_meridian_boundary G ct inj center axis
  have unit : EqOn (G ∘ unitMeridian) (A ∘ unitMeridian) (Ioo (-1:ℝ) 1) := by
    intro u hu
    have ic := Ioo_subset_Icc_self hu
    have norm := n u hu
    have pos := lt_of_lt_of_le hm (lo u ic).1
    have lat := y u ic
    unfold meridianLatitude at lat
    rw [norm] at lat
    have sc := homogeneous_quotient_scales α γ κ (unitMeridian u 0) u 1 (G (unitMeridian u) 0) (G (unitMeridian u) 1)
      ha hk (inside u) (half (inside u)) zero_lt_one (by simpa using (unit_square ic).symm)
      (by simpa only [div_one,←norm] using pos) (by simpa only [one_pow,one_mul,div_one] using norm)
      (by simpa only [div_one,one_mul] using lat) cal
    ext i; fin_cases i
    exact sc.2
    exact sc.1
  have cls := unit.of_subset_closure (ct.comp path.continuousOn (fun u _ => inside u)) (ca.comp path).continuousOn
    Ioo_subset_Icc_self (by rw [closure_Ioo (by norm_num : (-1:ℝ)≠1)])
  refine ⟨α,ha,?_⟩
  intro p hp
  by_cases h : p=0
  · subst p; rw [center]; ext i; fin_cases i <;> simp
  obtain ⟨ρ,hr,u,hu,rfl⟩ := unit_meridian_ray hp h
  have form : G (unitMeridian u)=A (unitMeridian u) := cls hu
  rw [hom _ (inside u) ρ hr,form]
  ext i; fin_cases i <;> simp [A] <;> ring

end
end Ericksen.Plane
