import Ericksen.AnalyticAngularContinuation

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Phase Frame Matrix Meridian

private theorem arc_nonneg {t : ℝ} (h : t∈Ioo (-1:ℝ) 1) : 0≤1-t^2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr h.2.le) (show 0≤1+t by linarith only [h.1])]

/-- With calibrated norm and latitude, the spherical transfer has the
two cylindrical scale factors for every longitude and positive radius. -/
theorem calibrated_spherical_reading {α γ k : ℝ} (ha : 0<α) (hk : 0<k) (cal : (k*α)^2*(α+γ)=1)
    {N y : ℝ → ℝ} {q : V} (φ : V → ℝ) (hr : 0<q 0) (ht : q 2∈Ioo (-1:ℝ) 1)
    (hy : y (q 2)∈Ioo (-1:ℝ) 1) (pos : 0<N (q 2)) (norm : N (q 2)=α+γ*(q 2)^2)
    (lat : y (q 2)=q 2/(k*α*Real.sqrt (α+γ*(q 2)^2))) :
    let x := cylindricalReading (angularSphere q)
    cylindricalReading (angularSphere (angularTransfer N y φ q))=![Real.sqrt α*x 0,x 1/(k*α)] := by
  let t := q 2
  let n := Real.sqrt (N t)
  let v := y t
  have hn : 0<n := Real.sqrt_pos.mpr pos
  have ns : n^2=N t := Real.sq_sqrt pos.le
  have ss := Real.sq_sqrt (arc_nonneg ht)
  have sv := Real.sq_sqrt (arc_nonneg hy)
  have polar : (n*Real.sqrt (1-v^2))^2+(n*v)^2=1^2*(α+γ*(t/1)^2) := by
    simp only [mul_pow,one_pow,one_mul,div_one]; rw [show Real.sqrt (1-v^2)^2=1-v^2 from sv,←norm]; linear_combination ns
  have rel : N t=α+γ*t^2 := norm
  have angular : (n*v)/(1*Real.sqrt (α+γ*(t/1)^2))=(t/1)/(k*α*Real.sqrt (α+γ*(t/1)^2)) := by
    simp only [div_one,one_mul,←rel]; change n*v/n=t/(k*α*n)
    rw [mul_div_cancel_left₀ v hn.ne']; simpa only [n,rel,t,v,norm] using lat
  obtain ⟨Z,R⟩ := homogeneous_quotient_scales α γ k (Real.sqrt (1-t^2)) t 1 (n*Real.sqrt (1-v^2)) (n*v)
    ha hk (Real.sqrt_nonneg _) (mul_nonneg hn.le (Real.sqrt_nonneg _)) one_pos
    (by dsimp [t]; linear_combination -ss) (by simpa only [div_one,←rel] using pos) polar angular cal
  have rd {w : V} (h : 0≤w 0) : cylindricalReading (angularSphere w)=![w 0*Real.sqrt (1-(w 2)^2),w 0*w 2] := by
    let z : V := ![w 0*Real.sqrt (1-(w 2)^2),w 1,w 0*w 2]
    have rd := cylindrical_source_reading (q:=z) (mul_nonneg h (Real.sqrt_nonneg _))
    exact rd.trans (by ext i; fin_cases i <;> rfl)
  dsimp only
  rw [rd hr.le,rd (w:=angularTransfer N y φ q) (mul_nonneg hr.le hn.le)]
  ext i; fin_cases i
  · change q 0*n*Real.sqrt (1-v^2)=Real.sqrt α*(q 0*Real.sqrt (1-t^2))
    linear_combination q 0*R
  · change q 0*n*v=q 0*t/(k*α)
    linear_combination q 0*Z

/-- The two scalar extensions of a single physical unit-meridian germ,
with uniform norm bounds and unit absolute pole readings, calibrate the
radius and height on an open neighborhood in the original meridian. -/
theorem scalar_arc_calibrates_meridian {d : V} {G : P → P} {k u : ℝ}
    (hu : u∈Ioo (-1:ℝ) 1) (hk : 0<k) (m : RealizedMeridianMark d G k (unitMeridian u))
    (N y : ℝ → ℝ) (nGerm : N =ᶠ[𝓝 u] meridianNormProfile G) (yGerm : y =ᶠ[𝓝 u] meridianLatitude G)
    (an : AnalyticOnNhd ℝ N (Ioo (-1:ℝ) 1)) (ay : AnalyticOnNhd ℝ y (Ioo (-1:ℝ) 1))
    (bounds : ∃ A B : ℝ,0<A ∧ ∀ t ∈ Ioo (-1:ℝ) 1,A≤N t ∧ |N t|≤B)
    (ct : ContinuousOn y (Icc (-1:ℝ) 1)) (south : |y (-1)|=1) (north : |y 1|=1) :
    ∃ α : ℝ,0<α ∧ ∀ᶠ z in 𝓝 (unitMeridian u),G z=![Real.sqrt α*z 0,z 1/(k*α)] := by
  obtain ⟨α,γ,ha,n,yEq,cal⟩ := one_mark_analytic_angular_rigidity hu hk m N y nGerm yGerm an ay bounds ct south north
  obtain ⟨v,hr,hv,val⟩ := off_axis_spherical_parameters _ m.offAxis
  let F := placed m.frame.chart
  have base : angularSphere (angularSection u)=meridianEmbedding (unitMeridian u) := by
    ext i; fin_cases i <;> simp [angularSphere,angularSection,meridianEmbedding,unitMeridian,cyl]
  -- Build the spherical chart using this very frame, so that its placement
  -- can be restricted back to the original meridian section.
  have sm : ContDiffAt ℝ 2 F (angularSphere (angularSection u)) := by
    rw [base,←m.mark]; exact (m.frame.chart.smooth.contDiffAt (m.frame.chart.openSource.mem_nhds m.frame.chart.hasBase)).of_le (by decide)
  have rot := m.rotation; have dil := m.dilation
  rw [m.mark,←base] at rot dil
  obtain ⟨M,L,φ,cm,cl,_,pm,zv,agree⟩ := local_spherical_quotient_from_motions F u k m.drift v hu hr hv (base.symm ▸ val) sm rot dil
  have lat0 : L u∈Ioo (-1:ℝ) 1 := zv.symm ▸ hv
  have sectionEq : ∀ᶠ t in 𝓝 u,N t=M t ∧ y t=L t := by
    have path : Continuous unitMeridian := by
      apply continuous_pi; intro i; fin_cases i
      exact Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))
      exact continuous_id
    filter_upwards [angular_section_smooth.continuous.continuousAt.eventually agree,path.continuousAt.eventually m.agreement,
      nGerm,yGerm,cm.continuousAt.eventually (lt_mem_nhds pm),cl.continuousAt.eventually (isOpen_Ioo.mem_nhds lat0)] with t ag gg n0 y0 mp lpos
    have base' : angularSphere (angularSection t)=meridianEmbedding (unitMeridian t) := by
      ext i; fin_cases i <;> simp [angularSphere,angularSection,meridianEmbedding,unitMeridian,cyl]
    have tgt := angular_sphere_readings (q:=angularTransfer M L φ (angularSection t)) (show 0<1*Real.sqrt (M t) by positivity) lpos
    change F (angularSphere (angularSection t))=angularSphere _ at ag
    rw [base'] at ag
    change G (unitMeridian t)=cylindricalReading (F (meridianEmbedding (unitMeridian t))) at gg
    let w := F (meridianEmbedding (unitMeridian t))
    have nr : normRadius w=Real.sqrt (M t) := by simpa only [w,ag,angularTransfer,angularSection,cons_val_zero,one_mul] using tgt.1
    have latw : axialCosine w=L t := by rw [show w=angularSphere _ from ag]; exact tgt.2
    have nr2 : meridianNormProfile G t=M t := by
      rw [meridianNormProfile,gg]
      change Real.sqrt ((w 0)^2+(w 1)^2)^2+(w 2)^2=M t
      rw [Real.sq_sqrt (by positivity)]
      have e := congrArg (fun z : ℝ => z^2) nr
      simp only [normRadius,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _),Real.sq_sqrt mp.le,dot,Fin.sum_univ_three] at e
      rw [Real.sq_sqrt (by nlinarith only [sq_nonneg (w 0),sq_nonneg (w 1),sq_nonneg (w 2)])] at e
      linear_combination e
    refine ⟨n0.trans nr2,?_⟩
    rw [y0,meridianLatitude,nr2,gg]; change w 2/Real.sqrt (M t)=L t
    rwa [←nr]
  let A := fun z : P => (![Real.sqrt α*z 0,z 1/(k*α)]:P)
  have physical : cylindricalReading ∘ F =ᶠ[𝓝 (angularSphere (angularSection u))] A ∘ cylindricalReading := by
    rw [←angular_sphere_map_nhds (q:=angularSection u) one_pos hu]
    change ∀ᶠ q in 𝓝 (angularSection u),_
    have pr := continuousAt_apply (π:=fun _ : Fin 3 => ℝ) (x:=angularSection u) (i:=2)
    filter_upwards [agree,pr.eventually sectionEq,pr.eventually (isOpen_Ioo.mem_nhds hu),
      (continuousAt_apply (x:=angularSection u) (i:=0)).eventually (lt_mem_nhds (show 0<(angularSection u) 0 from one_pos)),
      pr.eventually (cm.continuousAt.eventually (lt_mem_nhds pm)),pr.eventually (cl.continuousAt.eventually (isOpen_Ioo.mem_nhds lat0))] with q ag eq ht qr mp lp
    change cylindricalReading (F (angularSphere q))=A (cylindricalReading (angularSphere q))
    rw [show F (angularSphere q)=_ from ag]
    exact calibrated_spherical_reading ha hk cal φ qr ht lp mp (eq.1.symm.trans (n _ ht)) (eq.2.symm.trans (yEq _ (Ioo_subset_Icc_self ht)))
  rw [base] at physical
  have rad : 0<unitMeridian u 0 := Real.sqrt_pos.mpr (by nlinarith only [mul_pos (sub_pos.mpr hu.2) (show 0<1+u by linarith only [hu.1])])
  refine ⟨α,ha,?_⟩
  filter_upwards [m.agreement,meridianEmbedding.continuous.continuousAt.eventually physical,
    (continuousAt_apply (x:=unitMeridian u) (i:=0)).eventually (lt_mem_nhds rad)] with z gg h pz
  change cylindricalReading (F (meridianEmbedding z))=A (cylindricalReading (meridianEmbedding z)) at h
  rw [←source_meridian_section z,cylindrical_source_reading pz.le] at h
  rw [source_meridian_section,radius_height_meridian] at h
  exact gg.trans h

/-- A single original rank-one patch at an interior unit-arc mark is
incompatible with bounded analytic extensions of its two scalar readings
and continuous latitude with unit absolute values at the two poles. -/
theorem analytic_scalar_arc_excludes_rank_one {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G : P → P} {k u : ℝ} (hu : u∈Ioo (-1:ℝ) 1) (B : PhysicalSimilarityPatch d G k (unitMeridian u))
    (N y : ℝ → ℝ) (nGerm : N =ᶠ[𝓝 u] meridianNormProfile G) (yGerm : y =ᶠ[𝓝 u] meridianLatitude G)
    (an : AnalyticOnNhd ℝ N (Ioo (-1:ℝ) 1)) (ay : AnalyticOnNhd ℝ y (Ioo (-1:ℝ) 1))
    (bounds : ∃ A M : ℝ,0<A ∧ ∀ t ∈ Ioo (-1:ℝ) 1,A≤N t ∧ |N t|≤M)
    (ct : ContinuousOn y (Icc (-1:ℝ) 1)) (south : |y (-1)|=1) (north : |y 1|=1) : False := by
  obtain ⟨hk,⟨m⟩⟩ := physical_similarity_patch_realizes pos inj B
  obtain ⟨α,ha,h⟩ := scalar_arc_calibrates_meridian hu hk m N y nGerm yGerm an ay bounds ct south north
  apply no_calibrated_rank_one_patch pos inj B (Real.sqrt_pos.mpr ha) (b:=1/(k*α))
  filter_upwards [h] with q eq
  simpa [div_eq_mul_inv,mul_comm] using eq

end
end Ericksen.Plane
