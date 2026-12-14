import Ericksen.CartesianMeridianJets

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Meridian

/-- A real analytic continuation of the three components of the placed
unit meridian propagates both the weighted trace and signed volume to
each interior label. No longitude branch or endpoint extension enters. -/
theorem continue_cartesian_arc_equations {d : V} {G : P → P} {k u : ℝ}
    (hu : u∈Ioo (-1:ℝ) 1) (m : RealizedMeridianMark d G k (unitMeridian u)) {X : ℝ → V}
    (an : ∀ i,AnalyticOnNhd ℝ (fun t => X t i) (Ioo (-1:ℝ) 1))
    (agree : X =ᶠ[𝓝 u] placed m.frame.chart ∘ cartesianMeridian) :
    ∀ t ∈ Ioo (-1:ℝ) 1,arcTrace k m.drift X t=(1-t^2)*(diagonal d).trace ∧ arcVolume k X t=1 := by
  have germ := physical_cartesian_arc_equations hu m agree
  have atTr : AnalyticOnNhd ℝ (arcTrace k m.drift X) (Ioo (-1:ℝ) 1) := by
    intro t ht
    change AnalyticAt ℝ (fun z => arcTrace k m.drift X z) t
    simp only [arcTrace,axis_rotation_field,dot,Fin.sum_univ_three,arcVelocity,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,cons_val_zero,cons_val_one,cons_val_two,head_cons,tail_cons,mul_zero,add_zero]
    repeat' first | exact analyticAt_const | exact analyticAt_id | exact (an _ t ht).deriv | exact an _ t ht
                  | apply AnalyticAt.sub | apply AnalyticAt.add | apply AnalyticAt.mul
  have atVol : AnalyticOnNhd ℝ (arcVolume k X) (Ioo (-1:ℝ) 1) := by
    intro t ht
    change AnalyticAt ℝ (fun z => arcVolume k X z) t
    simp only [arcVolume,axis_rotation_field,dot,crossProduct,Fin.sum_univ_three,arcVelocity,
      cons_val_zero,cons_val_one,cons_val_two,head_cons,tail_cons,mul_zero,zero_mul,sub_zero,zero_sub]
    repeat' first | exact analyticAt_const | exact (an _ t ht).deriv | exact an _ t ht
                  | apply AnalyticAt.sub | apply AnalyticAt.add | apply AnalyticAt.mul
  have a := atTr.eqOn_of_preconnected_of_eventuallyEq
    (g:=fun t : ℝ => (1-t^2)*(diagonal d).trace)
    (fun _ _ => (analyticAt_const.sub (analyticAt_id.pow 2)).mul analyticAt_const)
    isPreconnected_Ioo hu (germ.mono fun _ h => h.1)
  have b := atVol.eqOn_of_preconnected_of_eventuallyEq (g:=fun _ => (1:ℝ)) (fun _ _ => analyticAt_const)
    isPreconnected_Ioo hu (germ.mono fun _ h => h.2)
  exact fun _ ht => ⟨a ht,b ht⟩

private theorem dot_nonnegative (a : V) : 0≤dot a a := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
private theorem triple_bound (a b c : V) : (dot a (crossProduct b c))^2≤dot a a*(dot b b*dot c c) := by
  let v := crossProduct b c
  have cs : (dot a v)^2≤dot a a*dot v v := by
    simpa only [dot,sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a v
  have cv : dot v v=dot b b*dot c c-(dot b c)^2 := by
    change dotProduct (crossProduct b c) (crossProduct b c)=_
    rw [cross_dot_cross,dotProduct_comm c b,sq]; rfl
  rw [cv] at cs
  exact cs.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (dot_nonnegative a))

/-- A Cartesian meridian position and velocity satisfying the signed
volume and trace identities have uniformly bounded squared norm and
satisfy the axial radius estimate at the given latitude. -/
theorem meridian_jet_distortion (U D : V) {k η T t : ℝ} (ht : t∈Ioo (-1:ℝ) 1)
    (trace : let K := (axisRotation k).field U
             (1-t^2)*dot (U+η • K) (U+η • K)+dot K K+(1-t^2)^2*dot D D=(1-t^2)*T)
    (volume : dot U (crossProduct ((axisRotation k).field U) D)=1) :
    let N := dot U U
    0<N ∧ 1≤T^2*N ∧ N≤T ∧ k^2*((U 0)^2+(U 1)^2)≤T*(1-t^2) := by
  intro N
  let K := (axisRotation k).field (U)
  let w := 1-t^2
  have pw : 0<w := by dsimp [w]; nlinarith only [mul_pos (sub_pos.mpr ht.2) (show 0<1+t by linarith only [ht.1])]
  have split : dot (U+η • K) (U+η • K)=N+η^2*dot K K := by
    simp [N,K,axis_rotation_field,dot,Fin.sum_univ_three]; ring
  have kr : dot K K=k^2*((U 0)^2+(U 1)^2) := by
    simp [K,axis_rotation_field,dot,Fin.sum_univ_three]; ring
  change w*dot (U+η • K) (U+η • K)+dot K K+w^2*dot D D=w*T at trace
  rw [split] at trace
  have nN := dot_nonnegative (U)
  have nK := dot_nonnegative K
  have nD := dot_nonnegative D
  have drift : 0≤w*(η^2*dot K K) := mul_nonneg pw.le (mul_nonneg (sq_nonneg η) nK)
  have upperK : dot K K≤w*T := by nlinarith only [trace,drift,mul_nonneg pw.le nN,mul_nonneg (sq_nonneg w) nD]
  have upperD : w*dot D D≤T := (le_of_mul_le_mul_left (a:=w) (by nlinarith only [trace,drift,mul_nonneg pw.le nN,nK]) pw)
  have upperN : N≤T := le_of_mul_le_mul_left (a:=w) (by nlinarith only [trace,drift,nK,mul_nonneg (sq_nonneg w) nD]) pw
  have pT := nN.trans upperN
  have triple := triple_bound (U) K D
  change dot (U) (crossProduct K D)=1 at volume
  rw [volume,one_pow] at triple
  have bound : dot K K*dot D D≤T^2 := calc
    _ ≤ (w*T)*dot D D := mul_le_mul_of_nonneg_right upperK nD
    _ = T*(w*dot D D) := by ring
    _ ≤ T*T := mul_le_mul_of_nonneg_left upperD pT
    _ = T^2 := by ring
  have lower : 1≤N*T^2 := triple.trans (mul_le_mul_of_nonneg_left bound nN)
  refine ⟨?_,by rwa [mul_comm],upperN,?_⟩
  · by_contra! h; linarith only [lower,mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg T)]
  · rwa [←kr,mul_comm T]

/-- The signed determinant and weighted trace of one Cartesian section
give the uniform norm floor and the vanishing-rate upper bound for its
squared target radius, at each interior source latitude. -/
theorem cartesian_arc_distortion {X : ℝ → V} {k η T t : ℝ} (ht : t∈Ioo (-1:ℝ) 1)
    (trace : arcTrace k η X t=(1-t^2)*T) (volume : arcVolume k X t=1) :
    let N := dot (X t) (X t)
    0<N ∧ 1≤T^2*N ∧ N≤T ∧ k^2*((X t 0)^2+(X t 1)^2)≤T*(1-t^2) := by
  exact meridian_jet_distortion (X t) (arcVelocity X t) ht trace volume

/-- The positive square root of a real analytic scalar is analytic on its positive locus. -/
theorem meridian_sqrt_analytic {N : ℝ → ℝ} {t : ℝ} (a : AnalyticAt ℝ N t) (p : 0<N t) :
    AnalyticAt ℝ (fun x => Real.sqrt (N x)) t := by
  have e : AnalyticAt ℝ (fun x => Real.exp (Real.log (N x)*(1/2))) t :=
    analyticAt_rexp.comp (((analyticAt_log p).comp a).mul analyticAt_const)
  apply e.congr
  filter_upwards [a.continuousAt.eventually (lt_mem_nhds p)] with x hx
  rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hx]

/-- Analytic continuation of just the three Cartesian coordinates along
the open unit meridian calibrates the original meridian germ. No marks
away from the base and no endpoint observations are required. -/
theorem analytic_cartesian_arc_calibration {d : V} {G : P → P} {k u : ℝ}
    (hu : u∈Ioo (-1:ℝ) 1) (hk : 0<k) (m : RealizedMeridianMark d G k (unitMeridian u))
    {X : ℝ → V} (an : ∀ i,AnalyticOnNhd ℝ (fun t => X t i) (Ioo (-1:ℝ) 1))
    (agree : X =ᶠ[𝓝 u] placed m.frame.chart ∘ cartesianMeridian) :
    ∃ α : ℝ,0<α ∧ ∀ᶠ q in 𝓝 (unitMeridian u),G q=![Real.sqrt α*q 0,q 1/(k*α)] := by
  let N := fun t => dot (X t) (X t)
  let y := fun t => X t 2/Real.sqrt (N t)
  have laws := continue_cartesian_arc_equations hu m an agree
  have geom t ht := cartesian_arc_distortion ht (laws t ht).1 (laws t ht).2
  have anN : AnalyticOnNhd ℝ N (Ioo (-1:ℝ) 1) := by
    intro t ht
    simp only [N,dot,Fin.sum_univ_three]
    exact (((an 0 t ht).mul (an 0 t ht)).add ((an 1 t ht).mul (an 1 t ht))).add ((an 2 t ht).mul (an 2 t ht))
  have cy : AnalyticOnNhd ℝ y (Ioo (-1:ℝ) 1) := fun t ht =>
    (an 2 t ht).div (meridian_sqrt_analytic (anN t ht) (geom t ht).1) (Real.sqrt_pos.mpr (geom t ht).1).ne'
  have ct : Continuous unitMeridian := by
    apply continuous_pi; intro i; fin_cases i
    exact Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))
    exact continuous_id
  have gg : ∀ᶠ t in 𝓝 u,G (unitMeridian t)=cylindricalReading (X t) := by
    filter_upwards [ct.continuousAt.eventually m.agreement,agree] with t h same
    exact same.symm ▸ h
  have ng : N =ᶠ[𝓝 u] meridianNormProfile G := by
    filter_upwards [gg] with t h
    simp [N,meridianNormProfile,h,cylindricalReading,dot,Fin.sum_univ_three,Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]; ring
  have yg : y =ᶠ[𝓝 u] meridianLatitude G := by
    filter_upwards [gg,ng] with t h norm
    unfold meridianLatitude; rw [←norm,h]; rfl
  have cl := closure_Ioo (by norm_num : (-1:ℝ)≠1)
  apply sparse_angular_calibration hu hk m ng yg anN cy (S:=Ioo (-1:ℝ) 1) (T:=(diagonal d).trace)
    (Subset.rfl) (cl ▸ (show (-1:ℝ)∈Icc (-1:ℝ) 1 by constructor <;> norm_num)) (cl ▸ (show (1:ℝ)∈Icc (-1:ℝ) 1 by constructor <;> norm_num))
  intro t ht
  obtain ⟨pn,lo,hi,radius⟩ := geom t ht
  have r2 : N t*(1-(y t)^2)=(X t 0)^2+(X t 1)^2 := by
    dsimp only [y]; rw [div_pow,Real.sq_sqrt pn.le]; field_simp [pn.ne']; simp only [N,dot,Fin.sum_univ_three]; ring
  refine ⟨lo,hi,nonneg_of_mul_nonneg_right (r2.symm ▸ add_nonneg (sq_nonneg _) (sq_nonneg _)) pn,?_⟩
  rwa [mul_assoc,r2]

/-- A physical rank-one patch has positive centered source radius by
its nonzero material rotation field and spin. -/
theorem rank_one_source_radius {d : V} {G : P → P} {k : ℝ} {p : P}
    (b : PhysicalSimilarityPatch d G k p) : 0<p 0 := by
  rw [←b.mark]
  change 0<Real.sqrt (dotProduct (b.sourceRotation.field _) (b.sourceRotation.field _))/
    Real.sqrt (dotProduct b.sourceRotation.spin b.sourceRotation.spin)
  have pos (v : V) (h : v≠0) : 0<dotProduct v v :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (fun e => h (dotProduct_self_eq_zero.mp e.symm))
  exact div_pos (Real.sqrt_pos.mpr (pos _ b.off)) (Real.sqrt_pos.mpr (pos _ b.spin))

/-- At the mark of any original positive simple-spectrum rank-one
patch, simultaneous dilation gives a unit representative whose actual
Cartesian section cannot extend real analytically across the open arc. -/
theorem original_rank_one_obstructs_cartesian_arc {d : V} (positive : ∀ i,0<d i) (inj : Function.Injective d)
    {G : P → P} {p : P} {k : ℝ} (b : PhysicalSimilarityPatch d G k p) :
    ∃ s : ℝ,0<s ∧ ∃ u ∈ Ioo (-1:ℝ) 1,s⁻¹ • p=unitMeridian u ∧
      ∃ n : RealizedMeridianMark d (dilationConjugate s G) k (unitMeridian u),
        ¬∃ X : ℝ → V,(∀ i,AnalyticOnNhd ℝ (fun t => X t i) (Ioo (-1:ℝ) 1)) ∧
          X =ᶠ[𝓝 u] placed n.frame.chart ∘ cartesianMeridian := by
  obtain ⟨hk,⟨m⟩⟩ := physical_similarity_patch_realizes positive inj b
  obtain ⟨s,hs,u,hu,eq,n,_,_⟩ := physical_unit_meridian_normalization (rank_one_source_radius b) m
  refine ⟨s,hs,u,hu,eq,n,?_⟩
  rintro ⟨X,an,agree⟩
  obtain ⟨α,ha,h⟩ := analytic_cartesian_arc_calibration hu hk n an agree
  rw [←eq] at h
  exact no_calibrated_rank_one_patch positive inj b (Real.sqrt_pos.mpr ha)
    (unscale_meridian_germ (a:=Real.sqrt α) (b:=1/(k*α)) hs.ne' G p (by simpa [div_eq_mul_inv,mul_comm] using h))

end
end Ericksen.Plane
