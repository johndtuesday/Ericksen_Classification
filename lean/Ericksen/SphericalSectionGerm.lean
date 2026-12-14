import Ericksen.HomogeneousPhysicalQuotient

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Frame Phase Cartesian Matrix

private abbrev pr (i : Fin 3) := (ContinuousLinearMap.proj i : V →L[ℝ] ℝ)

theorem angular_section_smooth : ContDiff ℝ 2 angularSection := by
  apply contDiff_pi.mpr; intro i; fin_cases i
  exact contDiff_const
  exact contDiff_const
  exact contDiff_id

/-- On a neighborhood of the unit section, a scalar whose first two
Cartesian parameter derivatives vanish is determined by its values on
that section. The comparison takes place within a single convex ball. -/
theorem angular_section_descends (g : V → ℝ) {u : ℝ}
    (flat : ∀ᶠ p in 𝓝 (angularSection u),DifferentiableAt ℝ g p ∧
      fderiv ℝ g p (basisVector 0)=0 ∧ fderiv ℝ g p (basisVector 1)=0) :
    g =ᶠ[𝓝 (angularSection u)] fun p => g (angularSection (p 2)) := by
  let q := angularSection u
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp flat
  have near := Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (x:=q) hr)
  have map : ContinuousAt (fun z : V => angularSection (z 2)) q :=
    angular_section_smooth.continuous.continuousAt.comp (f:=fun z : V => z 2) (pr 2).continuous.continuousAt
  filter_upwards [near,map.eventually (show Metric.ball q r∈𝓝 (angularSection (q 2)) from near)] with p hp hs
  let a := angularSection (p 2)
  let path := AffineMap.lineMap (k:=ℝ) a p
  have h (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt (g ∘ path) 0 t := by
    obtain ⟨dg,h0,h1⟩ := sub ((convex_ball q r).lineMap_mem hs hp ht)
    have der := dg.hasFDerivAt.comp_hasDerivAt t (AffineMap.hasDerivAt_lineMap (a:=a) (b:=p) (x:=t))
    have v : p-a=(p 0-1) • basisVector 0+p 1 • basisVector 1 := by
      ext i; fin_cases i <;> simp [a,angularSection,basisVector]
    simpa only [v,map_add,map_smul,h0,h1,smul_zero,add_zero] using der
  have eq := (convex_Icc (0:ℝ) 1).is_const_of_fderivWithin_eq_zero (𝕜:=ℝ)
    (fun t ht => (h t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [fderivWithin_eq_fderiv (uniqueDiffOn_Icc (by norm_num : (0:ℝ)<1) t ht)
      (h t ht).differentiableAt,(h t ht).hasFDerivAt.fderiv]; ext; simp)
    (x:=1) (y:=0) (by constructor <;> norm_num) (by constructor <;> norm_num)
  simpa [path,Function.comp_def] using eq

/-- Radial and axial components of a spherical parameter map descend
to angular profiles when its Euler and longitude columns have the
respective homothety and rotation components. -/
theorem spherical_parameter_profiles (F : V → V) {u : ℝ} (κ β : ℝ)
    (sm : ContDiffAt ℝ 2 F (angularSection u)) (pos : 0<F (angularSection u) 0)
    (radial : ∀ᶠ p in 𝓝 (angularSection u), fderiv ℝ F p (p 0 • basisVector 0)=
      F p 0 • basisVector 0+β • basisVector 1)
    (angular : ∀ᶠ p in 𝓝 (angularSection u), fderiv ℝ F p (basisVector 1)=κ • basisVector 1) :
    ∃ (N y : ℝ → ℝ) (φ : V → ℝ), ContDiffAt ℝ 2 N u ∧ ContDiffAt ℝ 2 y u ∧
      DifferentiableAt ℝ φ (angularSection u) ∧ 0<N u ∧ y u=F (angularSection u) 2 ∧
      F =ᶠ[𝓝 (angularSection u)] angularTransfer N y φ := by
  let q := angularSection u
  let g := fun p : V => F p 0*(p 0)⁻¹
  let y := fun u => F (angularSection u) 2
  let R := fun u => F (angularSection u) 0
  have rho : ∀ᶠ p in 𝓝 q,0<p 0 := (pr 0).continuous.continuousAt.eventually (lt_mem_nhds (show 0<(pr 0) q from zero_lt_one))
  have df := (sm.eventually (by norm_num)).mono fun p h => h.differentiableAt (by norm_num)
  have both : ∀ᶠ p in 𝓝 q,(DifferentiableAt ℝ g p ∧ fderiv ℝ g p (basisVector 0)=0 ∧ fderiv ℝ g p (basisVector 1)=0) ∧
      (DifferentiableAt ℝ (fun z => F z 2) p ∧ fderiv ℝ (fun z => F z 2) p (basisVector 0)=0 ∧ fderiv ℝ (fun z => F z 2) p (basisVector 1)=0) := by
    filter_upwards [rho,df,radial,angular] with p hp ds hr ha
    have row (i : Fin 3) := (pr i).hasFDerivAt.comp p ds.hasFDerivAt
    have iv := (hasDerivAt_inv hp.ne').comp_hasFDerivAt p ((pr 0).hasFDerivAt (x:=p))
    have dg := (row 0).mul iv
    simp only [Function.comp_def,pr,ContinuousLinearMap.proj_apply] at dg
    have dr (i : Fin 3) := congrFun hr i
    have da (i : Fin 3) := congrFun ha i
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,Pi.add_apply] at dr
    simp only [Pi.smul_apply,smul_eq_mul] at da
    refine ⟨⟨dg.differentiableAt,?_,?_⟩,⟨(row 2).differentiableAt,?_,?_⟩⟩
    · change fderiv ℝ (fun x : V => F x 0*(x 0)⁻¹) p _=0
      rw [dg.fderiv]
      have h := dr 0
      simp [pr,basisVector] at h ⊢
      field_simp [hp.ne']
      linear_combination (norm := ring_nf) (p 0)*h
    · change fderiv ℝ (fun x : V => F x 0*(x 0)⁻¹) p _=0
      rw [dg.fderiv]
      simp [pr,basisVector,ContinuousLinearMap.comp_apply,da]
    · change fderiv ℝ (pr 2 ∘ F) p _=0
      rw [(row 2).fderiv]
      have h := dr 2
      simp [pr,basisVector] at h ⊢
      exact h.resolve_left hp.ne'
    · change fderiv ℝ (pr 2 ∘ F) p _=0
      rw [(row 2).fderiv]; simpa [pr,basisVector] using da 2
  have a := angular_section_descends g (both.mono fun p h => h.1)
  have b := angular_section_descends (fun z => F z 2) (both.mono fun p h => h.2)
  have c (i : Fin 3) : ContDiffAt ℝ 2 (fun z => F z i) q := (pr i).contDiff.contDiffAt.comp q sm
  have r : ContDiffAt ℝ 2 R u := (c 0).comp (g:=fun z : V => F z 0) u angular_section_smooth.contDiffAt
  have yy : ContDiffAt ℝ 2 y u := (c 2).comp (g:=fun z : V => F z 2) u angular_section_smooth.contDiffAt
  refine ⟨fun t => R t^2,y,fun p => F p 1,r.pow 2,yy,(c 1).differentiableAt (by norm_num),sq_pos_of_pos pos,rfl,?_⟩
  have pt := (r.continuousAt.comp (f:=fun p : V => p 2) ((pr 2).continuous.continuousAt (x:=q))).eventually (lt_mem_nhds pos)
  filter_upwards [a,b,rho,pt] with p hR hy hp hpos
  change F p 0*(p 0)⁻¹=R (p 2)*1⁻¹ at hR
  simp only [inv_one,mul_one,←div_eq_mul_inv] at hR
  change 0<R (p 2) at hpos
  ext i; fin_cases i
  · change F p 0=p 0*Real.sqrt (R (p 2)^2)
    rw [Real.sqrt_sq hpos.le,mul_comm]; exact (div_eq_iff hp.ne').mp hR
  · rfl
  · exact hy

end
end Ericksen.Plane
