import Ericksen.ScrewHeightSection
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Phase Ericksen.Plane Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- Exact Cartesian return after one signed turn of the canonical screw,
starting at (R,0,0). The clock advances by 2π/w, including for negative spin. -/
theorem screw_clock_return {G : V → V} (an : ∀ z,AnalyticAt ℝ G z) (g : Generator 0)
    (vert : ∀ z,fderiv ℝ G z (basisVector 2)=g.field (G z)) {w τ R : ℝ} (ho : w≠0)
    (field : ∀ x,g.field x= ![-w*x 1,w*x 0,τ]) {e : V} (start : G e= ![R,0,0]) :
    let T:=2*Real.pi/w
    G (e+T • basisVector 2)= ![R,0,T*τ] := by
  let a (t : ℝ) : V:= ![R*Real.cos (w*t),R*Real.sin (w*t),t*τ]
  have reg : ContDiff ℝ 1 g.field:=((contDiff_const.smul contDiff_id).add g.rotation.contDiff).add contDiff_const
  have der (t : ℝ) : HasDerivAt a (g.field (a t)) t:=by
    rw [field];apply hasDerivAt_pi.mpr;intro i;fin_cases i
    · change HasDerivAt (fun t=>R*Real.cos (w*t)) (-w*(R*Real.sin (w*t))) t
      convert ((((hasDerivAt_id t).const_mul w).cos).const_mul R) using 1; simp; ring
    · change HasDerivAt (fun t=>R*Real.sin (w*t)) (w*(R*Real.cos (w*t))) t
      convert ((((hasDerivAt_id t).const_mul w).sin).const_mul R) using 1; simp; ring
    · simpa [a] using (hasDerivAt_id t).mul_const τ
  have eq (t : ℝ) : G (e+t • basisVector 2)=a t:=
    CylinderModes.connected_ode_agreement reg isOpen_univ isPreconnected_univ (s:=0) (mem_univ _)
      (f:=fun t=>G (e+t • basisVector 2)) (g:=a) (by simp [a,start])
      (fun t _=>(cover_line_orbit g G an vert e).2 t) (fun t _=>der t) (mem_univ t)
  intro T
  rw [eq]
  have ang : w*T=2*Real.pi:=by dsimp [T];field_simp
  simp [a,ang]

/-- Differential of the actual global inverse followed by the development
is the identity. The inverse inherited from continuation is differentiable everywhere. -/
theorem development_inverse_push {G : V → V} (an : ∀ z,AnalyticAt ℝ G z) (H : V ≃ₜ V)
    (matchG : (H : V → V)=G) (rank : ∀ z,Function.Bijective (fderiv ℝ G z)) (y v : V) :
    DifferentiableAt ℝ H.symm y ∧ fderiv ℝ G (H.symm y) (fderiv ℝ H.symm y v)=v := by
  let e:=(LinearEquiv.ofBijective (fderiv ℝ G (H.symm y)).toLinearMap (rank _)).toContinuousLinearEquiv
  have h : HasFDerivAt H (e : V →L[ℝ] V) (H.symm y):=matchG ▸ (an _).differentiableAt.hasFDerivAt
  have hi : HasFDerivAt H.symm (e.symm : V →L[ℝ] V) y:=H.toPartialHomeomorph.hasFDerivAt_symm (Set.mem_univ _) h
  exact ⟨hi.differentiableAt,by rw [hi.fderiv];exact e.apply_symm_apply v⟩

/-- The inverse of a target segment in a region where the development
expands by M moves its endpoints by at most the segment's Euclidean length divided by M. -/
theorem inverse_segment_displacement {G : V → V} (an : ∀ z,AnalyticAt ℝ G z) (H : V ≃ₜ V)
    (matchG : (H : V → V)=G) (rank : ∀ z,Function.Bijective (fderiv ℝ G z)) (x v : V) {M : ℝ} (hM : 0<M)
    (expands : ∀ t∈Icc (0:ℝ) 1,∀ u,M*dot u u≤dot (fderiv ℝ G (H.symm (x+t • v)) u) (fderiv ℝ G (H.symm (x+t • v)) u)) :
    ‖H.symm (x+v)-H.symm x‖≤Real.sqrt (dot v v/M) := by
  let u:=fun t : ℝ=>fderiv ℝ H.symm (x+t • v) v
  have h (t : ℝ) : HasDerivAt (fun t : ℝ=>H.symm (x+t • v)) (u t) t := by
    simpa only [one_smul] using ((development_inverse_push an H matchG rank _ v).1.hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const v).const_add x))
  have bd (t) (ht : t∈Icc (0:ℝ) 1) : ‖u t‖≤Real.sqrt (dot v v/M) := by
    have b:=expands t ht (u t)
    rw [(development_inverse_push an H matchG rank _ v).2] at b
    apply Real.le_sqrt_of_sq_le;apply (le_div_iff₀ hM).2
    exact (mul_le_mul_of_nonneg_right (sup_norm_sq_le_energy _) hM.le).trans ((mul_comm ..).le.trans b)
  simpa using norm_image_sub_le_of_norm_deriv_le_segment' (a:=(0:ℝ)) (b:=1)
    (fun t _=>(h t).hasDerivWithinAt) (fun t ht=>bd t (Ico_subset_Icc_self ht)) 1 (right_mem_Icc.mpr zero_le_one)
end
end Ericksen.OneTwist
