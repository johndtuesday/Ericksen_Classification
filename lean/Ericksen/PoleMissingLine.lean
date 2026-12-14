import Ericksen.PoleCylinderPolynomial

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Every point away from the missing vertical axis lies in a facing half-plane,
so the cover admits a continuous local section at that point. -/
theorem pole_off_axis_section (x : V) (off : ¬(x 0=0 ∧ x 1=0)) :
    ∃ P : V→V,ContinuousAt P x ∧ ∀ᶠ y in 𝓝 x,tubeLogPosition (P y)=y := by
  have facing : ∃ t : ℝ,0<x 0*Real.cos t+x 1*Real.sin t:=by
    rcases lt_trichotomy (x 0) 0 with a|a|a
    · exact ⟨Real.pi,by simpa using a⟩
    · rcases lt_or_gt_of_ne (show x 1≠0 from fun b=>off ⟨a,b⟩) with b|b
      · exact ⟨-(Real.pi/2),by simpa using b⟩
      · exact ⟨Real.pi/2,by simpa using b⟩
    · exact ⟨0,by simpa using a⟩
  obtain ⟨t,ht⟩:=facing
  refine ⟨polarBallLabel t,(polar_ball_label_regular t x ht).1,?_⟩
  have ct : Continuous (fun x : V=>x 0*Real.cos t+x 1*Real.sin t):=by fun_prop
  filter_upwards [ct.continuousAt.eventually (Ioi_mem_nhds ht)] with y hy
  exact (polar_ball_label_regular t y hy).2

/-- If a polynomially continued rotating block has a center point inside the
covered domain, approach it along two radii on the same local sheet. Continuity
forces the symmetric horizontal block to be scalar. -/
theorem pole_covered_axis_isotropic (g : Motion) (M : Mat) (sym : M 1 0=M 0 1)
    (L : V→(Fin 3→V)) (ct : Continuous L) (h : ℝ)
    (off : ¬(g.act (cyl 0 0 h) 0=0 ∧ g.act (cyl 0 0 h) 1=0))
    (identity : ∀ y i,let z:=g.undo (tubeLogPosition y)
      (z 0^2+z 1^2)*poleBlockEntry g (L y) i=poleBlockNumerator M (z 0) (z 1) i) :
    M 0 0=M 1 1 ∧ M 0 1=0 := by
  let o:=g.act (cyl 0 0 h)
  obtain ⟨P,cp,right⟩:=pole_off_axis_section o off
  have read (θ : ℝ) (i : Fin 2) : poleBlockEntry g (L (P o)) i=poleBlockEntry g (BlockStress.conjugate (posedPolarFrame g θ) M) i:=by
    let path:=fun r=>g.act (cyl r θ h)
    have at0 : path 0=o:=by simp [o,path,cyl]
    have cv : Tendsto path (𝓝 (0:ℝ)) (𝓝 o):=at0 ▸ ((g.act_deriv _).continuousAt.comp (cylindrical_path_rates 0 θ h).1.continuousAt).tendsto
    have cE : Continuous (fun A : Fin 3→V=>poleBlockEntry g A i):=by
      unfold poleBlockEntry; simp only [Matrix.mul_apply];fun_prop
    have lim:=cE.continuousAt.tendsto.comp (ct.continuousAt.tendsto.comp (cp.tendsto.comp cv))
    have agree : ∀ᶠ r in 𝓝[>] (0:ℝ),poleBlockEntry g (L (P (path r))) i=
        poleBlockEntry g (BlockStress.conjugate (posedPolarFrame g θ) M) i:=by
      filter_upwards [self_mem_nhdsWithin,(cv.mono_left nhdsWithin_le_nhds).eventually right] with r pr hit
      have val:=identity (P (path r)) i
      dsimp only at val;rw [hit,show g.undo (path r)=cyl r θ h from g.undo_act _] at val
      have form:=pole_block_polynomial g M r θ i
      have nz : (r*Real.cos θ)^2+(r*Real.sin θ)^2≠0:=by
        have eq : (r*Real.cos θ)^2+(r*Real.sin θ)^2=r^2:=by nlinarith [congrArg (fun z : ℝ=>r^2*z) (Real.sin_sq_add_cos_sq θ)]
        exact eq ▸ pow_ne_zero _ (ne_of_gt pr)
      exact mul_left_cancel₀ nz (val.trans form.symm)
    exact tendsto_nhds_unique (lim.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' (agree.mono fun _ e=>e.symm))
  exact pole_block_quarter_entries g M sym (fun i=>(read 0 i).symm.trans (read _ i))

/-- Analytic uniqueness propagates the two cleared identities from one local
physical spiral chart to all lifted labels. Every point on its posed axis must
lie on the missing line. No descent of the tensor around that line is required. -/
theorem pole_spiral_axis_contained (g : Motion) (M : Mat) (sym : M 1 0=M 0 1)
    (anis : ¬(M 0 0=M 1 1 ∧ M 0 1=0)) (L : V→(Fin 3→V)) (an : AnalyticOnNhd ℝ L univ)
    (x : V) (germ : ∀ᶠ y in 𝓝 x,∀ i,let z:=g.undo (tubeLogPosition y)
      (z 0^2+z 1^2)*poleBlockEntry g (L y) i=poleBlockNumerator M (z 0) (z 1) i) :
    ∀ h : ℝ,g.act (cyl 0 0 h) 0=0 ∧ g.act (cyl 0 0 h) 1=0 := by
  intro h;by_contra off
  apply anis (pole_covered_axis_isotropic g M sym L (continuous_iff_continuousAt.mpr fun y=>(an y trivial).continuousAt) h off ?_)
  intro y i
  apply sub_eq_zero.mp
  exact (show AnalyticOnNhd ℝ _ univ from fun z _=>pole_block_residual_analytic g M L an i z).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const isPreconnected_univ (show x∈univ from trivial) (germ.mono fun z hz=>sub_eq_zero.mpr (hz i)) (show y∈univ from trivial)

/-- A rigidly posed straight axis contained in the missing vertical line fills
that line at every height. The orientation may be reversed. -/
theorem pole_spiral_axis_range (g : Motion) (inside : ∀ h : ℝ,g.act (cyl 0 0 h) 0=0 ∧ g.act (cyl 0 0 h) 1=0) :
    Set.range (fun h=>g.act (cyl 0 0 h))={x : V | x 0=0 ∧ x 1=0} := by
  have coord (s : ℝ) (j : Fin 3) : g.act (cyl 0 0 s) j=g.Q j 2*s+g.offset j:=by simp [Motion.act,cyl,mulVec,dotProduct,Fin.sum_univ_three]
  have col0:= (inside 0).1;have col1:=(inside 0).2
  rw [coord] at col0 col1;simp only [mul_zero,zero_add] at col0 col1
  have b0:=(inside 1).1;have b1:=(inside 1).2
  rw [coord,col0,mul_one,add_zero] at b0
  rw [coord,col1,mul_one,add_zero] at b1
  have nz : g.Q 2 2≠0:=by
    have h:=congrArg (fun m : Mat=>m 2 2) g.orthogonal
    simp [Matrix.mul_apply,Fin.sum_univ_three,b0,b1] at h
    intro eq;simp [eq] at h
  ext y;constructor
  · rintro ⟨s,rfl⟩;exact inside s
  · intro hy
    let s:=(y 2-g.offset 2)/g.Q 2 2
    refine ⟨s,?_⟩
    ext j;fin_cases j
    · exact (inside s).1.trans hy.1.symm
    · exact (inside s).2.trans hy.2.symm
    · change g.act (cyl 0 0 s) 2=y 2
      rw [coord];dsimp only [s];field_simp

end
end Ericksen.Plane.Dilation
