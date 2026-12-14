import Ericksen.ProperCurveFlowJets

namespace Ericksen.Plane.Dilation
noncomputable section
open private Ericksen.Plane.offset_jets from Ericksen.DevelopedLiftJets
open Set Filter Topology Metric Local Phase Frame Cartesian Matrix

/-- Each Cartesian curve at the mark of a transverse finite section lifts,
as a C² germ, to its two actual labels and proper homothety time. -/
theorem proper_curve_lift (s : OrbitSection) (D : Generator 1) (q : V) (cen : D.field q=0) (nd : s.scale≠0) (p : P) (smooth : ContDiffAt ℝ 2 s.position p)
    (den : (properOrbitReading D s p).density p≠0)
    (X : ℝ → V) (based : X 0=s.position p) (reg : ContDiffAt ℝ 2 X 0) :
    ∃ h : ℝ → V,h 0=sliceMap p ∧ ContDiffAt ℝ 2 h 0 ∧ (properSectionFlow s D q) ∘ h =ᶠ[𝓝 0] X := by
  let z:=sliceMap p
  have sr : ContDiffAt ℝ 2 (properSectionFlow s D q) z:=proper_flow_regular s D q z 2 (by simpa only [z,labels_slice] using smooth)
  have det : (jac (properSectionFlow s D q) z).det≠0:=by
    rw [←chartJac_eq (sr.differentiableAt (by norm_num)),proper_flow_basis s D q p cen nd (smooth.of_le (by decide)),axes_det]
    exact den
  obtain ⟨e,co,mem,inv⟩:=regular_parameters sr det
  have b : X 0=e z:=by rw [co,proper_flow_slice s D q p nd,based]
  have back : e.symm (X 0)=z:=b ▸ e.left_inv mem
  have loc:=reg.continuousAt.tendsto.eventually (e.open_target.mem_nhds (b.symm ▸ e.map_source mem))
  have f : ContDiffAt ℝ 2 e.symm (X 0):=by rwa [based,←proper_flow_slice s D q p nd]
  exact ⟨e.symm ∘ X,back,f.comp 0 reg,loc.mono fun t ht => co ▸ e.right_inv ht⟩

/-- Every late target section admits a based C² proper-time lift for each
regular based Cartesian curve, using the actual density floor. -/
theorem proper_target_lifts {d box g s t} {Q : AnalyticTranslationTangent (d:=d) box g s t}
    {c} (m : AlignedCylinder c Q.u Q.v) (B : SliceDisk Q m.toMarkedCylinder) (D : Generator 1) (q : V)
    (cen : D.field q=0) (nz : ∀ n,brackets (g n).state≠0)
    (small : Tendsto (fun n=>(g (Q.index n)).scale) atTop (𝓝 0))
    (cv : Tendsto (fun n=>D.field (g (Q.index n)).point) atTop (𝓝 Q.v)) :
    ∀ᶠ n in atTop,∀ X : ℝ → V,X 0=0 → ContDiffAt ℝ 2 X 0 →
      ∃ h : ℝ → V,h 0=sliceMap m.label ∧ ContDiffAt ℝ 2 h 0 ∧
        properSectionFlow (targetOrbitSlice Q m.toMarkedCylinder n) D q ∘ h =ᶠ[𝓝 0] X := by
  let dev:=targetSectionDevelopment m B 0 0
  have mn : m.M≠0:=by intro e;have v:=m.volume;rw [e,mul_zero,zero_mul] at v;norm_num at v
  have pv : 0<dot Q.v Q.v:=lt_of_le_of_ne (Finset.sum_nonneg fun _ _=>mul_self_nonneg _) (fun eq=>Q.spatial_nonzero (dotProduct_self_eq_zero.mp eq.symm))
  obtain ⟨δ,pδ,den⟩:=proper_density_floor dev D cv small pv mn
  have mark : m.label∈ball m.label B.radius:=mem_ball_self B.positive
  filter_upwards [den] with n hn X x0 reg
  exact proper_curve_lift _ D q cen (inv_ne_zero (norm_ne_zero_iff.mpr (nz _))) _ ((B.jets 2).2.regular n _ mark)
    (abs_pos.mp (pδ.trans_le (hn _ mark))) X (x0.trans (dev.based n).symm) reg

/-- The derivative limits of any actual finite target chart lifts of based
Cartesian curves with non-orbit-parallel limiting velocity and zero limiting
acceleration pass to the developed F5 plane, on the same subsequence for a unit-rate proper flow. -/
theorem proper_developed_lift_jets {d box g s t} {q : AnalyticTranslationTangent (d:=d) box g s t}
    {c} (m : AlignedCylinder c q.u q.v) (D : SliceDisk q m.toMarkedCylinder)
    (φ : ℕ → ℕ) (mono : StrictMono φ)
    (Z : Generator 1) (o : V) (cen : Z.field o=0) (nz : ∀ n,brackets (g n).state≠0)
    (endVelocity : Tendsto (fun n=>Z.field (g (q.index n)).point) atTop (𝓝 q.v))
    (shrinks : Tendsto (fun n=>(g (q.index n)).scale) atTop (𝓝 0))
    (X h : ℕ → ℝ → V) (v : V)
    (based : ∀ n,X n 0=0 ∧ h n 0=sliceMap m.label)
    (reg : ∀ᶠ n in atTop,ContDiffAt ℝ 2 (h n) 0)
    (matchX : ∀ᶠ n in atTop,properSectionFlow (targetOrbitSlice q m.toMarkedCylinder (φ n)) Z o ∘ h n =ᶠ[𝓝 0] X n)
    (trans : ∀ a : ℝ,v≠a • q.v) (vel : Tendsto (fun n => deriv (X n) 0) atTop (𝓝 v))
    (acc : Tendsto (fun n => deriv (deriv (X n)) 0) atTop (𝓝 0)) :
    let G:=fun n => planar m.M m.K ∘ orbitProjection ∘ h n
    ∃ w : P,w≠0 ∧ Tendsto (fun n => deriv (G n) 0) atTop (𝓝 w) ∧
      Tendsto (fun n => deriv (deriv (G n)) 0) atTop (𝓝 0) := by
  let dev:=targetSectionDevelopment m D 0 0
  let E:=dev.plane
  let N:=axisForm q.v
  let B : V →L[ℝ] P:=ContinuousLinearMap.pi (fun i => dev.factor⁻¹ • axisForm (E (basisVector i)))
  have normal z : N (E z)=0:=(axisForm_apply _ _).trans (dev.normal z)
  have left z : B (E z)=z:=by
    funext i
    change dev.factor⁻¹ * axisForm (E (basisVector i)) (E z)=_
    rw [axisForm_apply,dev.inner,←mul_assoc,inv_mul_cancel₀ dev.positive.ne',one_mul]
    fin_cases i <;> simp [basisVector]
  have yn : N q.v≠0:=by rw [show N q.v=_ from axisForm_apply q.v q.v]; exact fun he => q.spatial_nonzero (dotProduct_self_eq_zero.mp he)
  let G n:=planar m.M m.K ∘ orbitProjection ∘ h n
  let p:=planar m.M m.K m.label
  let Y n r:=E (G n r-p)
  let τ n r:=h n r 2
  let f n:=g (q.index (φ n))
  have cy:=endVelocity.comp mono.tendsto_atTop
  have small:=shrinks.comp mono.tendsto_atTop
  have eqs : ∀ᶠ n in atTop,
      deriv (X n) 0=E (deriv (G n) 0)+deriv (τ n) 0 • Z.field (f n).point ∧
      deriv (deriv (X n)) 0=E (deriv (deriv (G n)) 0)+deriv (deriv (τ n)) 0 • Z.field (f n).point+
        deriv (τ n) 0 • ((f n).scale • (properIncrement Z) (E (deriv (G n) 0)))+
        deriv (τ n) 0 • ((f n).scale • (properIncrement Z) (E (deriv (G n) 0)+deriv (τ n) 0 • Z.field (f n).point)) := by
    filter_upwards [reg,matchX] with n sh eq
    have tt : τ n 0=0:=by change h n 0 2=0; rw [(based n).2,time_slice]
    have yb : Y n 0=0:=by simp [Y,G,p,Function.comp_def,(based n).2,labels_slice]
    have st : ContDiffAt ℝ 2 (τ n) 0 := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3 => ℝ) 2).contDiff.contDiffAt.comp 0 sh
    have sy : ContDiffAt ℝ 2 (Y n) 0:= (m.offsets_smooth.2.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))).contDiffAt.comp 0 (orbitProjection.contDiff.contDiffAt.comp 0 sh)
    have base : G n=fun r => B (Y n r)+p :=by funext r; simp [Y,left]
    have sg : ContDiffAt ℝ 2 (G n) 0:=base ▸ (B.contDiff.contDiffAt.comp 0 sy).add contDiffAt_const
    obtain ⟨dy,ddy⟩:=Ericksen.Plane.offset_jets E (G n) p sg
    have nd : (f n).scale≠0:=inv_ne_zero (norm_ne_zero_iff.mpr (nz _))
    obtain ⟨d1,d2⟩:=proper_based_curve_jets Z o (f n).point (f n).scale nd cen (Y n) (τ n) yb tt sy st
    change (fun r=>zoomAt (f n).point (f n).scale (properRay Z o (undilate (f n).point (f n).scale (Y n r))
      ((f n).scale*τ n r))) =ᶠ[𝓝 0] X n at eq
    rw [←eq.deriv_eq,d1,dy]
    rw [←eq.deriv.deriv_eq,d2,ddy,dy]
    exact ⟨rfl,rfl⟩
  exact transverse_flow_limits E N B normal left (properIncrement Z) cy yn small vel acc trans
    (eqs.mono fun _ he => he.1) (eqs.mono fun _ he => he.2)

end
end Ericksen.Plane.Dilation
