import Ericksen.SixPressurePrincipalNormal
import Ericksen.InvariantRankProfiles

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- The measured gradient in any Cartesian direction evaluates the
actual Fréchet differential on that direction. -/
theorem invariant_directional_reading (u:V→ℝ) (y v:V) :
    fderiv ℝ u y v=dot v (invariantGradient u y) := by
  conv_lhs=>rw [←basis_sum v,map_sum]
  simp only [map_smul,smul_eq_mul];rfl

/-- From the original six pressure germs at an isochoric chart, the
physical invariant differential has rank at most one. This includes a
change of spectral multiplicity at the mark. -/
theorem six_pressure_invariant_rank {c:Chart} (iso:isochoric c) {p:Fin 6→V→ℝ}
    (bal:∀ i,pressureBalances (elastic c (sixTrialEnergy i)) (p i) (placed c c.base.coords)) :
    let z:=placed c c.base.coords;let I:=fun (i:Fin 2) (x:V)=>tracePair (spatialB c x) i
    ∀ v w:V,fderiv ℝ (I 0) z v*fderiv ℝ (I 1) z w=fderiv ℝ (I 0) z w*fderiv ℝ (I 1) z v := by
  intro z I
  let B:=spatialB c z
  have sym:B.transpose=B:=by simp [B,spatialB,transpose_mul]
  have vol:B.det=1:=(spatial_isochoric_determinant iso).self_of_nhds
  rcases principal_multiplicity_frame B sym with ⟨Q,d,o,h,inj⟩|⟨Q,d,e,o,h⟩
  · have test:=six_pressures_principal_equations (c.mapsTo _ c.hasBase) o h vol bal
    have changeFrame (a:Fin 2):(fun i=>fderiv ℝ (I a) z (Q i))=Q.mulVec (invariantGradient (I a) z):=
      funext fun i=>invariant_directional_reading (I a) z (Q i)
    apply (simple_cubic_invariant_rank _ _ Q o d inj ?_).2
    rw [changeFrame,changeFrame];exact test
  · have prod:=congrArg Matrix.det h
    simp only [BlockStress.conjugate,det_mul,det_transpose,vol,mul_one,BlockStress.det_square Q o,det_diagonal,Fin.prod_univ_three] at prod
    change 1=d*d*e at prod
    have nz:d≠0:=by intro zero;simp [zero] at prod
    have rel:=(physical_repeated_invariant_differentials iso o nz h).1
    intro v w
    change fderiv ℝ (I 1) z=d • fderiv ℝ (I 0) z at rel
    rw [rel];simp;ring

/-- Local unit determinant of the spatial strain recovers isochoricity
of the chart rebased at the inverse image of that spatial particle. The
orientation of the physical placement selects the positive square root. -/
theorem rebase_volume_from_spatial {c:Chart} {y:V} (hy:y∈c.target)
    (vol:∀ᶠ w in 𝓝 y,(spatialB c w).det=1) :
    isochoric (c.rebase (inverseCoord c y) (c.inverseMapsTo y hy)) := by
  let x:=inverseCoord c y
  have hx:x∈c.source:=c.inverseMapsTo y hy
  have at0:placed c x=y:=congrArg Current.coords (c.rightInv y hy)
  have near:ContinuousAt (placed c) x:=(c.smooth.contDiffAt (c.openSource.mem_nhds hx)).continuousAt
  have data:∀ᶠ q in 𝓝 x,q∈c.source ∧ jacobian c ⟨q⟩=1:=by
    filter_upwards [c.openSource.mem_nhds hx,near.tendsto.eventually (at0.symm ▸ vol)] with q h law
    have back:inverseCoord c (placed c q)=q:=congrArg Material.coords (c.leftInv q h)
    change ((gradient c.place (inverseCoord c (placed c q)))*(gradient c.place (inverseCoord c (placed c q))).transpose).det=1 at law
    rw [back,det_mul,det_transpose] at law
    exact ⟨h,by change (gradient c.place q).det=1;nlinarith [c.oriented q h]⟩
  obtain ⟨r,pr,sub⟩:=Metric.mem_nhds_iff.mp data
  exact ⟨_,Metric.isOpen_ball,Metric.mem_ball_self pr,fun _ h=>(sub h).1,fun _ h=>(sub h).2⟩

/-- Every regular six-test ball has a regular invariant coordinate, a
smooth one-variable profile for the other invariant, and one principal
eigenspace containing both gradients at every point. -/
theorem six_test_ball_invariant_profiles {c:Chart} {z:V} {r:ℝ} (ball:regularSixTestBall c z r) :
    let I:=fun (i:Fin 2) y=>tracePair (spatialB c y) i
    ∃ j:Fin 2,∀ y∈Metric.ball z r,invariantGradient (I j) y≠0 ∧
      (∃ a:ℝ,∀ i:Fin 2,(spatialB c y).mulVec (invariantGradient (I i) y)=a • invariantGradient (I i) y) ∧
      ∀ i:Fin 2,∃ A:ℝ→ℝ,ContDiffAt ℝ ∞ A (I j y) ∧ ∀ᶠ x in 𝓝 y,I i x=A (I j x) := by
  intro I
  obtain ⟨_,target,vol,⟨p,pres⟩,⟨j,reg⟩,_⟩:=ball
  have rank (x:V) (hx:x∈Metric.ball z r):∀ v w:V,fderiv ℝ (I 0) x v*fderiv ℝ (I 1) x w=fderiv ℝ (I 0) x w*fderiv ℝ (I 1) x v:=by
    have hy:=target hx
    have iso:=rebase_volume_from_spatial hy (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx) fun t mem=>vol t mem)
    have at0:placed c (inverseCoord c x)=x:=congrArg Current.coords (c.rightInv x hy)
    let c':=c.rebase (inverseCoord c x) (c.inverseMapsTo x hy)
    have base:placed c' c'.base.coords=x:=at0
    have h:=six_pressure_invariant_rank (c:=c') iso (p:=p) (by rw [base];exact pres x hx)
    dsimp only at h;rw [base] at h;exact h
  refine ⟨j,fun y hy=>?_⟩
  have sm (i:Fin 2):ContDiffAt ℝ ∞ (I i) y:=(contDiffAt_pi.mp (tracePair_smooth c y (target hy))) i
  have nz:invariantGradient (I j) y≠0:=by
    intro zero;apply (reg y hy).1;ext v;rw [invariant_directional_reading,zero];simp [dot]
  obtain ⟨a,h0,h1⟩:=six_pressures_common_principal_space (target hy) (vol y hy) (pres y hy)
  refine ⟨nz,⟨a,fun i=>by fin_cases i <;> assumption⟩,?_⟩
  intro i;apply regular_invariant_rank_profile (sm j) (sm i) nz
  filter_upwards [Metric.isOpen_ball.mem_nhds hy] with x hx
  intro v w
  fin_cases j <;> fin_cases i <;> first | exact rank x hx v w | exact (mul_comm _ _).trans ((rank x hx w v).trans (mul_comm _ _)) | ring
end
end Ericksen.Variable
