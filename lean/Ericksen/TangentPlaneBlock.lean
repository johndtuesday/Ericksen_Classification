import Ericksen.PrincipalProduct

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian OrbitPair
open scoped ContDiff

/-- The measured transverse entries of the material Gram tensor in rigid translation coordinates. -/
def blockMatrix (A B D k : ℝ) : Mat := !![A,B,0;B,D,0;0,0,k]

/-- Coordinate and equilibrium data obtained by aligning the actual material translation. -/
structure TransverseBlock (c : Chart) where
  pose : SourcePose
  origin : V
  mark : pose.act origin=c.base.coords
  A : V → ℝ
  B : V → ℝ
  D : V → ℝ
  k : ℝ
  trace : ℝ
  gapSq : ℝ
  positive_k : 0<k
  positive_gap : 0<gapSq
  pressure : V → ℝ
  balances : pressureBalances (fun x => blockMatrix (A x) (B x) (D x) k) pressure origin
  measured : ∀ᶠ x in 𝓝 origin,
    pullMetric (placed c ∘ pose.act) x=blockMatrix (A x) (B x) (D x) k ∧
    A x+D x=trace ∧ (A x*D x-(B x)^2)*k=1 ∧ (A x-D x)^2+4*(B x)^2=gapSq ∧
    0<A x ∧ 0<D x ∧
    ContDiffAt ℝ ∞ A x ∧ ContDiffAt ℝ ∞ B x ∧ ContDiffAt ℝ ∞ D x ∧
    partialD 2 A x=0 ∧ partialD 2 B x=0 ∧ partialD 2 D x=0

private theorem metric_smooth (f : V → V) {x : V} (sf : ContDiffAt ℝ ∞ f x) (i j : Fin 3) :
    ContDiffAt ℝ ∞ (fun z => pullMetric f z i j) x := by
  let col (a i : Fin 3) (z : V):=chartJac f z a i
  have sm (a i) : ContDiffAt ℝ ∞ (col a i) x :=
    ((contDiffAt_pi.mp sf a).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  exact ContDiffAt.sum (s:=Finset.univ) fun a _ => (sm a i).mul (sm a j)

private theorem column_pos (c : Chart) {x : V} (hx : x∈c.source) (i : Fin 3) :
    0<pullMetric (placed c) x i i := by
  let f:=placed c; let J:=jac f x; let e:=basisVector (n:=3) i
  have df : DifferentiableAt ℝ f x := (c.smooth.contDiffAt (c.openSource.mem_nhds hx)).differentiableAt (by simp)
  rw [entry_reading (placed c) df]; change 0<dotProduct (fderiv ℝ f x e) (fderiv ℝ f x e)
  have unit : IsUnit J:=(isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (c.oriented x hx).ne')
  have nz : fderiv ℝ f x e≠0 := by
    intro eq; have z : J.mulVec e=J.mulVec 0 := by rw [Matrix.mulVec_zero,show J.mulVec e=_ from mat_action _ _ _,eq]
    have bad:=congrFun (Matrix.mulVec_injective_iff_isUnit.mpr unit z) i
    simp [e,basisVector] at bad
  exact lt_of_le_of_ne (Finset.sum_nonneg (fun j _ => mul_self_nonneg _)) (fun eq => nz (dotProduct_self_eq_zero.mp eq.symm))

private theorem div_eq {S T : V → Mat} {x : V} (eq : S =ᶠ[𝓝 x] T) : divergence S x=divergence T x := by
  funext i; unfold divergence; apply Finset.sum_congr rfl; intro j _
  have e : (fun y => S y i j) =ᶠ[𝓝 x] fun y => T y i j := eq.mono fun y h => congrFun (congrFun h i) j
  exact DFunLike.congr_fun (e.fderiv_eq (𝕜:=ℝ)) _

/-- Produces a measured two-dimensional simple-spectrum block from the physical tangent. The positive transverse gap, axial invariance and a pressure for the measured block are conclusions. -/
theorem tangent_transverse_block_axis {d T U u v y} (a : TranslationChartAt d T U u v y) (nu : u≠0) :
    ∃ b : TransverseBlock a.frame.chart,∃ σ : ℝ,0<σ ∧ σ • b.pose.Q.mulVec (basisVector 2)=u := by
  classical
  let c:=a.frame.chart
  obtain ⟨p,n,pn,axis⟩:=align_source_axis u nu
  let o:=p.back c.base.coords
  have mark : p.act o=c.base.coords:=p.act_back _
  let C:=p.chart c o mark; let f:=placed C; let G:=pullMetric f
  let A:=fun x => G x 0 0; let B:=fun x => G x 0 1; let D:=fun x => G x 1 1
  let v':=n⁻¹ • v; let k:=dot v' v'
  have nv : v≠0 := by
    intro h; have eq:=a.inverse_translation (placed c c.base.coords) (c.mapsTo _ c.hasBase)
    exact nu (eq.symm.trans ((congrArg (fderiv ℝ (inverseCoord c) (placed c c.base.coords)) h).trans (map_zero _)))
  have pk : 0<k := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) (by
    intro z; have nv':v'=0:=dotProduct_self_eq_zero.mp z.symm; exact nv ((smul_eq_zero.mp nv').resolve_left (inv_ne_zero pn.ne')))
  have tend : Tendsto p.act (𝓝 o) (𝓝 c.base.coords) := by
    have ct : Continuous p.act := (SourcePose.linear p.Q).continuous.add continuous_const
    simpa only [mark] using ct.continuousAt (x:=o) |>.tendsto
  have src:=tend.eventually (c.openSource.mem_nhds c.hasBase)
  have ax : ∀ᶠ x in 𝓝 o,fderiv ℝ f x (basisVector 2)=v' := by
    filter_upwards [src] with x hx
    have law : fderiv ℝ (placed c) (p.act x) u=v:=a.forward_translation _ hx
    rw [← axis,map_smul] at law
    change fderiv ℝ (placed (p.chart c o mark)) x (basisVector 2)=_
    rw [SourcePose.chart_derivative hx]
    simpa only [smul_smul,inv_mul_cancel₀ pn.ne',one_smul] using congrArg (fun w : V => n⁻¹ • w) law
  have pr:=tend.eventually (tangent_principal_germ a nu)
  have read : ∀ᶠ x in 𝓝 o,G x=blockMatrix (A x) (B x) (D x) k := by
    filter_upwards [pr,ax,src] with x principal translate hx
    obtain ⟨m,prin⟩:=principal
    have orth (w z : V) : dot (p.Q.mulVec w) (p.Q.mulVec z)=dot w z := by
      change dotProduct _ _=_; rw [dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,p.unit,one_mulVec]; rfl
    have cross (i : Fin 3) (ne : i≠2) : G x 2 i=0 := by
      let e:=basisVector (n:=3) i; let z:=basisVector (n:=3) 2
      have law:=prin (p.Q.mulVec e)
      change dot ((jac (placed c) (p.act x)).mulVec u) ((jac (placed c) (p.act x)).mulVec (p.Q.mulVec e))=m*dot u (p.Q.mulVec e) at law
      rw [mat_action,mat_action,←axis,map_smul] at law
      change dotProduct (n • _) _=m*dotProduct (n • _) _ at law
      rw [smul_dotProduct,smul_dotProduct] at law
      change n*dot _ _=m*(n*dot (p.Q.mulVec z) (p.Q.mulVec e)) at law
      rw [orth,show dot z e=0 by simp [z,e,dot,basisVector,ne,Ne.symm ne],mul_zero,mul_zero] at law
      have eq:=(mul_eq_zero.mp law).resolve_left pn.ne'
      rw [show G x 2 i=_ from entry_reading f ((C.smooth.contDiffAt (C.openSource.mem_nhds hx)).differentiableAt (by simp)) 2 i]
      change dot (fderiv ℝ (placed (p.chart c o mark)) x z) (fderiv ℝ (placed (p.chart c o mark)) x e)=_
      rw [SourcePose.chart_derivative hx,SourcePose.chart_derivative hx]; exact eq
    have diag : G x 2 2=k := by
      rw [show G x 2 2=_ from entry_reading f ((C.smooth.contDiffAt (C.openSource.mem_nhds hx)).differentiableAt (by simp)) 2 2]
      change dot (fderiv ℝ f x _) (fderiv ℝ f x _)=_; rw [translate]
    have sym (i j) : G x i j=G x j i:=pullMetric_symmetric _ _ _ _
    ext i j; fin_cases i <;> fin_cases j <;> simp [blockMatrix,A,B,D,cross,diag,sym 0 2,sym 1 2,sym 1 0]
  let L:=(tracePair (Matrix.diagonal d)) 0
  have traces:=SourcePose.chart_readings (p:=p) (mark:=mark) (fixedReadings_of_tracePair c _ _ (tangent_material_pair a))
  have inc : incompressible C:=SourcePose.chart_incompressible a.frame.inc
  obtain ⟨N,op,base,sub,iso⟩:=inc.1
  let s:=L-k; let Δ:=s^2-4/k
  have measure : ∀ᶠ x in 𝓝 o,A x+D x=s ∧ (A x*D x-(B x)^2)*k=1 ∧ (A x-D x)^2+4*(B x)^2=Δ := by
    filter_upwards [read,traces,op.mem_nhds base,src] with x gm trc hn hx
    have tr' : tr (G x)=L := trc.1
    rw [gm] at tr'; simp [tr,blockMatrix,Fin.sum_univ_three] at tr'
    have det : (G x).det=1 := by
      have df : DifferentiableAt ℝ f x := (C.smooth.contDiffAt (C.openSource.mem_nhds hx)).differentiableAt (by simp)
      change (pullMetric f x).det=1
      rw [pullMetric,chartJac_eq df,det_mul,det_transpose]
      change jacobian C ⟨x⟩*jacobian C ⟨x⟩=1; rw [iso x hn,one_mul]
    rw [gm] at det; simp [blockMatrix,det_fin_three] at det
    have tr : A x+D x=s := by dsimp [s]; linarith
    have dt : (A x*D x-(B x)^2)*k=1 := by linear_combination det
    refine ⟨tr,dt,?_⟩
    dsimp [Δ]; rw [←tr]; field_simp [pk.ne']; linear_combination -4*dt
  have pg : 0<Δ := by
    apply lt_of_not_ge; intro small
    have frozen : G =ᶠ[𝓝 o] fun _ => blockMatrix (s/2) 0 (s/2) k := by
      filter_upwards [read,measure] with x m weights
      have zero : A x-D x=0 := sq_eq_zero_iff.mp (by nlinarith [weights.2.2,sq_nonneg (B x),sq_nonneg (A x-D x)])
      have bz : B x=0 := sq_eq_zero_iff.mp (by nlinarith [weights.2.2,sq_nonneg (B x),sq_nonneg (A x-D x)])
      rw [m,bz,show A x=s/2 by linear_combination (weights.1+zero)/2,show D x=s/2 by linear_combination (weights.1-zero)/2]
    obtain ⟨M,d,_,V₀,e,b₀,_,aff⟩:=SourcePose.chart_affine_back (p:=p) (mark:=mark) (affine_of_constant_gram C frozen)
    apply a.nonaffine_forward c.base.coords c.hasBase (Cartesian.linear M) d
    exact Filter.mem_of_superset (e.mem_nhds b₀) fun x hx => aff x hx
  obtain ⟨pressure,_,hp,_⟩:=metric_pressures_of_incompressible C inc
  have old : ∀ᶠ x in 𝓝 o,DifferentiableAt ℝ pressure x ∧ ∀ i,divergence G x i=fderiv ℝ pressure x (basisVector i) := hp
  refine ⟨⟨p,o,mark,A,B,D,k,s,Δ,pk,pg,pressure,?_,?_⟩,n,pn,axis⟩
  · filter_upwards [old,eventually_eventually_nhds.mpr read] with x h eq
    exact ⟨h.1,fun i => (congrFun (div_eq eq) i).symm.trans (h.2 i)⟩
  · filter_upwards [src,read,measure,eventually_eventually_nhds.mpr ax] with x hx r eq axes
    have sm : ContDiffAt ℝ ∞ f x:=C.smooth.contDiffAt (C.openSource.mem_nhds hx)
    have vertical (i j) : partialD 2 (fun y => G y i j) x=0 := by
      have m:=matched_reading f (constantTranslation (basisVector 2)) (constantTranslation v') (sm.of_le (by decide))
        (by simpa only [constantTranslation_field] using axes) i j
      simpa [partialD,Compatibility.along,constantTranslation,Generator.field,Tilt.derivativeMetric,dot] using m
    exact ⟨r,eq.1,eq.2.1,eq.2.2,column_pos C hx 0,column_pos C hx 1,metric_smooth f sm 0 0,
      metric_smooth f sm 0 1,metric_smooth f sm 1 1,vertical 0 0,vertical 0 1,vertical 1 1⟩


theorem tangent_transverse_block {d T U u v y} (a : TranslationChartAt d T U u v y) (nu : u≠0) :
    Nonempty (TransverseBlock a.frame.chart) := by
  obtain ⟨b,_⟩:=tangent_transverse_block_axis a nu
  exact ⟨b⟩

end
end Ericksen.Plane
