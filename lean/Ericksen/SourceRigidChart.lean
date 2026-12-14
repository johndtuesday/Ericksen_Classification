import Ericksen.CanonicalCylinderPair

namespace Ericksen.OrbitPair
noncomputable section
open Set Filter Topology Matrix Local Cartesian Phase Frame
open scoped ContDiff

/-- A proper rigid change of the material Cartesian coordinates. -/
structure SourcePose where
  Q : Mat
  unit : Q.transpose*Q=1
  proper : Q.det=1
  shift : V

namespace SourcePose
variable (p : SourcePose)

def linear (M : Mat) : V →L[ℝ] V := M.mulVecLin.toContinuousLinearMap
def act (x : V) : V := p.Q.mulVec x+p.shift
def back (x : V) : V := p.Q.transpose.mulVec (x-p.shift)

theorem back_act (x : V) : p.back (p.act x)=x := by simp [back,act,mulVec_mulVec,p.unit]
theorem act_back (x : V) : p.act (p.back x)=x := by simp [back,act,mulVec_mulVec,mul_eq_one_comm.mp p.unit]

private theorem dact (x : V) : HasFDerivAt p.act (linear p.Q) x := (linear p.Q).hasFDerivAt.add_const p.shift
private theorem smoothAct : ContDiff ℝ ∞ p.act := (linear p.Q).contDiff.add contDiff_const
private theorem smoothBack : ContDiff ℝ ∞ p.back := (linear p.Q.transpose).contDiff.comp (contDiff_id.sub contDiff_const)

theorem placed_jac (c : Chart) {x : V} (hx : p.act x∈c.source) :
    jac (placed c ∘ p.act) x=jac (placed c) (p.act x)*p.Q := by
  rw [jac_comp (placed c) p.act x ((c.smooth.contDiffAt (c.openSource.mem_nhds hx)).differentiableAt (by simp)) (p.dact x).differentiableAt]
  have e : jac p.act x=p.Q := by
    ext i j; simp [jac,(p.dact x).fderiv,linear,Matrix.mulVecLin_apply,mulVec,dotProduct,basisVector]
  rw [e]

/-- Original chart precomposed with this rigid map, with an explicitly marked source point. -/
def chart (c : Chart) (o : V) (mark : p.act o=c.base.coords) : Chart where
  source := p.act ⁻¹' c.source
  target := c.target
  openSource := c.openSource.preimage p.smoothAct.continuous
  openTarget := c.openTarget
  base := ⟨o⟩
  hasBase := by change p.act o∈c.source; rw [mark]; exact c.hasBase
  place := fun X => c.place ⟨p.act X.coords⟩
  inverse := fun y => ⟨p.back (c.inverse y).coords⟩
  mapsTo := fun x hx => c.mapsTo (p.act x) hx
  inverseMapsTo := fun y hy => by change p.act (p.back (c.inverse ⟨y⟩).coords)∈c.source; rw [p.act_back]; exact c.inverseMapsTo y hy
  leftInv := fun x hx => by
    apply congrArg Material.mk
    change p.back (c.inverse (c.place ⟨p.act x⟩)).coords=x
    rw [c.leftInv _ hx,p.back_act]
  rightInv := fun y hy => by
    change c.place ⟨p.act (p.back (c.inverse ⟨y⟩).coords)⟩=_
    rw [p.act_back]; exact c.rightInv y hy
  smooth := c.smooth.comp p.smoothAct.contDiffOn (fun _ h => h)
  smoothInverse := p.smoothBack.comp_contDiffOn c.smoothInverse
  oriented := fun x hx => by
    change 0<(jac (placed c ∘ p.act) x).det
    rw [p.placed_jac c hx,det_mul,p.proper,mul_one]; exact c.oriented _ hx

variable {p} {c : Chart} {o : V} {mark : p.act o=c.base.coords}

theorem chart_derivative {x : V} (hx : p.act x∈c.source) (u : V) :
    fderiv ℝ (placed (p.chart c o mark)) x u=fderiv ℝ (placed c) (p.act x) (p.Q.mulVec u) := by
  change fderiv ℝ (placed c ∘ p.act) x u=_
  rw [fderiv_comp (g := placed c) (f := p.act) x ((c.smooth.contDiffAt (c.openSource.mem_nhds hx)).differentiableAt (by simp)) (p.dact x).differentiableAt,(p.dact x).fderiv]; rfl

theorem chart_metric {x : V} (hx : p.act x∈c.source) :
    pullMetric (placed (p.chart c o mark)) x =p.Q.transpose*pullMetric (placed c) (p.act x)*p.Q := by
  have df : DifferentiableAt ℝ (placed c) (p.act x) := (c.smooth.contDiffAt (c.openSource.mem_nhds hx)).differentiableAt (by simp)
  change pullMetric (placed c ∘ p.act) x=_
  unfold pullMetric; rw [chartJac_eq (df.comp x (p.dact x).differentiableAt),chartJac_eq df,p.placed_jac c hx,transpose_mul]
  simp only [Matrix.mul_assoc]

private theorem spatial_eq {y : V} (hy : y∈c.target) :
    spatialB (p.chart c o mark) y=spatialB c y := by
  let x := (c.inverse ⟨y⟩).coords
  have hx : p.act (p.back x)∈c.source := by rw [p.act_back]; exact c.inverseMapsTo _ hy
  change jac (placed c ∘ p.act) (p.back x)*(jac (placed c ∘ p.act) (p.back x)).transpose=
    jac (placed c) x*(jac (placed c) x).transpose
  rw [p.placed_jac c hx,p.act_back,transpose_mul]
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc p.Q p.Q.transpose,mul_eq_one_comm.mp p.unit,one_mul]

/-- Rigid reparametrization preserves every trial energy and its pressure
on the same current-space neighborhood. -/
theorem chart_incompressible (inc : incompressible c) : incompressible (p.chart c o mark) := by
  let k := p.chart c o mark
  obtain ⟨N,op,m,sub,det⟩ := inc.1
  have iso : isochoric k := by
    refine ⟨p.act ⁻¹' N,op.preimage p.smoothAct.continuous,?_,fun x hx => sub hx,?_⟩
    · change p.act o∈N; rwa [mark]
    · intro x hx; change (jac (placed c ∘ p.act) x).det=1
      rw [p.placed_jac c (sub hx),det_mul,p.proper,mul_one]; exact det _ hx
  have mark' : (k.place k.base).coords=(c.place c.base).coords := by
    change (c.place ⟨p.act o⟩).coords=_; rw [mark]
  have spec (y) (hy : y∈c.target) : spatialB k y=spatialB c y :=
    spatial_eq (mark := mark) hy
  refine ⟨iso,?_⟩; intro Ω W opΩ hw reg
  rw [mark',spec _ (c.mapsTo _ c.hasBase)] at hw
  obtain ⟨press,S,os,ms,ss,force⟩ := inc.2 Ω W opΩ hw reg
  refine ⟨press,S,os,mark' ▸ ms,ss,?_⟩
  intro y hy
  have e : elastic k W =ᶠ[𝓝 y] elastic c W := Filter.mem_of_superset (c.openTarget.mem_nhds (ss hy))
    fun q hq => by change elastic k W q=elastic c W q; simp only [elastic,spec _ hq]
  obtain ⟨sp,dp,law⟩ := force _ hy
  refine ⟨(spec y (ss hy)) ▸ sp,dp,?_⟩
  intro i; rw [← law]
  unfold divergence; apply Finset.sum_congr rfl; intro j _
  exact DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) (e.mono fun q h => congrFun (congrFun h i) j)) _

theorem chart_readings {L S : ℝ} (spec : fixedReadings c L S) :
    fixedReadings (p.chart c o mark) L S := by
  have tend : Tendsto p.act (𝓝 o) (𝓝 c.base.coords) := by simpa only [← mark] using (p.dact o).continuousAt.tendsto
  filter_upwards [tend.eventually spec,tend.eventually (c.openSource.mem_nhds c.hasBase)] with x hs hx
  rw [chart_metric hx]
  have e : p.Q.transpose*pullMetric (placed c) (p.act x)*p.Q=
      BlockStress.conjugate p.Q.transpose (pullMetric (placed c) (p.act x)) := by simp [BlockStress.conjugate]
  have unit : p.Q.transpose.transpose*p.Q.transpose=1 := by simpa using mul_eq_one_comm.mp p.unit
  rwa [e,trace_orthogonal _ _ unit,squared_orthogonal _ _ unit]

theorem chart_affine_back (aff : affinePositive (p.chart c o mark)) : affinePositive c := by
  obtain ⟨L,b,pos,N,op,base,sub,law⟩ := aff
  refine ⟨L*p.Q.transpose,b-(L*p.Q.transpose).mulVec p.shift,?_,p.back ⁻¹' N,op.preimage p.smoothBack.continuous,?_,?_,?_⟩
  · simpa [det_mul,det_transpose,p.proper] using pos
  · change p.back c.base.coords∈N; rw [← mark,p.back_act]; exact base
  · intro x hx; have mem := sub hx; change p.act (p.back x)∈c.source at mem; rwa [p.act_back] at mem
  · intro x hx; have e := law (p.back x) hx
    change (c.place ⟨p.act (p.back x)⟩).coords=L.mulVec (p.Q.transpose.mulVec (x-p.shift))+b at e
    rw [p.act_back,mulVec_mulVec,Matrix.mulVec_sub] at e
    rw [e]; abel

theorem chart_principal_back (fixed : p.Q.mulVec (basisVector 2)=basisVector 2)
    (principal : principalSource (p.chart c o mark) o (basisVector 2)) :
    principalSource c c.base.coords (basisVector 2) := by
  have hx : p.act o∈c.source := mark ▸ c.hasBase
  have ortho (v w : V) : dot (p.Q.mulVec v) (p.Q.mulVec w)=dot v w := by
    change dotProduct _ _=_; rw [dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,p.unit,one_mulVec]; rfl
  have read (k : Chart) (x v w : V) : pulledMetric k ⟨x⟩ v w=dot (fderiv ℝ (placed k) x v) (fderiv ℝ (placed k) x w) := by
    change dot ((jac (placed k) x).mulVec v) ((jac (placed k) x).mulVec w)=_; rw [mat_action,mat_action]
  obtain ⟨m,hm⟩ := principal
  refine ⟨m,fun w => ?_⟩
  let y := p.Q.transpose.mulVec w
  have fy : p.Q.mulVec y=w := by change p.Q.mulVec (p.Q.transpose.mulVec w)=_; rw [mulVec_mulVec,mul_eq_one_comm.mp p.unit,one_mulVec]
  have src := hm y
  have same := ortho (basisVector 2) y
  rw [fixed,fy] at same
  rw [read,chart_derivative hx,chart_derivative hx,fixed,fy,mark,← same] at src
  rwa [read]

end SourcePose
end
end Ericksen.OrbitPair
