import Ericksen.PlanarPrincipalFlow

namespace Ericksen.Variable
open Set Filter Topology Ericksen.Local Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- Shoot the signed planar flow from a straight transversal. The first
column is the given vector field throughout a neighborhood. The second
column at the origin is the specified initial transversal vector. -/
theorem principal_transverse_shoot {a : P→P} {z : P} (h : ContDiffAt ℝ ∞ a z) (v : P) :
    ∃ S : P→P,S 0=z ∧ ContDiffAt ℝ ∞ S 0 ∧ surfacePartial 1 S 0=v ∧
      ∀ᶠ u in 𝓝 (0:P),surfacePartial 0 S u=a (S u) := by
  obtain ⟨F,s,init,ode⟩:=principal_planar_flow h
  let seed (u : P) := (u 0,z+u 1 • v)
  have rs : ContDiff ℝ ∞ seed := (ContinuousLinearMap.proj 0 : P→L[ℝ]ℝ).contDiff.prodMk (contDiff_const.add ((ContinuousLinearMap.proj 1 : P→L[ℝ]ℝ).contDiff.smul contDiff_const))
  have zero : seed 0=(0,z) := by simp [seed]
  let S := F ∘ seed
  have reg : ContDiffAt ℝ ∞ S 0 := (zero ▸ s).comp (f:=seed) 0 rs.contDiffAt
  have first : S 0=z := by simp [S,zero,init]
  refine ⟨S,first,reg,?_,?_⟩
  · have d:=planar_line_partial (reg.differentiableAt (by simp)) 1
    have eq : (fun t : ℝ=>S (0+t • basisVector 1))=fun t=>z+t • v := by
      funext t;simp [S,seed,basisVector,init]
    rw [eq] at d
    exact d.unique (by simpa using (hasDerivAt_const (0:ℝ) z).add ((hasDerivAt_id (0:ℝ)).smul_const v))
  · have tend : Tendsto seed (𝓝 0) (𝓝 (0,z)) := zero ▸ rs.continuous.continuousAt.tendsto
    filter_upwards [tend ode,((contDiffAt_infty.mp reg 1).eventually (by decide))] with u hu su
    have d:=planar_line_partial (su.differentiableAt (by decide)) 0
    have eq : (fun t : ℝ=>S (u+t • basisVector 0))=fun t=>F ((u 0+t),z+u 1 • v) := by
      funext t;simp [S,seed,basisVector]
    rw [eq] at d
    change HasDerivAt (fun t=>F (t,z+u 1 • v)) (a (S u)) (u 0) at hu
    have dp : HasDerivAt (fun t : ℝ=>u 0+t) 1 0 := by simpa using (hasDerivAt_const (0:ℝ) (u 0)).add (hasDerivAt_id (0:ℝ))
    have ht : HasDerivAt (fun t=>F (t,z+u 1 • v)) (a (S u)) (u 0+0) := by simpa using hu
    exact d.unique (by simpa [Function.comp_def] using ht.scomp 0 dp)

/-- The second inverse coordinate of a regular flow box labels the
trajectories. Its differential vanishes on the field locally and evaluates
to one on the prescribed transversal at the mark. -/
theorem principal_transverse_label {a : P→P} {z : P} (h : ContDiffAt ℝ ∞ a z) (v : P)
    (det : a z 0*v 1-a z 1*v 0≠0) :
    ∃ g : P→ℝ, g z=0 ∧ ContDiffAt ℝ ∞ g z ∧ fderiv ℝ g z v=1 ∧
      ∀ᶠ y in 𝓝 z,fderiv ℝ g y (a y)=0 := by
  obtain ⟨S,base,sm,col,field⟩:=principal_transverse_shoot h v
  obtain ⟨A,ha⟩:=planar_column_equiv (fderiv ℝ S 0) (base ▸ field.self_of_nhds) col det
  have one : (1:WithTop ℕ∞)≤∞ := by simp
  have ds : HasFDerivAt S (A : P→L[ℝ]P) 0 := ha ▸ (sm.differentiableAt one).hasFDerivAt
  let e := sm.toPartialHomeomorph S ds one
  have mem : (0:P)∈e.source := sm.mem_toPartialHomeomorph_source ds one
  have back : e.symm z=0 := base ▸ e.left_inv mem
  have inv : ContDiffAt ℝ ∞ e.symm z := base ▸ sm.to_localInverse ds one
  let g (y : P) := e.symm y 1
  have gs : ContDiffAt ℝ ∞ g z := (ContinuousLinearMap.proj 1 : P→L[ℝ]ℝ).contDiff.contDiffAt.comp _ inv
  have lr : g ∘ S =ᶠ[𝓝 (0:P)] fun t=>t 1 :=
    by filter_upwards [e.open_source.mem_nhds mem] with u hu;exact congrFun (e.left_inv hu) 1
  have idcol : ∀ᶠ t in 𝓝 (0:P),∀ i : Fin 2,
      fderiv ℝ g (S t) (surfacePartial i S t)=basisVector i 1 := by
    have tend : Tendsto S (𝓝 0) (𝓝 z) := base ▸ sm.continuousAt.tendsto
    filter_upwards [eventually_eventually_nhds.mpr lr,(contDiffAt_infty.mp sm 1).eventually (by decide),
      tend ((contDiffAt_infty.mp gs 1).eventually (by decide))] with t ht st gt
    intro i
    have localLaw : g ∘ S =ᶠ[𝓝 t] fun u=>u 1 := ht
    change ContDiffAt ℝ 1 g (S t) at gt
    have eq:=localLaw.fderiv_eq (𝕜:=ℝ)
    rw [fderiv_comp t (gt.differentiableAt (by decide)) (st.differentiableAt (by decide))] at eq
    have d : fderiv ℝ (fun y : P=>y 1) t=ContinuousLinearMap.proj 1 := (ContinuousLinearMap.proj 1 : P→L[ℝ]ℝ).hasFDerivAt.fderiv
    rw [d] at eq
    exact DFunLike.congr_fun eq (basisVector i)
  refine ⟨g,by simp [g,back],gs,?_,?_⟩
  · simpa [base,col,basisVector] using idcol.self_of_nhds 1
  · have tend : Tendsto e.symm (𝓝 z) (𝓝 0) := back ▸ inv.continuousAt.tendsto
    have mt : z∈e.target := base ▸ e.map_source mem
    filter_upwards [e.open_target.mem_nhds mt,tend (field.and idcol)] with y hy h
    have right : S (e.symm y)=y := e.right_inv hy
    have eq:=h.2 0
    rw [h.1,right] at eq
    simpa [basisVector] using eq

end
end Ericksen.Variable
