import Ericksen.PrincipalTransversalLabels

namespace Ericksen.Variable
open Set Filter Topology Ericksen.Local Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- If the two prescribed columns have coordinate-vector images, a linear
map of parameter planes is invertible. -/
theorem planar_dual_equiv (D : P→L[ℝ]P) (v : Fin 2→P) (hv : ∀ i,D (v i)=basisVector i) :
    ∃ A : P≃L[ℝ]P,(A : P→L[ℝ]P)=D := by
  have onto : Function.Surjective D := by
    intro y
    refine ⟨y 0 • v 0+y 1 • v 1,?_⟩
    rw [map_add,map_smul,map_smul,hv,hv]
    ext i;fin_cases i <;> simp [basisVector]
  exact ⟨(LinearEquiv.ofBijective D.toLinearMap
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr onto,onto⟩).toContinuousLinearEquiv,rfl⟩

/-- Independent normalized first integrals give simultaneous coordinates.
The inverse chart and both positive speed factors are smooth at the mark.
The two speeds equal one there; each is the reciprocal of an actual
directional derivative of a first integral. -/
theorem principal_chart_of_labels {v : Fin 2→P→P} {z : P} (sv : ∀ i,ContDiffAt ℝ ∞ (v i) z)
    (g : Fin 2→P→ℝ) (sg : ∀ i,ContDiffAt ℝ ∞ (g i) z) (zero : ∀ i,g i z=0)
    (diag : ∀ i,fderiv ℝ (g i) z (v i z)=1)
    (off : ∀ᶠ y in 𝓝 z,∀ i j : Fin 2,i≠j → fderiv ℝ (g i) y (v j y)=0) :
    ∃ (s : PartialHomeomorph P P) (speed : Fin 2→P→ℝ),0∈s.source ∧ s 0=z ∧
      ContDiffAt ℝ ∞ s 0 ∧ ContDiffAt ℝ ∞ s.symm z ∧
      (∀ i,ContDiffAt ℝ ∞ (speed i) 0 ∧ speed i 0=1) ∧
      ∀ᶠ t in 𝓝 (0:P),∀ i,0<speed i t ∧ surfacePartial i s t=speed i t • v i (s t) := by
  let G (y : P) : P := fun i=>g i y
  have sm : ContDiffAt ℝ ∞ G z := contDiffAt_pi.mpr sg
  have base : G z=0 := funext zero
  let c (i : Fin 2) (y : P) := fderiv ℝ (g i) y (v i y)
  have sc (i) : ContDiffAt ℝ ∞ (c i) z :=
    ((sg i).fderiv_right (m:=∞) (by simp)).clm_apply (sv i)
  have dc : ∀ᶠ y in 𝓝 z,∀ i,fderiv ℝ G y (v i y)=c i y • basisVector i := by
    filter_upwards [off,Filter.eventually_all.mpr (fun i=>(contDiffAt_infty.mp (sg i) 1).eventually (by decide))] with y ho hy
    intro i;funext j
    have D : HasFDerivAt G (ContinuousLinearMap.pi (fun j=>fderiv ℝ (g j) y)) y :=
      hasFDerivAt_pi.mpr fun j=>(hy j).differentiableAt (by decide) |>.hasFDerivAt
    rw [D.fderiv]
    change fderiv ℝ (g j) y (v i y)=c i y * basisVector i j
    by_cases ji : j=i
    · subst j;simp [basisVector,c]
    · simp [basisVector,ji,Ne.symm ji,ho j i ji]
  obtain ⟨A,ha⟩:=planar_dual_equiv (fderiv ℝ G z) (fun i=>v i z)
    (fun i=>by simpa [c,diag] using dc.self_of_nhds i)
  have one : (1:WithTop ℕ∞)≤∞ := by simp
  have ds : HasFDerivAt G (A : P→L[ℝ]P) z := ha ▸ (sm.differentiableAt one).hasFDerivAt
  let e := sm.toPartialHomeomorph G ds one
  have mem : z∈e.source := sm.mem_toPartialHomeomorph_source ds one
  have mt : (0:P)∈e.target := base ▸ e.map_source mem
  have back : e.symm 0=z := base ▸ e.left_inv mem
  have inv : ContDiffAt ℝ ∞ e.symm 0 := base ▸ sm.to_localInverse ds one
  let speed (i : Fin 2) (t : P) := (c i (e.symm t))⁻¹
  have pos : ∀ᶠ y in 𝓝 z,∀ i,0<c i y :=
    Filter.eventually_all.mpr fun i=> (sc i).continuousAt.eventually (lt_mem_nhds (by simp [c,diag] : 0<c i z))
  refine ⟨e.symm,speed,mt,back,inv,sm,fun i=>⟨?_,?_⟩,?_⟩
  · exact (((back ▸ sc i).comp (f:=e.symm) 0 inv).inv (by simp [back,c,diag]))
  · simp [speed,back,c,diag]
  · have tend : Tendsto e.symm (𝓝 0) (𝓝 z) := back ▸ inv.continuousAt.tendsto
    have lr : e.symm ∘ G =ᶠ[𝓝 z] id := by filter_upwards [e.open_source.mem_nhds mem] with y hy;exact e.left_inv hy
    filter_upwards [e.open_target.mem_nhds mt,tend (dc.and pos),tend (eventually_eventually_nhds.mpr lr),
      (contDiffAt_infty.mp inv 1).eventually (by decide),tend ((contDiffAt_infty.mp sm 1).eventually (by decide))] with t ht read eq st sy
    let y:=e.symm t
    have right : G y=t := e.right_inv ht
    change ContDiffAt ℝ 1 G y at sy
    have localLaw : e.symm ∘ G =ᶠ[𝓝 y] id := eq
    have dsinv : DifferentiableAt ℝ e.symm (G y) := right ▸ st.differentiableAt (by decide)
    have chain:=localLaw.fderiv_eq (𝕜:=ℝ)
    rw [fderiv_comp y dsinv (sy.differentiableAt (by decide)),right,fderiv_id] at chain
    intro i
    have d:=DFunLike.congr_fun chain (v i y)
    change fderiv ℝ e.symm t (fderiv ℝ G y (v i y))=v i y at d
    rw [read.1 i,map_smul] at d
    have hp : 0<c i y := read.2 i
    refine ⟨inv_pos.mpr hp,?_⟩
    change fderiv ℝ e.symm t (basisVector i)=(c i y)⁻¹ • v i y
    rw [←d,inv_smul_smul₀ hp.ne']

/-- Any two smooth transverse planar direction fields give one smooth
principal parameter chart. Both local coordinate speeds are positive,
normalized at the mark, and smooth there. No first integrals, flow box,
or commuting extensions are assumed. -/
theorem principal_parameter_chart {v : Fin 2→P→P} {z : P} (sv : ∀ i,ContDiffAt ℝ ∞ (v i) z)
    (det : v 0 z 0*v 1 z 1-v 0 z 1*v 1 z 0≠0) :
    ∃ (s : PartialHomeomorph P P) (speed : Fin 2→P→ℝ),0∈s.source ∧ s 0=z ∧
      ContDiffAt ℝ ∞ s 0 ∧ ContDiffAt ℝ ∞ s.symm z ∧
      (∀ i,ContDiffAt ℝ ∞ (speed i) 0 ∧ speed i 0=1) ∧
      ∀ᶠ t in 𝓝 (0:P),∀ i,0<speed i t ∧ surfacePartial i s t=speed i t • v i (s t) := by
  have rev : v 1 z 0*v 0 z 1-v 1 z 1*v 0 z 0≠0 := fun h=>det (by linarith)
  obtain ⟨g,gb,gs,gd,go⟩:=principal_transverse_label (sv 1) (v 0 z) rev
  obtain ⟨h,hb,hs,hd,ho⟩:=principal_transverse_label (sv 0) (v 1 z) det
  apply principal_chart_of_labels sv ![g,h]
  · intro i;fin_cases i;exact gs;exact hs
  · intro i;fin_cases i;exact gb;exact hb
  · intro i;fin_cases i;exact gd;exact hd
  · filter_upwards [go,ho] with y ga ha
    intro i j hij;fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact ga
    · exact ha
    · exact (hij rfl).elim

end
end Ericksen.Variable
