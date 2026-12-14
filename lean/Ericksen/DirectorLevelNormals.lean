import Ericksen.PhysicalLevelDevelopment
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Repeated
open scoped ContDiff
noncomputable section

/-- The transverse coordinate measures one unit of invariant increment.
Subtracting its two tangential projections gives the precise normal vector,
with its sign fixed by increasing invariant. -/
theorem transverse_director_normal {X : V → V} {u : V → ℝ} {m : V} {t : V}
    (dx : DifferentiableAt ℝ X t) (du : DifferentiableAt ℝ u (X t))
    (label : ∀ᶠ y in 𝓝 t,u (X y)=y 2) (reg : invariantGradient u (X t)≠0)
    (unit : dot m m=1) (perp : dot m (invariantGradient u (X t))=0)
    (cols : pd 0 X t=m ∧ pd 1 X t=crossProduct (invariantGradient u (X t)) m) :
    let g:=invariantGradient u (X t)
    let N:=pd 2 X t
    dot g N=1 ∧ N-dot (pd 0 X t) N • pd 0 X t-(dot (pd 1 X t) N/dot g g) • pd 1 X t=(dot g g)⁻¹ • g := by
  intro g N
  have law : u ∘ X =ᶠ[𝓝 t] (ContinuousLinearMap.proj 2 : V →L[ℝ] ℝ) := label
  have e:=DFunLike.congr_fun (law.fderiv_eq (𝕜:=ℝ)) (basisVector 2)
  rw [fderiv_comp t du dx,(ContinuousLinearMap.proj (2:Fin 3) : V →L[ℝ] ℝ).fderiv,ContinuousLinearMap.comp_apply,invariant_differential] at e
  have lift : dot g N=1 := by simpa [N,g,pd,basisVector] using e
  have parts:=director_frame_resolve reg unit perp N
  change N=dot m N • m + (dot (crossProduct g m) N/dot g g) • crossProduct g m + (dot g N/dot g g) • g at parts
  rw [lift,one_div] at parts
  exact ⟨lift,by rw [cols.1,cols.2]; linear_combination (norm := abel) parts⟩

/-- For the inverse deformation gradient the two chosen normal vectors
have unit length and are perpendicular to the corresponding two tangent
columns. This fixes the normalization of both actual second forms in B.10. -/
theorem both_unit_level_normals {L : V →L[ℝ] V} {u : ℝ} {m g : V}
    (pu : 0<u) (reg : g≠0) (unit : dot m m=1) (perp : dot m g=0)
    (metric : ∀ v h,dot (L v) (L h)=u⁻¹*dot v h+(u^2-u⁻¹)*dot m v*dot m h) :
    let G:=Real.sqrt (dot g g)
    let N:=G⁻¹ • g
    let M:=(Real.sqrt u/G) • L g
    dot N N=1 ∧ dot m N=0 ∧ dot (crossProduct g m) N=0 ∧
    dot M M=1 ∧ dot (L m) M=0 ∧ dot (L (crossProduct g m)) M=0 := by
  intro G N M
  obtain ⟨mw,gw,_,_⟩:=director_frame_metric unit perp
  have wg : dot (crossProduct g m) g=0 := by simpa only [dot,mul_comm] using gw
  have pg : 0<dot g g := lt_of_le_of_ne (Finset.sum_nonneg fun _ _=>mul_self_nonneg _)
    (fun h=>reg (dotProduct_self_eq_zero.mp h.symm))
  have Gsq : G^2=dot g g := Real.sq_sqrt pg.le
  have un : G≠0 := (Real.sqrt_pos.mpr pg).ne'
  have s1 (a : ℝ) (v w : V) : dot (a • v) w=a*dot v w := smul_dotProduct ..
  have s2 (a : ℝ) (v w : V) : dot v (a • w)=a*dot v w := dotProduct_smul ..
  simp only [N,M,s1,s2,metric,perp,wg,mul_zero,add_zero]
  rw [←Gsq]
  have r:=Real.sq_sqrt pu.le
  constructor
  · field_simp [un] <;> ring
  · field_simp [un,pu.ne'];nlinarith [r]

/-- B.10 at the original physical mark, reached from the strain tensor and
its divergence. Both second forms are contractions of the Hessians of the
constructed X and the literal inverse placement composed with X. -/
theorem physical_both_level_shapes {c : Chart} {u : V → ℝ} {m : V → V} {p : ℝ → ℝ} {z : V}
    (patch : repeatedDirectorPatch c u m p z) :
    let b : V:=![0,0,u z]
    ∃ X : PartialHomeomorph V V,b∈X.source ∧ X b=z ∧ ContDiffAt ℝ ∞ X b ∧
      let Y:=inverseCoord c ∘ X
      let G:=fun t=>Real.sqrt (dot (invariantGradient u (X t)) (invariantGradient u (X t)))
      let A:=fun t=>dot (pd 0 (X : V → V) t) (pd 2 (X : V → V) t)
      let D:=fun t=>dot (pd 1 (X : V → V) t) (pd 2 (X : V → V) t)
      let q:=(p (u z)-1)/((u z)⁻¹^2-u z)
      let α:=dot (m z) (directorCurl m z)
      let τ:=(α+pd 0 D b-2*D b*pd 0 G b/G b)/2
      let ℓ:=pd 1 D b/G b-pd 2 G b+A b*pd 0 G b-D b*pd 1 G b/(G b)^2
      let B:=adaptedBending X b (G b) (A b) (D b) (G b)
      let H:=adaptedBending Y b (G b) (A b) (D b) (Real.sqrt (u z)*G b)
      B 0 0=q*G b ∧ B 0 1=G b*τ ∧ B 1 1=(G b)^2*ℓ ∧
      H 0 0=(u z)^2*(Real.sqrt (u z)*G b*(q-(u z)⁻¹)) ∧
      H 0 1=u z*(G b/Real.sqrt (u z))*(τ/u z+((u z)^3-1)/(2*u z)*α) ∧
      H 1 1=(G b/Real.sqrt (u z))^2*(Real.sqrt (u z)*(ℓ+G b/(2*u z))) := by
  intro b
  obtain ⟨X,hb,mark,sx,_,sy,sg,sa,sd,pg,cx,cy,flow⟩:=physical_level_developments patch
  refine ⟨X,hb,mark,sx,?_⟩
  have eq:=both_measured_shapes (sx.of_le (by decide)) (sy.of_le (by decide)) (sg.differentiableAt (by decide))
    (sa.differentiableAt (by decide)) (sd.differentiableAt (by decide)) pg patch.2.2.2.2.self_of_nhds.1 cx cy
  obtain ⟨_,_,_,_,q,a⟩:=flow.self_of_nhds
  dsimp only at eq ⊢
  rw [q,a] at eq
  simpa only [b,mark,Matrix.cons_val_two] using eq

end
end Ericksen.Variable
