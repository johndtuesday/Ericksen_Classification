import Ericksen.UmbilicDirectorObstruction
import Ericksen.CylinderRadiusFibre
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- From a simple positive spectrum and both force balances, every
spectral projector force is normal. The coefficient is pointwise. -/
theorem simple_spectral_projectors_normal {u : V → ℝ} {d : Fin 3 → ℝ → ℝ} {P : Fin 3 → V → Mat} {p q : ℝ → ℝ} {z : V}
    (patch : simpleNormalSpectralBalance u d P p q z)
    (simple : ∀ᶠ x in 𝓝 z,Function.Injective (fun i=>d i (u x))) :
    ∀ᶠ x in 𝓝 z,∃ h : V,∀ i,divergence (P i) x=h i • increasingLevelNormal u x := by
  obtain ⟨su,reg,sm,law⟩:=patch
  have rows:=simple_projector_moment_rows d P p q _ (((su.of_le (show (1:WithTop ℕ∞)≤∞ by decide)).eventually (by decide)).mono fun _ s=>s.differentiableAt (by decide)) sm law
  obtain ⟨_,_,unit⟩:=regular_gradient_normalization su reg
  filter_upwards [rows,simple,law,unit] with x r inj ph nx
  obtain ⟨v,h⟩:=simple_projector_forces (fun i=>d i (u x)) ![0,p (u x)-deriv (d 0) (u x),q (u x)-deriv (fun s=>(d 0 s)⁻¹) (u x)]
    (fun i=>divergence (P i) x) (invariantGradient u x) ph.1 inj ⟨by simpa only [Matrix.cons_val_zero,zero_smul] using r.1,r.2⟩
  exact ⟨fun i=>v i*Real.sqrt (dot (invariantGradient u x) (invariantGradient u x)),fun i=>
    (h i).trans ((congrArg (v i • ·) nx.2.1).trans (smul_smul ..))⟩

/-- A measured smooth tangent unit principal line at simple spectrum
is parallel for the surface connection in every tangential direction. -/
theorem simple_tangent_principal_parallel {u : V → ℝ} {d : Fin 3 → ℝ → ℝ} {P : Fin 3 → V → Mat} {p q : ℝ → ℝ} {z : V}
    (patch : simpleNormalSpectralBalance u d P p q z) (simple : ∀ᶠ x in 𝓝 z,Function.Injective (fun i=>d i (u x)))
    (i : Fin 3) {m : V → V} (sm : ContDiffAt ℝ ∞ m z)
    (line : ∀ᶠ x in 𝓝 z,P i x=axialTensor 0 1 (m x) ∧ dot (m x) (m x)=1 ∧ dot (m x) (increasingLevelNormal u x)=0) :
    ∀ᶠ x in 𝓝 z,(jac m x).trace=0 ∧ ∀ v : V,dot v (increasingLevelNormal u x)=0 →
      ∃ a : ℝ,fderiv ℝ m x v=a • increasingLevelNormal u x := by
  obtain ⟨_,sn,_⟩:=regular_gradient_normalization patch.1 patch.2.1
  obtain ⟨_,_,_,_,_,_,_,dist,_⟩:=simple_normal_spectral_distance patch
  filter_upwards [simple_spectral_projectors_normal patch simple,eventually_eventually_nhds.mpr line,dist,
    (sm.of_le (show (1:WithTop ℕ∞)≤∞ by decide)).eventually (by decide),(sn.of_le (show (1:WithTop ℕ∞)≤∞ by decide)).eventually (by decide)] with x coeff near shape dm dn
  obtain ⟨h,row⟩:=coeff
  have force:=(germ_divergence_equal _ _ (near.mono fun _ k=>k.1)).symm.trans (row i)
  have dM:=dm.differentiableAt (by decide)
  have jets:=tangent_projector_balance dM (near.mono fun _ h=>h.2.1) near.self_of_nhds.2.2 force
  exact ⟨jets.1,tangent_director_parallel dM (dn.differentiableAt (by decide)) (near.mono fun _ h=>h.2) shape.2.2.1 shape.2.2.2.1 jets.1 jets.2⟩

/-- Simple-spectrum B.3 precludes spherical layers from the spectral
balances, one actual tangent director, and the umbilic derivative
equation. A nonzero curvature at the marked particle is impossible. -/
theorem simple_spectral_umbilic_exclusion {u : V → ℝ} {d : Fin 3 → ℝ → ℝ} {P : Fin 3 → V → Mat} {p q : ℝ → ℝ} {z : V}
    (patch : simpleNormalSpectralBalance u d P p q z) (simple : ∀ᶠ x in 𝓝 z,Function.Injective (fun i=>d i (u x)))
    (i : Fin 3) {m : V → V} (sm : ContDiffAt ℝ ∞ m z)
    (line : ∀ᶠ x in 𝓝 z,P i x=axialTensor 0 1 (m x) ∧ dot (m x) (m x)=1 ∧ dot (m x) (increasingLevelNormal u x)=0)
    {k : V → ℝ} (dk : DifferentiableAt ℝ k z)
    (shape : ∀ᶠ x in 𝓝 z,∀ v : V,dot v (increasingLevelNormal u x)=0 → fderiv ℝ (increasingLevelNormal u) x v=k x • v) :
    k z=0 := by
  classical
  let n:=increasingLevelNormal u
  obtain ⟨_,sn,_⟩:=regular_gradient_normalization patch.1 patch.2.1
  obtain ⟨_,_,_,_,_,_,_,dist,_⟩:=simple_normal_spectral_distance patch
  let g:=fun x=>dot (divergence (P i) x) (n x)
  apply umbilic_director_zero_curvature (m:=m) (n:=n) (a:=g) (sm.of_le (by decide)) (sn.of_le (by decide)) dk
  filter_upwards [simple_spectral_projectors_normal patch simple,eventually_eventually_nhds.mpr line,dist,shape] with x coeff near normal sh
  obtain ⟨a,eq⟩:=coeff
  have read : g x=a i:=by
    unfold g;rw [eq];change dotProduct (_ • _) _=_;rw [smul_dotProduct];change a i*dot (n x) (n x)=_;rw [normal.2.2.1,mul_one]
  refine ⟨near.self_of_nhds.2.1,near.self_of_nhds.2.2,normal.2.2.1,normal.2.2.2.1,?_,sh⟩
  rw [read];exact (germ_divergence_equal _ _ (near.mono fun _ e=>e.1)).symm.trans (eq i)

/-- On parallel planes every actual smooth tangent principal director
is a single smooth vector-valued profile of the invariant on a neighborhood. -/
theorem simple_planar_director_profile {u : V → ℝ} {d : Fin 3 → ℝ → ℝ} {P : Fin 3 → V → Mat} {p q : ℝ → ℝ} {z : V}
    (patch : simpleNormalSpectralBalance u d P p q z) (simple : ∀ᶠ x in 𝓝 z,Function.Injective (fun i=>d i (u x)))
    (i : Fin 3) {m : V → V} (sm : ContDiffAt ℝ ∞ m z)
    (line : ∀ᶠ x in 𝓝 z,P i x=axialTensor 0 1 (m x) ∧ dot (m x) (m x)=1 ∧ dot (m x) (increasingLevelNormal u x)=0)
    {N : V} (plane : ∀ᶠ x in 𝓝 z,increasingLevelNormal u x=N) :
    ∃ M : ℝ → V,ContDiffAt ℝ ∞ M (u z) ∧ ∀ᶠ x in 𝓝 z,m x=M (u x) := by
  obtain ⟨_,_,norm⟩:=regular_gradient_normalization patch.1 patch.2.1
  have par:=simple_tangent_principal_parallel patch simple i sm line
  have tangent : ∀ᶠ x in 𝓝 z,∀ v : V,fderiv ℝ u x v=0 → fderiv ℝ m x v=0:=by
    have fix : (fun x=>dot (m x) N) =ᶠ[𝓝 z] fun _=>(0:ℝ):=(line.and plane).mono fun _ e=>e.2 ▸ e.1.2.2
    filter_upwards [fix.eventuallyEq_nhds,par,norm,plane,(sm.of_le (show (1:WithTop ℕ∞)≤∞ by decide)).eventually (by decide)] with x eq pr nx hx dx
    intro v hv
    rw [invariant_differential,nx.2.1] at hv
    have tv:= (mul_eq_zero.mp ((smul_dotProduct ..).symm.trans hv)).resolve_left nx.1.ne'
    obtain ⟨a,da⟩:=pr.2 v ((dotProduct_comm ..).trans tv)
    have der:=DFunLike.congr_fun (eq.fderiv_eq (𝕜:=ℝ)) v
    have dotd:=Ericksen.Tilt.dot_derivative (fun _=>v) m (fun _=>N) (dx.differentiableAt (by decide)) (differentiableAt_const _)
    change fderiv ℝ (fun y=>dot (m y) N) x v=dot (fderiv ℝ m x v) N+dot (m x) (fderiv ℝ (fun _:V=>N) x v) at dotd
    rw [fderiv_const] at der;rw [der,fderiv_const,da,←hx] at dotd
    change 0=dotProduct (_ • _) _+dotProduct _ 0 at dotd
    rw [smul_dotProduct,dotProduct_zero,add_zero] at dotd
    change 0=a*dot (increasingLevelNormal u x) (increasingLevelNormal u x) at dotd;rw [nx.2.2,mul_one] at dotd
    rw [da,←dotd,zero_smul]
  have each (j : Fin 3) := regular_scalar_factor patch.1 patch.2.1 (contDiffAt_pi.mp sm j) (show ∀ᶠ x in 𝓝 z,∀ v : V,fderiv ℝ u x v=0 → fderiv ℝ (fun y=>m y j) x v=0 by
    filter_upwards [tangent,(sm.of_le (show (1:WithTop ℕ∞)≤∞ by decide)).eventually (by decide)] with x h dx
    intro v hv
    have eq:=DFunLike.congr_fun ((hasFDerivAt_pi'.mp (dx.differentiableAt (by decide)).hasFDerivAt j).fderiv) v
    exact eq.trans (congrFun (h v hv) j))
  choose M sM value using each
  exact ⟨fun t j=>M j t,contDiffAt_pi.mpr sM,(Filter.eventually_all.mpr value).mono fun x h=>funext h⟩
end
end Ericksen.Variable
