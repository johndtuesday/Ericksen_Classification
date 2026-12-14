import Ericksen.DirectorLayerTransport
import Ericksen.MarkedReadingInverse
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Repeated
open scoped ContDiff
noncomputable section

/-- Complete any smooth regular scalar invariant to a local Cartesian
coordinate system with that scalar as its last coordinate. -/
theorem regular_scalar_coordinate {u : V → ℝ} {z : V} (su : ContDiffAt ℝ ∞ u z) (reg : invariantGradient u z≠0) :
    ∃ e : PartialHomeomorph V V,z∈e.source ∧ ContDiffAt ℝ ∞ e z ∧ ContDiffAt ℝ ∞ e.symm (e z) ∧
      ∀ y,e y 2=u y := by
  obtain ⟨i,hi⟩ : ∃ i,pd i u z≠0:=by by_contra! h;exact reg (funext h)
  let F (a b : Fin 3) (y : V) : V:=![y a,y b,u y]
  have smooth (a b : Fin 3) : ContDiffAt ℝ ∞ (F a b) z:=by
    apply contDiffAt_pi.mpr;intro k;fin_cases k
    · exact (ContinuousLinearMap.proj (R:=ℝ) a : V →L[ℝ] ℝ).contDiff.contDiffAt
    · exact (ContinuousLinearMap.proj (R:=ℝ) b : V →L[ℝ] ℝ).contDiff.contDiffAt
    · exact su
  have jacF (a b : Fin 3) : jac (F a b) z=(![basisVector a,basisVector b,invariantGradient u z] : Mat):=by
    ext k j
    have h:=(hasFDerivAt_pi'.mp ((smooth a b).differentiableAt (by decide)).hasFDerivAt k).fderiv
    change fderiv ℝ (fun y=>F a b y k) z=_ at h
    have e:=DFunLike.congr_fun h (basisVector j)
    change fderiv ℝ (fun y=>F a b y k) z (basisVector j)=jac (F a b) z k j at e
    rw [←e];fin_cases k
    · change fderiv ℝ (fun y : V=>y a) z (basisVector j)=_
      rw [show fderiv ℝ (fun y : V=>y a) z=_ from (ContinuousLinearMap.proj (R:=ℝ) a : V →L[ℝ] ℝ).hasFDerivAt.fderiv];simp [basisVector,eq_comm]
    · change fderiv ℝ (fun y : V=>y b) z (basisVector j)=_
      rw [show fderiv ℝ (fun y : V=>y b) z=_ from (ContinuousLinearMap.proj (R:=ℝ) b : V →L[ℝ] ℝ).hasFDerivAt.fderiv];simp [basisVector,eq_comm]
    · rfl
  have pick : ∃ a b : Fin 3,(jac (F a b) z).det≠0:=by
    fin_cases i
    · exact ⟨1,2,by simpa [jacF,det_fin_three,basisVector,invariantGradient] using hi⟩
    · exact ⟨2,0,by simpa [jacF,det_fin_three,basisVector,invariantGradient] using hi⟩
    · exact ⟨0,1,by simpa [jacF,det_fin_three,basisVector,invariantGradient] using hi⟩
  obtain ⟨a,b,h⟩:=pick
  obtain ⟨e,eq,hz,back⟩:=marked_reading_inverse (smooth a b) h
  exact ⟨e,hz,eq ▸ smooth a b,by simpa only [eq] using back,fun y=>by rw [show e y=F a b y from congrFun eq y];rfl⟩

/-- A smooth measurement annihilating the tangent kernels of a regular
scalar on an ambient germ is one smooth function of that scalar. -/
theorem regular_scalar_factor {u F : V → ℝ} {z : V} (su : ContDiffAt ℝ ∞ u z) (reg : invariantGradient u z≠0)
    (sf : ContDiffAt ℝ ∞ F z)
    (tan : ∀ᶠ y in 𝓝 z,∀ v : V,fderiv ℝ u y v=0 → fderiv ℝ F y v=0) :
    ∃ g : ℝ → ℝ,ContDiffAt ℝ ∞ g (u z) ∧ ∀ᶠ y in 𝓝 z,F y=g (u y) := by
  obtain ⟨e,hz,se,si,last⟩:=regular_scalar_coordinate su reg
  let b:=e z;let X:V → V:=e.symm
  have back : X b=z:=e.left_inv hz
  have lim : Tendsto X (𝓝 b) (𝓝 z):=by
    have t : Tendsto X (𝓝 b) (𝓝 (X b)):=si.continuousAt.tendsto
    rwa [back] at t
  have suX : ∀ᶠ q in 𝓝 b,u (X q)=q 2:=Filter.mem_of_superset (e.open_target.mem_nhds (e.map_source hz)) fun q h=>by
    change u (e.symm q)=q 2;rw [←last,e.right_inv h]
  have data : ∀ᶠ q in 𝓝 b,DifferentiableAt ℝ (F ∘ X) q ∧ pd 0 (F ∘ X) q=0 ∧ pd 1 (F ∘ X) q=0:=by
    filter_upwards [eventually_eventually_nhds.mpr suX,lim.eventually tan,
      (si.of_le (show (1:WithTop ℕ∞)≤∞ by decide)).eventually (by decide),
      lim.eventually ((sf.of_le (show (1:WithTop ℕ∞)≤∞ by decide)).eventually (by decide)),
      lim.eventually ((su.of_le (show (1:WithTop ℕ∞)≤∞ by decide)).eventually (by decide))] with q law tf dx df du
    have deriv (i : Fin 3) (hi : i≠2) : pd i (F ∘ X) q=0:=by
      unfold pd;rw [fderiv_comp q (df.differentiableAt (by decide)) (dx.differentiableAt (by decide)),ContinuousLinearMap.comp_apply]
      apply tf
      have eq : u ∘ X =ᶠ[𝓝 q] fun v=>v 2:=law
      have h:=DFunLike.congr_fun (eq.fderiv_eq (𝕜:=ℝ)) (basisVector i)
      rw [fderiv_comp q (du.differentiableAt (by decide)) (dx.differentiableAt (by decide)),show fderiv ℝ (fun v : V=>v 2) q=_ from (ContinuousLinearMap.proj (R:=ℝ) (2:Fin 3) : V →L[ℝ] ℝ).hasFDerivAt.fderiv] at h
      simpa [basisVector,hi,Ne.symm hi] using h
    exact ⟨(df.differentiableAt (by decide)).comp q (dx.differentiableAt (by decide)),deriv 0 (by decide),deriv 1 (by decide)⟩
  let sec:=fun t : ℝ=>(![b 0,b 1,t] : V)
  have ds : ContDiff ℝ ∞ sec:=by apply contDiff_pi.mpr;intro i;fin_cases i;exact contDiff_const;exact contDiff_const;exact contDiff_id
  have mark : sec (u z)=b:=by ext i;fin_cases i <;> simp [sec,b,last]
  have comp : ContDiffAt ℝ ∞ (F ∘ X) b:=ContDiffAt.comp (g:=F) (f:=X) b (back.symm ▸ sf) si
  refine ⟨(F ∘ X) ∘ sec,ContDiffAt.comp (g:=F ∘ X) (f:=sec) (u z) (mark.symm ▸ comp) ds.contDiffAt,?_⟩
  filter_upwards [se.continuousAt.tendsto.eventually (zero_horizontal_profile data),e.open_source.mem_nhds hz] with x h hx
  change F (e.symm (e x))=F (X ![b 0,b 1,e x 2]) at h
  simpa only [e.left_inv hx,last] using h
end
end Ericksen.Variable
