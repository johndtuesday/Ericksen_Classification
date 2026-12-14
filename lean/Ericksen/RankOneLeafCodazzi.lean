import Ericksen.UniaxialShapeKernel
import Ericksen.NormalChartCalculus
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Compatibility Ericksen.Plane Ericksen.Tilt
open scoped ContDiff
noncomputable section

/-- Differentiating two principal-direction equations for the Cartesian normal
and commuting its second derivative gives the ambient vector Codazzi equation. -/
theorem ruling_codazzi_difference {D T n : V→V} {k : V→ℝ} {x : V}
    (sn : ContDiffAt ℝ 2 n x) (dD : DifferentiableAt ℝ D x) (dT : DifferentiableAt ℝ T x)
    (dk : DifferentiableAt ℝ k x) (shape : ∀ᶠ y in 𝓝 x,dir D n y=0 ∧ dir T n y=k y • T y) :
    k x • dir D T x+along D k x • T x=fderiv ℝ n x (dir D T x-dir T D x) := by
  have dn:=(sn.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
  have chain (U Z : V→V) (dZ : DifferentiableAt ℝ Z x) :
      dir U (dir Z n) x=fderiv ℝ (fderiv ℝ n) x (U x) (Z x)+fderiv ℝ n x (dir U Z x) := by
    unfold dir
    rw [fderiv_clm_apply dn dZ];simp [add_comm]
  have e₁ : dir D (dir T n) x=dir D (fun y=>k y • T y) x := by
    have h : dir T n =ᶠ[𝓝 x] fun y=>k y • T y := shape.mono fun _ a=>a.2
    exact DFunLike.congr_fun (h.fderiv_eq (𝕜:=ℝ)) _
  have e₂ : dir T (dir D n) x=0 := by
    have h : dir D n =ᶠ[𝓝 x] fun _=>0 := shape.mono fun _ a=>a.1
    unfold dir;rw [show (fun y=>fderiv ℝ n y (D y))=dir D n from rfl,h.fderiv_eq];simp
  rw [dir_smul _ _ _ dk dT,chain D T dT] at e₁
  rw [chain T D dD,sn.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) (T x) (D x)] at e₂
  rw [map_sub,←e₁,eq_neg_of_add_eq_zero_left e₂];abel

/-- The skew relations measured in an orthonormal moving frame follow by
differentiating the local Gram identities in any ambient direction. -/
theorem ruling_frame_skew {e : Fin 3→V→V} {x : V} (d : ∀ i,DifferentiableAt ℝ (e i) x)
    (gr : ∀ᶠ y in 𝓝 x,gram (fun i=>e i y) (fun _=>1)) (U : V→V) (i j : Fin 3) :
    dot (dir U (e i) x) (e j x)+dot (dir U (e j) x) (e i x)=0 := by
  have law : (fun y=>dot (e i y) (e j y)) =ᶠ[𝓝 x] fun _=>if i=j then (1:ℝ) else 0 := gr.mono fun _ h=>h i j
  rw [show dot (dir U (e j) x) (e i x)=dot (e i x) (dir U (e j) x) from dotProduct_comm ..,←dot_derivative _ _ _ (d i) (d j)]
  unfold along;rw [law.fderiv_eq];simp

/-- On a differentiable orthonormal principal frame on a rank-one patch,
the null direction has zero ambient acceleration and transports the other
curvature by Dk = −bk, with b measured from the derivative of D along T. -/
theorem ruling_geodesic_curvature {e : Fin 3→V→V} {k : V→ℝ} {x : V}
    (sn : ContDiffAt ℝ 2 (e 2) x) (d : ∀ i,DifferentiableAt ℝ (e i) x)
    (dk : DifferentiableAt ℝ k x) (nz : k x≠0) (gr : ∀ᶠ y in 𝓝 x,gram (fun i=>e i y) (fun _=>1))
    (shape : ∀ᶠ y in 𝓝 x,dir (e 0) (e 2) y=0 ∧ dir (e 1) (e 2) y=k y • e 1 y) :
    dir (e 0) (e 0) x=0 ∧ along (e 0) k x= -dot (dir (e 1) (e 0) x) (e 1 x)*k x := by
  let c (a i j : Fin 3):=dot (dir (e a) (e i) x) (e j x)
  have skew (a i j : Fin 3) : c a i j+c a j i=0 := ruling_frame_skew d gr _ _ _
  have diag (a i : Fin 3) : c a i i=0 := by linarith only [skew a i i]
  have g (i j : Fin 3) : dotProduct (e i x) (e j x)=if i=j then 1 else 0 := gr.self_of_nhds i j
  obtain ⟨nul,curv⟩:=shape.self_of_nhds
  have n0 (i : Fin 3) : c 0 2 i=0 := by change dotProduct _ _=_;rw [nul,zero_dotProduct]
  have n1 : c 1 2 0=0 := by change dotProduct _ _=_;rw [curv,smul_dotProduct,g];norm_num
  have v2 : c 0 1 2=0 := by linarith only [skew 0 1 2,n0 1]
  have d2 : c 1 0 2=0 := by linarith only [skew 1 0 2,n1]
  let w:=dir (e 0) (e 1) x-dir (e 1) (e 0) x
  have read (i : Fin 3) : dotProduct w (e i x)=c 0 1 i-c 1 0 i := sub_dotProduct ..
  have dec : w=c 0 1 0 • e 0 x-c 1 0 1 • e 1 x := by
    apply sub_eq_zero.mp
    apply (basis_tests gr.self_of_nhds (fun _=>one_ne_zero)).2
    intro i
    change dotProduct (w-(_-_)) (e i x)=0
    rw [sub_dotProduct,read,sub_dotProduct,smul_dotProduct,smul_dotProduct,g,g]
    fin_cases i <;> simp +decide [diag,v2,d2]
  have eq:=ruling_codazzi_difference sn (d 0) (d 1) dk shape
  change _=fderiv ℝ (e 2) x w at eq
  rw [dec,map_sub,map_smul,map_smul,show fderiv ℝ (e 2) x (e 0 x)=0 from nul,
    show fderiv ℝ (e 2) x (e 1 x)=_ from curv,smul_zero,zero_sub] at eq
  have component (i : Fin 3) := congrArg (fun v : V=>dotProduct v (e i x)) eq
  have proj (i : Fin 3) : k x*c 0 1 i+along (e 0) k x*(if (1:Fin 3)=i then 1 else 0)=
      -(c 1 0 1*(k x*(if (1:Fin 3)=i then 1 else 0))) := by
    simpa only [add_dotProduct,smul_dotProduct,neg_dotProduct,smul_eq_mul,g] using component i
  have z : c 0 1 0=0 := (mul_eq_zero.mp (by simpa +decide using proj 0 : k x*c 0 1 0=0)).resolve_left nz
  refine ⟨(basis_tests gr.self_of_nhds (fun _=>one_ne_zero)).2 _ (fun i=>?_ ),?_⟩
  · change c 0 0 i=0;fin_cases i
    · exact diag 0 0
    · change c 0 0 1=0;linarith only [skew 0 0 1,z]
    · change c 0 0 2=0;linarith only [skew 0 0 2,n0 0]
  · simpa +decide [diag,neg_mul] using proj 1

end
end Ericksen.Repeated
