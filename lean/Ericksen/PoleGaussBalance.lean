import Ericksen.PoleVariationCurl
namespace Ericksen.OneTwist
open Set Matrix Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- Equation (P) gives the constant and linear shift coefficients of the
leaf curvature separately, for the actual principal logarithmic derivatives. -/
theorem pole_shift_gauss_legs {d p : V} {L : Fin 3 → V → ℝ} {X : V → V} {n i j : Fin 3}
    (ij : i≠j) (ni : n≠i) (nj : n≠j) (inj : Function.Injective d) (phys : properPhysicalPoleRows d L X n i j p) :
    let t:=fun k=>d k-d n
    ∀ᶠ y in 𝓝 p,t i*poleGaussLeg L i j y+t j*poleGaussLeg L j i y=0 ∧
      -(poleGaussLeg L i j y+poleGaussLeg L j i y)=netShapeRate L n i y*netShapeRate L n j y := by
  intro t
  have nz (k) (kn : k≠n) : t k≠0:=sub_ne_zero.mpr (inj.ne kn)
  have shifts : ∀ᶠ ε in 𝓝 (0:ℝ),∀ k,k≠n → t k+ε≠0 := by
    apply eventually_all.mpr;intro k;by_cases kn : k=n
    · exact Filter.Eventually.of_forall fun _ ne=>False.elim (ne kn)
    have ct : Continuous (fun ε : ℝ=>t k+ε) := continuous_const.add continuous_id
    exact (ct.continuousAt.eventually_ne (by simpa using nz k kn : t k+0≠0)).mono fun ε h _=>h
  obtain ⟨δ,good,δ0⟩:= ((shifts.filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ ε in 𝓝[≠] (0:ℝ),ε≠0 from self_mem_nhdsWithin)).exists
  filter_upwards [phys.2.2,Filter.eventually_all.mpr fun k=>(phys.1 k).eventually_analyticAt] with y obs an
  have row (ε : ℝ) (ok : ∀ k,k≠n → t k+ε≠0) :
      -((t i+ε)*poleGaussLeg L i j y+(t j+ε)*poleGaussLeg L j i y)=ε*netShapeRate L n i y*netShapeRate L n j y := by
    have h:=obs.2.2.2.2.2.2 ε ok
    rw [net_leaf_gauss_eq _ _ ij ni nj ok] at h
    simpa only [poleGaussLeg,netSlope,if_neg ij,if_neg ij.symm,net_log_offdiag L y ij,net_log_offdiag L y ij.symm,
      net_log_offdiag_jet (fun k=>(an k).contDiffAt) i ij,net_log_offdiag_jet (fun k=>(an k).contDiffAt) j ij.symm] using h
  have flat:=row 0 shifts.self_of_nhds
  simp only [add_zero,zero_mul,neg_eq_zero] at flat
  refine ⟨flat,sub_eq_zero.mp ((mul_eq_zero.mp (show δ*(-(poleGaussLeg L i j y+poleGaussLeg L j i y)-
      netShapeRate L n i y*netShapeRate L n j y)=0 by linear_combination row δ good+flat)).resolve_left δ0)⟩

/-- Scalar conversion from the signed double curl of the physical
pencil to the first shifted Gauss coefficient. -/
theorem pole_signed_curvature_balance {s t e f g I J : ℝ} (ns : s≠0) (nt : t≠0)
    (sf : f^2=1) (area : s*t=e*f*g^2) (flat : s*I+t*J=0) :
    let c:= -((-s⁻¹/s)+(-(t/s))*(-t⁻¹/t))*(e*g);
    -((-(e*g)*J)*c+((e*g)*I)*(c*(s/t)))/2=(e*f)*(-(I+J)) := by
  intro c
  have dd : (e*g)^2=e*f*(s*t) := by rw [area];linear_combination -e^2*g^2*sf
  have jval : J= -(s/t)*I := by field_simp [nt];linear_combination flat
  rw [jval]
  calc
    _ = (e*g)^2*((s-t)*I/(s*t^2)) := by dsimp only [c];field_simp [ns,nt];ring
    _ = _ := by rw [dd];field_simp [ns,nt];ring

/-- Taking the second spatial curl of the actual pencil gives its
Cartesian curvature in terms of the two physical principal Gauss legs. -/
theorem pole_developed_gauss_legs {d t p : V} {L : Fin 3 → V → ℝ} {X : V → V} {n i j : Fin 3}
    {e f g : ℝ} {h T : ℝ → ℝ} {K : PartialHomeomorph V V} (ij : i≠j) (ni : n≠i) (nj : n≠j)
    (ns : t i≠0) (nt : t j≠0) (phys : properPhysicalPoleRows d L X n i j p)
    (chart : centeredPoleChart L t X n i j p e f g h T K) :
    let M:=poleVariationEntry L t i j K
    let c:= -((-(t i)⁻¹/t i)+(-(t j/t i))*(-(t j)⁻¹/t j))*(e*g)
    ∀ᶠ z in 𝓝 (K p),poleCartesianCurvature (M 0 0) (M 0 1) (M 1 1) z=
      -((-(e*g)*poleGaussLeg L j i (K.symm z))*c+((e*g)*poleGaussLeg L i j (K.symm z))*(c*(t i/t j)))/2 := by
  intro M c
  let A:=fun (k : Fin 2) x=>netD L j (L i) (K.symm x)*poleInverseRow L K i x k
  let B:=fun (k : Fin 2) x=>netD L i (L j) (K.symm x)*poleInverseRow L K j x k
  have reg (u v) : AnalyticAt ℝ (netD L u (L v) ∘ K.symm) (K p) := by
    apply AnalyticAt.comp _ chart.2.2.2.1
    rw [K.left_inv chart.2.1,funext (netD_eq L u (L v))]
    exact (phys.1 u).neg.rexp'.mul (null_partial_analytic (phys.1 v) u)
  have ab:=Filter.eventually_all.mpr fun k : Fin 2=>
    ((((reg j i).mul (pole_inverse_weights phys chart k).1.1).eventually_analyticAt).and
      (((reg i j).mul (pole_inverse_weights phys chart k).2.1).eventually_analyticAt))
  have symm : M 1 0=M 0 1 := by funext z;dsimp [M,poleVariationEntry,poleDyad];ring
  filter_upwards [ab,(pole_variation_column_curl ij ni nj ns nt phys chart).eventually_nhds,
    pole_structure_jets ij ni nj chart phys.1,Filter.eventually_all.mpr fun k=>Filter.eventually_all.mpr fun m=>
    (pole_tensor_weights phys chart k m).2.1.eventually_analyticAt] with z hab near str hm
  have eq (k : Fin 2) : (fun x=>pd 1 (M 1 k) x-pd 2 (M 0 k) x) =ᶠ[𝓝 z] (fun x=>A k x*c+B k x*(c*(t i/t j))) := by
    filter_upwards [near] with x hx
    rw [show pd 1 (M 1 k) x-pd 2 (M 0 k) x=_ from hx k];dsimp only [A,B,c];ring
  rw [pole_curvature_double_curl hm symm,pole_curl_congr eq,pole_curl_linear (a:=A) (b:=B)
    (fun k=>(hab k).1.differentiableAt) (fun k=>(hab k).2.differentiableAt),
    show poleCurl A z=_ from str.2.2.1,show poleCurl B z=_ from str.2.2.2]
end
end Ericksen.OneTwist
