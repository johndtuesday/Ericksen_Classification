import Ericksen.PoleCoframeJets
import Ericksen.PoleStructureEquations
namespace Ericksen.OneTwist
open Set Matrix Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- Principal logarithmic derivative and its Riccati combination in one
leaf direction. This is the coefficient of its gap in the leaf Gauss reading. -/
def poleGaussLeg (L : Fin 3 → V → ℝ) (i j : Fin 3) (y : V) :=
  netD L i (netD L i (L j)) y+(netD L i (L j) y)^2

/-- Both physical coframe structure coefficients and their weighted curls,
with the same oriented area factor in all four equations. -/
theorem pole_structure_jets {t p : V} {L : Fin 3 → V → ℝ} {X : V → V} {n i j : Fin 3}
    {e f g : ℝ} {h T : ℝ → ℝ} {K : PartialHomeomorph V V} (ij : i≠j) (ni : n≠i) (nj : n≠j)
    (chart : centeredPoleChart L t X n i j p e f g h T K) (reg : ∀ m,AnalyticAt ℝ (L m) p) :
    let a:=poleInverseRow L K i
    let b:=poleInverseRow L K j
    let A:=netD L j (L i) ∘ K.symm
    let B:=netD L i (L j) ∘ K.symm
    ∀ᶠ z in 𝓝 (K p),poleCurl (fun k x=>a x k) z= -A z*(e*g) ∧
      poleCurl (fun k x=>b x k) z=B z*(e*g) ∧
      poleCurl (fun k x=>A x*a x k) z= -(e*g)*poleGaussLeg L j i (K.symm z) ∧
      poleCurl (fun k x=>B x*b x k) z=(e*g)*poleGaussLeg L i j (K.symm z) := by
  intro a b A B
  have rate (u v) : AnalyticAt ℝ (netD L u (L v)) p := by
    rw [funext (netD_eq L u (L v))];exact (reg u).neg.rexp'.mul (null_partial_analytic (reg v) u)
  have one : AnalyticAt ℝ (fun _ : V=>(1:ℝ)) p:=analyticAt_const
  have zero (u y) : netD L u (fun _=>1) y=0:=by simp [netD_eq,pd]
  filter_upwards [pole_scaled_structure ij ni nj chart (reg i) (reg j) one one,
    pole_scaled_structure ij ni nj chart (reg i) (reg j) (rate j i) (rate i j)] with z plain weighted
  dsimp only at plain weighted
  simp only [zero,one_mul,zero_add] at plain
  refine ⟨plain.1.trans (by dsimp [A];ring),plain.2.trans (by dsimp [B];ring),?_,?_⟩
  · simpa only [A,a,Function.comp_apply,poleGaussLeg,pow_two] using weighted.1
  · simpa only [B,b,Function.comp_apply,poleGaussLeg,pow_two] using weighted.2

/-- The measured first variation has a prescribed Cartesian curl on each
column throughout the chart. This is an identity of germs for subsequent
differentiation, including the indefinite middle pole. -/
theorem pole_variation_column_curl {d t p : V} {L : Fin 3 → V → ℝ} {X : V → V} {n i j : Fin 3}
    {e f g : ℝ} {h T : ℝ → ℝ} {K : PartialHomeomorph V V} (ij : i≠j) (ni : n≠i) (nj : n≠j)
    (ns : t i≠0) (nt : t j≠0) (phys : properPhysicalPoleRows d L X n i j p)
    (chart : centeredPoleChart L t X n i j p e f g h T K) :
    let M:=poleVariationEntry L t i j K
    let c:= -((-(t i)⁻¹/t i)+(-(t j/t i))*(-(t j)⁻¹/t j))*(e*g)
    ∀ᶠ z in 𝓝 (K p),∀ k,pd 1 (M 1 k) z-pd 2 (M 0 k) z=c*(
      netD L j (L i) (K.symm z)*poleInverseRow L K i z k+
      (t i/t j)*netD L i (L j) (K.symm z)*poleInverseRow L K j z k) := by
  intro M c
  have gram:= (pole_measured_inverse_rows chart).mono fun z h=>
    (show poleDot e f (poleInverseRow L K i z) (poleInverseRow L K i z)=t i ∧
      poleDot e f (poleInverseRow L K j z) (poleInverseRow L K j z)=t j ∧
      poleDot e f (poleInverseRow L K i z) (poleInverseRow L K j z)=0 by
        simpa only [poleDot,pow_two,←mul_assoc] using h.2.2)
  have regs := Filter.eventually_all.mpr fun k : Fin 2=>
    ((pole_inverse_weights phys chart k).1.1.eventually_analyticAt.and (pole_inverse_weights phys chart k).2.1.eventually_analyticAt)
  have ne : e≠0:=by intro eq;have h:=chart.2.2.2.2.1;rw [eq] at h;norm_num at h
  filter_upwards [regs,gram.eventually_nhds,pole_coframe_area chart,pole_structure_jets ij ni nj chart phys.1] with z re gr area str
  intro k
  exact pole_dyad_column_jet (fun m=>⟨(re m).1.differentiableAt,(re m).2.differentiableAt⟩) gr
    (area.trans_ne (mul_ne_zero ne chart.2.2.2.2.2.2.1.ne')) ns nt str.1 str.2.1 _ _ k

/-- The linear Cartesian curvature of a symmetric spatial tensor is minus
one half the second curl. Its mixed derivative is justified at the mark. -/
theorem pole_curvature_double_curl {M : Fin 2 → Fin 2 → V → ℝ} {z : V}
    (reg : ∀ k m,AnalyticAt ℝ (M k m) z) (symm : M 1 0=M 0 1) :
    poleCartesianCurvature (M 0 0) (M 0 1) (M 1 1) z=
      -poleCurl (fun k x=>pd 1 (M 1 k) x-pd 2 (M 0 k) x) z/2 := by
  unfold poleCartesianCurvature poleCurl
  dsimp only
  rw [symm]
  have diff k m j:=(null_partial_analytic (reg k m) j).differentiableAt
  rw [(null_partial_rules (diff 1 1 1) (diff 0 1 2) 1).2.1,
    (null_partial_rules (diff 0 1 1) (diff 0 0 2) 2).2.1,pd_commute (reg 0 1).contDiffAt 2 1];ring

/-- Spatial curl commutes with a constant linear combination of two
differentiable one-forms. -/
theorem pole_curl_linear {a b : Fin 2 → V → ℝ} {z : V} (ra : ∀ k,DifferentiableAt ℝ (a k) z)
    (rb : ∀ k,DifferentiableAt ℝ (b k) z) (u v : ℝ) :
    poleCurl (fun k x=>a k x*u+b k x*v) z=poleCurl a z*u+poleCurl b z*v := by
  unfold poleCurl;rw [null_constant_linear_jet (ra 1) (rb 1),null_constant_linear_jet (ra 0) (rb 0)];ring
end
end Ericksen.OneTwist
