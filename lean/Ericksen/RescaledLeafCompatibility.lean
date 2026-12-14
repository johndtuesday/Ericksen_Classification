import Ericksen.FrozenLevelCoordinates
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Repeated
noncomputable section

/-- Measured first and second forms on the single leaf through z with
two constant tangent scale factors. Nearby transverse leaves are unrestricted. -/
def scaledLeafForms (X N : V → V) (G p b h : V → ℝ) (L M : ℝ) (z : V) : Prop :=
  ∀ᶠ y in 𝓝 z,y 2=z 2 →
    let S:=pd 0 X y;let T:=pd 1 X y;let n:=N y
    dot S S=L^2 ∧ dot S T=0 ∧ dot T T=(M*G y)^2 ∧ dot S n=0 ∧ dot T n=0 ∧ dot n n=1 ∧
    dot (pd 0 (pd 0 X) y) n=L^2*p y ∧ dot (pd 0 (pd 1 X) y) n=L*M*G y*b y ∧
    dot (pd 1 (pd 1 X) y) n=(M*G y)^2*h y

/-- Gauss and both Codazzi equations of the fixed reference level in its
original coordinate labels. Applying L = u and M = 1/sqrt(u) restores
the physical factors in B.11–B.12. -/
theorem scaled_leaf_compatibility {X N : V → V} {G p b h : V → ℝ} {z : V} {L M : ℝ}
    (sX : ContDiffAt ℝ 3 X z) (sN : DifferentiableAt ℝ N z) (sG : ContDiffAt ℝ 2 G z)
    (sp : DifferentiableAt ℝ p z) (sb : DifferentiableAt ℝ b z) (sh : DifferentiableAt ℝ h z)
    (ng : 0<G z) (l : L≠0) (m : M≠0) (data : scaledLeafForms X N G p b h L M z) :
    G z*pd 0 b z+2*pd 0 G z*b z=(L/M)*pd 1 p z ∧
    G z*pd 0 h z=(L/M)*pd 1 b z+pd 0 G z*(p z-h z) ∧
    (p z*h z-b z^2)*(L^2*G z)= -pd 0 (pd 0 G) z := by
  let k : V:=![L⁻¹,M⁻¹,0]
  let R:=levelReparam k z
  have fix : R z=z := by simp [R,levelReparam]
  have height (t : V) : R t 2=z 2 := by
    change z 2+linear (diagonal k) (t-z) 2=z 2;simp [linear_apply,Matrix.mulVec,dotProduct,k,Matrix.diagonal_apply]
  have sr : ContDiff ℝ 3 R := contDiff_const.add ((linear (diagonal k)).contDiff.comp (contDiff_id.sub contDiff_const))
  have lim : Tendsto R (𝓝 z) (𝓝 z) := by simpa only [fix] using sr.continuous.tendsto z
  have forms : immersedLeafForms (X ∘ R) (N ∘ R) (G ∘ R) (p ∘ R) (b ∘ R) (h ∘ R) z := by
    filter_upwards [lim.eventually data,lim.eventually (sX.eventually (by decide))] with t d s
    obtain ⟨ss,st,tt,sn,tn,nn,xx,xy,yy⟩:=d (height t)
    have v (i) := reparam_partial k z t (s.differentiableAt (by decide)) i
    have vv (i j) := reparam_second k z t (s.of_le (by decide)) i j
    have a (r : ℝ) (x y : V) : dot (r • x) y=r*dot x y := smul_dotProduct ..
    have c (r : ℝ) (x y : V) : dot x (r • y)=r*dot x y := dotProduct_smul ..
    dsimp only at ss st tt sn tn nn xx xy yy ⊢
    simp only [R] at ss st tt sn tn nn xx xy yy
    simp only [show R=levelReparam k z from rfl,v,vv,a,c,ss,st,tt,sn,tn,nn,xx,xy,yy,Function.comp_apply]
    simp [k] <;> field_simp [l,m] <;> ring_nf <;> simp
  have dr:=sr.differentiable (by decide) z
  have dh {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V → E} (d : DifferentiableAt ℝ f z) :
      DifferentiableAt ℝ (f ∘ R) z := (fix.symm ▸ d : DifferentiableAt ℝ f (R z)).comp _ dr
  obtain ⟨c1,c2,g⟩:=immersed_leaf_compatibility ((fix.symm ▸ sX : ContDiffAt ℝ 3 X (R z)).comp z sr.contDiffAt)
    (dh sN) ((fix.symm ▸ sG : ContDiffAt ℝ 2 G (R z)).comp z (sr.contDiffAt.of_le (by decide))) (dh sp) (dh sb) (dh sh)
    (show 0<(G ∘ R) z from by simp [fix,ng]) forms
  have r1 {f : V → ℝ} (d : DifferentiableAt ℝ f z) (i : Fin 3) : pd i (f ∘ R) z=k i*pd i f z := by
    simpa only [← show R=levelReparam k z from rfl,fix,smul_eq_mul] using reparam_partial k z z (fix.symm ▸ d : DifferentiableAt ℝ f (R z)) i
  have r2 : pd 0 (pd 0 (G ∘ R)) z=(k 0*k 0)*pd 0 (pd 0 G) z := by
    simpa only [← show R=levelReparam k z from rfl,fix,smul_eq_mul] using reparam_second k z z (fix.symm ▸ sG : ContDiffAt ℝ 2 G (R z)) 0 0
  simp only [r1 sp,r1 sb,r1 sh,r1 (sG.differentiableAt (by decide)),r2,Function.comp_apply,fix] at c1 c2 g
  simp only [k,Matrix.cons_val_zero,Matrix.cons_val_one] at c1 c2 g
  refine ⟨?_,?_,?_⟩
  · linear_combination (norm := field_simp [l,m] <;> ring) L*c1
  · linear_combination (norm := field_simp [l,m] <;> ring) L*c2
  · linear_combination (norm := field_simp [l,m] <;> ring) L^2*g
end
end Ericksen.Variable
