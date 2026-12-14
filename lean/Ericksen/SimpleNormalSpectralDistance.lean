import Ericksen.NormalShapeRiccati
import Ericksen.SpectralProjectorBalance
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- The actual norm and normalized normal of a smooth regular invariant
are smooth at the mark and give an oriented unit decomposition nearby. -/
theorem regular_gradient_normalization {u : V → ℝ} {z : V} (su : ContDiffAt ℝ ∞ u z) (reg : invariantGradient u z≠0) :
    let G:=fun x=>Real.sqrt (dot (invariantGradient u x) (invariantGradient u x))
    let n:=increasingLevelNormal u
    ContDiffAt ℝ ∞ G z ∧ ContDiffAt ℝ ∞ n z ∧
      ∀ᶠ x in 𝓝 z,0<G x ∧ invariantGradient u x=G x • n x ∧ dot (n x) (n x)=1 := by
  intro G n
  let g:=invariantGradient u
  have dg : ContDiffAt ℝ ∞ g z:=contDiffAt_pi.mpr fun i=>pd_smooth su i
  have sv : ContDiffAt ℝ ∞ (fun y=>dot (g y) (g y)) z:=(lower.contDiff.contDiffAt.comp z dg).clm_apply dg
  have pos : 0<dot (g z) (g z):=lt_of_le_of_ne (Finset.sum_nonneg fun i _=>mul_self_nonneg _) fun e=>reg (dotProduct_self_eq_zero.mp e.symm)
  have sg : ContDiffAt ℝ ∞ G z:=sv.sqrt pos.ne'
  have pg : 0<G z:=Real.sqrt_pos.mpr pos
  refine ⟨sg,(sg.inv pg.ne').smul dg,?_⟩
  filter_upwards [sg.continuousAt.eventually (Ioi_mem_nhds pg)] with x h
  change 0<G x at h
  have eq : n x=(G x)⁻¹ • g x:=rfl
  have sq : (G x)^2=dot (g x) (g x):=Real.sq_sqrt (Finset.sum_nonneg fun _ _=>mul_self_nonneg _)
  rw [eq,smul_smul,mul_inv_cancel₀ h.ne',one_smul]
  refine ⟨h,rfl,?_⟩
  change dotProduct (_ • _) (_ • _)=_;rw [smul_dotProduct,dotProduct_smul]
  change (G x)⁻¹*((G x)⁻¹*dot (g x) (g x))=1;rw [←sq];field_simp [h.ne'];ring

/-- Spectral and force data on the original current domain in B.2. The
direct and reciprocal spectral sums are measured, and only the normal
eigenvalue is required to be simple. -/
def simpleNormalSpectralBalance (u : V → ℝ) (d : Fin 3 → ℝ → ℝ) (P : Fin 3 → V → Mat) (p q : ℝ → ℝ) (z : V) : Prop :=
  ContDiffAt ℝ ∞ u z ∧ invariantGradient u z≠0 ∧
  (∀ᶠ x in 𝓝 z,(∀ i,DifferentiableAt ℝ (d i) (u x)) ∧ ∀ i j k,DifferentiableAt ℝ (fun y=>P i y j k) x) ∧
  ∀ᶠ x in 𝓝 z,(∀ i,0<d i (u x)) ∧ d 0 (u x)≠d 1 (u x) ∧ d 0 (u x)≠d 2 (u x) ∧
    (∑ i,P i x)=(1:Mat) ∧ P 0 x=axialTensor 0 1 (increasingLevelNormal u x) ∧
    (∀ i,(P i x).mulVec (invariantGradient u x)=if i=0 then invariantGradient u x else 0) ∧
    divergence (fun y=>∑ i,d i (u y) • P i y) x=p (u x) • invariantGradient u x ∧
    divergence (fun y=>∑ i,(d i (u y))⁻¹ • P i y) x=q (u x) • invariantGradient u x

/-- From the two spectral balances obtain the signed unit distance,
both one-variable shape traces, and simultaneous straight normal offsets
of all nearby particles. The input contains no level-curvature profile. -/
theorem simple_normal_spectral_distance {u : V → ℝ} {d : Fin 3 → ℝ → ℝ} {P : Fin 3 → V → Mat} {p q : ℝ → ℝ} {z : V}
    (patch : simpleNormalSpectralBalance u d P p q z) :
    let n:=increasingLevelNormal u
    ∃ g R H : ℝ → ℝ,ContDiffAt ℝ ∞ g (u z) ∧ ContDiffAt ℝ ∞ R (u z) ∧ R (u z)=0 ∧ ContDiffAt ℝ ∞ H 0 ∧
      (∀ᶠ x in 𝓝 z,Real.sqrt (dot (invariantGradient u x) (invariantGradient u x))=g (u x) ∧
        invariantGradient (R ∘ u) x=n x ∧ dot (n x) (n x)=1 ∧ fderiv ℝ n x (n x)=0 ∧
        (jac n x).trace=H (R (u x)) ∧ ((jac n x)*(jac n x)).trace= -deriv H (R (u x))) ∧
      ∀ᶠ t : ℝ × V in 𝓝 (0,z),n (t.2+t.1 • n t.2)=n t.2 ∧ R (u (t.2+t.1 • n t.2))=R (u t.2)+t.1 := by
  intro n
  obtain ⟨su,reg,sm,bal⟩:=patch
  let G:=fun x=>Real.sqrt (dot (invariantGradient u x) (invariantGradient u x))
  obtain ⟨sg,sn,unit⟩:=regular_gradient_normalization su reg
  obtain ⟨h,force⟩:=simple_normal_projector_balance d P p q n
    (((su.of_le (show (1:WithTop ℕ∞)≤∞ by decide)).eventually (by decide)).mono fun _ s=>s.differentiableAt (by decide)) sm bal
  obtain ⟨g,R,H,sG,sR,base,dist,offset⟩:=simple_normal_distance_from_projector su sg sn reg (h:=h) ((unit.and force).mono fun x e=>by
    refine ⟨e.1.1,e.1.2.1,e.1.2.2,?_⟩
    calc
      _=h (u x) • invariantGradient u x:=e.2
      _=h (u x) • (G x • n x):=congrArg (fun v : V=>h (u x) • v) e.1.2.1
      _= _:=smul_smul ..)
  obtain ⟨sH,tr⟩:=normal_shape_traces (sR.comp z su) sn ((dist.and unit).mono fun _ e=>⟨e.1.2.1,e.2.2.2,e.1.2.2⟩)
  refine ⟨g,R,H,sG,sR,base,by simpa only [Function.comp_apply,base] using sH,?_,offset⟩
  filter_upwards [dist,unit,tr] with x k a b
  exact ⟨k.1,k.2.1,a.2.2,k.2.2.1,b⟩
end
end Ericksen.Variable
