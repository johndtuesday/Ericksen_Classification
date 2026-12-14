import Ericksen.SimpleNormalDistance
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
noncomputable section

/-- Row divergence of an invariant-dependent linear combination of matrix
fields. A derivative of each weight acts on the actual invariant gradient. -/
theorem spectral_sum_divergence {u : V → ℝ} {x : V} (du : DifferentiableAt ℝ u x)
    (d : Fin 3 → ℝ → ℝ) (P : Fin 3 → V → Mat)
    (dd : ∀ i,DifferentiableAt ℝ (d i) (u x)) (dp : ∀ i j k,DifferentiableAt ℝ (fun y=>P i y j k) x) :
    divergence (fun y=>∑ i,d i (u y) • P i y) x=
      ∑ i,(d i (u x) • divergence (P i) x+deriv (d i) (u x) • (P i x).mulVec (invariantGradient u x)) := by
  have col (i j k : Fin 3) : fderiv ℝ (fun y=>d i (u y)*P i y j k) x (basisVector k)=
      d i (u x)*fderiv ℝ (fun y=>P i y j k) x (basisVector k)+deriv (d i) (u x)*P i x j k*invariantGradient u x k:=by
    have h:=(dd i).hasDerivAt.hasFDerivAt.comp x du.hasFDerivAt
    change fderiv ℝ (fun y=>(d i ∘ u) y*P i y j k) x (basisVector k)=_
    rw [(h.mul (dp i j k).hasFDerivAt).fderiv];simp [invariantGradient,pd];ring
  ext j
  have term (k : Fin 3) : (fun y=>(∑ i,d i (u y) • P i y) j k)=fun y=>∑ i,d i (u y)*P i y j k:=by
    funext y;simp [Fin.sum_univ_three]
  have entry (k : Fin 3) : fderiv ℝ (fun y=>(∑ i,d i (u y) • P i y) j k) x (basisVector k)=
      ∑ i,(d i (u x)*fderiv ℝ (fun y=>P i y j k) x (basisVector k)+deriv (d i) (u x)*P i x j k*invariantGradient u x k):=by
    rw [term,fderiv_sum (A:=fun i y=>d i (u y)*P i y j k) (fun i _=>((dd i).comp x du).mul (dp i j k)),ContinuousLinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _=>col i j k
  change (∑ k,fderiv ℝ (fun y=>(∑ i,d i (u y) • P i y) j k) x (basisVector k))=_
  simp only [entry]
  simp [divergence,invariantGradient,pd,mulVec,dotProduct,Fin.sum_univ_three];ring

/-- Isolating the normal projector in the three spectral moment equations
requires only that its eigenvalue differ from each tangential eigenvalue.
The two tangential eigenvalues may coincide. -/
theorem isolate_normal_moment (d : V) (P : Fin 3 → V) (g : V) (s t : ℝ)
    (pos : ∀ i,0<d i) (one : d 0≠d 1) (two : d 0≠d 2)
    (total : ∑ i,P i=0) (direct : ∑ i,d i • P i=s • g) (inv : ∑ i,(d i)⁻¹ • P i=t • g) :
    P 0=((d 0)*(s+d 1*d 2*t)/((d 0-d 1)*(d 0-d 2))) • g := by
  ext j
  have a:=congrFun total j;have b:=congrFun direct j;have c:=congrFun inv j
  simp [Fin.sum_univ_three] at a b c
  change P 0 j=_*g j
  field_simp [sub_ne_zero.mpr one,sub_ne_zero.mpr two]
  field_simp [(pos 0).ne',(pos 1).ne',(pos 2).ne'] at c
  linear_combination (d 0)*b+c-(d 0)*(d 1+d 2)*a

/-- Eventual matrix equality fixes every entry derivative in the divergence. -/
theorem germ_divergence_equal {x : V} (T S : V → Mat) (eq : T =ᶠ[𝓝 x] S) : divergence T x=divergence S x:=by
    ext i;apply Finset.sum_congr rfl;intro j _
    have e : (fun y=>T y i j) =ᶠ[𝓝 x] fun y=>S y i j:=eq.mono fun _ k=>congrFun (congrFun k i) j
    exact DFunLike.congr_fun (e.fderiv_eq (𝕜:=ℝ)) _

/-- The measured direct and reciprocal spectral balances reduce to three
vector moment rows after differentiating the eigenvalue weights. -/
theorem simple_projector_moment_rows {u : V → ℝ} {z : V} (d : Fin 3 → ℝ → ℝ)
    (P : Fin 3 → V → Mat) (p q : ℝ → ℝ) (n : V → V)
    (du : ∀ᶠ x in 𝓝 z,DifferentiableAt ℝ u x)
    (smooth : ∀ᶠ x in 𝓝 z,(∀ i,DifferentiableAt ℝ (d i) (u x)) ∧ ∀ i j k,DifferentiableAt ℝ (fun y=>P i y j k) x)
    (law : ∀ᶠ x in 𝓝 z,(∀ i,0<d i (u x)) ∧ d 0 (u x)≠d 1 (u x) ∧ d 0 (u x)≠d 2 (u x) ∧
      (∑ i,P i x)=(1:Mat) ∧ P 0 x=axialTensor 0 1 (n x) ∧
      (∀ i,(P i x).mulVec (invariantGradient u x)=if i=0 then invariantGradient u x else 0) ∧
      divergence (fun y=>∑ i,d i (u y) • P i y) x=p (u x) • invariantGradient u x ∧
      divergence (fun y=>∑ i,(d i (u y))⁻¹ • P i y) x=q (u x) • invariantGradient u x) :
    ∀ᶠ x in 𝓝 z,let F:=fun i=>divergence (P i) x;let G:=invariantGradient u x
      (∑ i,F i)=0 ∧ (∑ i,d i (u x) • F i)=(p (u x)-deriv (d 0) (u x)) • G ∧
      (∑ i,(d i (u x))⁻¹ • F i)=(q (u x)-deriv (fun s=>(d 0 s)⁻¹) (u x)) • G := by
  let e:=fun i t=>(d i t)⁻¹
  filter_upwards [du,smooth,eventually_eventually_nhds.mpr law] with x ux ds near
  obtain ⟨pos,g1,g2,_,_,act,b,bi⟩:=near.self_of_nhds
  have de (i) : DifferentiableAt ℝ (e i) (u x):=(ds.1 i).inv (pos i).ne'
  let G:=invariantGradient u x
  let F:=fun i=>divergence (P i) x
  have sum : ∑ i,F i=0:=by
    have vals:=spectral_sum_divergence ux (fun _ _=>1) P (fun _=>differentiableAt_const 1) ds.2
    simp only [one_smul,deriv_const,zero_smul,add_zero] at vals
    have fixed:=germ_divergence_equal (fun y=>∑ i,P i y) (fun _=>(1:Mat)) (near.mono fun _ k=>k.2.2.2.1)
    rw [←vals,fixed];ext i;simp [divergence]
  have solve (a : Fin 3 → ℝ → ℝ) (v : ℝ) (da : ∀ i,DifferentiableAt ℝ (a i) (u x))
      (row : divergence (fun y=>∑ i,a i (u y) • P i y) x=v • G) :
      (∑ i,a i (u x) • F i)=(v-deriv (a 0) (u x)) • G:=by
    rw [spectral_sum_divergence ux a P da ds.2,Finset.sum_add_distrib] at row
    have simple : (∑ i,deriv (a i) (u x) • (P i x).mulVec G)=deriv (a 0) (u x) • G:=by
      simp [G,act,Fin.sum_univ_three]
    rw [sub_smul];apply eq_sub_of_add_eq
    rw [←simple];exact row
  exact ⟨sum,solve d _ ds.1 b,solve e _ de bi⟩

/-- The normal projector force profile follows from the two measured balance
laws. Each projector acts on the invariant gradient by the normal spectral
indicator. The tangential multiplicity may be one or two. -/
theorem simple_normal_projector_balance {u : V → ℝ} {z : V} (d : Fin 3 → ℝ → ℝ)
    (P : Fin 3 → V → Mat) (p q : ℝ → ℝ) (n : V → V)
    (du : ∀ᶠ x in 𝓝 z,DifferentiableAt ℝ u x)
    (smooth : ∀ᶠ x in 𝓝 z,(∀ i,DifferentiableAt ℝ (d i) (u x)) ∧ ∀ i j k,DifferentiableAt ℝ (fun y=>P i y j k) x)
    (law : ∀ᶠ x in 𝓝 z,(∀ i,0<d i (u x)) ∧ d 0 (u x)≠d 1 (u x) ∧ d 0 (u x)≠d 2 (u x) ∧
      (∑ i,P i x)=(1:Mat) ∧ P 0 x=axialTensor 0 1 (n x) ∧
      (∀ i,(P i x).mulVec (invariantGradient u x)=if i=0 then invariantGradient u x else 0) ∧
      divergence (fun y=>∑ i,d i (u y) • P i y) x=p (u x) • invariantGradient u x ∧
      divergence (fun y=>∑ i,(d i (u y))⁻¹ • P i y) x=q (u x) • invariantGradient u x) :
    ∃ h : ℝ → ℝ,∀ᶠ x in 𝓝 z,divergence (fun y=>axialTensor 0 1 (n y)) x=h (u x) • invariantGradient u x := by
  let e:=fun i t=>(d i t)⁻¹
  let h:=fun s=>d 0 s*(p s-deriv (d 0) s+d 1 s*d 2 s*(q s-deriv (e 0) s))/((d 0 s-d 1 s)*(d 0 s-d 2 s))
  refine ⟨h,?_⟩
  filter_upwards [simple_projector_moment_rows d P p q n du smooth law,eventually_eventually_nhds.mpr law] with x moments near
  obtain ⟨pos,g1,g2,_,_,_,_,_⟩:=near.self_of_nhds
  have s:=isolate_normal_moment (fun i=>d i (u x)) (fun i=>divergence (P i) x) (invariantGradient u x) _ _ pos g1 g2 moments.1 moments.2.1 moments.2.2
  exact (germ_divergence_equal _ _ (near.mono fun _ k=>k.2.2.2.2.1)).symm.trans s
end
end Ericksen.Variable
