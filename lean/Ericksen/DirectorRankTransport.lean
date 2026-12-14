import Ericksen.ParallelCurvatureGradient
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- Two continuous unit representatives of the same measured line
projector differ by one constant sign on a neighborhood of the mark. -/
theorem director_fixed_sign {n N : V→V} {x : V} (cn : ContinuousAt n x) (cN : ContinuousAt N x)
    (rep : ∀ᶠ q in 𝓝 x,dot (n q) (n q)=1 ∧ dot (N q) (N q)=1 ∧ vecMulVec (n q) (n q)=vecMulVec (N q) (N q)) :
    ∃ σ : ℝ,σ^2=1 ∧ n =ᶠ[𝓝 x] fun q=>σ • N q := by
  let a:=fun q=>dot (N q) (n q)
  have ca : ContinuousAt a x:=by
    have ci (i : Fin 3):=(continuousAt_pi.mp cN i).mul (continuousAt_pi.mp cn i)
    simpa only [a,dot,Fin.sum_univ_three] using ((ci 0).add (ci 1)).add (ci 2)
  have vals : ∀ᶠ q in 𝓝 x,n q=a q • N q ∧ (a q)^2=1:=by
    filter_upwards [rep] with q ⟨h,j,r⟩
    have eq:=congrArg (fun M : Mat=>M.mulVec (n q)) r
    change (vecMulVec (n q) (n q)).mulVec _=(vecMulVec (N q) (N q)).mulVec _ at eq
    rw [line_dyad_action,line_dyad_action,h,one_smul] at eq
    refine ⟨eq,?_⟩
    have same:=congrArg (fun w : V=>dotProduct w w) eq
    change dotProduct (n q) (n q)=dotProduct (a q • N q) (a q • N q) at same
    rw [smul_dotProduct,dotProduct_smul,show dotProduct (N q) (N q)=1 from j,show dotProduct (n q) (n q)=1 from h] at same
    simpa [pow_two,smul_eq_mul] using same.symm
  have fix:=ruling_orientation_germ ca (vals.mono fun _ h=>h.2)
  exact ⟨a x,vals.self_of_nhds.2,(vals.and fix).mono fun _ h=>h.2 ▸ h.1.1⟩

/-- If a smooth unit director has zero derivative on its tangent plane,
its Cartesian divergence vanishes at that point. -/
theorem planar_director_divergence {n : V→V} {x : V} (dn : DifferentiableAt ℝ n x)
    (u : ∀ᶠ q in 𝓝 x,dot (n q) (n q)=1)
    (flat : ∀ w : V,dot w (n x)=0 → fderiv ℝ n x w=0) : vectorDiv n x=0 := by
  let J:=fderiv ℝ n x
  have eq (w : V) : J w=dot w (n x) • J (n x):=by
    have z:=flat (w-dot w (n x) • n x) (by
      change dotProduct (_-_) _=0;rw [sub_dotProduct,smul_dotProduct,show dotProduct (n x) (n x)=1 from u.self_of_nhds];change dot w (n x)-dot w (n x)*1=0;ring)
    rw [map_sub,map_smul,sub_eq_zero] at z;exact z
  have read (i : Fin 3) : partialD i (fun q=>n q i) x=n x i*J (n x) i:=by
    have t:=(hasFDerivAt_pi'.mp dn.hasFDerivAt i).fderiv
    change fderiv ℝ (fun q=>n q i) x (basisVector i)=_
    rw [t];change J (basisVector i) i=_;rw [eq (basisVector i)]
    simp [dot,basisVector]
  change (∑ i,partialD i (fun q=>n q i) x)=0; simp only [read]
  exact (dotProduct_comm ..).trans (ruling_normal_tangent dn u (n x))

/-- A fixed change of director sign multiplies the divergence and its
differential by that sign. The acceleration of the director is invariant. -/
theorem signed_director_jets {n N : V→V} {x : V} {σ : ℝ} (u : σ^2=1)
    (reg : ContDiffAt ℝ 2 N x) (eq : n =ᶠ[𝓝 x] fun q=>σ • N q) :
    (vectorDiv n =ᶠ[𝓝 x] fun q=>σ*vectorDiv N q) ∧ Tilt.dir n n x=Tilt.dir N N x := by
  constructor
  · filter_upwards [eq.eventually_nhds,reg.eventually (by decide)] with q g s
    change (∑ i,partialD i (fun z=>n z i) q)=σ*(∑ i,partialD i (fun z=>N z i) q)
    rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _
    have gr : (fun z=>n z i) =ᶠ[𝓝 q] (fun z=>σ*N z i):=g.mono fun _ h=>congrFun h i
    change fderiv ℝ _ q _=σ*fderiv ℝ _ q _
    rw [gr.fderiv_eq,(((contDiffAt_pi.mp s i).differentiableAt (by decide)).hasFDerivAt.const_mul σ).fderiv];rfl
  · unfold Tilt.dir;rw [eq.fderiv_eq,eq.self_of_nhds,((reg.differentiableAt (by decide)).hasFDerivAt.const_smul σ).fderiv]
    change σ • (fderiv ℝ N x (σ • N x))=_
    rw [map_smul,smul_smul,←pow_two,u,one_smul]

/-- At an actual nonplanar point the curvature transport law holds for
any specified smooth unit lift of the spectral projector. The same
lift has nonzero divergence, irrespective of the sign of the ruled frame. -/
theorem physical_director_transport {A : V→Mat} {Φ n : V→V} {m s a b : ℝ} {x : V} {p : V→ℝ}
    (ds : m≠s) (pa : 0<a) (pb : 0<b) (ab : a≠b) (reg : ContDiffAt ℝ 3 Φ x)
    (sm : ∀ i j,ContDiffAt ℝ 4 (fun y=>A y i j) x)
    (spec : ∀ᶠ q in 𝓝 x,∃ U : Mat,U.transpose*U=1 ∧ A q=BlockStress.conjugate U (diagonal ![m,m,s]))
    (metric : ∀ᶠ q in 𝓝 x,pullMetric Φ q=a • (1:Mat)+(b-a) • simpleLineProjector m s (A q))
    (bal : pressureBalances (fun q=>simpleLineProjector m s (A q)) p x) (active : nonplanarProjector A m s x)
    (cn : ContinuousAt n x) (line : ∀ᶠ q in 𝓝 x,dot (n q) (n q)=1 ∧ simpleLineProjector m s (A q)=vecMulVec (n q) (n q)) :
    vectorDiv n x≠0 ∧ ∀ w : V,fderiv ℝ (vectorDiv n) x w=
      vectorDiv n x*(dot (Tilt.dir n n x) w-vectorDiv n x*dot (n x) w) := by
  obtain ⟨D,T,N,k,P,pt,dt,sf,sd,st,sN,sk,pr,frame⟩:=physical_parallel_frame ds pa pb ab reg sm spec metric bal active
  obtain ⟨κ,law⟩:=parallel_curvature_gradient pt dt sf sd st sN sk pr (frame.mono fun _ h=>⟨h.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.2⟩)
  obtain ⟨σ,unit,eq⟩:=director_fixed_sign cn sN.continuousAt ((line.and frame).mono fun _ ⟨g,h⟩=>⟨g.1,h.1 2 2,g.2.symm.trans h.2.1⟩)
  obtain ⟨v,a⟩:=signed_director_jets unit (sN.of_le (by decide)) eq
  have kn : vectorDiv N x≠0:=κ ▸ frame.self_of_nhds.2.2.2.2.2.1
  have nz : σ≠0:=by rintro rfl;norm_num at unit
  refine ⟨v.self_of_nhds ▸ mul_ne_zero nz kn,?_⟩
  intro w
  have dk : DifferentiableAt ℝ (vectorDiv N) x:=(ContDiffAt.sum (s:=Finset.univ) fun i _=>((contDiffAt_pi.mp sN i).fderiv_right (m:=1) (by decide)).clm_apply (contDiffAt_const (c:=basisVector i))).differentiableAt le_rfl
  rw [v.fderiv_eq,(dk.hasFDerivAt.const_mul σ).fderiv,v.self_of_nhds,a,eq.self_of_nhds]
  change σ*fderiv ℝ (vectorDiv N) x w=σ*vectorDiv N x*(_-_*dotProduct (σ • N x) w)
  rw [law,smul_dotProduct];change _=σ*vectorDiv N x*(_-_* (σ*dot (N x) w))
  linear_combination σ*(vectorDiv N x)^2*dot (N x) w*unit

end
end Ericksen.Repeated
