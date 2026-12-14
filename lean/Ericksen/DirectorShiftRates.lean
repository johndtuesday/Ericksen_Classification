import Ericksen.DirectorCurlIdentities
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Repeated
noncomputable section

/-- The alternating derivative of the Cartesian director reading in an
actual coordinate chart. The mixed second derivatives of the chart cancel. -/
theorem pulled_director_curl {X m : V → V} {z : V} (sx : ContDiffAt ℝ 2 X z)
    (dm : DifferentiableAt ℝ m (X z)) (i j : Fin 3) :
    pd i (fun t=>dot (m (X t)) (pd j X t)) z - pd j (fun t=>dot (m (X t)) (pd i X t)) z =
      dot (directorCurl m (X z)) (crossProduct (pd i X z) (pd j X z)) := by
  have dx:=sx.differentiableAt (by decide)
  have d:=dm.comp z dx
  have p (i : Fin 3) : pd i (m ∘ X) z=fderiv ℝ m (X z) (pd i X z) := by
    unfold pd; rw [fderiv_comp z dm dx,ContinuousLinearMap.comp_apply]
  change pd i (fun t => dot ((m ∘ X) t) (pd j X t)) z - pd j (fun t => dot ((m ∘ X) t) (pd i X t)) z=_
  rw [normal_pd_dot d ((normal_pd_regular (k:=1) sx _).differentiableAt (by decide)),
    normal_pd_dot d ((normal_pd_regular (k:=1) sx _).differentiableAt (by decide)),p,p,normal_pd_commute sx i j,
    ←director_curl_area];ring

/-- Lemma B.8: for the actual chart with the prescribed columns and unit
determinant, the two derivatives of its shift are the acceleration coefficient
and the physical Cartesian twist, respectively. -/
theorem physical_shift_rates {X m : V → V} {u : V → ℝ} {z : V} {q : ℝ}
    (sx : ContDiffAt ℝ 2 X z) (dm : DifferentiableAt ℝ m (X z))
    (measure : ∀ᶠ y in 𝓝 (X z),dot (m y) (m y)=1 ∧ dot (m y) (invariantGradient u y)=0)
    (acc : fderiv ℝ m (X z) (m (X z))=q • invariantGradient u (X z))
    (volume : (jac X z).det=1)
    (cols : ∀ᶠ t in 𝓝 z,pd 0 X t=m (X t) ∧ pd 1 X t=crossProduct (invariantGradient u (X t)) (m (X t))) :
    let A:=fun t=>dot (pd 0 X t) (pd 2 X t)
    pd 0 A z=q ∧ pd 1 A z=dot (m (X z)) (directorCurl m (X z)) := by
  intro A
  let b:=m (X z)
  let w:=crossProduct (invariantGradient u (X z)) b
  let N:=pd 2 X z
  let α:=dot b (directorCurl m (X z))
  have h:=cols.self_of_nhds
  have tri (a b c : V) : dot a (crossProduct b c)=dot (crossProduct a b) c := by
    simp [dot,cross_apply,Fin.sum_univ_three];ring
  have det : dot (pd 0 X z) (crossProduct (pd 1 X z) N)=(jac X z).det := by
    simp [dot,cross_apply,Fin.sum_univ_three,Matrix.det_fin_three,N,jac,pd];ring
  have v : dot b (crossProduct w N)=1 := by rw [←volume,←det,h.1,h.2]
  have rev : dot w (crossProduct b N)= -1 := by
    rw [←v]
    simp [dot,cross_apply,Fin.sum_univ_three];ring
  have zero (a n : V) : dot a (crossProduct a n)=0 := by simp [dot,cross_apply,Fin.sum_univ_three];ring
  have atX := sx.continuousAt.tendsto.eventually measure
  have form (i : Fin 3) (c : ℝ) (fixed : ∀ᶠ t in 𝓝 z,dot (m (X t)) (pd i X t)=c) :
      pd i A z=dot (directorCurl m (X z)) (crossProduct (pd i X z) N) := by
    have eq : A =ᶠ[𝓝 z] fun t=>dot (m (X t)) (pd 2 X t) := cols.mono fun t e=>by simp [A,e.1]
    rw [pd_congr eq]
    have k:=pulled_director_curl sx dm i 2
    rw [pd_congr (g:=fun _ : V => c) fixed] at k
    simpa [pd,N] using k
  have a0 := form 0 1 ((cols.and atX).mono fun t h=>by rw [h.1.1]; exact h.2.1)
  have a1 := form 1 0 ((cols.and atX).mono fun t h=>by rw [h.1.2]; exact (director_frame_metric h.2.1 h.2.2).1)
  have de : directorCurl m (X z)=α • b - q • w := director_curl_decomposition dm (measure.mono fun _ e=>e.1) acc
  rw [h.1,de] at a0; rw [h.2,de] at a1
  change pd 0 A z=dotProduct (α • b-q • w) (crossProduct b N) at a0
  change pd 1 A z=dotProduct (α • b-q • w) (crossProduct w N) at a1
  simp only [sub_dotProduct,smul_dotProduct,smul_eq_mul] at a0 a1
  change pd 0 A z=α*dot b (crossProduct b N)-q*dot w (crossProduct b N) at a0
  change pd 1 A z=α*dot b (crossProduct w N)-q*dot w (crossProduct w N) at a1
  exact ⟨by simpa [zero,rev] using a0,by simpa [v,zero] using a1⟩

/-- A reading that depends only on the invariant label has zero derivative
in either level direction. No derivative of the scalar profile is needed. -/
theorem level_profile_tangent (q : ℝ → ℝ) (z : V) {i : Fin 3} (hi : i≠2) :
    pd i (fun y : V => q (y 2)) z=0 := by
  let f:=fun y : V=>q (y 2)
  by_cases df : DifferentiableAt ℝ f z
  · let line := fun t : ℝ => z+t • basisVector i
    have dl : HasDerivAt line (basisVector i) 0 := by simpa [line] using ((hasDerivAt_id (0:ℝ)).smul_const (basisVector i)).const_add z
    have eq : line 0=z := by simp [line]
    have der := (eq.symm ▸ df.hasFDerivAt : HasFDerivAt f (fderiv ℝ f z) (line 0)).comp_hasDerivAt 0 dl
    have flat : f ∘ line=fun _=>q (z 2) := by ext t; simp [f,line,basisVector,Ne.symm hi]
    rw [flat] at der
    exact der.unique (hasDerivAt_const _ _)
  · exact by change fderiv ℝ f z _=0; rw [fderiv_zero_of_not_differentiableAt df];rfl

/-- The two shift equations imply transport of the actual twist along the
director coordinate, even when no differentiability of the profile q is assumed. -/
theorem shift_twist_transport {A α : V → ℝ} {q : ℝ → ℝ} {z : V}
    (sa : ContDiffAt ℝ 2 A z)
    (rates : ∀ᶠ y in 𝓝 z,pd 0 A y=q (y 2) ∧ pd 1 A y=α y) : pd 0 α z=0 := by
  rw [← pd_congr (rates.mono fun _ h=>h.2),normal_pd_commute sa 0 1,pd_congr (rates.mono fun _ h=>h.1)]
  exact level_profile_tangent _ _ (by decide)
end
end Ericksen.Variable
