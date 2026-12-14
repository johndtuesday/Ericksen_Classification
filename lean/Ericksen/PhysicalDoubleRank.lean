import Ericksen.DirectorRankTransport
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.AffineMap

namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- A scalar whose differential equals the scalar times a continuous
covector cannot leave zero at an interior mark. Gronwall is applied on
each Cartesian segment in a single ball where the coefficient is bounded. -/
theorem homogeneous_germ_zero {f : V→ℝ} {a : V→V→L[ℝ]ℝ} {x : V} (zero : f x=0)
    (ca : ContinuousAt a x) (law : ∀ᶠ q in 𝓝 x,HasFDerivAt f (f q • a q) q) :
    ∀ᶠ q in 𝓝 x,f q=0 := by
  let C:=‖a x‖+1
  have bounded : ∀ᶠ q in 𝓝 x,‖a q‖<C:=ca.norm.eventually (eventually_lt_nhds (by dsimp [C];linarith))
  obtain ⟨r,pr,ball⟩:=Metric.mem_nhds_iff.mp (law.and bounded)
  apply Filter.mem_of_superset (Metric.ball_mem_nhds x pr)
  intro q hq
  let L:=AffineMap.lineMap (k:=ℝ) x q
  have inside (t : ℝ) (h : t∈Icc (0:ℝ) 1):=ball ((convex_ball x r).lineMap_mem (Metric.mem_ball_self pr) hq h)
  have der (t : ℝ) (h : t∈Icc (0:ℝ) 1) : HasDerivAt (f ∘ L) (f (L t)*a (L t) (q-x)) t:=
    (inside t h).1.comp_hasDerivAt t (AffineMap.hasDerivAt_lineMap)
  have est:=norm_le_gronwallBound_of_norm_deriv_right_le (a:=0) (b:=1) (δ:=0) (ε:=0) (K:=C*‖q-x‖)
    (fun t h=>(der t h).continuousAt.continuousWithinAt) (fun t h=>(der t ⟨h.1,h.2.le⟩).hasDerivWithinAt)
    (by simp [L,zero]) (fun t h=>by
      simp only [norm_mul,Function.comp_apply,add_zero]
      calc _ ≤ ‖f (L t)‖*(C*‖q-x‖):=by
             apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
             exact ((a (L t)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (inside t ⟨h.1,h.2.le⟩).2.le (norm_nonneg _))
           _ = _ := by ring) 1 ⟨by norm_num,le_rfl⟩
  exact norm_le_zero_iff.mp (by simpa [L,gronwallBound_ε0_δ0] using est)

/-- In a smooth measured uniaxial germ the rank test is locally constant
at its mark. The squared divergence satisfies a homogeneous equation
with a single continuous coefficient through all potential transition points. -/
theorem physical_double_open_rank {A : V→Mat} {Φ : V→V} {m s a b : ℝ} {x : V} {p : V→ℝ}
    (ds : m≠s) (pa : 0<a) (pb : 0<b) (ab : a≠b) (reg : ContDiffAt ℝ 3 Φ x)
    (sm : ∀ i j,ContDiffAt ℝ 4 (fun y=>A y i j) x)
    (spec : ∀ᶠ q in 𝓝 x,∃ U : Mat,U.transpose*U=1 ∧ A q=BlockStress.conjugate U (diagonal ![m,m,s]))
    (metric : ∀ᶠ q in 𝓝 x,pullMetric Φ q=a • (1:Mat)+(b-a) • simpleLineProjector m s (A q))
    (bal : pressureBalances (fun q=>simpleLineProjector m s (A q)) p x) :
    (∀ᶠ q in 𝓝 x,nonplanarProjector A m s q) ∨ (∀ᶠ q in 𝓝 x,¬nonplanarProjector A m s q) := by
  obtain ⟨n,sn,line⟩:=double_spectrum_director ds (fun i j=>(sm i j).of_le (by decide)) spec
  let k:=vectorDiv n
  let B:=fun z=>(2:ℝ) • axisForm (Tilt.dir n n z-k z • n z)
  have sk : ContDiffAt ℝ 1 k x:=ContDiffAt.sum (s:=Finset.univ) fun i _=>((contDiffAt_pi.mp sn i).fderiv_right (m:=1) (by decide)).clm_apply contDiffAt_const
  have ac : ContinuousAt (Tilt.dir n n) x:=((sn.fderiv_right (m:=1) (by decide)).clm_apply (sn.of_le (by decide))).continuousAt
  have cB : ContinuousAt B x:=by
    have cv:=ac.sub (sk.continuousAt.smul sn.continuousAt)
    change ContinuousAt (fun z=>(2:ℝ) • axisForm _) x
    apply ContinuousAt.const_smul
    have ci (i : Fin 3):=(continuousAt_pi.mp cv i).smul (continuousAt_const (y:=(ContinuousLinearMap.proj i : V→L[ℝ]ℝ)))
    simpa only [axisForm,Fin.sum_univ_three] using ((ci 0).add (ci 1)).add (ci 2)
  have localData : ∀ᶠ q in 𝓝 x,(nonplanarProjector A m s q ↔ k q≠0) ∧ HasFDerivAt (fun z=>(k z)^2) ((k q)^2 • B q) q:=by
    filter_upwards [line.eventually_nhds,reg.eventually (by decide),Filter.eventually_all.mpr (fun i=>Filter.eventually_all.mpr (fun j=>(sm i j).eventually (by decide))),spec.eventually_nhds,metric.eventually_nhds,eventually_eventually_nhds.mpr bal,sn.eventually (by decide),sk.eventually (by decide)] with q g f regA sp h p0 n3 k1
    have d:=k1.differentiableAt le_rfl
    have h2:=((hasDerivAt_pow 2 (k q)).comp_hasFDerivAt q d.hasFDerivAt)
    by_cases active : nonplanarProjector A m s q
    · obtain ⟨nonzero,grad⟩:=physical_director_transport ds pa pb ab f regA sp h p0 active n3.continuousAt g
      refine ⟨iff_of_true active nonzero,?_⟩
      convert h2 using 1
      ext w
      change k q^2*((2:ℝ) • axisForm (Tilt.dir n n q-k q • n q)) w=_*fderiv ℝ k q w
      rw [show fderiv ℝ k q w=_ from grad w]
      simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,axisForm_apply]
      change k q^2*(2*dotProduct (_-_) w)=_
      rw [sub_dotProduct,smul_dotProduct];change k q^2*(2*(dot (Tilt.dir n n q) w-k q*dot (n q) w))=(2:ℝ)*k q^(2-1)*(k q*(_-_));ring
    · have hz : k q=0:=planar_director_divergence (n3.differentiableAt (by decide)) (g.mono fun _ l=>l.1) (fun w per=>by by_contra ne;exact active ((nonplanar_projector_iff ds (n3.differentiableAt (by decide)) g).mpr ⟨w,per,ne⟩))
      refine ⟨iff_of_false active (not_not_intro hz),?_⟩
      simpa [hz] using h2
  by_cases hz : k x=0
  · right
    have zero:=homogeneous_germ_zero (f:=fun z=>(k z)^2) (by change k x^2=0;rw [hz];norm_num) cB (localData.mono fun _ h=>h.2)
    filter_upwards [zero,localData] with q z h v
    exact (h.1.mp v) (sq_eq_zero_iff.mp z)
  · left
    exact ((sk.continuousAt.eventually_ne hz).and localData).mono fun _ h=>h.2.1.mpr h.1

end
end Ericksen.Repeated
