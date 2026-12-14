import Ericksen.ParallelPressureTransport
import Ericksen.RankOneAxisContinuation
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- A nonplanar measured point has a complete based principal frame with
a constant first vector in the source. Its second Euclidean development
is normalized at the actual simple stretch and retains the projector pressure. -/
theorem physical_parallel_frame {A : V→Mat} {Φ : V→V} {m s a b : ℝ} {x : V} {P : V→ℝ}
    (ds : m≠s) (pa : 0<a) (pb : 0<b) (ab : a≠b) (reg : ContDiffAt ℝ 3 Φ x)
    (sm : ∀ i j,ContDiffAt ℝ 4 (fun y=>A y i j) x)
    (spec : ∀ᶠ q in 𝓝 x,∃ U : Mat,U.transpose*U=1 ∧ A q=BlockStress.conjugate U (diagonal ![m,m,s]))
    (met : ∀ᶠ q in 𝓝 x,pullMetric Φ q=a • (1:Mat)+(b-a) • simpleLineProjector m s (A q))
    (bal : pressureBalances (fun q=>simpleLineProjector m s (A q)) P x) (active : nonplanarProjector A m s x) :
    let t:=Real.sqrt (b/a);let F:=fun q=>(Real.sqrt a)⁻¹ • Φ q
    ∃ (D T n : V→V) (k p : V→ℝ),0<t ∧ t≠1 ∧ ContDiffAt ℝ 3 F x ∧
      ContDiffAt ℝ 2 D x ∧ ContDiffAt ℝ 2 T x ∧ ContDiffAt ℝ 4 n x ∧ ContDiffAt ℝ 2 k x ∧
      pressureBalances (Tilt.tensor n n) p x ∧
      ∀ᶠ q in 𝓝 x,gram ![D q,T q,n q] (fun _=>1) ∧ simpleLineProjector m s (A q)=vecMulVec (n q) (n q) ∧
        D q=D x ∧ Tilt.dir D n q=0 ∧ Tilt.dir T n q=k q • T q ∧ k q≠0 ∧
        pullMetric F q=1+(t^2-1) • vecMulVec (n q) (n q) := by
  intro t F
  have seed:=double_rulings_from_development ds pa pb ab reg (fun i j=>(sm i j).of_le (by decide)) spec met bal active
  obtain ⟨D,T,n,k,h,p,sd,st,sn,sk,_,pr,f,alt⟩:=physical_ruling_alternative_of_chart (physical_ruled_chart_of_germ seed)
  obtain ⟨pt,dt,sf,metric⟩:=normalize_double_gram pa pb ab reg ((met.and f).mono fun _ ⟨g,z⟩=>g.trans (by rw [z.2.1]))
  rcases alt with par|⟨_,c,ε,sign,r⟩
  · have regQ (i j : Fin 3) : ContDiffAt ℝ 4 (fun q=>simpleLineProjector m s (A q) i j) x:=(contDiffAt_const.mul (sm i j)).add contDiffAt_const
    have n4:=cone_director_regularity regQ sn.continuousAt (f.mono fun _ z=>⟨z.2.1,z.1 2 2⟩)
    exact ⟨D,T,n,k,p,pt,dt,sf,sd,st,n4,sk,pr,(f.and (par.2.and metric)).mono fun _ ⟨z,pa,g⟩=>
      ⟨z.1,z.2.1,pa.2,z.2.2.2.1,z.2.2.2.2.1,z.2.2.1,g⟩⟩
  ·
    let e : Fin 3→V→V:=![D,T,n]
    have grain (q : V) : (fun i=>e i q)=![D q,T q,n q]:=by funext i;fin_cases i <;> rfl
    have se (i) : ContDiffAt ℝ 2 (e i) x:=by fin_cases i <;> first | exact sd | exact st | exact sn
    obtain ⟨c',shell⟩:=cone_shell_of_radial_frame (k:=k) (b:=h) (c:=c) se (sf.of_le (by decide)) pt pr
      (f.mono fun q z=>⟨grain q ▸ z.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1,z.2.2.2.2.2.2⟩) (by
        filter_upwards [r] with q z
        exact ⟨z.1,z.2.1 ▸ div_ne_zero (by rcases sign with eq|eq <;> rw [eq] <;> norm_num) z.1.ne',z.2.2⟩) metric
    apply False.elim
    apply cone_radial_shell_impossible pt dt sf st sn sk (Q:=fun z=>simpleLineProjector m s (A z)) ?_ ?_ shell
    · intro i j
      exact (contDiffAt_const.mul (sm i j)).add contDiffAt_const
    · have gr : ∀ᶠ q in 𝓝 x,gram (fun i=>e i q) (fun _=>1):=f.mono fun q z=>grain q ▸ z.1
      filter_upwards [f,gr.eventually_nhds,Filter.eventually_all.mpr (fun i=>(se i).eventually (by decide))] with q z g u
      exact ⟨z.2.1,z.1 1 1,z.1 2 2,z.1 2 1,(cone_principal_divergence (fun i=>(u i).differentiableAt (by decide)) g z.2.2.2.1 z.2.2.2.2.1).symm⟩
end
end Ericksen.Repeated
