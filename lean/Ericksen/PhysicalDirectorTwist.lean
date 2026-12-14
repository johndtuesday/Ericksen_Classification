import Ericksen.PhysicalDirectorCoordinates
import Ericksen.DirectorShiftRates
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Repeated
open scoped ContDiff
noncomputable section

/-- C² Cartesian director data make the scalar twist differentiable at the mark. -/
theorem director_twist_differentiable {m : V → V} {x : V} (sm : ContDiffAt ℝ 2 m x) :
    DifferentiableAt ℝ (fun y=>dot (m y) (directorCurl m y)) x := by
  have jet (i j : Fin 3) : DifferentiableAt ℝ (fun y=>jac m y i j) x :=
    (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).differentiableAt.comp _ ((normal_pd_regular (k:=1) sm j).differentiableAt (by decide))
  have curl : DifferentiableAt ℝ (directorCurl m) x := by
    apply differentiableAt_pi.mpr; intro i; fin_cases i
    exact (jet 2 1).sub (jet 1 2)
    exact (jet 0 2).sub (jet 2 0)
    exact (jet 1 0).sub (jet 0 1)
  have dp := (lower.differentiableAt.comp x (sm.differentiableAt (by decide))).clm_apply curl
  simpa only [Function.comp_apply,lower_apply,axisForm_apply] using dp

/-- Lemmas B.7–B.8 on the actual physical germ. The curl, companion
divergence, and derivative of the twist along m are determined before
returning the joint chart with both measured shift derivatives on a neighborhood. -/
theorem physical_director_twist {u : V → ℝ} {m : V → V} {z : V} {q : ℝ → ℝ}
    (su : ContDiffAt ℝ ∞ u z) (sm : ContDiffAt ℝ ∞ m z) (regular : invariantGradient u z≠0)
    (law : ∀ᶠ y in 𝓝 z,dot (m y) (m y)=1 ∧ dot (m y) (invariantGradient u y)=0 ∧
      (jac m y).trace=0 ∧ fderiv ℝ m y (m y)=q (u y) • invariantGradient u y) :
    let α:=fun y=>dot (m y) (directorCurl m y)
    let w:=fun y=>crossProduct (invariantGradient u y) (m y)
    let b : V:=![0,0,u z]
    directorCurl m z=α z • m z-q (u z) • w z ∧ (jac w z).trace=0 ∧ fderiv ℝ α z (m z)=0 ∧
      ∃ X : PartialHomeomorph V V,b∈X.source ∧ X b=z ∧ ContDiffAt ℝ ∞ X b ∧ ContDiffAt ℝ ∞ X.symm z ∧
        let A:=fun t=>dot (pd 0 (X : V → V) t) (pd 2 (X : V → V) t)
        ∀ᶠ t in 𝓝 b,u (X t)=t 2 ∧ pd 0 (X : V → V) t=m (X t) ∧ pd 1 (X : V → V) t=w (X t) ∧
          (jac X t).det=1 ∧ pd 0 A t=q (t 2) ∧ pd 1 A t=α (X t) := by
  intro α w b
  obtain ⟨X,hb,mark,sx,si,flow⟩:=physical_director_coordinates su sm regular law
  let A:=fun t=>dot (pd 0 (X : V → V) t) (pd 2 (X : V → V) t)
  have lim : Tendsto X (𝓝 b) (𝓝 z) := mark ▸ sx.continuousAt.tendsto
  have rates : ∀ᶠ t in 𝓝 b,pd 0 A t=q (t 2) ∧ pd 1 A t=α (X t) := by
    filter_upwards [eventually_eventually_nhds.mpr flow,lim.eventually (eventually_eventually_nhds.mpr law),
      (sx.of_le (show (2 : WithTop ℕ∞)≤∞ by decide)).eventually (by decide),
      lim.eventually ((sm.of_le (show (1 : WithTop ℕ∞)≤∞ by decide)).eventually (by decide))] with t f l dx dm
    have k:=physical_shift_rates dx (dm.differentiableAt (by decide)) (l.mono fun _ h=>⟨h.1,h.2.1⟩)
      l.self_of_nhds.2.2.2 f.self_of_nhds.2.2.2 (f.mono fun _ h=>⟨h.2.1,h.2.2.1⟩)
    exact ⟨k.1.trans (congrArg q f.self_of_nhds.1),k.2⟩
  have sA : ContDiffAt ℝ 2 A b := by
    have p (i : Fin 3) := normal_pd_regular (k:=2) (sx.of_le (by decide)) i
    have h := (lower.contDiff.contDiffAt.comp b (p 0)).clm_apply (p 2)
    simpa only [Function.comp_apply,lower_apply,axisForm_apply] using h
  have transport := shift_twist_transport (α:=α ∘ X) sA rates
  change fderiv ℝ (α ∘ X) b (basisVector 0)=0 at transport
  rw [fderiv_comp b (mark.symm ▸ director_twist_differentiable (sm.of_le (by decide))) (sx.differentiableAt (by decide)),
    ContinuousLinearMap.comp_apply,show fderiv ℝ (X : V → V) b (basisVector 0)=m (X b) from flow.self_of_nhds.2.1,mark] at transport
  have unit := law.mono fun _ h=>h.1
  have h:=law.self_of_nhds
  refine ⟨director_curl_decomposition (sm.differentiableAt (by decide)) unit h.2.2.2,
    companion_divergence (su.of_le (by decide)) (sm.differentiableAt (by decide)) unit h.2.1 h.2.2.2,
    transport,X,hb,mark,sx,si,?_⟩
  filter_upwards [flow,rates] with t f r
  exact ⟨f.1,f.2.1,f.2.2.1,f.2.2.2,r⟩

/-- Integrate the first shift equation on an actual neighborhood of the
based coordinates. The free function is the restriction of A to xi = 0,
and the second measured rate is the twist. -/
theorem affine_director_shift {A α : V → ℝ} {q : ℝ → ℝ} {b : V} (mark : b 0=0)
    (sA : ContDiffAt ℝ 1 A b)
    (rates : ∀ᶠ t in 𝓝 b,pd 0 A t=q (t 2) ∧ pd 1 A t=α t) :
    let a:=fun t : V=>A (![0,t 1,t 2] : V)
    ∀ᶠ t in 𝓝 b,A t=q (t 2)*t 0+a t ∧ pd 1 A t=α t := by
  intro a
  obtain ⟨r,hr,ball⟩:=Metric.mem_nhds_iff.mp (rates.and (sA.eventually (by decide)))
  filter_upwards [Metric.ball_mem_nhds b hr] with t ht
  let o : V:=![0,t 1,t 2]
  let ray:=fun s : ℝ=>o+s • basisVector 0
  have coords (s : ℝ) : ray s=(![s,t 1,t 2] : V) := by
    ext i; change o i+s*basisVector 0 i=_
    fin_cases i <;> simp [o,basisVector]
  have mem (s : ℝ) (hs : s∈Ioo (-r) r) : ray s∈Metric.ball b r := by
    apply (dist_pi_lt_iff hr).mpr; intro i; fin_cases i
    · simpa [coords,mark,Real.dist_eq,abs_lt] using hs
    · simpa [coords] using (dist_pi_lt_iff hr).mp ht 1
    · simpa [coords] using (dist_pi_lt_iff hr).mp ht 2
  have zero : (0:ℝ)∈Ioo (-r) r := ⟨by linarith,hr⟩
  have endpt : t 0∈Ioo (-r) r := by simpa [Real.dist_eq,mark,abs_lt] using (dist_pi_lt_iff hr).mp ht 0
  have deriv (s : ℝ) (hs : s∈Ioo (-r) r) : HasDerivAt (fun v=>A (ray v)-q (t 2)*v) 0 s := by
    have h:=ball (mem s hs)
    have d : HasDerivAt ray (basisVector 0) s := by simpa [ray] using ((hasDerivAt_id s).smul_const (basisVector (0:Fin 3))).const_add o
    have e := ((h.2.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s d).sub ((hasDerivAt_id s).const_mul (q (t 2)))
    have eq : fderiv ℝ A (ray s) (basisVector 0)=q (t 2) := by change pd 0 A (ray s)=_; rw [h.1.1,coords]; rfl
    simpa [Function.comp_def,eq] using e
  have same := constant_on_interval isOpen_Ioo (convex_Ioo _ _).isPreconnected deriv endpt zero
  have rt : ray (t 0)=t := by rw [coords]; ext i;fin_cases i <;> rfl
  have ro : ray 0=o := by simp [ray]
  rw [rt,ro,mul_zero,sub_zero] at same
  exact ⟨by change A t=q (t 2)*t 0+A o;linarith, (ball ht).1.2⟩
/-- The eta derivative of the free shift on xi = 0 equals the twist. This
uses constancy of the remaining affine term on each eta line and allows an
arbitrary scalar profile q. -/
theorem transverse_shift_twist {A α : V → ℝ} {q : ℝ → ℝ} {b : V} (mark : b 0=0)
    (sA : ContDiffAt ℝ 1 A b)
    (rates : ∀ᶠ t in 𝓝 b,pd 0 A t=q (t 2) ∧ pd 1 A t=α t) :
    let a:=fun t : V=>A (![0,t 1,t 2] : V)
    ∀ᶠ t in 𝓝 b,A t=q (t 2)*t 0+a t ∧ pd 1 a t=α t := by
  intro a
  let P:=fun t : V=>(![0,t 1,t 2] : V)
  have sp : ContDiff ℝ 1 P := by
    apply contDiff_pi.mpr;intro i;fin_cases i
    exact contDiff_const
    exact (ContinuousLinearMap.proj 1 : V →L[ℝ] ℝ).contDiff
    exact (ContinuousLinearMap.proj 2 : V →L[ℝ] ℝ).contDiff
  have fix : P b=b := by ext i;fin_cases i; exact mark.symm; rfl; rfl
  have sa : ContDiffAt ℝ 1 a b := (fix.symm ▸ sA : ContDiffAt ℝ 1 A (P b)).comp _ sp.contDiffAt
  have law:=affine_director_shift mark sA rates
  filter_upwards [eventually_eventually_nhds.mpr law,sA.eventually (by decide),sa.eventually (by decide)] with y l d e
  let line:=fun t : ℝ => y+t • basisVector 1
  have dl : HasDerivAt line (basisVector 1) 0 := by simpa [line] using ((hasDerivAt_id (0:ℝ)).smul_const (basisVector 1)).const_add y
  have at0 : line 0=y := by simp [line]
  have lim : Tendsto line (𝓝 0) (𝓝 y) := at0 ▸ dl.continuousAt.tendsto
  have equal : A ∘ line =ᶠ[𝓝 0] fun s=>q (y 2)*y 0+a (line s) := by
    filter_upwards [lim.eventually l] with s h
    have h0 : line s 0=y 0 := by change y 0+s*basisVector 1 0=_;simp [basisVector]
    have h2 : line s 2=y 2 := by change y 2+s*basisVector 1 2=_;simp [basisVector]
    exact (show A (line s)=q (line s 2)*line s 0+a (line s) from h.1).trans (by rw [h0,h2])
  have lhs:=((at0.symm ▸ d.differentiableAt (by decide) : DifferentiableAt ℝ A (line 0)).hasFDerivAt.comp_hasDerivAt 0 dl)
  have rhs:=((at0.symm ▸ e.differentiableAt (by decide) : DifferentiableAt ℝ a (line 0)).hasFDerivAt.comp_hasDerivAt 0 dl).const_add (q (y 2)*y 0)
  have same:=lhs.unique (rhs.congr_of_eventuallyEq equal)
  rw [at0] at same
  exact ⟨l.self_of_nhds.1,same.symm.trans l.self_of_nhds.2⟩

end
end Ericksen.Variable
