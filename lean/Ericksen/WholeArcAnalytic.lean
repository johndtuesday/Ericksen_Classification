import Ericksen.AnalyticArcSubstitution
namespace Ericksen.OneTwist
open Set Filter Topology Ericksen.Frame
noncomputable section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Restriction and reparametrization of paths as a bounded linear operator. -/
def arcReparam (g : C(UnitTime,UnitTime)) : Arc E →L[ℝ] Arc E :=
  LinearMap.mkContinuous {toFun:=fun v=>v.comp g,map_add':=by intros;rfl,map_smul':=by intros;rfl}
    1 (fun v=>by rw [one_mul];exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t=>v.norm_coe_le_norm _)

/-- Substitution of a globally analytic field is analytic in the uniform
norm at every continuous path. Stopping the path at time t lets the local
power-series construction at a constant path propagate from zero to one. -/
theorem analytic_substitution_arc [CompleteSpace F] (f : C(E,F)) (an : ∀ x,AnalyticAt ℝ f x)
    (u : Arc E) : AnalyticAt ℝ (fun v : Arc E=>f.comp v) u := by
  let stop (t : UnitTime) : C(UnitTime,UnitTime):=⟨fun r=>min r t,continuous_id.min continuous_const⟩
  let chunk (t s : UnitTime) : C(UnitTime,UnitTime):=
    ⟨fun r=>min (max r (min t s)) (max t s),(continuous_id.max continuous_const).min continuous_const⟩
  let N (t : UnitTime) (v : Arc E):=f.comp (v.comp (stop t))
  let good (t : UnitTime):=AnalyticAt ℝ (N t) u
  have nearby (t : UnitTime) : ∀ᶠ s in 𝓝 t,good t ↔ good s := by
    let pieces : C(UnitTime × UnitTime,E):=⟨fun p=>u (chunk t p.1 p.2),by
      change Continuous (fun p : UnitTime × UnitTime=>u (min (max p.2 (min t p.1)) (max t p.1)))
      fun_prop⟩
    have ct : Tendsto (fun s=>u.comp (chunk t s)) (𝓝 t) (𝓝 (constantArc (u t))) := by
      have eq : pieces.curry t=constantArc (u t) := by ext r;change u (min (max r (min t t)) (max t t))=u t;simp
      simpa only [← eq] using pieces.curry.continuous.continuousAt (x:=t) |>.tendsto
    filter_upwards [ct.eventually (analytic_substitution_constant f (u t) (an _)).eventually_analyticAt] with s h
    let M (v : Arc E):=f.comp (v.comp (chunk t s))
    have am : AnalyticAt ℝ M u := h.comp (f:=arcReparam (E:=E) (chunk t s)) ((arcReparam (E:=E) (chunk t s)).analyticAt u)
    let a:=min t s
    have ca : AnalyticAt ℝ (fun v : Arc E=>constantArc (f (v a))) u :=
      ((constantArc (E:=F)).analyticAt _).comp ((an _).comp ((ContinuousMap.evalCLM ℝ a (M:=E)).analyticAt u))
    have eq : (fun v=>N (max t s) v-N a v)=(fun v=>M v-constantArc (f (v a))) := by
      funext v; ext r
      change f (v (min r (max t s)))-f (v (min r a))=f (v (min (max r a) (max t s)))-f (v a)
      by_cases ra : r≤a
      · have ab : a≤max t s := (min_le_left ..).trans (le_max_left ..)
        simp only [min_eq_left (ra.trans ab),min_eq_left ra,max_eq_right ra,min_eq_left ab,sub_self]
      · have ar:=le_of_not_ge ra
        simp only [min_eq_right ar,max_eq_left ar]
    have ad : AnalyticAt ℝ (fun v=>M v-constantArc (f (v a))) u := am.sub ca
    rw [← eq] at ad
    have iff : good a ↔ good (max t s) := by
      constructor
      · intro h;exact (ad.add h).congr (Eventually.of_forall fun v=>sub_add_cancel ..)
      · intro h;exact (h.sub ad).congr (Eventually.of_forall fun v=>sub_sub_cancel ..)
    rcases le_total t s with ts|st
    · simpa only [a,min_eq_left ts,max_eq_right ts] using iff
    · simpa only [a,min_eq_right st,max_eq_left st] using iff.symm
  let T:={t | good t}
  have op : IsOpen T := isOpen_iff_mem_nhds.mpr fun t ht=>(nearby t).mono fun _ h=>h.mp ht
  have cl : IsClosed T := isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun t ht=>(nearby t).mono fun _ h h'=>ht (h.mpr h'))
  have start : (0:UnitTime)∈T := by
    have eq : N 0=fun v=>constantArc (f (v 0)) := by funext v;ext r;change f (v (min r 0))=f (v 0);rw [min_eq_right unitInterval.nonneg']
    change AnalyticAt ℝ (N 0) u
    rw [eq];exact ((constantArc (E:=F)).analyticAt _).comp ((an _).comp ((ContinuousMap.evalCLM ℝ 0 (M:=E)).analyticAt u))
  have full := IsClopen.eq_univ ⟨cl,op⟩ ⟨0,start⟩
  have last : good 1 := (show (1:UnitTime)∈T from full.symm ▸ mem_univ _)
  apply last.congr
  apply Eventually.of_forall
  intro v;ext r;change f (v (min r 1))=f (v r);rw [min_eq_left unitInterval.le_one']
end
end Ericksen.OneTwist
