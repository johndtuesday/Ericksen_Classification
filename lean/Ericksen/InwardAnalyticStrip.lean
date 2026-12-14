import Ericksen.InwardSeriesDivision
import Ericksen.InwardAxialWindow

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Metric
variable {E D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]

/-- Germ of an iterated Taylor expansion in radius and scaled axial label,
read in ambient coordinates through the supplied free-chart map. -/
def ScaledInwardReading (z : ℝ → ℝ → E) (j : ℝ) (H : D → E) (u : ℕ → ℕ → D) : Prop :=
  ∀ᶠ r in 𝓝[>] (0:ℝ),∀ᶠ s in 𝓝 (0:ℝ),∃ x, HasSum (fun n : ℕ => r^n • inwardScaledRow u n s) x ∧
    z (j+r*s) r=H x

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] in
/-- The row identities give one joint analytic physical-coordinate extension
as a germ on every sufficiently small positive-radius slice. -/
theorem inward_divided_germ {z : ℝ → ℝ → E} {j : ℝ} {H : D → E} {u : ℕ → ℕ → D}
    (supp : ∀ n k,n≤k → u n k=0) (rad : 0<(inwardQuotientSeries u).radius)
    (src : ScaledInwardReading z j H u) :
    let Q := (inwardQuotientSeries u).sum
    AnalyticAt ℝ Q 0 ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),∀ᶠ w in 𝓝 (0:ℝ),z (j+w) r=H (r • Q (r,w)) := by
  let p := inwardQuotientSeries u
  refine ⟨(p.hasFPowerSeriesOnBall rad).analyticAt,?_⟩
  have enter : ∀ᶠ r in 𝓝[>] (0:ℝ),(r,(0:ℝ))∈EMetric.ball 0 p.radius :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds).eventually (EMetric.ball_mem_nhds _ rad)
  filter_upwards [src,enter,self_mem_nhdsWithin] with r hs at0 pr
  have divide : Tendsto (fun w : ℝ => w/r) (𝓝 0) (𝓝 0) := by simpa using (tendsto_id (x:=𝓝 (0:ℝ))).div_const r
  have near := (tendsto_const_nhds.prodMk_nhds (tendsto_id (x:=𝓝 (0:ℝ)))).eventually (EMetric.isOpen_ball.mem_nhds at0)
  filter_upwards [divide.eventually hs,near] with w hw inBall
  have cancel : r*(w/r)=w := by field_simp [(show 0<r from pr).ne']
  obtain ⟨x,series,eq⟩ := hw
  have id := inward_divided_sum supp series (by rwa [cancel])
  rw [cancel] at eq id
  exact eq.trans (congrArg H id)

/-- A joint analytic candidate that is constant along the radius-zero edge
agrees with the measured axial trajectory across one fixed physical interval.
The same interval has a uniform linear rate in r. -/
theorem analytic_inward_strip {z : ℝ → ℝ → E} {j : ℝ} {o : E} {F : E → E} {P : ℝ×ℝ → E}
    (an : AnalyticAt ℝ P 0) (edge : ∀ w : ℝ,P (0,w)=o)
    (germ : ∀ᶠ r in 𝓝[>] (0:ℝ),∀ᶠ w in 𝓝 (0:ℝ),z (j+w) r=P (r,w))
    (af : ∀ x,AnalyticAt ℝ F x)
    (ax : ∀ᶠ r in 𝓝[>] (0:ℝ),∀ i,HasDerivAt (fun t => z t r) (r⁻¹ • F (z i r)) i) :
    ∃ δ M : ℝ,0<δ ∧ 0≤M ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),∀ w∈Ioo (-δ) δ,
      z (j+w) r=P (r,w) ∧ dist (z (j+w) r) o≤M*r := by
  obtain ⟨M,U,nh,lip⟩ := (an.contDiffAt (n:=1)).exists_lipschitzOnWith
  obtain ⟨δ,dp,inside⟩ := Metric.mem_nhds_iff.mp (inter_mem nh an.eventually_analyticAt)
  refine ⟨δ,M,dp,M.coe_nonneg,?_⟩
  have ball (r w : ℝ) (hr : |r|<δ) (hw : w∈Ioo (-δ) δ) : (r,w)∈Metric.ball (0:ℝ×ℝ) δ := by
    change max (dist r 0) (dist w 0)<δ
    simpa only [Real.dist_eq,sub_zero] using max_lt hr (abs_lt.mpr hw)
  filter_upwards [germ,ax,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds dp)] with r near law pos small
  have hr : |r|<δ := by simpa only [abs_of_pos (show 0<r from pos)] using small
  have trial : AnalyticOnNhd ℝ (fun w : ℝ => P (r,w)) (Ioo (-δ) δ) := fun w hw =>
    (inside (ball r w hr hw)).2.comp (f:=fun t : ℝ => (r,t)) (analyticAt_const.prod analyticAt_id)
  have extend := trial_orbit_continuation isOpen_Ioo isPreconnected_Ioo
    (show (0:ℝ)∈Ioo (-δ) δ from ⟨neg_neg_of_pos dp,dp⟩) (F:=fun x => r⁻¹ • F x)
    (fun x => analyticAt_const.smul (af x)) (f:=fun w => z (j+w) r)
    (fun w _ => by simpa using (law (j+w)).scomp w ((hasDerivAt_id w).const_add j)) trial near
  intro w hw
  have eq := extend hw
  refine ⟨eq,?_⟩
  change z (j+w) r=P (r,w) at eq
  rw [eq,←edge w]
  have est := lip.dist_le_mul _ (inside (ball r w hr hw)).1 _ (inside (ball 0 w (by simpa using dp) hw)).1
  simpa only [Prod.dist_eq,dist_self,Real.dist_eq,sub_zero,abs_of_pos (show 0<r from pos),max_eq_left (show 0≤r from le_of_lt pos)] using est

/-- The two field recurrences and a geometrically bounded scaled expansion yield
the joint analytic extension and O(r) approach on a fixed physical interval. -/
theorem inward_strip_of_taylor_equations {z : ℝ → ℝ → E} {j : ℝ} {o : E} {H : D → E}
    (mapAn : AnalyticAt ℝ H 0) (mark : H 0=o) {u : ℕ → ℕ → D} {A B : D →L[ℝ] D}
    {R Z : FormalMultilinearSeries ℝ D D} (ai : Function.Injective A) (rec : InwardTaylorEquations u A B R Z)
    {C K : ℝ} (hc : 0≤C) (hk : 0<K) (bd : ∀ n k,k<n → ‖u n k‖≤C*K^n) (src : ScaledInwardReading z j H u)
    {F : E → E} (af : ∀ x,AnalyticAt ℝ F x)
    (ax : ∀ᶠ r in 𝓝[>] (0:ℝ),∀ i,HasDerivAt (fun t => z t r) (r⁻¹ • F (z i r)) i) :
    ∃ (Q : ℝ×ℝ → D) (δ M : ℝ),AnalyticAt ℝ Q 0 ∧ 0<δ ∧ 0≤M ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ),∀ w∈Ioo (-δ) δ,z (j+w) r=H (r • Q (r,w)) ∧ dist (z (j+w) r) o≤M*r := by
  let Q := (inwardQuotientSeries u).sum
  obtain ⟨qAn,germ⟩ := inward_divided_germ (inward_strict_support ai rec) (inward_quotient_radius hc hk bd) src
  let P := fun x : ℝ×ℝ => H (x.1 • Q x)
  have qa : AnalyticAt ℝ Q 0 := qAn
  have an : AnalyticAt ℝ P 0 := mapAn.comp_of_eq (analyticAt_fst.smul qa) (by simp)
  obtain ⟨δ,M,hd,hm,tail⟩ := analytic_inward_strip (P:=P) (o:=o) an (fun w => by simp [P,mark]) germ af ax
  exact ⟨Q,δ,M,qa,hd,hm,tail⟩

end
end Ericksen.Plane.CylinderModes
