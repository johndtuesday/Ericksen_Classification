import Ericksen.ContinuedCircleData
import Ericksen.AngularCircleBound
import Mathlib.Topology.MetricSpace.Thickening

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Phase Frame

/-- Embed the two real meridian coordinates in a fixed Cartesian basis. -/
def planeEmbed (e : V ≃L[ℝ] V) (z : ℂ) : V := e ![z.re,z.im,0]

private theorem embed_continuous (e : V ≃L[ℝ] V) : Continuous (planeEmbed e) := by
  apply e.continuous.comp; apply continuous_pi; intro i; fin_cases i
  · exact Complex.continuous_re
  · exact Complex.continuous_im
  · exact continuous_const

/-- The fixed-radius coordinate circle and all its translates in the target meridian.
An orthonormal choice of the first two basis vectors gives a Euclidean circle. -/
def meridianCenters (e : V ≃L[ℝ] V) (R : ℝ) (o : V) : Set V :=
  {y | y-o∈planeEmbed e '' sphere (0:ℂ) R}

/-- A physical neighborhood of the translated circle, using the Cartesian metric. -/
def meridianCollar (e : V ≃L[ℝ] V) (R w : ℝ) (o : V) : Set V :=
  {y | y-o∈thickening w (planeEmbed e '' sphere (0:ℂ) R)}

/-- For any reconstruction radius there is one positive collar width for all
translates of the fixed meridian circle. A continuous radial projection reaches
the center circle, fixes it and moves each collar point less than that radius. -/
theorem translated_circle_retractions (e : V ≃L[ℝ] V) (R : ℝ) (pos : 0<R) {r : ℝ} (pr : 0<r) :
    ∃ w>0, ∀ o : V, IsOpen (meridianCollar e R w o) ∧ meridianCenters e R o⊆meridianCollar e R w o ∧
    ∃ π : V → V, ContinuousOn π (meridianCollar e R w o) ∧
      MapsTo π (meridianCollar e R w o) (meridianCenters e R o) ∧
      (∀ y∈meridianCenters e R o,π y=y) ∧ ∀ y∈meridianCollar e R w o,y∈ball (π y) r := by
  let C := planeEmbed e '' sphere (0:ℂ) R
  have compact : IsCompact C := (isCompact_sphere (0:ℂ) R).image (embed_continuous e)
  let q (x : V) : ℂ := ⟨e.symm x 0,e.symm x 1⟩
  have cq : Continuous q := Complex.equivRealProdCLM.symm.continuous.comp
    (((continuous_apply 0).comp e.symm.continuous).prodMk ((continuous_apply 1).comp e.symm.continuous))
  have qe (z : ℂ) : q (planeEmbed e z)=z := by simp [q,planeEmbed]
  let p (x : V) := planeEmbed e ((R/‖q x‖) • q x)
  let N := {x : V | q x≠0}
  have opN : IsOpen N := isOpen_ne_fun cq continuous_const
  have cp (x) (hx : x∈N) : ContinuousAt p x :=
    (embed_continuous e).continuousAt.comp ((continuousAt_const.div cq.continuousAt.norm (norm_ne_zero_iff.mpr hx)).smul cq.continuousAt)
  have lands (x) (hx : x∈N) : p x∈C := by
    refine ⟨_,?_,rfl⟩; rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (div_nonneg pos.le (norm_nonneg _)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)]
  have fixed (x) (hx : x∈C) : x∈N ∧ p x=x := by
    obtain ⟨z,hz,rfl⟩ := hx
    rw [mem_sphere,dist_zero_right] at hz
    constructor
    · change q (planeEmbed e z)≠0; rw [qe]; exact norm_ne_zero_iff.mp (hz ▸ pos.ne')
    · simp only [p,qe,hz,div_self pos.ne',one_smul]
  let W := {x : V | x∈N ∧ dist x (p x)<r}
  have opW : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr; intro x hx
    exact inter_mem (opN.mem_nhds hx.1) ((continuousAt_id.dist (cp x hx.1)).eventually_lt continuousAt_const hx.2)
  have sub : C⊆W := fun x hx => ⟨(fixed x hx).1,by simpa [(fixed x hx).2] using pr⟩
  obtain ⟨w,pw,tube⟩ := compact.exists_thickening_subset_open opW sub
  refine ⟨w,pw,?_⟩; intro o
  have ct : Continuous (fun y : V => y-o) := continuous_id.sub continuous_const
  refine ⟨isOpen_thickening.preimage ct,fun _ hx => self_subset_thickening pw C hx,
    fun y => o+p (y-o),?_,?_,?_,?_⟩
  · intro y hy; exact (continuousAt_const.add ((cp _ (tube hy).1).comp (f := fun z : V => z-o) ct.continuousAt)).continuousWithinAt
  · intro y hy; change o+p (y-o)-o∈C; rw [add_sub_cancel_left]; exact lands _ (tube hy).1
  · intro y hy; change o+p (y-o)=y; rw [(fixed _ hy).2]; abel
  · intro y hy
    change dist y (o+p (y-o))<r
    have h := (tube hy).2
    change dist (y-o) (p (y-o))<r at h
    rwa [dist_eq_norm,show y-(o+p (y-o))=y-o-p (y-o) by abel,←dist_eq_norm]

/-- A translation smaller than half the collar width places a whole half-width
collar about the next circle inside the current collar. -/
theorem translated_half_collar (e : V ≃L[ℝ] V) (R w : ℝ) (a b : V) (step : dist b a<w/2) :
    meridianCollar e R (w/2) b⊆meridianCollar e R w a := by
  intro y hy
  change y-b∈thickening (w/2) (planeEmbed e '' sphere (0:ℂ) R) at hy
  change y-a∈thickening w (planeEmbed e '' sphere (0:ℂ) R)
  obtain ⟨z,hz,near⟩ := mem_thickening_iff.mp hy
  apply mem_thickening_iff.mpr; refine ⟨z,hz,?_⟩
  have tri := dist_triangle (y-a) (y-b) z
  have trans : dist (y-a) (y-b)=dist b a := by
    simp only [dist_eq_norm]; exact congrArg norm (show (y-a)-(y-b)=b-a by abel)
  rw [trans] at tri; exact tri.trans_lt (by linarith only [step,near])

/-- H.5.1 supplies the bracket bound and H.5.2 gives a uniform analytic collar
for all translates carrying coherent physical readings. The next half-width
collar lies inside the continuation whenever the center moves less than w/2. -/
theorem uniform_translated_circle_collar (d : Vec 3) (iso : IsolatedBrackets d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (c : CircleGeometry) (e : V ≃L[ℝ] V) :
    ∃ w>0,∀ (o : V) (a : CircleReadings d c) (f : meridianCenters e c.radius o → BasedFrame d) (old : V → V),
    (∀ j,(f j).point=j.val ∧ c.Realized (f j) ∧ (∃ t, ‖brackets (f j).state‖=a.bracket t) ∧
      inverseCoord (f j).chart =ᶠ[𝓝 j.val] old) →
    ∃ H : V → V,AnalyticOnNhd ℝ H (meridianCollar e c.radius w o) ∧
      (∀ y∈meridianCenters e c.radius o,H =ᶠ[𝓝 y] old) ∧
      (∀ y∈meridianCollar e c.radius w o,orbitRadiusSq c.target c.axisPoint y∈Icc (c.minRadius^2) (c.maxRadius^2) →
        ∃ h : BasedFrame d,h.point=y ∧ c.Realized h ∧ inverseCoord h.chart =ᶠ[𝓝 y] H) ∧
      ∀ b : V,dist b o<w/2 → meridianCollar e c.radius (w/2) b⊆meridianCollar e c.radius w o := by
  obtain ⟨M,pm,bound⟩ := angular_closed_circle_bound d iso pos inj c
  obtain ⟨r,pr,collar⟩ := uniform_realized_collar d iso pos inj M pm.le
  obtain ⟨w,pw,geometry⟩ := translated_circle_retractions e c.radius c.radius_pos pr
  refine ⟨w,pw,?_⟩; intro o a f old centers
  obtain ⟨op,sub,π,ct,maps,fix,tube⟩ := geometry o
  have input (j) := centers j
  obtain ⟨H,reg,ag,rea⟩ := collar c _ _ f old (fun j => by
    obtain ⟨mark,real,⟨t,eq⟩,germ⟩ := input j
    exact ⟨mark,real,eq ▸ (bound a t).le,germ⟩) op π ct maps tube
  exact ⟨H,reg,fun y hy => ag y (sub hy) (fix _ hy),rea,fun b h => translated_half_collar _ _ _ _ _ h⟩

end
end Ericksen.Plane
