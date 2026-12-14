import Ericksen.MeridianParameters

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Phase Frame

/-- The actual marked chart realizes the fixed physical data and reads the specified
inverse development as a germ. -/
def realizedInverseAt (d : Vec 3) (c : CircleGeometry) (H : V → V) (y : V) : Prop :=
  ∃ g : BasedFrame d,g.point=y ∧ c.Realized g ∧ inverseCoord g.chart =ᶠ[𝓝 y] H

/-- Geometric conditions for using the original radial/axial arclength parameter
and retaining the same prescribed band on a translated meridian. -/
def admissibleMeridian (c : CircleGeometry) (e : V ≃L[ℝ] V) (o : V) : Prop :=
  ∀ y∈meridianCenters e c.radius o,meridianRadial c.target c.axisPoint y=e (basisVector 0) ∧
    orbitRadiusSq c.target c.axisPoint y∈Icc (c.minRadius^2) (c.maxRadius^2)

/-- A succession of actual inverse developments. At each step the new analytic
collar agrees with the preceding inverse as germs along the entire old circle
and contains a half-width collar about the new one. -/
inductive CollarChain (d : Vec 3) (c : CircleGeometry) (e : V ≃L[ℝ] V) (w : ℝ)
    (o : ℕ → V) (start : V → V) : ℕ → (V → V) → Prop where
  | initial : CollarChain d c e w o start 0 start
  | step {i H K} : CollarChain d c e w o start i H →
      AnalyticOnNhd ℝ K (meridianCollar e c.radius w (o i)) →
      (∀ y∈meridianCenters e c.radius (o i),K =ᶠ[𝓝 y] H) →
      (∀ y∈meridianCollar e c.radius w (o i),orbitRadiusSq c.target c.axisPoint y∈Icc (c.minRadius^2) (c.maxRadius^2) →
        realizedInverseAt d c K y) →
      dist (o (i+1)) (o i)<w/2 →
      meridianCollar e c.radius (w/2) (o (i+1))⊆meridianCollar e c.radius w (o i) →
      CollarChain d c e w o start (i+1) K

/-- The scalar readings needed by the uniform collar theorem are supplied anew
at every attained meridian from the actual chart germs on that circle. -/
theorem attained_meridian_collar (d : Vec 3) (iso : IsolatedBrackets d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (c : CircleGeometry) (e : V ≃L[ℝ] V)
    (axis : unitDirection c.target.spin=e (basisVector 1)) :
    ∃ w>0,∀ (o : V) (H : V → V),admissibleMeridian c e o →
      (∀ y∈meridianCenters e c.radius o,realizedInverseAt d c H y) →
      ∃ K,AnalyticOnNhd ℝ K (meridianCollar e c.radius w o) ∧
        (∀ y∈meridianCenters e c.radius o,K =ᶠ[𝓝 y] H) ∧
        (∀ y∈meridianCollar e c.radius w o,orbitRadiusSq c.target c.axisPoint y∈Icc (c.minRadius^2) (c.maxRadius^2) →
          realizedInverseAt d c K y) := by
  obtain ⟨w,pw,step⟩ := uniform_translated_circle_collar d iso pos inj c e
  refine ⟨w,pw,?_⟩; intro o H adm actual
  let γ := meridianParam e c.radius o
  obtain ⟨cover,ct,period⟩ := meridian_param_circle e c.radius_pos o
  have inside (t : ℝ) : γ t∈meridianCenters e c.radius o := cover ▸ mem_range_self t
  obtain ⟨a,_,witness⟩ := readings_of_realized_meridian inj c H γ (mul_pos (mul_pos (by norm_num) Real.pi_pos) c.radius_pos) ct period
    (fun t => actual _ (inside t)) (fun x => ⟨_,Filter.EventuallyEq.of_eq (meridian_param_marked axis (fun y hy => (adm y hy).1) x)⟩)
  have each (j : meridianCenters e c.radius o) : ∃ g : BasedFrame d,g.point=j.val ∧ c.Realized g ∧
      (∃ t, ‖brackets g.state‖=a.bracket t) ∧ inverseCoord g.chart =ᶠ[𝓝 j.val] H := by
    have mem : j.val∈range (meridianParam e c.radius o) := by rw [cover]; exact j.property
    obtain ⟨t,hit⟩ := mem
    obtain ⟨g,mark,real,ag,b⟩ := witness t
    change γ t=j.val at hit
    exact ⟨g,mark.trans hit,real,⟨t,b⟩,hit ▸ ag⟩
  choose f hf using each
  obtain ⟨K,reg,agree,real,_⟩ := step o a f H hf
  exact ⟨K,reg,agree,real⟩

/-- Any finite ordered sequence of small meridian translations in the radial band
is realized by a chain of compatible physical collars, including all terminal marks. -/
theorem finite_meridian_chain (d : Vec 3) (iso : IsolatedBrackets d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (c : CircleGeometry) (e : V ≃L[ℝ] V)
    (axis : unitDirection c.target.spin=e (basisVector 1)) :
    ∃ w>0,∀ (o : ℕ → V) (N : ℕ) (start : V → V),
      (∀ i,i≤N → admissibleMeridian c e (o i)) → (∀ i,i<N → dist (o (i+1)) (o i)<w/2) →
      (∀ y∈meridianCenters e c.radius (o 0),realizedInverseAt d c start y) →
      ∃ H,CollarChain d c e w o start N H ∧ ∀ y∈meridianCenters e c.radius (o N),realizedInverseAt d c H y := by
  obtain ⟨w,pw,extend⟩ := attained_meridian_collar d iso pos inj c e axis
  refine ⟨w,pw,?_⟩; intro o N start adm small initial
  have all (i : ℕ) (hi : i≤N) : ∃ H,CollarChain d c e w o start i H ∧
      ∀ y∈meridianCenters e c.radius (o i),realizedInverseAt d c H y := by
    induction i with
    | zero => exact ⟨start,.initial,initial⟩
    | succ i ih =>
      obtain ⟨H,chain,actual⟩ := ih (by omega)
      obtain ⟨K,an,agree,real⟩ := extend (o i) H (adm i (by omega)) actual
      have dist := small i (by omega)
      have sub := translated_half_collar e c.radius w (o i) (o (i+1)) dist
      refine ⟨K,.step chain an agree real dist sub,?_⟩; intro y hy
      have inner : y∈meridianCollar e c.radius (w/2) (o (i+1)) := by
        change y-o (i+1)∈thickening (w/2) (planeEmbed e '' sphere (0:ℂ) c.radius)
        change y-o (i+1)∈planeEmbed e '' sphere (0:ℂ) c.radius at hy
        exact self_subset_thickening (half_pos pw) _ hy
      exact real y (sub inner) (adm _ hi y hy).2
  exact all N le_rfl

/-- Uniform continuity supplies an ordered subdivision of any continuous path
of meridian centers on the closed unit interval. -/
theorem ordered_path_mesh (p : ℝ → V) (ct : ContinuousOn p (Icc 0 1)) {ε : ℝ} (pe : 0<ε) :
    ∃ n : ℕ,0<n ∧ ∀ i : ℕ,i<n → dist (p ((i+1:ℕ)/ (n:ℝ))) (p (i/(n:ℝ)))<ε := by
  obtain ⟨δ,pδ,h⟩ := Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous ct) ε pe
  obtain ⟨n,large⟩ := exists_nat_gt (1/δ)
  have pn : (0:ℝ)<n := (one_div_pos.mpr pδ).trans large
  have short : 1/(n:ℝ)<δ := (div_lt_iff₀ pn).mpr (by have := (div_lt_iff₀ pδ).mp large; nlinarith only [this])
  refine ⟨n,by exact_mod_cast pn,?_⟩; intro i lim
  have mem (k : ℕ) (hk : k≤n) : (k:ℝ)/n∈Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_iff₀ pn).mpr (by simpa using (show (k:ℝ)≤n by exact_mod_cast hk))⟩
  apply h _ (mem _ lim) _ (mem _ (Nat.le_of_lt lim))
  simp only [Nat.cast_succ,Real.dist_eq]; rw [add_div,add_sub_cancel_left,abs_of_pos (one_div_pos.mpr pn)]
  exact short

/-- Finite continuation along an arbitrary continuous center path of fixed-radius
meridians in one prescribed band. The chain follows the path in increasing
parameter order, retaining the old inverse germs at every intermediate circle. -/
theorem continue_meridian_path (d : Vec 3) (iso : IsolatedBrackets d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (c : CircleGeometry) (e : V ≃L[ℝ] V)
    (axis : unitDirection c.target.spin=e (basisVector 1)) (p : ℝ → V)
    (ct : ContinuousOn p (Icc 0 1)) (band : ∀ t∈Icc (0:ℝ) 1,admissibleMeridian c e (p t))
    (start : V → V) (initial : ∀ y∈meridianCenters e c.radius (p 0),realizedInverseAt d c start y) :
    ∃ w>0,∃ n : ℕ,0<n ∧ ∃ H,CollarChain d c e w (fun i => p (i/(n:ℝ))) start n H ∧
      ∀ y∈meridianCenters e c.radius (p 1),realizedInverseAt d c H y := by
  obtain ⟨w,pw,steps⟩ := finite_meridian_chain d iso pos inj c e axis
  obtain ⟨n,pn,mesh⟩ := ordered_path_mesh p ct (half_pos pw)
  have h : 0<(n:ℝ) := by exact_mod_cast pn
  obtain ⟨H,chain,actual⟩ := steps (fun i => p (i/(n:ℝ))) n start
    (fun i hi => band _ ⟨by positivity,(div_le_iff₀ h).mpr (by simpa using (show (i:ℝ)≤n by exact_mod_cast hi))⟩)
    mesh (by simpa using initial)
  exact ⟨w,pw,n,pn,H,chain,by simpa [h.ne'] using actual⟩

end
end Ericksen.Plane
