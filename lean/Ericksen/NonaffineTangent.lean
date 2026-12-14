import Ericksen.TranslationBlowup

namespace Ericksen.Frame
noncomputable section
open Set Metric Filter Topology Local
open scoped ContDiff

private lemma coeff_antisymm (x : Vec 9) (i j k : Fin 3) : coeff x i j k= -coeff x j i k := by
  fin_cases i <;> fin_cases j <;> simp [coeff]

private lemma skew_gamma (w : Vec 3) (hw : ∀ i, w i≠0) (x : Vec 9) (i j k : Fin 3) :
    w k*gamma w x i j k+w j*gamma w x i k j=0 := by
  simp only [gamma,smul_eq_mul]
  rw [coeff_antisymm x i k j,coeff_antisymm x k j i,coeff_antisymm x j i k]
  field_simp [hw j,hw k]; ring

/-- A single connection preserving both diagonal metrics at simple spectrum
has zero connection coefficients and hence zero torsion-free bracket readings. -/
theorem brackets_zero_of_equal_connections {d : Vec 3} (unit : ∀ i, d i≠0) (inj : Function.Injective d)
    (x : Vec 9) (same : ∀ i j k, gamma d x i j k=gamma (fun _ => 1) x i j k) : x=0 := by
  let G := gamma (fun _ => 1) x
  have sk (i j k) : G i j k+G i k j=0 := by simpa [G] using skew_gamma _ (fun _ => one_ne_zero) x i j k
  have zero (i j k) : G i j k=0 := by
    by_cases jk : j=k
    · subst k; linarith only [sk i j j]
    have eq := skew_gamma d unit x i j k
    rw [same,same] at eq
    have mul : (d k-d j)*G i j k=0 := by linear_combination eq - d j * sk i j k
    exact (mul_eq_zero.mp mul).resolve_left (sub_ne_zero.mpr (inj.ne (Ne.symm jk)))
  have tors (i j k) : G i j k-G j i k=coeff x i j k := by
    simp only [G,gamma,smul_eq_mul,one_mul]
    rw [coeff_antisymm x j i k,coeff_antisymm x k i j,coeff_antisymm x k j i]; ring
  have cz (i j k) : coeff x i j k=0 := by rw [← tors,zero,zero,sub_self]
  funext n; obtain ⟨⟨p,k⟩,rfl⟩ := (finProdFinEquiv (m := 3) (n := 3)).surjective n
  fin_cases p
  · exact cz 0 1 k
  · exact cz 0 2 k
  · exact cz 1 2 k

theorem cartesianDifferential_director (d : Vec 3) (unit : ∀ i, d i≠0) (X : RulerData) (h : gram X.2.1 d) (i : Fin 3) :
    cartesianDifferential d X (X.2.1 i)=directorRate d i X := by
  simp only [cartesianDifferential,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply,cartesianRate,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  have sum (j : Fin 3) : (∑ a, X.2.1 i a*(X.2.1 j a/d j))=if i=j then 1 else 0 := by
    simp_rw [← mul_div_assoc]; rw [← Finset.sum_div,h]; split_ifs with eq
    · subst j; exact div_self (unit i)
    · exact zero_div _
  simp [sum,ite_smul]

private def spatialColumn (i : Fin 3) : RulerData →L[ℝ] V :=
  (ContinuousLinearMap.proj i : RulerColumns →L[ℝ] V).comp ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
private def materialColumn (i : Fin 3) : RulerData →L[ℝ] V :=
  (ContinuousLinearMap.proj i : RulerColumns →L[ℝ] V).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

/-- Affine agreement of the inverse placement on a germ forces all nine
measured brackets to vanish at its base. This uses a simple fixed spectrum. -/
theorem affine_germ_brackets_zero {d : Vec 3} (unit : ∀ i, d i≠0) (inj : Function.Injective d)
    {T : V → RulerData} {x : V} (laws : ∀ᶠ y in 𝓝 x, spatialLaw (cartesianRate d) T y ∧ gram (T y).2.1 d)
    (material : gram (T x).2.2.1 (fun _ => 1)) (L : V →L[ℝ] V) (b : V)
    (aff : inverseProjection ∘ T =ᶠ[𝓝 x] fun z => L z+b) : brackets (T x).1=0 := by
  have matchCol (i) : (fun y => L (spatialColumn i (T y))) =ᶠ[𝓝 x] materialColumn i ∘ T := by
    filter_upwards [eventually_eventually_nhds.mpr aff,laws] with y eq h
    change inverseProjection ∘ T =ᶠ[𝓝 y] fun z => L z+b at eq
    have df := eq.fderiv_eq (𝕜 := ℝ)
    rw [(inverseProjection.hasFDerivAt.comp y (derivative_of_spatialLaw h.1)).fderiv,(L.hasFDerivAt.add_const b).fderiv] at df
    have e := DFunLike.congr_fun df ((T y).2.1 i)
    rw [ContinuousLinearMap.comp_apply,cartesianDifferential_director _ unit _ h.2] at e
    exact e.symm
  obtain ⟨sys,sp⟩ := laws.self_of_nhds
  apply brackets_zero_of_equal_connections unit inj
  intro i j k
  have df := (matchCol j).fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (L ∘ spatialColumn j ∘ T) x=fderiv ℝ (materialColumn j ∘ T) x at df
  have der := derivative_of_spatialLaw sys
  rw [(L.hasFDerivAt.comp x ((spatialColumn j).hasFDerivAt.comp x der)).fderiv,
    ((materialColumn j).hasFDerivAt.comp x der).fderiv] at df
  have act := DFunLike.congr_fun df ((T x).2.1 i)
  simp only [ContinuousLinearMap.comp_apply,cartesianDifferential_director _ unit _ sp] at act
  let B := (T x).2.1
  let A := (T x).2.2.1
  let s := brackets (T x).1
  have frame (w X) : frameRate w s X i j=∑ m, gamma w s i j m • X m := by ext l; simp [frameRate,Finset.sum_apply]
  change L (frameRate d s B i j)=frameRate (fun _ => 1) s A i j at act
  rw [frame,frame,map_sum] at act
  have mapCol (m) : L (B m)=A m := (matchCol m).self_of_nhds
  simp only [map_smul,mapCol] at act
  have test := congrArg (fun z : V => ∑ a, z a*A k a) act
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at test
  have hm : gram A (fun _ => 1) := material
  rw [dot_combination hm (gamma d s i j) k,dot_combination hm (gamma (fun _ => 1) s i j) k] at test
  simpa only [mul_one] using test

private theorem BasedFrame.gram_germ {d} (g : BasedFrame d) (pos : ∀ i, 0<d i) :
    ∀ᶠ x in 𝓝 (0:V), gram (g.readings x).2.1 d ∧ gram (g.readings x).2.2.1 (fun _ => 1) := by
  have ct : Continuous (fun x : V => g.point+g.scale • x) := continuous_const.add (continuous_const.smul continuous_id)
  have lim : Tendsto (fun x : V => g.point+g.scale • x) (𝓝 0) (𝓝 g.point) := by simpa using (ct.continuousAt (x := 0)).tendsto
  filter_upwards [lim.eventually g.frame,lim.eventually (g.chart.openTarget.mem_nhds (g.chart.mapsTo _ g.chart.hasBase))] with x h mem
  exact chart_grams _ _ pos _ mem h.2.1 h.2.2.1

theorem AnalyticRulerExtension.grams {d} {b : RulerBox d} {g : BasedFrame d} (a : AnalyticRulerExtension b g)
    (pos : ∀ i, 0<d i) : ∀ x∈b.domain, gram (a.map x).2.1 d ∧ gram (a.map x).2.2.1 (fun _ => 1) := by
  have germ := g.gram_germ pos
  have inner (F : Fin 3 → RulerData →L[ℝ] V) (w : Vec 3) (h : ∀ᶠ x in 𝓝 0, gram (fun i => F i (a.map x)) w)
      (x) (hx : x∈b.domain) : gram (fun i => F i (a.map x)) w := by
    intro i j
    have col (k l) (y) (hy : y∈b.domain) := ((ContinuousLinearMap.proj l : V →L[ℝ] ℝ).analyticAt _).comp
      (((F k).analyticAt _).comp (a.analytic y hy))
    have an : AnalyticOnNhd ℝ (fun y => ∑ l, (F i (a.map y)) l*(F j (a.map y)) l) b.domain :=
      fun y hy => Finset.univ.analyticAt_sum (fun l _ => (col i l y hy).mul (col j l y hy))
    exact an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected
      (mem_ball_self b.flow.time_pos) (h.mono fun _ eq => eq i j) hx
  intro x hx
  refine ⟨inner spatialColumn d ?_ x hx,inner materialColumn (fun _ => 1) ?_ x hx⟩
  · filter_upwards [germ,a.agrees] with y h e; rw [e]; exact h.1
  · filter_upwards [germ,a.agrees] with y h e; rw [e]; exact h.2

theorem nonaffine_ruler_limit {d} (box : RulerBox d) (pos : ∀ i, 0<d i) (inj : Function.Injective d)
    (g : ℕ → BasedFrame d) (nz : ∀ n, brackets (g n).state≠0)
    (a : ∀ n, AnalyticRulerExtension box (g n)) {b : RulerData} (hb : b∈basedData d)
    (lim : Tendsto (fun n => (g n).initial) atTop (𝓝 b)) :
    ∀ᶠ x in 𝓝 (0:V), ∀ L : V →L[ℝ] V, ∀ c : V, ¬ inverseProjection ∘ rayEndpoint box.flow b =ᶠ[𝓝 x] fun z => L z+c := by
  let T := rayEndpoint box.flow b
  obtain ⟨at0,law,cv⟩ := realized_ruler_limit box pos inj g nz a hb lim
  have near : box.domain∈𝓝 (0:V) := ball_mem_nhds _ box.flow.time_pos
  have gramLim (F : Fin 3 → RulerData →L[ℝ] V) (w : Vec 3) (h : ∀ n x, x∈box.domain → gram (fun i => F i ((a n).map x)) w)
      (x) (hx : x∈box.domain) : gram (fun i => F i (T x)) w := by
    have ll : Tendsto (fun n => (a n).map x) atTop (𝓝 (T x)) := (cv []).tendsto_at hx
    intro i j
    have ct : Continuous (fun X => ∑ l, F i X l * F j X l) := continuous_finset_sum _
      (fun l _ => ((continuous_apply l).comp (F i).continuous).mul ((continuous_apply l).comp (F j).continuous))
    exact tendsto_nhds_unique (ct.continuousAt.tendsto.comp ll) (tendsto_const_nhds.congr (fun n => (h n x hx i j).symm))
  have gs := gramLim spatialColumn d (fun n x hx => ((a n).grams pos x hx).1)
  have gm := gramLim materialColumn (fun _ => 1) (fun n x hx => ((a n).grams pos x hx).2)
  have ct : Continuous (fun X : RulerData => brackets X.1) := continuous_pi (fun j =>
    (continuous_apply (into17 (into15 j))).comp continuous_fst)
  have nn : brackets (T 0).1≠0 := by
    rw [show T 0=b from at0]; intro e
    have n := hb.2.1; simp [e] at n
  have nonzero := (ct.continuousAt.comp (law 0 (mem_ball_self box.flow.time_pos)).1.continuousAt).eventually_ne nn
  filter_upwards [near,nonzero] with x hx ne
  intro L c eq
  apply ne
  exact affine_germ_brackets_zero (fun i => (pos i).ne') inj
    (Filter.mem_of_superset (isOpen_ball.mem_nhds hx) (fun y hy => ⟨law y hy,gs y hy⟩)) (gm x hx) L c eq

end
end Ericksen.Frame
