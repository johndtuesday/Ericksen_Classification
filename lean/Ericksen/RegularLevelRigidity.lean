import Ericksen.FixedLevelRestrictions
import Ericksen.RegularDirectorVolume
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Repeated
open scoped ContDiff
noncomputable section

/-- The two curvature entries are genuinely smooth readings of the three
adapted metric coefficients wherever the measured gradient speed is positive. -/
theorem director_curvature_smooth {G A D : V → ℝ} {t : V} (sg : ContDiffAt ℝ ∞ G t)
    (sa : ContDiffAt ℝ ∞ A t) (sd : ContDiffAt ℝ ∞ D t) (pg : 0<G t) :
    ContDiffAt ℝ ∞ (directorShear G A D) t ∧ ContDiffAt ℝ ∞ (directorBend G A D) t := by
  have ratio {f h : V → ℝ} (sf : ContDiffAt ℝ ∞ f t) (sh : ContDiffAt ℝ ∞ h t) (nz : h t≠0) :
      ContDiffAt ℝ ∞ (fun y=>f y/h y) t := by simpa only [div_eq_mul_inv] using sf.mul (sh.inv nz)
  have κ:=ratio (((contDiffAt_const (c:=(2:ℝ))).mul sd).mul (pd_smooth sg 0)) sg pg.ne'
  constructor
  · unfold directorShear
    simpa only [div_eq_mul_inv] using (((pd_smooth sa 1).add (pd_smooth sd 0)).sub κ).mul (contDiffAt_const (c:=(2:ℝ)⁻¹))
  · have a:=((ratio (pd_smooth sd 1) sg pg.ne').sub (pd_smooth sg 2)).add (sa.mul (pd_smooth sg 0))
    exact a.sub
      (ratio (sd.mul (pd_smooth sg 1)) (sg.pow 2) (pow_ne_zero _ pg.ne'))

/-- B.6 through the constant-rank-one conclusion of B.15 in one physical
chart. On each sufficiently nearby level there is an open rectangle across
which gradient speed, twist, and both remaining curvature entries are constant.
At the mark the first fundamental form is nondegenerate and the shape has
rank exactly one. -/
theorem physical_regular_leaf_rigidity {c : Chart} {u : V → ℝ} {m : V → V} {p : ℝ → ℝ} {z : V}
    (patch : repeatedDirectorPatch c u m p z) :
    let b : V:=![0,0,u z]
    ∃ X : PartialHomeomorph V V,b∈X.source ∧ X b=z ∧ ContDiffAt ℝ ∞ X b ∧ ContDiffAt ℝ ∞ X.symm z ∧
      let G:=fun y=>Real.sqrt (dot (invariantGradient u (X y)) (invariantGradient u (X y)))
      let A:=fun y=>dot (pd 0 (X : V → V) y) (pd 2 (X : V → V) y)
      let D:=fun y=>dot (pd 1 (X : V → V) y) (pd 2 (X : V → V) y)
      let α:=pd 1 A;let τ:=directorShear G A D;let ℓ:=directorBend G A D
      let q:=fun s : ℝ=>(p s-1)/(s⁻¹^2-s)
      ContDiffAt ℝ ∞ G b ∧ scaledLeafForms X (coordinateLevelNormal X G 1) G (fun y=>q (b 2)*G y) τ ℓ 1 1 b ∧
      (∀ᶠ y in 𝓝 b,pd 0 (X : V → V) y=m (X y) ∧
        pd 1 (X : V → V) y=crossProduct (invariantGradient u (X y)) (m (X y)) ∧ (jac (X : V → V) y).det=1) ∧
      ∀ᶠ y in 𝓝 b,u (X y)=y 2 ∧ α y=dot (m (X y)) (directorCurl m (X y)) ∧ 0<G y ∧
        q (y 2)*G y*ℓ y=(τ y)^2 ∧ (q (y 2)*G y≠0 ∨ ℓ y<0) ∧
        ∃ r : ℝ,0<r ∧ ∀ v∈Metric.ball (y 0) r,∀ w∈Metric.ball (y 1) r,
          let s : V:=![v,w,y 2]
          G s=G y ∧ α s=α y ∧ τ s=τ y ∧ ℓ s=ℓ y := by
  intro b
  obtain ⟨X,hb,mark,sx,si,sy,sg,sa,sd,pg,cx,cy,flow⟩:=physical_level_developments patch
  let Y:=inverseCoord c ∘ X
  let G:=fun y=>Real.sqrt (dot (invariantGradient u (X y)) (invariantGradient u (X y)))
  let A:=fun y=>dot (pd 0 (X : V → V) y) (pd 2 (X : V → V) y)
  let D:=fun y=>dot (pd 1 (X : V → V) y) (pd 2 (X : V → V) y)
  let q:=fun s : ℝ=>(p s-1)/(s⁻¹^2-s)
  let α:=pd 1 A;let τ:=directorShear G A D;let ℓ:=directorBend G A D
  have lim : Tendsto X (𝓝 b) (𝓝 z) := mark ▸ sx.continuousAt.tendsto
  have finite {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V → E} (s : ContDiffAt ℝ ∞ f b) :=
    (s.of_le (show (3:WithTop ℕ∞)≤∞ by decide)).eventually (by decide)
  have shape:=director_curvature_smooth (G:=G) (A:=A) (D:=D) sg sa sd pg
  have ratio : ∀ᶠ y in 𝓝 b, (jac (X : V → V) y).det=1 ∧ (jac Y y).det=1 ∧ pd 0 A y=q (y 2) := by
    filter_upwards [flow,lim.eventually (repeated_patch_inverse_volume patch),finite sx,
      lim.eventually (c.openTarget.mem_nhds patch.1)] with y h vol s hy
    refine ⟨h.2.2.2.1,?_,h.2.2.2.2.1⟩
    change (jac (inverseCoord c ∘ (X : V → V)) y).det=1
    rw [jac_comp (inverseCoord c) (X : V → V) y
      ((c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hy)).differentiableAt (by decide)) (s.differentiableAt (by decide)),
      det_mul,vol,h.2.2.2.1,one_mul]
  have scalar : ∀ᶠ y in 𝓝 b,0<y 2 ∧ y 2≠1 ∧ 0<G y := by
    filter_upwards [flow,lim.eventually patch.2.2.2.2,sg.continuousAt.eventually (Ioi_mem_nhds pg)] with y h l g
    exact ⟨h.1 ▸ l.1,h.1 ▸ l.2.1,g⟩
  have forms:=physical_surface_forms (sx.of_le (by decide)) (sy.of_le (by decide)) (sg.of_le (by decide))
    (sa.of_le (by decide)) (sd.of_le (by decide)) scalar.self_of_nhds.1 pg cx cy ratio
  refine ⟨X,hb,mark,sx,si,sg,forms.1,flow.mono (fun _ h=>⟨h.2.1,h.2.2.1,h.2.2.2.1⟩),?_⟩
  have rows : ∀ᶠ y in 𝓝 b, 0<G y ∧ pd 0 α y=0 ∧ pairedCartesianRows (y 2) (q (y 2)) G α τ ℓ y := by
    filter_upwards [finite sx,finite sy,finite sg,finite sa,finite sd,eventually_eventually_nhds.mpr cx,
      eventually_eventually_nhds.mpr cy,eventually_eventually_nhds.mpr ratio,scalar] with y xS yS gS aS dS gx gy rr h
    exact ⟨h.2.2,shift_twist_transport (A:=A) (α:=α) (aS.of_le (by decide)) (rr.mono fun _ h=>⟨h.2.2,rfl⟩),
      developed_shape_compatibility xS yS (gS.of_le (by decide)) (aS.of_le (by decide)) (dS.of_le (by decide))
        h.1 h.2.2 gx gy rr⟩
  filter_upwards [eventually_eventually_nhds.mpr rows,scalar,flow,finite sg,finite (pd_smooth sa 1),
    finite shape.1,finite shape.2] with y near h f gS aS tS lS
  have pt : (![y 0,y 1,y 2] : V)=y := by ext i;fin_cases i <;> rfl
  obtain ⟨r,pr,data⟩:=rectangle_of_cartesian_rows (s:=y 0) (t:=y 1) (u:=y 2) (q:=q (y 2))
    (G:=G) (α:=α) (τ:=τ) (ℓ:=ℓ) (pt.symm ▸ gS.of_le (by decide)) (pt.symm ▸ aS.of_le (by decide))
    (pt.symm ▸ tS.of_le (by decide)) (pt.symm ▸ lS.of_le (by decide))
    (pt.symm ▸ near.mono fun v k eq=>⟨k.1,k.2.1,eq ▸ k.2.2⟩)
  have nz : (y 2)^3-1≠0 := by
    intro zero;apply h.2.1
    have factor : ((y 2)-1)*((y 2)^2+y 2+1)=0 := by linear_combination zero
    exact sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_right (by nlinarith [h.1,sq_nonneg (y 2)]))
  obtain ⟨rank,active,constant⟩:=measured_leaf_rank_one Metric.isOpen_ball (convex_ball _ _).isPreconnected
    Metric.isOpen_ball (convex_ball _ _).isPreconnected h.1 nz data (Metric.mem_ball_self pr) (Metric.mem_ball_self pr)
  refine ⟨f.1,f.2.2.2.2.2,h.2.2,by simpa only [pt] using rank,by simpa only [pt] using active,r,pr,?_⟩
  intro v hv w hw;simpa only [pt] using constant v hv w hw

end
end Ericksen.Variable
