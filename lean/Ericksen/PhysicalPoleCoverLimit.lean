import Ericksen.PoleDistanceStrainGerms
import Ericksen.LiftedPoleCompactness

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- A developed physical tube with its sharp source bracket bound has an analytic
strain limit on the whole punctured-cylinder cover at pole-distance scale. Every
compact set and every derivative use the same subsequence. The original axial
heights may vary in either signed slab and the winding numbers are unrestricted. -/
theorem physical_pole_cover_limit {d c q U ω S} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : DevelopedPolarFamily d c q U ω S) (h : V→BasedFrame (fun i=>(d i)⁻¹))
    (hh : ∀ x,(h x).chart=reciprocalChart (g.frame x).chart ∧ (h x).point=tubeLogPosition x)
    (sharp : ∀ l H : ℝ,0<l → l≤H → ∃ C>0,∀ u t s : ℝ,0<u → u≤min 1 l → |s|∈Icc l H →
      u*‖brackets (h ![Real.log u,t,s]).state‖≤C)
    (l H : ℝ) (pl : 0<l) (ord : l≤H) (δ s : ℕ→ℝ) (k : ℕ→ℤ)
    (pd : ∀ n,0<δ n) (small : Tendsto δ atTop (𝓝 0)) (heights : ∀ n,|s n|∈Icc l H) :
    ∃ (L : V→(Fin 3→V)) (φ : ℕ→ℕ),AnalyticOnNhd ℝ L univ ∧ StrictMono φ ∧ ∀ K : Set V,IsCompact K → ∀ w,
      TendstoUniformlyOn (fun n=>poleTensorWord w (poleZoomStrain g (δ (φ n)) (s (φ n)) (k (φ n)))) (poleTensorWord w L) atTop K := by
  let e:=fun i=>(d i)⁻¹
  obtain ⟨C,pc,bound⟩:=sharp (l/2) (H+1) (half_pos pl) (by linarith)
  apply lifted_pole_smooth_limit e _ (pole_state_strain_analytic e) tubeLogPosition (fun x _=>pole_log_position_analytic x)
    (fun n=>poleZoomStrain g (δ n) (s n) (k n)) (fun n=>pole_zoom_strain_analytic pos inj g h hh _ _ (pd n) _)
  intro x
  let M:=C/Real.exp (x 0)
  have pm : 0≤M:=(div_pos pc (Real.exp_pos _)).le
  refine ⟨boundedBasedData e M,compact_boundedBasedData _ (isolated_both_rulers (fun i=>inv_pos.mpr (pos i)) (fun _ _ eq=>inj (inv_injective eq))).1 pm,?_⟩
  filter_upwards [pole_zoom_in_slab x δ s small l H pl heights] with n hn
  refine ⟨radiusRulers (h (poleZoomLabel (δ n) (s n) (k n) x)) (δ n),?_⟩
  apply pole_zoom_strain_germ pos inj g h hh _ _ (pd n) _ x M
  have b:=bound (δ n*Real.exp (x 0)) (x 1+(k n:ℝ)*(2*Real.pi)) (s n+δ n*x 2) (mul_pos (pd n) (Real.exp_pos _)) hn.1 hn.2
  rw [Real.log_mul (pd n).ne' (Real.exp_pos _).ne',Real.log_exp] at b
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  calc
    _ = δ n*Real.exp (x 0)*‖brackets (h (poleZoomLabel (δ n) (s n) (k n) x)).state‖:=by ring
    _ ≤ C:=b

/-- From the original normalized fully twisting off-axis germ, retain the shell
branch, a nonremovable polar end, and a developed physical tube on whose entire
lifted pole-distance domain the actual strains converge smoothly on compact sets.
The quantifiers allow arbitrary axial base sequences on interior slabs and winding. -/
theorem marked_pole_cover_limit {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (D Y : Generator 1) (q : V) (cq : D.field q=0) (cy : Y.field 0=0) (f : BasedFrame d)
    (unit : dot f.point f.point=1) (off : Y.rotation f.point≠0)
    (law : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (D.field y)=Y.field (placed f.chart y))
    (twist : ∀ i,principalTwist f.axes i f.point≠0) :
    ∃ (U : Mat) (ω : ℝ) (b : shellStrip) (ort : U.transpose*U=1) (S : C(shellStrip,realizedSphereInverses d D Y))
      (e : ℝ) (p : BasedFrame (fun j=>(d j)⁻¹)),U.det=1 ∧ 0<ω ∧ Y.spin=ω • U.mulVec (basisVector 2) ∧
      realizesSphereInverse D Y (S b).val f ∧ (∀ z,inverseSphereProjection d D Y (S z)=angularSphereMap U ort z.val) ∧
      (e=0 ∨ e=Real.pi) ∧ ¬angularCapSection (inverseSphereProjection d D Y) U ort e S ∧ p.chart=reciprocalChart f.chart ∧
      ∃ g : DevelopedPolarFamily (fun j=>(d j)⁻¹) (poleSeedBand p Y D 0 cy) q U ω (ambientInverseStrip S),
      ∀ l H : ℝ,0<l → l≤H → ∀ (δ s : ℕ→ℝ) (k : ℕ→ℤ),
        (∀ n,0<δ n) → Tendsto δ atTop (𝓝 0) → (∀ n,|s n|∈Icc l H) →
        ∃ (L : V→(Fin 3→V)) (φ : ℕ→ℕ),AnalyticOnNhd ℝ L univ ∧ StrictMono φ ∧ ∀ K : Set V,IsCompact K → ∀ w,
          TendstoUniformlyOn (fun n=>poleTensorWord w (poleZoomStrain g (δ (φ n)) (s (φ n)) (k (φ n)))) (poleTensorWord w L) atTop K := by
  obtain ⟨U,ω,b,ort,S,e,p,det,pw,spin,rep,track,pole,blocked,ch,g,h,hh,sharp⟩:=marked_sharp_polar_brackets pos inj D Y q cq cy f unit off law twist
  refine ⟨U,ω,b,ort,S,e,p,det,pw,spin,rep,track,pole,blocked,ch,g,?_⟩
  apply physical_pole_cover_limit (fun i=>inv_pos.mpr (pos i)) (fun _ _ eq=>inj (inv_injective eq)) g h hh
  intro l H pl ord
  obtain ⟨C,pc,_,_,wc⟩:=sharp l H pl ord
  obtain ⟨_,bound⟩:=wc []
  exact ⟨C,pc,fun u t s pu us sh=>(bound u t s pu us sh).1⟩

end
end Ericksen.Plane.Dilation
