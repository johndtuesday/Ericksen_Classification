import Ericksen.PoleDistanceSpiralTangent

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- For a developed physical tube, the only additional bracket input at the
moving polar marks is a positive lower bound for radius times the measured source
bracket. One subsequence gives the smooth tensor on the entire angular cover,
the compatible local ruler, its two nonzero translations, and a classified
spiral whose spatial centerline is exactly the missing line. -/
theorem developed_pole_spiral_tangent {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {c q U ω S} (g : DevelopedPolarFamily d c q U ω S)
    (sc : c.sourceCenter=0) (cd : c.spatial.field q=0) (ort : U.transpose*U=1) (det : U.det=1)
    (spin : c.material.spin=ω • U.mulVec (basisVector 2))
    (phys : ∀ s,(S s).base=materialShellMark c.sourceCenter U 1 s ∧ materialRealizedGerm d c (S s)) :
    let e:=fun j=>(d j)⁻¹
    ∃ h : V→BasedFrame e,(∀ x,(h x).chart=reciprocalChart (g.frame x).chart ∧ (h x).point=tubeLogPosition x) ∧
      ∀ l H : ℝ,0<l → l≤H → ∀ (δ s t : ℕ→ℝ) (k : ℕ→ℤ) (a : ℝ),
      (∀ n,0<δ n ∧ δ n≤min 1 l) → Tendsto δ atTop (𝓝 0) → (∀ n,|s n|∈Icc l H) → Tendsto t atTop (𝓝 a) →
      let z:=fun n=>![0,t n,0]; let o : V:=![0,a,0]
      let f:=fun n=>h (poleZoomLabel (δ n) (s n) (k n) (z n))
      (∃ m>0,∀ n,m≤δ n*‖brackets (f n).state‖) →
      ∃ (L : V→(Fin 3→V)) (φ : ℕ→ℕ) (r : ℝ) (T : V→RulerData) (u v : V)
        (F : TranslationChartAt e T (ball (0:V) r) u v 0) (C : AlignedCylinder F.frame.chart u v),
        AnalyticOnNhd ℝ L univ ∧ StrictMono φ ∧ 0<r ∧ RulerJetLimit e r (fun n=>radiusRulers (f (φ n)) (δ (φ n))) T ∧
        u≠0 ∧ v≠0 ∧ (∀ K : Set V,IsCompact K → ∀ w,TendstoUniformlyOn (fun n=>poleTensorWord w
          (poleZoomStrain g (δ (φ n)) (s (φ n)) (k (φ n)))) (poleTensorWord w L) atTop K) ∧
        (L =ᶠ[𝓝 o] fun y=>spatialB F.frame.chart (tubeLogPosition y-tubeLogPosition o)) ∧
        Set.range (fun h=>C.h.act (cyl 0 0 h)+tubeLogPosition o)={y : V | y 0=0 ∧ y 1=0} := by
  intro e
  obtain ⟨h,hh,sharp⟩:=developed_sharp_polar_brackets pos inj g sc cd ort det spin phys
  refine ⟨h,hh,?_⟩
  intro l H pl ord δ s t k a pd small heights ct z o f floor
  obtain ⟨m,pm,low⟩:=floor
  obtain ⟨M,_,upper⟩:=sharp l H pl ord
  have bd (n) : δ n*‖brackets (f n).state‖∈Icc m M:=by
    refine ⟨low n,?_⟩
    simpa [f,z,poleZoomLabel] using upper (δ n) (t n+(k n:ℝ)*(2*Real.pi)) (s n) (pd n).1 (pd n).2 (heights n)
  have cz : Tendsto z atTop (𝓝 o):=tendsto_pi_nhds.mpr fun j=>by fin_cases j;exact tendsto_const_nhds;exact ct;exact tendsto_const_nhds
  obtain ⟨L,φ,r,T,b,an,mono,pr,jet,at0,_,_,inv,_,conv,ag⟩:=realized_pole_cover_germ pos inj g h hh sharp l H pl ord δ s k
    (fun n=>(pd n).1) small heights z o cz m M bd
  have dest : Tendsto (fun y=>tubeLogPosition y-tubeLogPosition o) (𝓝 o) (𝓝 0):=by
    simpa using ((pole_log_position_analytic o).sub (analyticAt_const (v:=tubeLogPosition o))).continuousAt.tendsto
  have loc:=pole_realized_strain b T at0 inv (Filter.mem_of_superset (ball_mem_nhds _ pr) (fun y hy=>jet.law _ hy))
  have read:=ag.trans (dest.eventually loc)
  let D:=polarRulerGenerator c.material U
  have cen : D.field 0=0:=by
    have hz:=polar_ruler_generator_field c.material U ort 0
    rw [mulVec_zero,←sc,c.source_zero] at hz
    simpa [mulVec_mulVec,ort,sc,D] using congrArg U.transpose.mulVec hz
  obtain ⟨K,ck,away,bounds⟩:=polar_quarter_compact_band l H pl ord
  have point (n) : (f n).point=cyl (δ n) (t n+(k n:ℝ)*(2*Real.pi)) (s n):=by
    rw [show (f n).point=_ from (hh _).2];simp [z,poleZoomLabel,tubeLogPosition,Real.exp_log (pd n).1]
  have push (n) : ∀ᶠ y in 𝓝 (f n).chart.base.coords,fderiv ℝ (placed (f n).chart) y (c.spatial.field y)=D.field (placed (f n).chart y):=by
    rw [show (f n).chart=_ from (hh _).1];exact inverse_proper_match _ _ _ (developed_frame_match g sc cd ort det spin phys _)
  obtain ⟨u,v,F,C,nu,nv,line⟩:=pole_distance_spiral_tangent (fun j=>inv_pos.mpr (pos j)) (fun _ _ eq=>inj (inv_injective eq)) (f ∘ φ) (δ ∘ φ)
    (fun n=>(pd _).1) (small.comp mono.tendsto_atTop) _ _ pm (fun n=>bd _) c.spatial D 0 cen K ck away
    (fun n=>by rw [sub_zero,Function.comp_apply,point];exact bounds _ _ _ (pd _).1 (pd _).2 (heights _) (mem_closedBall_self (div_nonneg (pd _).1.le (by norm_num))))
    (fun n=>push _) pr T jet L an o read
  refine ⟨L,φ,r,T,u,v,F,C,an,mono,pr,jet,nu,nv,conv,?_,line⟩
  have mem : (0:V)∈F.frame.chart.target:=Eq.mp (congrArg (fun p : V=>p∈F.frame.chart.target) F.marked) (F.frame.chart.mapsTo _ F.frame.chart.hasBase)
  filter_upwards [read,dest.eventually (F.frame.chart.openTarget.mem_nhds mem)] with y hy hm
  exact hy.trans (F.strain _ hm).symm

end
end Ericksen.Plane.Dilation
