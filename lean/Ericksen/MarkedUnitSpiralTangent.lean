import Ericksen.UnitSectionGermTransfer
import Ericksen.PolarUnitSequences
import Ericksen.PhysicalPoleLogMetrics

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- A classified limit of actual unit-shell readings. The index map refers to the
original sequence, and the integer labels retain the original branch on every zoom. -/
def UnitPoleSpiral {d c q U ω S} (g : DevelopedPolarFamily d c q U ω S)
    (h : V→BasedFrame (fun j=>(d j)⁻¹)) (z : ℕ→shellStrip) : Prop :=
  ∃ (φ : ℕ→ℕ) (t : ℕ→ℝ) (k : ℕ→ℤ) (a : ℝ) (L : V→(Fin 3→V)) (r : ℝ)
    (T : V→RulerData) (u v : V) (F : TranslationChartAt (fun j=>(d j)⁻¹) T (ball (0:V) r) u v 0)
    (C : AlignedCylinder F.frame.chart u v),
    let δ:=fun n=>Real.sin (z (φ n)).val.1;let s:=fun n=>Real.cos (z (φ n)).val.1;let o : V:=![0,a,0]
    StrictMono φ ∧ a∈Icc 0 (2*Real.pi) ∧ Tendsto t atTop (𝓝 a) ∧
    (∀ n,t n+(k n:ℝ)*(2*Real.pi)=(z (φ n)).val.2) ∧ Tendsto δ atTop (𝓝 0) ∧
    AnalyticOnNhd ℝ L univ ∧ 0<r ∧
    RulerJetLimit (fun j=>(d j)⁻¹) r (fun n=>radiusRulers (h (poleUnitLabel (z (φ n)))) (δ n)) T ∧
    u≠0 ∧ v≠0 ∧ (∀ K : Set V,IsCompact K → ∀ w,TendstoUniformlyOn
      (fun n=>poleTensorWord w (poleZoomStrain g (δ n) (s n) (k n))) (poleTensorWord w L) atTop K) ∧
    (L =ᶠ[𝓝 o] fun y=>spatialB F.frame.chart (tubeLogPosition y-tubeLogPosition o)) ∧
    Set.range (fun s=>C.h.act (cyl 0 0 s)+tubeLogPosition o)={y : V | y 0=0 ∧ y 1=0} ∧
    PhysicalPoleMetrics L ∧ ∀ x : V,∀ k : ℤ,L ![x 0,x 1+(k:ℝ)*(2*Real.pi),x 2]=L x

/-- At each specified nonremovable pole, the developed physical shell has a
classified nonaffine tangent along a subsequence of every sequence tending to
that pole. No floor, bounded winding, or convergence of input longitudes is assumed. -/
theorem unit_shell_spiral_tangents {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {D Y : Generator 1} {q : V} (cd : D.field q=0) {U : Mat} (ort : U.transpose*U=1) (det : U.det=1)
    {ω : ℝ} (spin : Y.spin=ω • U.mulVec (basisVector 2))
    {S : C(shellStrip,realizedSphereInverses d D Y)} (track : ∀ z,inverseSphereProjection d D Y (S z)=angularSphereMap U ort z.val)
    {c : MaterialCircleBand} (sc : c.sourceCenter=0) (dc : c.spatial=D) (yc : c.material=Y)
    (g : DevelopedPolarFamily (fun i=>(d i)⁻¹) c q U ω (ambientInverseStrip S))
    (phys : ∀ s,((ambientInverseStrip S) s).base=materialShellMark c.sourceCenter U 1 s ∧
      materialRealizedGerm (fun i=>(d i)⁻¹) c ((ambientInverseStrip S) s)) :
    ∃ h : V→BasedFrame (fun j=>((d j)⁻¹)⁻¹),(∀ x,(h x).chart=reciprocalChart (g.frame x).chart ∧ (h x).point=tubeLogPosition x) ∧
      ∀ e : ℝ,(e=0 ∨ e=Real.pi) → ¬angularCapSection (inverseSphereProjection d D Y) U ort e S →
      ∀ z : ℕ→shellStrip,Tendsto (fun n=>(z n).val.1) atTop (𝓝 e) → UnitPoleSpiral g h z := by
  obtain ⟨h,hh,lim⟩:=developed_pole_spiral_tangent (fun i=>inv_pos.mpr (pos i)) (fun _ _ eq=>inj (inv_injective eq))
    g sc (dc ▸ cd) ort det (yc ▸ spin) phys
  obtain ⟨m,pm,floor⟩:=developed_unit_floor pos inj
  refine ⟨h,hh,?_⟩;intro e pole bad z toward
  obtain ⟨σ,t,k,a,ms,ha,ct,rz,point⟩:=pole_unit_subsequence z e pole toward
  let δ:=fun n=>Real.sin (z (σ n)).val.1
  let s:=fun n=>Real.cos (z (σ n)).val.1
  have lbl (n) :=pole_zoom_unit_label (z (σ n)) (t n) (k n) (point n).1
  have low (n) : m≤δ n*‖brackets (h (poleZoomLabel (δ n) (s n) (k n) ![0,t n,0])).state‖:=by
    rw [show poleZoomLabel (δ n) (s n) (k n) ![0,t n,0]=_ from lbl n]
    exact (floor D Y U ort det S track e pole bad g h hh _ (point n).2.2.2.2).le
  obtain ⟨L,φ,r,T,u,v,F,C,an,mφ,pr,jet,nu,nv,smooth,ag,axis⟩:=lim (1/2) 1 (by norm_num) (by norm_num) δ s t k a
    (fun n=>⟨(point n).2.1,(point n).2.2.1⟩) rz (fun n=>(point n).2.2.2.1) ct ⟨m,pm,low⟩
  refine ⟨σ ∘ φ,t ∘ φ,k ∘ φ,a,L,r,T,u,v,F,C,ms.comp mφ,ha,ct.comp mφ.tendsto_atTop,fun n=>(point _).1,
    rz.comp mφ.tendsto_atTop,an,pr,?_,nu,nv,smooth,ag,axis,classified_physical_pole_metrics C L an _ F.marked ag⟩
  simpa only [δ,s,lbl,Function.comp_apply] using jet

/-- From one original normalized fully twisting mark, choose a single branch,
development and reciprocal gauge before the sequence is supplied. Every lifted
sequence approaching its blocked end has a centered, nonaffine spiral tangent. -/
theorem marked_unit_spiral_tangents {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (D Y : Generator 1) (q : V) (cd : D.field q=0) (cy : Y.field 0=0) (f : BasedFrame d)
    (unit : dot f.point f.point=1) (off : Y.rotation f.point≠0)
    (law : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (D.field y)=Y.field (placed f.chart y))
    (twist : ∀ i,principalTwist f.axes i f.point≠0) :
    ∃ (U : Mat) (ω : ℝ) (b : shellStrip) (ort : U.transpose*U=1) (S : C(shellStrip,realizedSphereInverses d D Y))
      (e : ℝ) (p : BasedFrame (fun i=>(d i)⁻¹)),U.det=1 ∧ 0<ω ∧ Y.spin=ω • U.mulVec (basisVector 2) ∧
      realizesSphereInverse D Y (S b).val f ∧ (∀ z,inverseSphereProjection d D Y (S z)=angularSphereMap U ort z.val) ∧
      (e=0 ∨ e=Real.pi) ∧ ¬angularCapSection (inverseSphereProjection d D Y) U ort e S ∧ p.chart=reciprocalChart f.chart ∧
      ∃ (g : DevelopedPolarFamily (fun i=>(d i)⁻¹) (poleSeedBand p Y D 0 cy) q U ω (ambientInverseStrip S))
        (h : V→BasedFrame (fun i=>((d i)⁻¹)⁻¹)),(∀ x,(h x).chart=reciprocalChart (g.frame x).chart ∧ (h x).point=tubeLogPosition x) ∧
        ∀ z : ℕ→shellStrip,Tendsto (fun n=>(z n).val.1) atTop (𝓝 e) → UnitPoleSpiral g h z := by
  obtain ⟨U,ω,b,ort,S,det,pw,spin,rep,track,e,pole,bad⟩:=marked_angular_obstruction pos inj D Y cy f unit off law twist
  obtain ⟨p,ch,phys,_⟩:=inverse_strip_reciprocal_data pos inj cy U ort S track b f rep
  obtain ⟨g⟩:=developed_polar_family (fun i=>inv_pos.mpr (pos i)) (fun _ _ eq=>inj (inv_injective eq))
    (poleSeedBand p Y D 0 cy) q rfl cd U ort det ω spin _ phys
  obtain ⟨h,hh,allz⟩:=unit_shell_spiral_tangents pos inj cd ort det spin track rfl rfl rfl g phys
  exact ⟨U,ω,b,ort,S,e,p,det,pw,spin,rep,track,pole,bad,ch,g,h,hh,allz e pole bad⟩

end
end Ericksen.Plane.Dilation
