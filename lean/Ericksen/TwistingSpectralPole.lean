import Ericksen.TerminalRadialColumns
import Ericksen.OffAxisSphereContinuation

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Phase Frame Cartesian Matrix
open scoped unitInterval NNReal
local notation "𝕊" => {x : V // dot x x=1}

/-- One fully twisting actual mark gives a failed stereographic arc with
a noncentral paired axial endpoint at a unique reciprocal spectral radius.
The material path has a uniform Lipschitz extension; both sets of brackets
escape. On each reciprocal chart the same spatial time parameter is used. -/
theorem twisting_spectral_pole {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) :
    ∃ (c : ℝ≥0),0<c ∧ ∃ w>0,∀ (D Y : Generator 1) (q : V),D.field q=0 → Y.field 0=0 →
      ∀ (f : BasedFrame d),dot f.point f.point=1 →
      (∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (D.field y)=Y.field (placed f.chart y)) →
      (∀ i,principalTwist f.axes i f.point≠0) →
      ∃ (a : realizedSphereInverses d D Y) (U : Mat) (h : U.transpose*U=1) (s : Bool) (z : ℂ) (K : ℝ≥0) (T : I),
        let γ:=stereoContinuationArc U h s z;let p:=inverseSphereProjection d D Y
        realizesSphereInverse D Y a.val f ∧ U.det=1 ∧ γ 0=a.val.base ∧ LipschitzWith K γ ∧ 0<T ∧
        (∀ t,(∃ e,liftPrefix p a γ t e) ↔ t<T) ∧
        ∃ (L : I → realizedSphereInverses d D Y) (G : I → V),ContinuousOn L (Iio T) ∧ L 0=a ∧
          LipschitzWith (c*K) G ∧ G T≠q ∧ D.rotation (G T-q)=0 ∧ Y.rotation (γ T).val=0 ∧
          (∃! i : Fin 3,dot (G T-q) (G T-q)=(d i)⁻¹) ∧
          ∀ t<T,p (L t)=γ t ∧ (∀ e,liftPrefix p a γ t e ↔ e=L t) ∧
            ∀ k : BasedFrame d,realizesSphereInverse D Y (L t).val k →
              G t=k.chart.base.coords ∧ w≤‖brackets k.state‖*((K:ℝ)*((T:ℝ)-(t:ℝ))) ∧
              ∀ g : BasedFrame (fun i=>(d i)⁻¹),g.chart=reciprocalChart k.chart →
                w≤‖brackets g.state‖*((K:ℝ)*((T:ℝ)-(t:ℝ))) := by
  obtain ⟨c,pc,ext⟩:=material_path_extension d pos
  obtain ⟨w,pw,escape⟩:=two_ruler_terminal_escape pos inj
  obtain ⟨_,_,arc⟩:=finite_length_sphere_obstruction pos inj
  refine ⟨c,pc,w,pw,fun D Y q cq cy f unit push twist=>?_⟩
  obtain ⟨a,U,h,s,z,K,T,rep,det,start,lip,pt,att,L,ct,seed,each⟩:=arc D Y cy f unit push twist
  let γ:=stereoContinuationArc U h s z
  let p:=inverseSphereProjection d D Y
  have reached (t : I) (ht : t<T) : liftPrefix p a γ t (L t):=((each t ht).2.1 _).mpr rfl
  obtain ⟨G,speed,readG⟩:=ext D Y γ K lip T L ct (fun t ht=>(each t ht).1)
  have values (t) (ht : t<T) : G t=materialReading (L t):=readG t ht _ (L t).property.choose_spec
  have miss : ¬∃ e,liftPrefix p a γ T e:=fun h=>(lt_irrefl T) ((att T).mp h)
  obtain ⟨ma,sp,away⟩:=first_missing_paired_axes pos inj D Y q cq cy a γ K lip T pt miss L ct reached G speed.continuous values
  have exactRadius:=first_missing_spectral_radius pos inj D Y q cq cy a γ K lip T pt miss L ct reached G speed.continuous values
  exact ⟨a,U,h,s,z,K,T,rep,det,start,lip,pt,att,L,G,ct,seed,speed,away,ma,sp,exactRadius,
    fun t ht=>⟨(each t ht).1,(each t ht).2.1,fun k hk=>⟨readG t ht k hk,
      escape D Y a γ K lip T miss t (L t) ht.le (reached t ht) k hk⟩⟩⟩
end
end Ericksen.Plane.Dilation
