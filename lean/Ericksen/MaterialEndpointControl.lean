import Ericksen.SphereMaterialReading
import Ericksen.IntervalSpeedPropagation

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Phase Frame Cartesian
open scoped unitInterval NNReal
local notation "𝕊" => {x : V // dot x x=1}

/-- For any continuous preterminal physical lift of a Lipschitz sphere
path, the material readings obey one Lipschitz bound on the whole time
interval. Its multiplier depends only on the positive squared stretches. -/
theorem preterminal_material_lipschitz (d : V) (pos : ∀ i,0<d i) :
    ∃ c : ℝ≥0,0<c ∧ ∀ (D Y : Generator 1) (γ : C(I,𝕊)) (K : ℝ≥0),LipschitzWith K γ →
      ∀ (T : I) (L : I → realizedSphereInverses d D Y),ContinuousOn L (Iio T) →
      (∀ t<T,inverseSphereProjection d D Y (L t)=γ t) → LipschitzOnWith (c*K) (materialReading ∘ L) (Iio T) := by
  obtain ⟨c,pc,bound⟩:=material_reading_local_dist d pos
  refine ⟨c,pc,fun D Y γ K lip T L ct tracks=>interval_lipschitz_of_local _ _ _ ?_⟩
  intro t ht
  obtain ⟨U,hu,distB⟩:=bound D Y (L t)
  let W:=L ⁻¹' U ∩ Iio T
  have nt : Iio T∈𝓝 t:=isOpen_Iio.mem_nhds ht
  refine ⟨W,inter_mem ((ct.continuousAt nt) hu) nt,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro a ha b hb
  have eq:=distB (L a) ha.1 (L b) hb.1
  rw [tracks a ha.2,tracks b hb.2] at eq
  exact eq.trans (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left (lip.dist_le_mul a b) c.coe_nonneg)

/-- The material development extends to a Lipschitz Cartesian path with
the same speed bound. Every preterminal representative has the indicated
material mark. Only values up to the terminal time are intrinsic. -/
theorem material_path_extension (d : V) (pos : ∀ i,0<d i) :
    ∃ c : ℝ≥0,0<c ∧ ∀ (D Y : Generator 1) (γ : C(I,𝕊)) (K : ℝ≥0),LipschitzWith K γ →
      ∀ (T : I) (L : I → realizedSphereInverses d D Y),ContinuousOn L (Iio T) →
      (∀ t<T,inverseSphereProjection d D Y (L t)=γ t) → ∃ G : I → V,LipschitzWith (c*K) G ∧
        ∀ t<T,∀ f : BasedFrame d,realizesSphereInverse D Y (L t).val f → G t=f.chart.base.coords := by
  obtain ⟨c,pc,bound⟩:=preterminal_material_lipschitz d pos
  refine ⟨c,pc,fun D Y γ K lip T L ct tracks=>?_⟩
  obtain ⟨G,hG,agree⟩:=(bound D Y γ K lip T L ct tracks).extend_pi
  exact ⟨G,hG,fun t ht f hf=>(agree ht).symm.trans (material_reading_eq f hf)⟩

/-- The finite material endpoint estimate archived at the previous stage.
The same positive constant works for all matched generators and paths at
the fixed spectrum and for every physical representative at every time. -/
theorem material_endpoint_of_finite_lift (d : V) (pos : ∀ i,0<d i) (_inj : Function.Injective d) :
    ∃ c>0,∀ (D Y : Generator 1) (γ : C(I,𝕊)) (K : ℝ≥0),LipschitzWith K γ →
      ∀ T : I,0<T → ∀ L : I → realizedSphereInverses d D Y,ContinuousOn L (Iio T) →
      (∀ t<T,inverseSphereProjection d D Y (L t)=γ t) →
      ∃ b : V,∀ t<T,∀ f : BasedFrame d,realizesSphereInverse D Y (L t).val f →
        ‖f.chart.base.coords-b‖≤c*(K:ℝ)*((T:ℝ)-(t:ℝ)) := by
  obtain ⟨c,pc,bound⟩:=material_path_extension d pos
  refine ⟨c,pc,fun D Y γ K lip T _ L ct tracks=>?_⟩
  obtain ⟨G,hG,agree⟩:=bound D Y γ K lip T L ct tracks
  refine ⟨G T,fun t ht f hf=>?_⟩
  rw [←agree t ht f hf,←dist_eq_norm,dist_comm]
  have step:=hG.dist_le_mul T t
  rwa [show dist T t=(T:ℝ)-t from abs_of_nonneg (sub_nonneg.mpr ht.le)] at step
end
end Ericksen.Plane.Dilation
