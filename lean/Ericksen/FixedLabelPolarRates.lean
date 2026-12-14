import Ericksen.ConnectedPolarSpectrum

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior AmbientGerm

/-- The fixed principal label, its least line sine, the physical strain-vector
error and the squared-speed ratio on a complete unwrapped polar tube. -/
def polarSpectralRates (d : V) (c : MaterialCircleBand) (U : Mat) (r e : ℝ)
    (S : C(shellStrip,AmbientGerm (id : V → V))) (G : shellStrip→V) (N : ℕ) (i : Fin 3) (K η : ℝ) : Prop :=
  ∀ (z : shellStrip) (f : BasedFrame d),f.chart.base.coords=materialShellMark c.sourceCenter U r z →
    S z∈graph (placed f.chart) univ → let s:=|z.val.1-e|
    s≤η → let v:=c.material.field f.chart.base.coords
    let C:=pullMetric (placed f.chart) f.chart.base.coords
    (∀ j,directorSine f v i≤directorSine f v j) ∧ directorSine f v i≤K*s^((N:ℝ)⁻¹) ∧
      readingLength (C.mulVec v-d i • v)≤K*s^((N:ℝ)⁻¹) ∧ |shellSpeedRatio c U r G z-d i|≤K*s^(2*(N:ℝ)⁻¹)

/-- At each nonremovable pole, a single eigenvalue works at every longitude
and in every physical representative. The strain defect has the line-sine rate,
and the squared-speed-ratio defect has twice its exponent. -/
theorem fixed_label_polar_rates {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) (prod : (∏ i,d i)=1) :
    ∃ N : ℕ,1≤N ∧ ∀ (c : MaterialCircleBand) (U : Mat) (r e : ℝ)
      (S : C(shellStrip,AmbientGerm (id : V → V))) (G : shellStrip→V),
      U.transpose*U=1 → 0<r → (e=0 ∨ e=Real.pi) →
      (∀ z,(S z).base=materialShellMark c.sourceCenter U r z ∧ materialRealizedGerm d c (S z)) →
      (∀ z (F : V→V),S z∈graph F univ → G =ᶠ[𝓝 z] F ∘ materialShellMark c.sourceCenter U r) →
      ¬polarCapExtends d c U r e S → ∃ i : Fin 3,∃ K>0,∃ η>0,polarSpectralRates d c U r e S G N i K η := by
  obtain ⟨N,pN,rate⟩:=nonremovable_polar_holder_rate pos inj prod
  refine ⟨N,pN,?_⟩
  intro c U r e S G ort pr pole phys read obs
  obtain ⟨A,pA,η,pη,angle⟩:=rate c U r e S ort pr pole phys obs
  obtain ⟨B,pB,speeds⟩:=shell_speed_bounds c U ort pr
  let a:=(N:ℝ)⁻¹
  have pa : 0<a:=inv_pos.mpr (by exact_mod_cast (show 0<N by omega))
  let M:=stretchDifferenceBound d
  have pM : 0<M:=(stretch_difference_bound d 0 0).1
  let K:=max A (max (M*B*A) (M*A^2))
  have kA : A≤K:=le_max_left .. 
  have kL : M*B*A≤K:=(le_max_left ..).trans (le_max_right ..)
  have kQ : M*A^2≤K:=(le_max_right ..).trans (le_max_right ..)
  let R:=shellSpeedRatio c U r G
  have point (z : shellStrip) (f : BasedFrame d) (mark : f.chart.base.coords=materialShellMark c.sourceCenter U r z)
      (rep : S z∈graph (placed f.chart) univ) (small : |z.val.1-e|≤η) :
      ∃ j,let s:=|z.val.1-e|;let v:=c.material.field f.chart.base.coords
          let C:=pullMetric (placed f.chart) f.chart.base.coords
          (∀ k,directorSine f v j≤directorSine f v k) ∧ directorSine f v j≤K*s^a ∧
          readingLength (C.mulVec v-d j • v)≤K*s^a ∧ |R z-d j|≤K*s^(2*a) := by
    obtain ⟨j,least,sine⟩:=angle z f mark rep small
    obtain ⟨lin,quad⟩:=shell_rep_principal_errors pos inj c U ort pr S G phys read z f mark rep j
    let s:=|z.val.1-e|;let v:=c.material.field f.chart.base.coords
    have ss : 0≤s:=abs_nonneg _
    have speed : readingLength v≤B:=by dsimp only [v];rw [mark];exact (speeds z).2
    have an : 0≤directorSine f v j:=Real.sqrt_nonneg _
    have sa : 0≤s^a:=Real.rpow_nonneg ss _
    have sq : (s^a)^2=s^(2*a):=by rw [mul_comm (2:ℝ),Real.rpow_mul ss,Real.rpow_two]
    change directorSine f v j≤A*s^a at sine
    refine ⟨j,least,sine.trans (mul_le_mul_of_nonneg_right kA sa),?_,?_⟩
    · change _≤K*s^a
      calc
        _ ≤ M*readingLength v*directorSine f v j:=lin
        _ ≤ (M*B)*(A*s^a):=mul_le_mul (mul_le_mul_of_nonneg_left speed pM.le) sine an (mul_nonneg pM.le pB.le)
        _ = M*B*A*s^a:=by ring
        _ ≤ _:=mul_le_mul_of_nonneg_right kL sa
    · change |R z-d j|≤K*s^(2*a)
      calc
        _ ≤ M*directorSine f v j^2:=quad
        _ ≤ M*(A*s^a)^2:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ an sine 2) pM.le
        _ = M*A^2*s^(2*a):=by rw [mul_pow,sq,mul_assoc]
        _ ≤ _:=mul_le_mul_of_nonneg_right kQ (Real.rpow_nonneg ss _)
  obtain ⟨δ,pδ,sep⟩:=spectrum_isolation_radius d inj
  obtain ⟨t,pt,tη,narrow⟩:=shrink_power_tube (B:=K) (mul_pos (by norm_num : (0:ℝ)<2) pa) pδ pη
  let tube:={z : shellStrip | |z.val.1-e|≤t}
  have cover (z) (hz : z∈tube) : ∃ j,|R z-d j|<δ:=by
    obtain ⟨f,m,_,_,rep⟩:=section_marked_rep c (S z) (phys z).1 (phys z).2
    obtain ⟨j,_,_,_,h⟩:=point z f m rep (hz.trans tη)
    exact ⟨j,h.trans_lt (narrow _ (abs_nonneg _) hz)⟩
  have ct:=(shell_speed_ratio_continuous c U ort pr S G phys read).2
  obtain ⟨i,label⟩:=principal_label_of_connected_reading (polar_tube_connected pole pt) R ct.continuousOn d sep cover
  refine ⟨i,K,pA.trans_le kA,t,pt,?_⟩
  intro z f mark rep s hz
  obtain ⟨j,least,an,lin,quad⟩:=point z f mark rep (hz.trans tη)
  have eq:=(label z hz j).mp (quad.trans_lt (narrow s (abs_nonneg _) hz))
  exact eq ▸ And.intro least ⟨an,lin,quad⟩

end
end Ericksen.Plane.Dilation
