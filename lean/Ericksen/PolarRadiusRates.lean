import Ericksen.PolarRadiusDifferential

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior AmbientGerm

/-- For exponents at most one and distances at most one, linear errors
are bounded by the Hölder power and squared errors by its square. -/
theorem unit_polar_powers {s a : ℝ} (ps : 0<s) (hs : s≤1) (pa : 0<a) (ha : a≤1) :
    s≤s^a ∧ s^a≤1 ∧ (s^a)^2=s^(2*a) := by
  exact ⟨by simpa using Real.rpow_le_rpow_of_exponent_ge ps hs ha,
    Real.rpow_le_one ps.le hs pa.le,by rw [mul_comm (2:ℝ),Real.rpow_mul ps.le,Real.rpow_two]⟩

/-- A squared-speed ratio near a stretch, with paired spin speeds linear in
polar distance, gives the same coarse two-power rate for the squared radius. -/
theorem radius_estimate_of_speed_balance {Q R b u v A B K s a : ℝ} (ps : 0<s) (hs : s≤1)
    (pa : 0<a) (ha : a≤1) (pK : 0≤K) (pu : 0≤u) (pv : 0≤v) (pA : 0≤A) (pB : 0≤B)
    (balance : Q=R+R*u^2-v^2) (ratio : |R-b|≤K*s^(2*a)) (src : u≤A*s) (tgt : v≤B*s) :
    |Q-b|≤(K+(|b|+K)*A^2+B^2)*s^(2*a) := by
  obtain ⟨sa,one,square⟩:=unit_polar_powers ps hs pa ha
  have p : 0≤s^a:=Real.rpow_nonneg ps.le _
  have one2 : s^(2*a)≤1:=Real.rpow_le_one ps.le hs (by linarith)
  have rb : |R|≤|b|+K:=calc
    _ = |(R-b)+b|:=by ring_nf
    _ ≤ |R-b|+|b|:=abs_add_le .. 
    _ ≤ _:=by linarith [mul_le_of_le_one_right pK one2]
  have sq (l w : ℝ) (pl : 0≤l) (pw : 0≤w) (h : w≤l*s) : w^2≤l^2*s^(2*a):=by
    rw [←square,←mul_pow];exact pow_le_pow_left₀ pw (h.trans (mul_le_mul_of_nonneg_left sa pl)) 2
  have U:=mul_le_mul rb (sq A u pA pu src) (sq_nonneg u) (add_nonneg (abs_nonneg _) pK)
  have V:=sq B v pB pv tgt
  have eq : Q-b=(R-b)+R*u^2-v^2:=by rw [balance];ring
  rw [eq];apply ((abs_sub _ _).trans (add_le_add_right (abs_add_le _ _) _)).trans
  rw [abs_mul,abs_of_nonneg (sq_nonneg u),abs_of_nonneg (sq_nonneg v)]
  linarith

/-- The angular differential bound is quantified over every physical representative
and every Euclidean-unit tangent to the actual source sphere. -/
def polarDifferentialRate (d : V) (c : MaterialCircleBand) (p : V) (U : Mat) (e : ℝ)
    (S : C(shellStrip,AmbientGerm (id : V→V))) (a K η : ℝ) : Prop :=
  ∀ (z : shellStrip) (f : BasedFrame d),f.chart.base.coords=materialShellMark c.sourceCenter U 1 z →
    S z∈graph (placed f.chart) univ → |z.val.1-e|≤η → ∀ w : V,dot w (f.chart.base.coords-c.sourceCenter)=0 →
      readingLength w=1 → |fderiv ℝ (placedRadiusSq (placed f.chart) p) f.chart.base.coords w|≤K*|z.val.1-e|^a

/-- In an oriented source axis ruler, the physical squared radius tends to the
selected spectral value and its angular differential has the single-power rate. -/
theorem polar_radius_preliminary {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (c : MaterialCircleBand) (p : V) (ctr : c.spatial.field p=0) (U : Mat) {e ω : ℝ}
    (ort : U.transpose*U=1) (det : U.det=1) (spin : c.material.spin=ω • U.mulVec (basisVector 2))
    (pole : e=0 ∨ e=Real.pi) (S : C(shellStrip,AmbientGerm (id : V→V))) (G : shellStrip→V)
    (phys : ∀ z,(S z).base=materialShellMark c.sourceCenter U 1 z ∧ materialRealizedGerm d c (S z))
    (read : ∀ z (F : V→V),S z∈graph F univ → G =ᶠ[𝓝 z] F ∘ materialShellMark c.sourceCenter U 1)
    (obs : ¬polarCapExtends d c U 1 e S) {N : ℕ} (pn : 1≤N) {i K η} (pK : 0<K) (ph : 0<η)
    (rates : polarSpectralRates d c U 1 e S G N i K η) :
    let a:=(N:ℝ)⁻¹
    ∃ L>0,∃ t>0,t≤η ∧ polarDifferentialRate d c p U e S a L t ∧
      ∀ z : shellStrip,|z.val.1-e|≤t → |placedRadiusSq id p (G z)-d i|≤L*|z.val.1-e|^(2*a) := by
  intro a
  obtain ⟨B,pB,tgt⟩:=opposite_polar_spin_speed pos inj c p ctr U ort zero_lt_one pole S G phys read obs
  obtain ⟨k,pk,jac⟩:=marked_forward_derivative_bound pos
  let A:=|ω|
  have pA : 0≤A:=abs_nonneg _
  let L:=max (6*(K+|d i| *A+k*B)) (K+(|d i|+K)*A^2+B^2)
  have pl : 0<L:=lt_of_lt_of_le (by dsimp [A];positivity) (le_max_left ..)
  have nn : (1:ℝ)≤N:=by exact_mod_cast pn
  have pa : 0<a:=inv_pos.mpr (zero_lt_one.trans_le nn)
  have ha : a≤1:=inv_le_one_of_one_le₀ nn
  have ps (z : shellStrip) : 0 < |z.val.1-e| :=abs_pos.mpr (by rcases pole with h|h <;> rw [h];exact sub_ne_zero.mpr z.property.1.1.ne';exact sub_ne_zero.mpr z.property.1.2.ne)
  let t:=min η 1
  have th : t≤η:=min_le_left ..
  refine ⟨L,pl,t,lt_min ph zero_lt_one,th,?_,?_⟩
  · intro z f mark rep hz w tan unit
    let s:=|z.val.1-e|
    obtain ⟨img,law⟩:=polar_rep_velocity c U 1 S G phys read z f mark rep
    rw [←img] at law
    have dif:=(rates z f mark rep (hz.trans th)).2.2.1
    have src:=(material_polar_spin_speed c.material c.sourceCenter U ω ort det spin z e pole).2
    rw [←mark] at src
    have τ:=tgt z;rw [←img] at τ
    have row:=(jac f w).trans (mul_le_of_le_one_right pk.le ((sup_norm_le_readingLength w).trans_eq unit))
    have ge:=(unit_polar_powers (ps z) (hz.trans (min_le_right ..)) pa ha).1
    have est:=tangential_radius_bound f c.material c.spatial c.sourceCenter p w (d i) c.source_zero ctr tan unit law dif
      (src.trans (mul_le_mul_of_nonneg_left ge pA)) (τ.trans (mul_le_mul_of_nonneg_left ge pB)) row
    calc
      _ ≤ _:=est
      _ = (6*(K+|d i| *A+k*B))*s^a:=by dsimp only [A,s,a];ring
      _ ≤ _:=mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg (ps z).le _)
  · intro z hz
    obtain ⟨f,m,_,_,rep⟩:=section_marked_rep c (S z) (phys z).1 (phys z).2
    have ratio:=(rates z f m rep (hz.trans th)).2.2.2
    exact (radius_estimate_of_speed_balance (ps z) (hz.trans (min_le_right ..)) pa ha pK.le (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) pA pB (shell_radius_speed_balance c p ctr U ort G z) ratio
      (material_polar_spin_speed _ _ U ω ort det spin z e pole).2 (tgt z)).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (ps z).le _))

end
end Ericksen.Plane.Dilation
