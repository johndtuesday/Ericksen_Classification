import Ericksen.ShellBandCutoff

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology MeasureTheory

/-- A reciprocal-cut band has area at most 2πL in the unweighted
angular parameter plane; this is the measure used in the flux tests. -/
theorem shell_band_volume (δ L : ℝ) (hd : 0≤δ) (hw : δ≤Real.pi-δ) (hl : 0≤L) :
    volume.real (shellBand δ L)≤2*Real.pi*L := by
  change volume.real (Icc (δ,-L) (Real.pi-δ,L))≤_
  rw [Icc_prod_eq,Measure.volume_eq_prod ℝ ℝ,measureReal_prod_prod]
  simp only [measureReal_def,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hw),
    ENNReal.toReal_ofReal (show 0≤L- -L by linarith)]
  nlinarith [mul_nonneg hd hl]

/-- Pointwise cost of the cutoff derivatives. For |v|≤C sin θ, the
cost density is O(1/L) uniformly across both polar strips. -/
theorem shell_cutoff_error (ω C L : ℝ) (large : 1≤L) (z : ℝ × ℝ) (hz : z∈shellBand (1/L) L)
    (w : ℝ) (v : |w|≤C*Real.sin z.1) :
    let η:=shellCutoff (1/L) L;let S:=Real.sin z.1
    S*w^2*((shellT η z.1 z.2)^2+shellA ω z.1*(shellP η z.1 z.2)^2)≤
      C^2*(5+4*ω^2)/L := by
  intro η S
  have lp : 0<L:=by linarith
  have hd : 0<1/L:=by positivity
  have mem:=shell_band_subset _ _ hd hz
  have hs : 0<S:=Real.sin_pos_of_pos_of_lt_pi mem.1.1 mem.1.2
  have s1 : S≤1:=Real.sin_le_one _
  let a:=Real.sin (1/L)
  have as' : a≤S:=shell_cut_sin_le _ _ hd.le hz.1.1 hz.2.1
  have av : a≤1/L:=Real.sin_le hd.le
  have ap : 0<a:=Real.sin_pos_of_pos_of_lt_pi hd (lt_of_le_of_lt hz.1.1 mem.1.2)
  have cv : 0≤C*S:=le_trans (abs_nonneg _) v
  have vv : w^2≤(C*S)^2:=sq_le_sq.mpr (by simpa [abs_of_nonneg cv] using v)
  obtain ⟨_,_,t,p⟩:=shell_cutoff_bounds (1/L) L hd lp z hz
  let T:=shellT η z.1 z.2;let P:=shellP η z.1 z.2
  have aa : 0≤shellA ω z.1:=add_nonneg (inv_nonneg.mpr (sq_nonneg _)) (sq_nonneg _)
  have tb : T^2≤(a/S^2)^2:=sq_le_sq.mpr (by rw [abs_of_nonneg (div_nonneg ap.le (sq_nonneg S))];exact t)
  have pb : P^2≤(2/L)^2:=sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity : (0:ℝ)≤2/L)];exact p)
  have major : S*w^2*(T^2+shellA ω z.1*P^2)≤S*(C*S)^2*((a/S^2)^2+shellA ω z.1*(2/L)^2):=
    mul_le_mul (mul_le_mul_of_nonneg_left vv hs.le) (add_le_add tb (mul_le_mul_of_nonneg_left pb aa))
      (add_nonneg (sq_nonneg _) (mul_nonneg aa (sq_nonneg _))) (mul_nonneg hs.le (sq_nonneg _))
  have red : S*(C*S)^2*((a/S^2)^2+shellA ω z.1*(2/L)^2)=C^2*(a*(a/S)+4*(S+ω^2*S^3)/L^2):=by
    change _*( _+((S^2)⁻¹+ω^2)*_)=_;field_simp [hs.ne',lp.ne'];ring
  have a1 : a/S≤1:=(div_le_one hs).mpr as'
  have p1 : a*(a/S)≤1/L:=(mul_le_of_le_one_right ap.le a1).trans av
  have s3 : S^3≤1:=by simpa using pow_le_pow_left₀ hs.le s1 3
  have h2 : S+ω^2*S^3≤1+ω^2:=by nlinarith [mul_nonneg (sq_nonneg ω) (sub_nonneg.mpr s3)]
  have h3 : 4*(S+ω^2*S^3)/L^2≤4*(1+ω^2)/L:=by
    apply (div_le_div_iff₀ (sq_pos_of_pos lp) lp).mpr
    have p2:=mul_le_mul_of_nonneg_right h2 lp.le
    have p3:=mul_nonneg (show 0≤1+ω^2 by positivity) (mul_nonneg lp.le (sub_nonneg.mpr large))
    nlinarith only [p2,p3]
  apply major.trans;rw [red]
  calc C^2*(a*(a/S)+4*(S+ω^2*S^3)/L^2) ≤ C^2*(1/L+4*(1+ω^2)/L) := mul_le_mul_of_nonneg_left (add_le_add p1 h3) (sq_nonneg _)
       _ = _ := by ring

/-- On the inner exhaustion rectangle the cutoff of the four-times
larger test band is at least one quarter. -/
theorem shell_cutoff_inner (L : ℝ) (large : 1≤L) (z : ℝ × ℝ) (hz : z∈shellBand (1/L) L) :
    z∈shellBand (1/(4*L)) (4*L) ∧ (1/4:ℝ)≤shellCutoff (1/(4*L)) (4*L) z.1 z.2 := by
  have hl : 0<L:=by linarith
  let δ:=1/L;let a:=1/(4*L)
  have d : 0<δ:=by dsimp [δ];positivity
  have e : a=δ/4:=by dsimp [a,δ];ring
  have δ1 : δ≤1:=(div_le_one hl).mpr large
  have ss:=shell_cut_sin_le δ z.1 d.le hz.1.1 hz.2.1
  have lb:=Real.mul_le_sin d.le (by linarith [Real.pi_gt_three] : δ≤Real.pi/2)
  have half : (1/2:ℝ)≤2/Real.pi:=(le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
  have low : δ/2≤Real.sin z.1:=by linarith [mul_le_mul_of_nonneg_right half d.le]
  have hs : 0<Real.sin z.1:=by linarith
  have fa : Real.sin a/Real.sin z.1≤1/2:=by
    apply (div_le_iff₀ hs).mpr;have :=Real.sin_le (show 0≤a by rw [e];positivity);linarith
  have az : |z.2/(4*L)|≤1/4:=by
    rw [abs_div,abs_of_pos (by positivity : 0<4*L)]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith [abs_le.mpr ⟨hz.1.2,hz.2.2⟩])
  have sq : (z.2/(4*L))^2≤(1/4:ℝ)^2:=sq_le_sq.mpr (by rw [abs_of_pos (by norm_num : (0:ℝ)<1/4)];exact az)
  constructor
  · exact ⟨⟨by change a≤_;linarith [hz.1.1],by change -(4*L)≤_;linarith [hz.1.2]⟩,
      ⟨by change _≤Real.pi-a;linarith [hz.2.1],by change _≤4*L;linarith [hz.2.2]⟩⟩
  · change 1/4≤(1-Real.sin a/Real.sin z.1)*(1-(z.2/(4*L))^2)
    have a0 : (1/2:ℝ)≤1-Real.sin a/Real.sin z.1:=by linarith
    have b0 : (1/2:ℝ)≤1-(z.2/(4*L))^2:=by linarith
    nlinarith [mul_le_mul a0 b0 (by norm_num : (0:ℝ)≤1/2) (by linarith : 0≤1-Real.sin a/Real.sin z.1)]
end
end Ericksen.Plane.Dilation
