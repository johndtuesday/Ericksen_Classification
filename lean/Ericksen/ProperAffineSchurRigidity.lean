import Ericksen.ProperPhysicalFrozenPhase
import Ericksen.ProperQuotientSchurLimit

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes
open private Ericksen.Phase.translated_affine from Ericksen.CylindricalPhase

/-- The normalized two-symbol phase equations force an affine form with
only one scalar coefficient multiplying its spatially linear part. -/
theorem proper_frozen_affine {p : P} {r M K : ℝ} (pr : 0<r) (mn : M≠0) (nf : K≠0 ∨ M^2≠1)
    (w : P → P) (smooth : ∀ x∈ball p r,ContDiffAt ℝ 2 w x)
    (laws : ∀ x∈ball p r,curl (phaseJac w x)=0 ∧ contraction (![1,0,1]:Sym) (phaseJac w x)=0 ∧
      contraction (![M^2,-(K*M),1+K^2]:Sym) (phaseJac w x)=0) :
    let H:=normal (![1,0,1]:Sym) (![M^2,-(K*M),1+K^2]:Sym)
    discr H<0 ∧ ∃ v : ℝ,∃ e : P,∀ x∈ball p r,w x=affinePhase v H e x := by
  dsimp only
  have ind : independent (![1,0,1]:Sym) (![M^2,-(K*M),1+K^2]:Sym):=by
    simpa using plane_symbol_independent (a:=1) (b:=1) one_ne_zero one_ne_zero mn nf
  have ell : 0<(![1,0,1]:Sym) 0:=by norm_num
  have det : 0<discr (![1,0,1]:Sym):=by change (0:ℝ)<1*1-0^2;norm_num
  obtain ⟨v,aff⟩:=frozen_affine _ isOpen_ball (convex_ball ..).isPreconnected p (mem_ball_self pr) w _ _ ell det ind smooth laws
  exact ⟨normal_det_neg _ _ ell det ind,v,Ericksen.Phase.translated_affine w p v _ _ aff⟩

/-- The two normalizations of the same observed quotient identify their
limits after subtracting the base value. Only the zoom divisor must be nonzero. -/
theorem proper_centered_rate {β : ℕ → P → ℝ} {η ε : ℕ → ℝ} {d r : ℝ} {p x : P} {L B : P → ℝ}
    (ep : ∀ᶠ n in atTop,ε n≠0) (ratio : Tendsto (fun n=>ε n/η n^2) atTop (𝓝 r))
    (atx : Tendsto (fun n=>(β n x-d)/η n^2) atTop (𝓝 (L x)))
    (base : Tendsto (fun n=>(β n p-d)/η n^2) atTop (𝓝 (L p)))
    (var : Tendsto (fun n=>(β n x-β n p)/ε n) atTop (𝓝 (B x))) :
    L x-L p=r*B x := by
  have eq : (fun n=>(β n x-d)/η n^2-(β n p-d)/η n^2) =ᶠ[atTop]
      fun n=>(ε n/η n^2)*((β n x-β n p)/ε n):=by
    filter_upwards [ep] with n hn
    by_cases hη : η n=0
    · simp [hη]
    · field_simp [hn,hη];ring
  exact tendsto_nhds_unique ((tendsto_congr' eq).mp (atx.sub base)) (ratio.mul var)

/-- The actual centered spiral speed profile forces an affine Schur-null
limit to be constant, and forces the limiting zoom-to-amplitude-squared ratio to vanish. -/
theorem proper_affine_speed_rigidity {c : Chart} {u v : V} (m : AlignedCylinder c u v) (Y D : Generator 1)
    (spin : Y.rotation u≠0) (nv : v≠0) (G H : Sym) (e : P) (j k ρ : ℝ)
    (gdet : discr G≠0) (hdet : discr H≠0) (nk : k≠0)
    (law : let L:=fun z : P=>Real.exp (-(2*z 0))*(k*quad (inverseForm G) (affinePhase j H e z))
      ∀ᶠ z in 𝓝 m.label,L z-L m.label=ρ*properSpiralProfile m Y D z) :
    ρ=0 ∧ j=0 ∧ quad (inverseForm G) e=0 := by
  let A:=gradientCoeffs v D.rotation (cylinderPlane m.h (m.A*m.R))
  let B:=gradientCoeffs u Y.rotation (cylinderPlane m.g m.R)
  let t:=dot v v/dot u u
  let W:=linearSpeed (A 0) (A 1) (t*B 0) (t*B 1) m.M m.K
  let Q:=k • inverseForm G
  let L:=fun z : P=>Real.exp (-(2*z 0))*(k*quad (inverseForm G) (affinePhase j H e z))
  have sc (x : P) : quad Q x=k*quad (inverseForm G) x:=by simp [Q,quad];ring
  have uu : dot u u≠0:=fun he=>spin (by rw [dotProduct_self_eq_zero.mp he,map_zero])
  have mn : m.M≠0:=by intro eq;have vv:=m.volume;rw [eq,mul_zero,zero_mul] at vv;norm_num at vv
  have tt : t≠0:=div_ne_zero (fun he=>nv (dotProduct_self_eq_zero.mp he)) uu
  have variation:=proper_transverse_variation Y m.g m.R m.σ u m.radius m.speed_positive.ne' m.material spin
  have act : ¬(A 0=0 ∧ A 1=0 ∧ t*B 0=0 ∧ t*B 1=0):=fun he=>variation
    ⟨(mul_eq_zero.mp he.2.2.1).resolve_left tt,(mul_eq_zero.mp he.2.2.2).resolve_left tt⟩
  let h:=ρ/dot u u
  let C:=L m.label-h*W m.label
  have iden : (fun z=>quad Q (affinePhase j H e z)) =ᶠ[𝓝 m.label]
      fun z=>Real.exp (z 0)^2*(C+h*W z):=by
    filter_upwards [law] with z hz
    rw [proper_profile_wave] at hz
    change L z-L m.label=ρ*((W z-W m.label)/dot u u) at hz
    have cancel : Real.exp (z 0)^2*Real.exp (-(2*z 0))=1:=by rw [Real.exp_neg,←Real.exp_nat_mul];simp
    calc
      _=Real.exp (z 0)^2*L z:=by dsimp [L];rw [←mul_assoc,cancel,one_mul,sc]
      _=_:=by congr 1;dsimp only [C,h];linear_combination hz
  obtain ⟨r0,_,null⟩:=schur_speed_rigidity Q H e m.label j C h _ _ _ _ _ _ mn m.nonaffine act iden
  have qdet : discr Q≠0:=by rw [show discr Q=k^2*discr (inverseForm G) from discr_scale ..,inverse_discr _ gdet];exact mul_ne_zero (pow_ne_zero _ nk) (inv_ne_zero gdet)
  obtain ⟨zero,qe⟩:=affine_null Q H j e qdet hdet null
  rw [sc] at qe
  exact ⟨(div_eq_zero_iff.mp r0).resolve_right uu,zero,(mul_eq_zero.mp qe).resolve_left nk⟩

/-- A nonzero null vector of the inverse transverse pencil places the
actual axial stretch strictly between two of the given principal values. -/
theorem proper_axial_strict_middle {d : V} (f : BasedFrame d) (m : MarkedCylinder f.chart)
    (inj : Function.Injective d) (e : P) (ne : e≠0)
    (null : quad (inverseForm (planeMetric ((m.A*m.R)^2) m.M m.K-m.E^2 • planeMetric (m.R^2) 1 0)) e=0) :
    ∃ i j k : Fin 3,d i=m.E^2 ∧ d j<d i ∧ d i<d k := by
  let G:=planeMetric ((m.A*m.R)^2) m.M m.K-m.E^2 • planeMetric (m.R^2) 1 0
  have nd:=proper_axial_pencil_regular f m inj
  have idet:=inverse_discr G nd
  have neg:=indefinite_of_null _ e ne (idet.trans_ne (inv_ne_zero nd)) null
  rw [idet,inv_lt_zero] at neg
  obtain ⟨i,ax⟩:=marked_cylinder_axial_stretch f m
  have ord (j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) : ∃ j k : Fin 3,d j<d i ∧ d i<d k:=by
    have fac:=proper_transverse_factor f m ij ik jk ax (m.E^2)
    have nn : (d j-m.E^2)*(d k-m.E^2)<0:=by
      by_contra! bad
      exact (not_le_of_gt neg) (fac.symm ▸ mul_nonneg (pow_nonneg m.radius.le 4) bad)
    rcases mul_neg_iff.mp nn with h | h
    · exact ⟨k,j,by linarith [h.2],by linarith [h.1]⟩
    · exact ⟨j,k,by linarith [h.1],by linarith [h.2]⟩
  have all : ∃ j k,d j<d i ∧ d i<d k:=by
    fin_cases i
    · exact ord 1 2 (by decide) (by decide) (by decide)
    · exact ord 0 2 (by decide) (by decide) (by decide)
    · exact ord 0 1 (by decide) (by decide) (by decide)
  obtain ⟨j,k,lt,gt⟩:=all;exact ⟨i,j,k,ax,lt,gt⟩

end
end Ericksen.Plane.Dilation
