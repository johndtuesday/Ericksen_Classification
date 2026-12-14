import Ericksen.NetSparsePlanes
import Ericksen.PhysicalNetIdeal
namespace Ericksen.OneTwist
open Set Filter Topology Matrix MvPolynomial Ericksen.Local Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

set_option maxHeartbeats 2400000

/-- The first derivative of the raw bracket residual along the selected field
in the four coordinates of each sparse plane. -/
def netSparseFirst {R : Type*} [CommRing R] (s : Fin 3) (z : Fin 4 → R) : R :=
  let t := z 0; let h := z 1; let j := z 2; let k := z 3
  ![16*(-4*h^2*k+3*h*t^2*j-8*h*j*k^2+t^4*k+4*t^2*j^2*k-t^2*k^3-4*j^2*k^3),
    16*(4*h^2*k-3*h*j*t^2-8*h*j*k^2+4*j^2*t^2*k+4*j^2*k^3+t^4*k+t^2*k^3),
    -16*(4*h^2*k+8*h*j*k^2+3*h*j*t^2+4*j^2*k^3+4*j^2*k*t^2-k^3*t^2-k*t^4)] s

/-- Ambient first differentiation agrees with the plane calculation at every
point, including points with nonzero transverse coordinates. -/
theorem net_sparse_first {R : Type*} [CommRing R] (g : ℂ →+* R) (s : Fin 3) (z : Fin 4 → R) :
    eval₂Hom g (netSparsePlane s z) (netLie (netSparseDir s) (netSparsePoly s)) = netSparseFirst s z := by
  rw [←(net_jet_evaluation g _ _ _).2,net_sparse_jet,net_sparse_restriction]
  fin_cases s <;> simp [netSparseJet,netSparseRate,netSparseConstraint,netSparseFirst,
    op_smul_eq_smul,smul_eq_mul,pow_two] <;> simp only [net_jet_numeral_value (R:=R) 2, net_jet_numeral_rate (R:=R) 2, net_jet_numeral_value (R:=R) 3, net_jet_numeral_rate (R:=R) 3, net_jet_numeral_value (R:=R) 4, net_jet_numeral_rate (R:=R) 4, net_jet_numeral_value (R:=R) 5, net_jet_numeral_rate (R:=R) 5, net_jet_numeral_value (R:=R) 8, net_jet_numeral_rate (R:=R) 8, net_jet_numeral_value (R:=R) 16, net_jet_numeral_rate (R:=R) 16] <;> ring

/-- The second Lie derivative of the original residual at the marked point of
each plane. Both derivatives precede the substitution of zero transverse coordinates. -/
theorem net_sparse_second {R : Type*} [CommRing R] (g : ℂ →+* R) (s : Fin 3) (t h : R) :
    eval₂Hom g (netSparsePlane s ![t,h,0,0])
      (netLie (netSparseDir s) (netLie (netSparseDir s) (netSparsePoly s))) =
    ![16*(7*h^2*t^2-t^6),-16*(7*h^2*t^2+t^6),-16*(7*h^2*t^2-t^6)] s := by
  rw [←(net_jet_evaluation g _ _ _).2,net_sparse_jet,net_sparse_first]
  fin_cases s <;> simp [netSparseFirst,netSparseJet,netSparseRate,op_smul_eq_smul,smul_eq_mul,pow_two] <;>
    try simp only [net_jet_numeral_value (R:=R) 2, net_jet_numeral_rate (R:=R) 2, net_jet_numeral_value (R:=R) 3, net_jet_numeral_rate (R:=R) 3, net_jet_numeral_value (R:=R) 4, net_jet_numeral_rate (R:=R) 4, net_jet_numeral_value (R:=R) 5, net_jet_numeral_rate (R:=R) 5, net_jet_numeral_value (R:=R) 8, net_jet_numeral_rate (R:=R) 8, net_jet_numeral_value (R:=R) 16, net_jet_numeral_rate (R:=R) 16] <;> ring

/-- On any complex zero set with the physical cubic, tangency, and bracket
laws, each marked sparse point has zero surviving bend and zero auxiliary. -/
theorem net_sparse_mark_zero {I : Ideal (MvPolynomial (Fin 9) ℂ)} (law : netIdealLaws I)
    (s : Fin 3) {t h : ℂ} (point : netSparsePlane s ![t,h,0,0] ∈ zeroLocus I) : t=0 ∧ h=0 := by
  have member : netSparsePoly s ∈ I := by
    fin_cases s
    exact (law.2.2 6).1
    exact (law.2.2 8).2.2
    exact (law.2.2 7).2.1
  have raw := (net_sparse_restriction (RingHom.id ℂ) s ![t,h,0,0]).symm.trans (point _ member)
  have second := (net_sparse_second (RingHom.id ℂ) s t h).symm.trans
    (point _ (law.2.1 _ _ (law.2.1 _ _ member)))
  have ht : t^6=0 := by
    fin_cases s
    · change -4*(2*(h+0*0)^2+2*(0^2-0^2)*t^2+t^4)=0 at raw
      change 16*(7*h^2*t^2-t^6)=0 at second
      linear_combination -second/72-14*t^2*raw/72
    · change -4*(2*(h-0*0)^2+2*(0^2+0^2)*t^2-t^4)=0 at raw
      change -16*(7*h^2*t^2+t^6)=0 at second
      linear_combination -second/72+14*t^2*raw/72
    · change -4*(2*(h+0*0)^2+2*(0^2-0^2)*t^2+t^4)=0 at raw
      change -16*(7*h^2*t^2-t^6)=0 at second
      linear_combination second/72-14*t^2*raw/72
  obtain rfl := pow_eq_zero ht
  refine ⟨rfl,pow_eq_zero (n:=2) ?_⟩
  fin_cases s <;> norm_num [netSparseConstraint] at raw <;> aesop
end
end Ericksen.OneTwist
