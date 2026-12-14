import Ericksen.PoleChartPairings
import Ericksen.PoleShiftJets
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- The shifted metric entries at zero are exactly the signed Cartesian
metric, throughout the developed neighborhood. -/
theorem pole_shift_origin {t p : V} {L : Fin 3 → V → ℝ} {X : V → V} {n i j : Fin 3}
    {e f g : ℝ} {h T : ℝ → ℝ} {K : PartialHomeomorph V V} (chart : centeredPoleChart L t X n i j p e f g h T K) :
    let G:=poleShiftEntry L t i j K
    ∀ᶠ z in 𝓝 (K p),G 0 0 z 0=e ∧ G 0 1 z 0=0 ∧ G 1 1 z 0=f := by
  intro G
  have lim : Tendsto K.symm (𝓝 (K p)) (𝓝 p) := by simpa only [K.left_inv chart.2.1] using chart.2.2.2.1.continuousAt.tendsto
  filter_upwards [lim.eventually (centered_pole_pairing chart),centered_pole_inverse_tangents chart] with z pair inv
  have eq (k m : Fin 2) : G k m z 0=e*basisVector k.succ 1*basisVector m.succ 1+
      f*basisVector k.succ 2*basisVector m.succ 2 := by
    have col (r : Fin 2) := inv.2 (basisVector r.succ) (by simp [basisVector,Ne.symm (Fin.succ_ne_zero r)])
    have row:=pair _ _ (col k).1 (col m).1
    dsimp only at row;rw [(col k).2,(col m).2] at row
    rw [←row]
    dsimp [G,poleShiftEntry,poleDyad,poleInverseRow,nullInverseColumn,poleLeafWeight];ring
  simp [eq,basisVector]

/-- The principal sectional curvature of the shifted pencil multiplied
by the determinant of that same shifted metric in the developed coordinates. -/
def polePrincipalNumerator (L : Fin 3 → V → ℝ) (t : V) (n i j : Fin 3)
    (K : PartialHomeomorph V V) (z : V) (ε : ℝ) :=
  let G:=poleShiftEntry L t i j K
  let y:=K.symm z
  (G 0 0 z ε*G 1 1 z ε-(G 0 1 z ε)^2)*
    netLeafGauss (fun m=>t m+ε) (netBends L y) (fun u m=>netD L u (fun v=>netBends L v m) y) n i j

/-- Differentiating the principal Gauss equation at zero shift gives the
actual lowered Cartesian shape determinant, including its signature sign. -/
theorem pole_principal_gauss_derivative {d p : V} {L : Fin 3 → V → ℝ} {X : V → V} {n i j : Fin 3}
    {e f g : ℝ} {h T : ℝ → ℝ} {K : PartialHomeomorph V V} (ni : n≠i) (nj : n≠j) (inj : Function.Injective d)
    (phys : properPhysicalPoleRows d L X n i j p) (chart : centeredPoleChart L (fun k=>d k-d n) X n i j p e f g h T K) :
    let t:=fun k=>d k-d n
    let B:=poleShapeEntry L t n i j K
    ∀ᶠ z in 𝓝 (K p),HasDerivAt (polePrincipalNumerator L t n i j K z)
      (B 0 0 z*B 1 1 z-(B 0 1 z)^2) 0 := by
  intro t B
  have nz (k) (kn : k≠n) : t k≠0:= sub_ne_zero.mpr (inj.ne kn)
  have lim : Tendsto K.symm (𝓝 (K p)) (𝓝 p) := by simpa only [K.left_inv chart.2.1] using chart.2.2.2.1.continuousAt.tendsto
  have shifts : ∀ᶠ ε in 𝓝 (0:ℝ),∀ k,k≠n → t k+ε≠0 := by
    apply eventually_all.mpr;intro k;by_cases kn : k=n
    · exact Filter.Eventually.of_forall fun _ ne=>False.elim (ne kn)
    have ct : Continuous (fun ε : ℝ=>t k+ε) := continuous_const.add continuous_id
    exact (ct.continuousAt.eventually_ne (by simpa using nz k kn : t k+0≠0)).mono fun ε h _=>h
  filter_upwards [pole_shift_origin chart,pole_measured_inverse_rows chart,lim.eventually phys.2.2] with z origin frame obs
  let y:=K.symm z
  let u:=netShapeRate L n i y
  let v:=netShapeRate L n j y
  let G:=poleShiftEntry L t i j K
  let D:=fun ε=>G 0 0 z ε*G 1 1 z ε-(G 0 1 z ε)^2
  have D0 : D 0=e*f := by dsimp only [D,G];rw [origin.1,origin.2.1,origin.2.2];ring
  have jet:=pole_variation_is_derivative L K (nz i ni.symm) (nz j nj.symm)
  have det := ((jet 0 0 z).mul (jet 1 1 z)).sub ((jet 0 1 z).pow 2)
  have eq : polePrincipalNumerator L t n i j K z =ᶠ[𝓝 0] (fun ε=>D ε*(ε*u*v)) :=
    shifts.mono fun ε r=>congrArg (D ε * ·) (obs.2.2.2.2.2.2 ε r)
  have dD : DifferentiableAt ℝ D 0:=det.differentiableAt
  have num:=(dD.hasDerivAt.mul (((hasDerivAt_id' (0:ℝ)).mul_const u).mul_const v)).congr_of_eventuallyEq eq
  have sp:=(pole_dyad_spectrum _ _ (nz i ni.symm) (nz j nj.symm)
    frame.2.2.1 frame.2.2.2.1 frame.2.2.2.2 u v 0 0).2.2.2
  have signed : e*f*(B 0 0 z*B 1 1 z-(B 0 1 z)^2)=u*v := by simpa only [B,pole_shape_dyad] using sp
  apply num.congr_deriv
  simp only [zero_mul,mul_zero,zero_add,one_mul,D0,←signed]
  have unit : (e*f)^2=1 := by rw [mul_pow,chart.2.2.2.2.1,chart.2.2.2.2.2.1,one_mul]
  linear_combination (B 0 0 z*B 1 1 z-(B 0 1 z)^2)*unit
end
end Ericksen.OneTwist
