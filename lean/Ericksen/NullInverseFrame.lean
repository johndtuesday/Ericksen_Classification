import Ericksen.NullChartMetricColumns
namespace Ericksen.OneTwist
open Filter Topology Matrix Set Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- One tangent column of the actual inverse developing chart. -/
def nullInverseColumn (K : PartialHomeomorph V V) (i : Fin 3) (y : V) : V :=
  fderiv ℝ (K.symm : V → V) y (basisVector i)

/-- The inverse column is tangent to the physical leaf for a horizontal
developed index and the forward differential sends it back to its basis
vector. These identities hold throughout the image germ. -/
theorem null_inverse_frame {L : Fin 3 → V → ℝ} {t p : V} {Z : V → ℝ} {K : PartialHomeomorph V V}
    (h : isMovingMiddlePoleChart L t p Z K) :
    ∀ᶠ y in 𝓝 (K p),∀ i : Fin 3,
      fderiv ℝ (K : V → V) (K.symm y) (nullInverseColumn K i y)=basisVector i ∧
      nullInverseColumn K i y 1=basisVector i 0 := by
  have base := K.left_inv h.2.1
  have back:=h.2.2.2.1
  have lim : Tendsto K.symm (𝓝 (K p)) (𝓝 p) := by simpa only [base] using back.continuousAt.tendsto
  filter_upwards [lim.eventually h.2.2.1.eventually_analyticAt,back.eventually_analyticAt,
    K.open_target.mem_nhds (K.map_source h.2.1),lim.eventually (moving_chart_readings h).2.2] with y fw inv inside row
  have same : ((K : V → V) ∘ (K.symm : V → V)) =ᶠ[𝓝 y] id := by
    filter_upwards [K.open_target.mem_nhds inside] with v hv;exact K.right_inv hv
  intro i
  have col := DFunLike.congr_fun (same.fderiv_eq (𝕜:=ℝ)) (basisVector i)
  rw [fderiv_comp (f:=(K.symm : V → V)) (g:=(K : V → V)) y fw.differentiableAt inv.differentiableAt,
    fderiv_id,ContinuousLinearMap.comp_apply] at col
  refine ⟨col,?_⟩
  rw [row] at col;exact congrArg (fun v : V=>v 0) col

/-- Pairing a material basis vector with a column of the inverse gives
the coefficient of the corresponding lowered developed covector. Pairing
two inverse columns gives the three entries of the flat target metric. -/
theorem null_inverse_pairings {L : Fin 3 → V → ℝ} {t p : V} {Z : V → ℝ} {K : PartialHomeomorph V V}
    (h : isMovingMiddlePoleChart L t p Z K) :
    let l := netLapse L 1
    ∀ᶠ y in 𝓝 (K p),let o:=K.symm y;let H:=fun i=>nullInverseColumn K i y
      (∀ k : Fin 3,k≠1 → poleLeafWeight L t k o*H 1 k=pd k Z o ∧
        poleLeafWeight L t k o*H 2 k=pd k l o) ∧
      ∀ i j : Fin 3,i≠0 → j≠0 →
        poleLeafWeight L t 0 o*H i 0*H j 0+poleLeafWeight L t 2 o*H i 2*H j 2=
          basisVector i 1*basisVector j 2+basisVector i 2*basisVector j 1 := by
  intro l
  have lim : Tendsto K.symm (𝓝 (K p)) (𝓝 p) := by simpa only [K.left_inv h.2.1] using h.2.2.2.1.continuousAt.tendsto
  filter_upwards [null_inverse_frame h,lim.eventually (moving_chart_polarization h),
    lim.eventually (moving_chart_readings h).2.2] with y inv form row
  intro o H
  have tang (i : Fin 3) (hi : i≠0) : H i 1=0 := by change nullInverseColumn K i y 1=0;rw [(inv i).2];simp [basisVector,hi,Ne.symm hi]
  have J (i : Fin 3) : fderiv ℝ (K : V → V) (K.symm y) (H i)=basisVector i := (inv i).1
  constructor
  · intro k hk
    have test (i : Fin 3) (hi : i≠0) := form (basisVector k) (H i) (by simp [basisVector,hk,Ne.symm hk]) (tang i hi)
    have a:=test 1 (by decide);have b:=test 2 (by decide)
    dsimp only at a b
    rw [J 1,row] at a;rw [J 2,row] at b
    change _=pd k l o*basisVector 1 2+pd k Z o*basisVector 1 1 at a
    change _=pd k l o*basisVector 2 2+pd k Z o*basisVector 2 1 at b
    fin_cases k
    · simpa [basisVector] using And.intro a b
    · exact (hk rfl).elim
    · simpa [basisVector] using And.intro a b
  · intro i j hi hj;have e:=form (H i) (H j) (tang i hi) (tang j hj)
    dsimp only at e
    rwa [J i,J j] at e

end
end Ericksen.OneTwist
