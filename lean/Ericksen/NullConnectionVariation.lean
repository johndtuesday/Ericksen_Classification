import Ericksen.NullPencilJets
namespace Ericksen.OneTwist
open Filter Topology Matrix Set Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- The raised lapse component of the leaf Levi-Civita connection in the
two slots (a,z), computed by the Christoffel formula in the specified
coordinates with the actual inverse of the two-by-two pencil metric. -/
def nullPencilGamma (L : Fin 3 → V → ℝ) (t : V) (K : PartialHomeomorph V V)
    (a : Fin 3) (y : V) (ε : ℝ) :=
  let g:=fun i j z=>nullPencilMetric L t K i j z ε
  let det:=g 1 1 y*g 2 2 y-(g 1 2 y)^2
  (g 2 2 y*(pd a (g 2 1) y+pd 2 (g a 1) y-pd 1 (g a 2) y)-g 1 2 y*pd a (g 2 2) y)/(2*det)

/-- Linearizing the raised Christoffel formula at the flat null metric
leaves half the variation of the vertical spatial jet. All coefficient
derivatives multiplying the zero background connection cancel. -/
theorem null_linearized_christoffel {A B C S D : ℝ → ℝ} {a b c s u : ℝ}
    (aa : HasDerivAt A a 0) (bb : HasDerivAt B b 0) (cc : HasDerivAt C c 0)
    (ss : HasDerivAt S s 0) (dd : HasDerivAt D u 0)
    (vA : A 0=0) (vB : B 0=1) (vC : C 0=0) (vS : S 0=0) (vD : D 0=0) :
    HasDerivAt (fun ε=>(C ε*S ε-B ε*D ε)/(2*(A ε*C ε-(B ε)^2))) (u/2) 0 := by
  have det : 2*(A 0*C 0-(B 0)^2)≠0 := by rw [vA,vB,vC];norm_num
  apply (HasDerivAt.div (HasDerivAt.sub (cc.mul ss) (bb.mul dd)) (HasDerivAt.const_mul 2 (HasDerivAt.sub (aa.mul cc) (bb.pow 2))) det).congr_deriv
  rw [vA,vB,vC,vS,vD];ring

/-- For the two rows used by (N4), the measured pencil connection varies
by half the corresponding spatial derivative of its actual vertical
metric variation, at every point of a single image neighborhood. -/
theorem null_pencil_connection_derivative {L : Fin 3 → V → ℝ} {t p : V} {Z : V → ℝ}
    {K : PartialHomeomorph V V} (chart : isMovingMiddlePoleChart L t p Z K)
    (reg : ∀ i,AnalyticAt ℝ (L i) p) (n₀ : t 0≠0) (n₂ : t 2≠0) :
    ∀ᶠ y in 𝓝 (K p),∀ a : Fin 3,a≠0 →
      HasDerivAt (nullPencilGamma L t K a y) (pd a (nullPencilVariation L t K 2 2) y/2) 0 := by
  have back:=chart.2.2.2.1
  have lim : Tendsto K.symm (𝓝 (K p)) (𝓝 p) := by simpa only [K.left_inv chart.2.1] using back.continuousAt.tendsto
  filter_upwards [lim.eventually (eventually_all.mpr fun i=>(reg i).eventually_analyticAt),
    back.eventually_analyticAt,null_zero_shift_metric chart] with y ar inv zero
  intro a ha
  have spatial (i j k : Fin 3) := null_metric_spatial_variation (t:=t) ar inv i j k n₀ n₂
  have value (i j : Fin 3) := null_pencil_metric_derivative L K n₀ n₂ i j y
  have s:=((spatial 2 1 a).add (spatial a 1 2)).sub (spatial a 2 1)
  apply null_linearized_christoffel (value 1 1) (value 1 2) (value 2 2) s (spatial 2 2 a)
  · simpa [basisVector] using (zero 1 1 (by decide) (by decide)).1
  · simpa [basisVector] using (zero 1 2 (by decide) (by decide)).1
  · simpa [basisVector] using (zero 2 2 (by decide) (by decide)).1
  · rw [(zero 2 1 (by decide) (by decide)).2,(zero a 1 ha (by decide)).2,(zero a 2 ha (by decide)).2];ring
  · exact (zero 2 2 (by decide) (by decide)).2 a

end
end Ericksen.OneTwist
