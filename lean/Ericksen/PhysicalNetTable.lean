import Ericksen.NetCurvatureRows
import Ericksen.NetSpectralElimination
import Ericksen.NetLogCommutators
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
  Ericksen.Plane.Dilation Ericksen.Plane.CylinderModes Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- The two sectional systems, six mixed Euclidean rows, and three
log-length commutators give every entry of the unnormalized p. 94 table.
No ordering is required in this elimination. -/
theorem net_first_order_elimination {w : V} {B : Vec 6} {D : Fin 3 → Vec 6}
    (unit : ∀ i,w i≠0) (inj : Function.Injective w)
    (g : ∀ i j k l,netCurvature (fun _=>1) B D i j k l=0)
    (h : ∀ i j k l,netCurvature w B D i j k l=0)
    (c : ∀ i j k,netLogRows (D i) j k-netLogRows (D j) i k=
      ∑ m,coeff (netBracketSlots B) i j m*netLogRows B m k) (i : Fin 3) (b : Fin 6) :
    D i b=netPhysicalTable (netRatio w) B ![D 1 5,D 2 1,D 2 3] b i := by
  obtain ⟨m0,m1,m2,m3,m4,m5⟩:=net_mixed_curvature_rows g
  obtain ⟨a,b₁,c₁⟩:=net_three_derivative_differences c
  obtain ⟨e0,e1,e2⟩:=net_sectional_curvature_rows (fun _=>one_ne_zero) g
  simp only [one_mul,mul_one] at e0 e1 e2
  obtain ⟨h0,h1,h2⟩:=net_sectional_curvature_rows unit h
  obtain ⟨nρ,ns,r0,r1,r2⟩:=net_cyclic_ratios unit inj
  have A:=net_section_eliminate (unit 2) (inj.ne (by decide : (1:Fin 3)≠0)) e0 (by simpa only [mul_assoc] using h0)
  have B':=net_section_eliminate (unit 0) (inj.ne (by decide : (2:Fin 3)≠1)) e1 (by simpa only [mul_assoc] using h1)
  have C:=net_section_eliminate (unit 1) (inj.ne (by decide : (0:Fin 3)≠2)) e2 (by simpa only [mul_assoc] using h2)
  rw [r0] at A;rw [r1] at B';rw [r2] at C
  have sa:=A.2.trans (congrArg (·+_) A.1)
  have sb:=B'.2.trans (congrArg (·+_) B'.1)
  have sc:=C.2.trans (congrArg (·+_) C.1)
  fin_cases b <;> fin_cases i
  · exact m0
  · change D 1 0=D 2 1+2*B 0*B 1-B 0*B 4-B 1*B 2-B 2*B 4
    linear_combination b₁-m4
  · change D 2 0= -(B 0)^2-_/_
    linear_combination (norm := (field_simp [nρ];ring)) sb
  · exact m5
  · change D 1 1=B 1^2-_/_
    linear_combination (norm := ring) B'.1
  · rfl
  · change D 0 2=D 2 3+B 0*(B 3+B 5)-2*B 2*B 3+B 2*B 5
    linear_combination m0-c₁
  · exact m1
  · change D 2 2=B 2^2-_/_
    linear_combination (norm := ring) C.1
  · change D 0 3= -(B 3)^2+_/_
    linear_combination (norm := (field_simp [ns];ring)) sc
  · exact m2
  · rfl
  · change D 0 4=D 1 5-B 1*(B 3+B 5)-B 3*B 4+2*B 4*B 5
    linear_combination a-m2
  · change D 1 4= -(B 4)^2+(_+1)*_*_
    linear_combination sa
  · exact m4
  · change D 0 5=B 5^2+_*_*_
    linear_combination A.1
  · rfl
  · exact m3

/-- Each of the eighteen entries in the paper's first-order derivative
table holds throughout the actual normalized physical coordinate germ. -/
theorem physical_net_first_order {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L) :
    ∀ᶠ y in 𝓝 F.base.coords,∀ i b,
    let D:=fun a k=>netD L a (fun t=>netBends L t k) y
    D i b=netPhysicalTable (netRatio (fun k=>(d k)⁻¹)) (netBends L y) ![D 1 5,D 2 1,D 2 3] b i := by
  have near:=net.2.2.2.mono fun _ h=>And.intro h.1 h.2.1
  filter_upwards [eventually_eventually_nhds.mpr near,physical_net_flatness pos net] with y loc flat
  exact net_first_order_elimination (fun i=>inv_ne_zero (pos i).ne') (inv_injective.comp inj)
    (fun i j k l=>(flat i j k l).1) (fun i j k l=>(flat i j k l).2) (net_log_commutators loc)

/-- Starting with the three vanishing physical twists, the common net,
volume normalization, and entire first-order derivative table hold on a
single neighborhood, in the original order of the principal labels. -/
theorem physical_zero_twist_net_table {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (zero : ∀ᶠ y in 𝓝 f.point,∀ i,principalTwist f.axes i y=0) :
    ∃ F J L,physicalPrincipalNet f F J L ∧
      ∀ᶠ y in 𝓝 F.base.coords,(∏ i,Real.exp (L i y))=1 ∧ ∀ i b,
        let D:=fun a k=>netD L a (fun t=>netBends L t k) y
        D i b=netPhysicalTable (netRatio (fun k=>(d k)⁻¹)) (netBends L y) ![D 1 5,D 2 1,D 2 3] b i := by
  obtain ⟨F,J,L,n⟩:=physical_normalized_net f pos inj zero
  exact ⟨F,J,L,n,((net_unit_volume n).and (physical_net_first_order pos inj n)).mono fun _ h=>⟨h.1.2,h.2⟩⟩
end
end Ericksen.OneTwist
