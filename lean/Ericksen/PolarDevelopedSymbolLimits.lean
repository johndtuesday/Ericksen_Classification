import Ericksen.PolarTargetMetricLimit
import Ericksen.PolarShellDecay

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Both finite signed, density-weighted flux symbols measured at the actual
developed germ on the specified lift of a pole-distance section. -/
def poleZoomSymbols {d c q U ω S} (g : DevelopedPolarFamily d c q U ω S)
    (δ h : ℝ) (k : ℤ) (x : P) : Sym × Sym :=
  let s:=poleSourceSection δ h
  let t:=poleTargetSectionAt g δ h k x
  let Y:=polarRulerGenerator c.material U
  (properRowSymbol s t Y c.spatial x,properRowSymbol t s c.spatial Y x)

/-- Limiting symbols of the two measured finite pressure rows on the
whole angular cover. Both constant weight factors are signed and nonzero. -/
def PoleSymbolLimits {d c q U ω S} (g : DevelopedPolarFamily d c q U ω S)
    (δ h : ℕ→ℝ) (k : ℕ→ℤ) : Prop :=
  ∃ (N : Matrix (Fin 2) (Fin 2) ℝ) (α β : ℝ),N.transpose=N ∧
    (∃ a b : ℝ,0<a ∧ a<b ∧ ∀ v : ℝ,(N-v • (1:Matrix (Fin 2) (Fin 2) ℝ)).det=0 ↔ v=a ∨ v=b) ∧
    α≠0 ∧ β≠0 ∧ ∀ x : P,
      Tendsto (fun n=>(poleZoomSymbols g (δ n) (h n) (k n) x).1) atTop (𝓝 (α • (![1,0,1]:Sym))) ∧
      Tendsto (fun n=>(poleZoomSymbols g (δ n) (h n) (k n) x).2) atTop (𝓝 (β • (![N 1 1,-N 0 1,N 0 0]:Sym)))

/-- At a simple positive transverse spectrum the determinant is nonzero.
The packed inverse metric density is its cofactor row divided by the determinant. -/
theorem pole_metric_cofactor (N : Matrix (Fin 2) (Fin 2) ℝ) (sym : N.transpose=N)
    (eig : ∃ a b : ℝ,0<a ∧ a<b ∧ ∀ v : ℝ,(N-v • (1:Matrix (Fin 2) (Fin 2) ℝ)).det=0 ↔ v=a ∨ v=b)
    (μ v : ℝ) :
    let G:Sym:=![N 0 0,N 0 1,N 1 1]
    discr G=N.det ∧ N.det≠0 ∧ fluxSymbol μ v G=(μ*v/N.det) • (![N 1 1,-N 0 1,N 0 0]:Sym) := by
  intro G
  have off : N 1 0=N 0 1:=congrFun (congrFun sym 0) 1
  have dg : discr G=N.det:=by simp [G,discr,Matrix.det_fin_two,off,pow_two]
  obtain ⟨a,b,pa,pb,roots⟩:=eig
  have ne : N.det≠0:=by intro h;rcases (roots 0).mp (by simpa using h) with aa|bb <;> linarith
  refine ⟨dg,ne,?_⟩
  funext i;fin_cases i <;> simp [fluxSymbol,inverseForm,dg,G,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]

/-- Both measured symbols converge with the regular polar pencil when the
unscaled strain tends at every point to a spiral with a fixed positive axial
eigenvalue in the reciprocal metric. The actual finite symbols retain their
density signs. No convergence of placements or of target frame orientations
is assumed. -/
theorem pole_zoom_symbol_limits {d c q U ω S} (g : DevelopedPolarFamily d c q U ω S)
    (sc : c.sourceCenter=0) (cd : c.spatial.field q=0) (ort : U.transpose*U=1) (det : U.det=1)
    (spin : c.material.spin=ω • U.mulVec (basisVector 2))
    (phys : ∀ z,(S z).base=materialShellMark c.sourceCenter U 1 z ∧ materialRealizedGerm d c (S z))
    (δ h : ℕ→ℝ) (k : ℕ→ℤ) {H κ : ℝ} (nz : H≠0) (pk : 0<κ) (pd : ∀ n,0<δ n)
    (small : Tendsto δ atTop (𝓝 0)) (height : Tendsto h atTop (𝓝 H)) (L : V→Mat) (metric : PhysicalPoleMetrics L)
    (ax : ∀ x : P,(L (sliceMap x))⁻¹.mulVec (basisVector 2)=κ • basisVector 2)
    (cv : ∀ x : P,Tendsto (fun n=>(poleZoomStrain g (δ n) (h n) (k n) (sliceMap x) : Mat)) atTop (𝓝 (L (sliceMap x)))) :
    PoleSymbolLimits g δ h k := by
  obtain ⟨N,sym,_,eig,met⟩:=metric
  let G:Sym:=![N 0 0,N 0 1,N 1 1]
  obtain ⟨dg,nd,packed⟩:=pole_metric_cofactor N sym eig H (H^2)
  have ni : discr (![1,0,1]:Sym)≠0:=by change (1:ℝ)*1-0^2≠0;norm_num
  have ng : discr G≠0:=dg.trans_ne nd
  refine ⟨N,H*(H^2*κ),H*H^2/N.det,sym,eig,by positivity,div_ne_zero (mul_ne_zero nz (pow_ne_zero 2 nz)) nd,?_⟩
  intro x
  let M:=Inv.inv (α:=Mat) (L (sliceMap x))
  have inv : ContinuousAt (Inv.inv : Mat→Mat) (L (sliceMap x)):=by
    apply continuousAt_matrix_inv;rw [(met _).1,Ring.inverse_eq_inv'];exact continuousAt_inv₀ one_ne_zero
  have invlim:=inv.tendsto.comp (cv x)
  have sy : M.transpose=M:=by
    apply tendsto_nhds_unique _ invlim
    have law n : (Inv.inv (α:=Mat) (poleZoomStrain g (δ n) (h n) (k n) (sliceMap x))).transpose=
        Inv.inv (α:=Mat) (poleZoomStrain g (δ n) (h n) (k n) (sliceMap x)):=by
      rw [Matrix.transpose_nonsing_inv];congr 1;simp [poleZoomStrain,inverseStrain]
    have trans : Continuous (Matrix.transpose : Mat→Mat):=continuous_id.matrix_transpose
    exact (trans.continuousAt.tendsto.comp invlim).congr (fun n=>law n)
  obtain ⟨speed,density,gram⟩:=pole_target_metric_limit g sc cd ort det spin phys δ h k nz pd small height x M pk sy (ax x) invlim
  have gm : (![poleHorizontalMetric polePhysicalPose M (sliceMap x) 0 0,poleHorizontalMetric polePhysicalPose M (sliceMap x) 0 1,
    poleHorizontalMetric polePhysicalPose M (sliceMap x) 1 1]:Sym)=Real.exp (2*x 0) • G:=by
    rw [(met _).2.2];ext i;fin_cases i <;> rfl
  rw [gm] at gram
  have sr:=pole_source_metric_limits c.material U ort det ω spin (sc ▸ c.source_zero) δ h nz small height univ
  constructor
  · have lim:=flux_limit (Real.exp_pos _).ne' ni (sr.density x trivial) speed (sr.metric x trivial)
    simpa only [show fluxSymbol H (H^2*κ) (![1,0,1]:Sym)=(H*(H^2*κ)) • (![1,0,1]:Sym) by
      unfold fluxSymbol;congr 1;ext i;fin_cases i <;> norm_num [inverseForm,discr,Matrix.cons_val_two,vecHead,vecTail]] using lim
  · rw [←packed]
    exact flux_limit (Real.exp_pos _).ne' ng density (sr.speed x trivial) gram

/-- Every classified unit-shell spiral subsequence supplies the actual two
limiting symbols after one choice of reduced angles and exact windings. -/
theorem pole_spiral_symbol_subsequence {d c q U ω S} (g : DevelopedPolarFamily d c q U ω S)
    (sc : c.sourceCenter=0) (cd : c.spatial.field q=0) (ort : U.transpose*U=1) (det : U.det=1)
    (spin : c.material.spin=ω • U.mulVec (basisVector 2))
    (phys : ∀ z,(S z).base=materialShellMark c.sourceCenter U 1 z ∧ materialRealizedGerm d c (S z))
    {e : ℝ} (pole : e=0 ∨ e=Real.pi) (z : ℕ→shellStrip) (near : Tendsto (fun n=>(z n).val.1) atTop (𝓝 e))
    {frame} (spiral : UnitPoleSpiral g frame z) :
    ∃ (σ : ℕ→ℕ) (θ : ℕ→ℝ) (k : ℕ→ℤ) (a : ℝ),StrictMono σ ∧ Tendsto θ atTop (𝓝 a) ∧
      (∀ n,θ n+(k n:ℝ)*(2*Real.pi)=(z (σ n)).val.2) ∧
      PoleSymbolLimits g (fun n=>Real.sin (z (σ n)).val.1) (fun n=>Real.cos (z (σ n)).val.1) k := by
  obtain ⟨σ,θ,k,a,L,r,T,u,v,F,C,ms,_,ct,wind,small,an,_,_,_,_,conv,ag,_,met,_⟩:=spiral
  have pE : C.E≠0:=by intro h;have ht:=C.volume;rw [h,mul_zero] at ht;norm_num at ht
  have nh : Real.cos e≠0:=by rcases pole with rfl|rfl <;> simp
  refine ⟨σ,θ,k,a,ms,ct,wind,pole_zoom_symbol_limits g sc cd ort det spin phys _ _ _ nh (inv_pos.mpr (sq_pos_of_ne_zero pE))
    (fun n=>Real.sin_pos_of_pos_of_lt_pi (z _).property.1.1 (z _).property.1.2) small
    ((Real.continuous_cos.continuousAt.tendsto.comp near).comp ms.tendsto_atTop) L met ?_ ?_⟩
  · obtain ⟨_,_,_,_,data⟩:=met
    exact fun x=>pole_inverse_axial_eigen _ (pow_ne_zero 2 pE) (data _).1 (pole_spiral_axial_eigen C L an _ F.marked ag _)
  · intro x
    exact (conv {sliceMap x} isCompact_singleton []).tendsto_at (mem_singleton _)

end
end Ericksen.Plane.Dilation
