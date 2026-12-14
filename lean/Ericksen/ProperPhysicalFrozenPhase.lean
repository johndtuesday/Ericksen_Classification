import Ericksen.ProperFrozenRows

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes
open private Ericksen.Phase.plane_symbol from Ericksen.TransverseRoots
open private Ericksen.Phase.translated_affine from Ericksen.CylindricalPhase

/-- For a simple nonaffine spiral the two oriented principal symbols are
nonzero scalar multiples of the two explicit constant planar matrices. -/
theorem proper_symbol_factors {c s t M L} (w : SectionDevelopment c s 1 0) (h : SectionDevelopment c t M L)
    (nv : w.velocity≠0) (nt : h.velocity≠0) (mn : M≠0) (nf : L≠0 ∨ M^2≠1) :
    ∃ α β : ℝ,α≠0 ∧ β≠0 ∧ spiralSymbol w h.velocity=α • (![1,0,1]:Sym) ∧
      spiralSymbol h w.velocity=β • (![M^2,-(L*M),1+L^2]:Sym) := by
  let α:=planeArea w.plane w.velocity*dot h.velocity h.velocity/w.factor
  let β:=M*planeArea h.plane h.velocity*dot w.velocity w.velocity/(h.factor*M^2)
  have fst : spiralSymbol w h.velocity=α • (![1,0,1]:Sym):=by
    unfold spiralSymbol;rw [Ericksen.Phase.plane_symbol _ _ _ _ _ w.positive.ne' one_ne_zero];norm_num [α]
  have snd : spiralSymbol h w.velocity=β • (![M^2,-(L*M),1+L^2]:Sym):=
    Ericksen.Phase.plane_symbol _ _ _ _ _ h.positive.ne' mn
  have nd:=(spiral_normal_regular w h nv nt mn nf).1
  rw [fst,snd] at nd
  refine ⟨α,β,?_,?_,fst,snd⟩
  · intro e;apply nd;simp [e,normal,symbol,crossProduct]
  · intro e;apply nd;simp [e,normal,symbol,crossProduct]

/-- Closedness and both constant-metric co-closedness equations hold for
one nonzero subsequential C² limit of the actual normalized phase. -/
theorem proper_physical_frozen_phase {d box g s t} (Q : AnalyticTranslationTangent (d:=d) box g s t)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (nz : ∀ n,brackets (g n).state≠0)
    (a : TranslationChartAt d (rayEndpoint box.flow Q.base) box.domain Q.u Q.v 0)
    (m : AlignedCylinder a.frame.chart Q.u Q.v) (Y D : Generator 1) (kp km : ℝ)
    (spin : Y.rotation Q.u≠0)
    (high : Tendsto (fun n=>‖brackets (g (Q.index n)).state‖) atTop atTop)
    (cu : Tendsto (fun n=>Y.field (inverseCoord (g (Q.index n)).chart (g (Q.index n)).point)) atTop (𝓝 Q.u))
    (cv : Tendsto (fun n=>D.field (g (Q.index n)).point) atTop (𝓝 Q.v))
    (physical : ∀ n,let f:=g (Q.index n)
      (∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (Y.field x)=D.field (placed f.chart x)) ∧
      dot (divergence (pullMetric (placed f.chart)) f.chart.base.coords) (Y.field f.chart.base.coords)=kp ∧
      dot (divergence (pullMetric (inverseCoord f.chart)) f.point) (D.field f.point)=km) :
    ∃ r : ℝ,0<r ∧ ∃ φ : ℕ → ℕ,StrictMono φ ∧ ∃ w : P → P,
      (∀ x∈ball m.label r,ContDiffAt ℝ 2 w x) ∧
      C2Converges (fun n x=>(properJetAmplitude Q m.toMarkedCylinder Y D (φ n))⁻¹ •
        properDiskPhase Q m.toMarkedCylinder Y D (φ n) x) w (ball m.label r) ∧
      (¬w =ᶠ[𝓝 m.label] fun _=>0) ∧ ∀ x∈ball m.label r,
        curl (phaseJac w x)=0 ∧ contraction (![1,0,1]:Sym) (phaseJac w x)=0 ∧
        contraction (![m.M^2,-(m.K*m.M),1+m.K^2]:Sym) (phaseJac w x)=0 := by
  have small : Tendsto (fun n=>(g (Q.index n)).scale) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp high
  obtain ⟨R₀,p₀,φ,mono,w,reg,cvw,nonzero⟩:=proper_physical_phase_limit Q pos inj nz a m Y D kp km spin high cu cv physical
  obtain ⟨R,pR,_,J,eqs,jets⟩:=proper_tangent_three_equations Q pos inj nz a m Y D kp km small cu cv physical
  obtain ⟨B⟩:=slice_disk_exists Q pos inj nz a m.toMarkedCylinder
  let r:=min R₀ (min R B.radius)
  let U:=ball m.label r
  have s₀ : U⊆ball m.label R₀:=ball_subset_ball (min_le_left ..)
  have sR : U⊆ball m.label R:=ball_subset_ball ((min_le_right ..).trans (min_le_left ..))
  have sB : U⊆ball m.label B.radius:=ball_subset_ball ((min_le_right ..).trans (min_le_right ..))
  let ψ:=fun n=>φ (n+J)
  have inc : StrictMono ψ:=mono.comp (fun _ _ lt=>Nat.add_lt_add_right lt J)
  have big n : J≤ψ n:=(Nat.le_add_left ..).trans (mono.id_le (n+J))
  let b:=properDiskPhase Q m.toMarkedCylinder Y D
  let η:=properJetAmplitude Q m.toMarkedCylinder Y D
  let f:=fun n x=>(η (ψ n))⁻¹ • b (ψ n) x
  let ε:=fun n=>(g (Q.index n)).scale
  let S:=sourceOrbitSlice Q m.toMarkedCylinder
  let T:=targetOrbitSlice Q m.toMarkedCylinder
  let P₀:=fun n=>properRowSymbol (S n) (T n) Y D
  let P₁:=fun n=>properRowSymbol (T n) (S n) D Y
  let w₀:=sourceSectionDevelopment m B 0 0 nz
  let w₁:=targetSectionDevelopment m B 0 0
  have mn : m.M≠0:=by intro eq;have vv:=m.volume;rw [eq,mul_zero,zero_mul] at vv;norm_num at vv
  obtain ⟨α,β,nα,nβ,a₀,a₁⟩:=proper_symbol_factors w₀ w₁ Q.material_nonzero Q.spatial_nonzero mn m.nonaffine
  have ratio:=(proper_physical_quadratic_scale Q pos inj nz a m Y D kp km spin high cu cv physical).2.comp inc.tendsto_atTop
  have restr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℕ → P → E} {k}
      (j : UniformJets k (ball m.label R) (fun n=>F (n+J))) : UniformJets k U (fun n=>F (ψ n)):=by
    have u:=proper_jet_restriction (f:=F) sR (le_refl J) j
    simpa only [Nat.sub_add_cancel (big _)] using u.reindex (fun n=>ψ n-J)
  have c:=phase_subsequence cvw (φ:=fun n=>n+J) (fun _ _ lt=>Nat.add_lt_add_right lt J)
  have conv : C2Converges f w U:=⟨c.value.mono s₀,c.first.mono s₀,c.second.mono s₀⟩
  refine ⟨r,lt_min p₀ (lt_min pR B.positive),ψ,inc,w,fun x hx=>reg x (s₀ hx),conv,nonzero,?_⟩
  intro x hx
  have z n:=eqs (ψ n) (big n) x (sR hx)
  have db n := ((restr (F:=b) (jets 1).1).regular n x hx).differentiableAt le_rfl
  have jf n : DifferentiableAt ℝ (f n) x:=(db n).const_smul _
  have j₀:=restr (F:=P₀) (jets 2).2.2.1
  have j₁:=restr (F:=P₁) (jets 2).2.2.2.1
  have sc₀ n:=proper_scaled_rows (b (ψ n)) (P₀ (ψ n)) (η (ψ n))⁻¹ x (db n) ((j₀.regular n x hx).differentiableAt (by decide))
  have sc₁ n:=proper_scaled_rows (b (ψ n)) (P₁ (ψ n)) (η (ψ n))⁻¹ x (db n) ((j₁.regular n x hx).differentiableAt (by decide))
  have rem {F : ℕ → P → ℝ} (j : UniformJets 2 (ball m.label R) (fun n=>F (n+J))) :=
    proper_source_vanishes (restr (F:=F) j).values hx ratio
  have cr : Tendsto (fun n=>curl (phaseJac (f n) x)) atTop (𝓝 0):=by
    apply (rem (F:=properDiskCurlCoeff Q m.toMarkedCylinder Y D) (jets 2).2.1).congr
    intro n;rw [(sc₀ n).1,(z n).1];dsimp only [Function.comp_apply];ring
  have fr : Tendsto (fun n=>fluxDiv (P₀ (ψ n)) (f n) x) atTop (𝓝 0):=by
    apply (rem (F:=fun n=>properRowSource (S n) (T n) Y D kp (diagonal d).trace) (jets 2).2.2.2.2.1).congr
    intro n;rw [(sc₀ n).2,(z n).2.1];dsimp only [Function.comp_apply];ring
  have bk : Tendsto (fun n=>fluxDiv (P₁ (ψ n)) (f n) x) atTop (𝓝 0):=by
    have h:=(rem (F:=fun n=>properRowSource (T n) (S n) D Y km (diagonal d).adjugate.trace) (jets 2).2.2.2.2.2).neg
    rw [neg_zero] at h;apply h.congr
    intro n;rw [(sc₁ n).2,(z n).2.2];dsimp only [Function.comp_apply];ring
  have dw:=(reg x (s₀ hx)).differentiableAt (by decide)
  have p:=proper_row_limit isOpen_ball j₀ (fun y hy=>(proper_symbol_converges w₀ w₁ Y D cu cv small small Q.material_nonzero one_ne_zero (sB hy)).comp inc.tendsto_atTop) conv hx jf dw cr fr
  have q:=proper_row_limit isOpen_ball j₁ (fun y hy=>(proper_symbol_converges w₁ w₀ D Y cv cu small small Q.spatial_nonzero mn (sB hy)).comp inc.tendsto_atTop) conv hx jf dw cr bk
  have unscale (a : Sym) (v : ℝ) (nv : v≠0) (h : contraction (v • a) (phaseJac w x)=0) : contraction a (phaseJac w x)=0:=by
    apply (mul_eq_zero.mp (show v*contraction a (phaseJac w x)=0 by
      simpa only [contraction,Pi.smul_apply,smul_eq_mul,mul_add,mul_assoc] using h)).resolve_left nv
  exact ⟨p.1,unscale _ _ nα (a₀ ▸ p.2),unscale _ _ nβ (a₁ ▸ q.2)⟩

end
end Ericksen.Plane.Dilation
