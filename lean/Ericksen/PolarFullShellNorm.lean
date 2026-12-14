import Ericksen.PolarFiniteBalanceReduction

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Euclidean length of the full physical relative covector at a unit-shell
point in the spin-adapted Cartesian ruler. -/
def poleFullShellReading {d c q U ω S} (g : DevelopedPolarFamily d c q U ω S) (z : shellStrip) : ℝ :=
  let a:=fun i=>poleDevelopedForm g (poleUnitLabel z) (basisVector i)
  Real.sqrt ((a 0)^2+(a 1)^2+(a 2)^2)

/-- On the polar half-radius cap the full Euclidean covector length is
controlled by its measured transverse length at the very same point.
The constant depends only on the aligned spin rate. -/
theorem pole_full_shell_bound {d : V} (pos : ∀ i,0<d i) {c q U ω S} (g : DevelopedPolarFamily d c q U ω S)
    (sc : c.sourceCenter=0) (cd : c.spatial.field q=0) (ort : U.transpose*U=1) (det : U.det=1)
    (spin : c.material.spin=ω • U.mulVec (basisVector 2))
    (phys : ∀ z,(S z).base=materialShellMark c.sourceCenter U 1 z ∧ materialRealizedGerm d c (S z))
    (z : shellStrip) (small : Real.sin z.val.1≤1/2) :
    poleFullShellReading g z≤Real.sqrt (5+4*ω^2)*poleShellReading g z := by
  have ps:=Real.sin_pos_of_pos_of_lt_pi z.property.1.1 z.property.1.2
  have h : 1/2≤|Real.cos z.val.1|:=by
    have sq:=(sq_le_sq₀ ps.le (by norm_num : 0≤(1/2:ℝ))).mpr small
    nlinarith only [sq,Real.sin_sq_add_cos_sq z.val.1,sq_abs (Real.cos z.val.1),abs_nonneg (Real.cos z.val.1)]
  have r : Real.exp (poleUnitLabel z 0)≤1:=by simpa [poleUnitLabel,Real.exp_log ps] using Real.sin_le_one z.val.1
  have bd:=pole_developed_slab_norm pos g sc cd ort det spin phys (poleUnitLabel z) h r
  have eq : (poleFullShellReading g z)^2= _ :=Real.sq_sqrt (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  change (poleFullShellReading g z)^2≤(Real.sqrt (5+4*ω^2)*poleShellReading g z)^2
  rw [eq,mul_pow,Real.sq_sqrt (by positivity : 0≤5+4*ω^2)]
  exact bd

/-- For the full Cartesian covector the supremum over every lifted label of
radius at most s tends to zero at the selected pole. -/
def PoleFullShellDecay {d c q U ω S} (g : DevelopedPolarFamily d c q U ω S) (e : ℝ) : Prop :=
  ∀ η : ℝ,0<η → ∃ s>0,∀ t∈Ioc (0:ℝ) s,
    poleEnvelope (@poleSideRadius e) (fun z : poleSide e=>poleFullShellReading g z.val) t≤η

/-- Full covector decay, with a single onset radius for all lifted labels,
follows from the transverse envelope and the cap comparison. -/
theorem pole_full_shell_decay {d c q U ω S} (g : DevelopedPolarFamily d c q U ω S) (e : ℝ)
    {K B : ℝ} (pK : 0<K) (bd : ∀ z,poleShellReading g z≤B)
    (comp : ∀ z : shellStrip,Real.sin z.val.1≤1/2 → poleFullShellReading g z≤K*poleShellReading g z)
    (decay : PoleShellDecay g e) : PoleFullShellDecay g e := by
  intro η pe
  obtain ⟨s,ps,cap⟩:=decay _ (div_pos pe pK)
  refine ⟨min s (1/2),lt_min ps (by norm_num),?_⟩;intro t ht
  have half : t≤1/2:=ht.2.trans (min_le_right ..)
  have one : t≤1:=by linarith
  have laws:=pole_envelope_laws (@poleSideRadius e) (@poleSideReading _ _ _ _ _ _ g e) (fun w _ _=>bd w.val)
  apply csSup_le ⟨0,mem_insert ..⟩
  rintro a (rfl|⟨z,hz,rfl⟩)
  · exact pe.le
  · have b:=(laws.2 t one).2.1 z hz.1 hz.2
    have upper:=(le_div_iff₀ pK).mp (b.trans (cap t ⟨ht.1,ht.2.trans (min_le_left ..)⟩))
    exact (comp z.val (hz.2.trans half)).trans (by simpa only [mul_comm K] using upper)

/-- On the polar cap the same conditional linear rate holds for the full
physical covector envelope, with the spin-dependent comparison factor. -/
theorem pole_full_shell_linear {d c q U ω S} (g : DevelopedPolarFamily d c q U ω S) (e : ℝ)
    {K B C : ℝ} (pK : 0≤K) (bd : ∀ z,poleShellReading g z≤B)
    (comp : ∀ z : shellStrip,Real.sin z.val.1≤1/2 → poleFullShellReading g z≤K*poleShellReading g z)
    (rate : ∀ s∈Ioc (0:ℝ) 1,poleEnvelope (@poleSideRadius e) (@poleSideReading _ _ _ _ _ _ g e) s≤C*s) (pC : 0≤C) :
    ∀ s∈Ioc (0:ℝ) (1/2),poleEnvelope (@poleSideRadius e) (fun z : poleSide e=>poleFullShellReading g z.val) s≤(K*C)*s := by
  intro s hs
  have cap:=pole_shell_linear_values g e (fun w=>bd w.val) rate
  apply csSup_le ⟨0,mem_insert ..⟩
  rintro a (rfl|⟨z,hz,rfl⟩)
  · exact mul_nonneg (mul_nonneg pK pC) hs.1.le
  · rw [mul_assoc]
    exact (comp z.val (hz.2.trans hs.2)).trans (mul_le_mul_of_nonneg_left
      ((cap z).trans (mul_le_mul_of_nonneg_left hz.2 pC)) pK)

end
end Ericksen.Plane.Dilation
