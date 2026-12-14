import Ericksen.PhysicalPolarCap

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior AmbientGerm
open scoped unitInterval

/-- Orthogonal rows at arbitrary real spherical coordinates vary continuously,
including the artificial north pole of a chart used for contracting a circle. -/
theorem polar_rows_continuous_full (U : Mat) (i : Fin 3) :
    Continuous fun z : ℝ × ℝ=>U.mulVec (polarDirections z.1 z.2 i) := by
  apply (Cartesian.linear U).continuous.comp
  apply continuous_pi;intro j;fin_cases i <;> fin_cases j <;> simp [polarDirections] <;> fun_prop

/-- A contracting family of framed spherical paths develops from a physical
germ supplied on its rim. At the end it yields periodic full ambient germs
around the rim with the original specified germ at phase zero. -/
theorem material_disk_rim {d} (pos : ∀ i,0<d i) (inj : Function.Injective d) (c : MaterialCircleBand)
    {r : ℝ} (hr : 0<r) (H : C(I × ℝ,V)) (E : I → ℝ → Mat)
    (ce : ∀ s i,Continuous fun t=>E t s i) (ort : ∀ t s,(E t s).transpose*E t s=1)
    (mark : ∀ t s,H (t,s)=c.sourceCenter+r • E t s 0)
    (axis : ∀ t s,c.material.rotation (H (t,s)-c.sourceCenter)≠0)
    (hub : ∀ s,H (0,s)=H (0,0)) (P : ℝ) (period : ∀ t,Function.Periodic (fun s=>H (t,s)) P)
    (F : V → V) (seed : materialRealizedAt d c F (H (1,0))) :
    ∃ A : C(ℝ,AmbientGerm (id : V → V)),Function.Periodic A P ∧
      A 0=sheet F (H (1,0)) ∧ ∀ s,(A s).base=H (1,s) ∧ materialRealizedGerm d c (A s) := by
  let back : C(I,V):=⟨fun t=>H (unitInterval.symm t,0),H.continuous.comp (unitInterval.continuous_symm.prodMk continuous_const)⟩
  obtain ⟨B,initial,phys⟩:=material_framed_path pos inj c hr (fun t=>E (unitInterval.symm t) 0)
    (fun i=>(ce 0 i).comp unitInterval.continuous_symm) (fun t=>ort _ 0) back (fun t=>mark _ 0)
    (fun t=>axis _ 0) F (by simpa [back] using seed)
  obtain ⟨F₀,real,rep⟩:=(phys 1).2
  have endBase : (B 1).base=H (0,0):=by simpa [back] using (phys 1).1
  have start : ∀ s,materialRealizedAt d c F₀ (H (0,s)):=fun s=>by rw [hub s,←endBase];exact real
  let ray (s : ℝ) : C(I,V):=⟨fun t=>H (t,s),H.continuous.comp (continuous_id.prodMk continuous_const)⟩
  choose L base path using fun s=>material_framed_path pos inj c hr (fun t=>E t s) (ce s)
    (fun t=>ort t s) (ray s) (fun t=>mark t s) (fun t=>axis t s) F₀ (start s)
  have same (s : ℝ) : L s 0=B 1 := by
    rw [base];change sheet F₀ (H (0,s))=B 1
    rw [hub,endBase.symm];exact sheet_eq _ F₀ (material_realized_analytic pos inj real) rep
  have cont : Continuous (fun w : I × ℝ=>L w.2 w.1) := by
    apply (base_localHomeomorph continuous_id).continuous_lift (base_separated continuous_id) H
      (funext fun z=>(path z.2 z.1).1)
    · exact continuous_const.congr (fun s=>(same s).symm)
    · exact fun s=>(L s).continuous
  let A : C(ℝ,AmbientGerm (id : V → V)):=⟨fun s=>L s 1,cont.comp (continuous_const.prodMk continuous_id)⟩
  have first : (L 0 : I → _) = fun t=>B (unitInterval.symm t) := by
    refine (base_separated continuous_id).eq_of_comp_eq (base_localHomeomorph continuous_id).isLocallyInjective
      (L 0).continuous (B.continuous.comp unitInterval.continuous_symm) ?_ 0 ?_
    · funext t;exact (path 0 t).1.trans (by simpa [back,ray] using (phys (unitInterval.symm t)).1.symm)
    · simpa using same 0
  refine ⟨A,?_,by simpa [A,back] using (congrFun first 1).trans (by simpa [back] using initial),fun s=>path s 1⟩
  intro s
  have eq : (L (s+P) : I → _) = L s := by
    refine (base_separated continuous_id).eq_of_comp_eq (base_localHomeomorph continuous_id).isLocallyInjective
      (L _).continuous (L _).continuous ?_ 0 ((same _).trans (same _).symm)
    exact funext fun t=>(path _ t).1.trans ((period t s).trans (path s t).1.symm)
  exact congrFun eq 1

end
end Ericksen.Plane.Dilation
