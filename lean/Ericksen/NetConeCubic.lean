import Ericksen.NetConeFlow
namespace Ericksen.OneTwist
open Set Filter Topology Matrix MvPolynomial Ericksen.Local Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
noncomputable section

/-- The compatibility cubic written in the nine coordinates of the cone. -/
def netConeCubic {R : Type*} [CommRing R] (x : Fin 9 → R) : R :=
  (x 0+x 2)*x 6 + (x 3+x 5)*x 7 + (x 1+x 4)*x 8 +
    (x 0-2*x 2)*(x 1+x 4)*(x 3+x 5) + 3*x 2*x 4*x 5

/-- On the actual nine-state map this polynomial is the physical cubic. -/
theorem net_cone_cubic_physical (e : Fin 3 → V → V) (B : Fin 6 → V → ℝ) (y : V) :
    netConeCubic (netNineState e B y) = netCubic (fun i => B i y) (netAuxiliary e B y) := rfl

/-- The cubic gains exactly three powers of the scale over any commutative ring. -/
theorem net_cone_cubic_scale {R : Type*} [CommRing R] (x : Fin 9 → R) (r : R) :
    netConeCubic (fun j => r ^ netStateWeight j * x j) = r^3 * netConeCubic x := by
  simp (config := {decide := true}) only [netConeCubic,netStateWeight,ite_true,ite_false,pow_one]
  ring

/-- Vanishing of (F.2) on a real patch places the complex cubic in the full
vanishing ideal of its weighted cone. -/
theorem net_cubic_mem_patch_ideal {U : Set V} {S : V → Vec 9} (h : ∀ y ∈ U, netConeCubic (S y) = 0) :
    netConeCubic (X : Fin 9 → MvPolynomial (Fin 9) ℂ) ∈ vanishingIdeal (netPatchCone U S) := by
  rw [net_patch_ideal]
  rintro _ ⟨y,hy,r,hr,rfl⟩
  have zero := (net_cone_cubic_scale (S y) r).trans (by rw [h y hy,mul_zero])
  have cast := congrArg (fun t : ℝ => (t : ℂ)) zero
  simpa [netConeCubic] using cast

/-- On the complex zero-defect slice at least one complete pair of bends vanishes.
The conclusion uses only the cubic and works even at singular cone points. -/
theorem net_zero_defect_pair {x : Fin 9 → ℂ} (cubic : netConeCubic x = 0)
    (hX : x 3+x 5 = 0) (hY : x 1+x 4 = 0) (hZ : x 0+x 2 = 0) :
    (x 0=0 ∧ x 2=0) ∨ (x 1=0 ∧ x 4=0) ∨ (x 3=0 ∧ x 5=0) := by
  simp only [netConeCubic,hX,hY,hZ,zero_mul,mul_zero,add_zero,zero_add] at cubic
  rcases mul_eq_zero.mp cubic with h | h
  · rcases mul_eq_zero.mp h with h | h
    · have q : x 2=0 := (mul_eq_zero.mp h).resolve_left (by norm_num)
      exact Or.inl ⟨by simpa [q] using hZ,q⟩
    · exact Or.inr (Or.inl ⟨by simpa [h] using hY,h⟩)
  · exact Or.inr (Or.inr ⟨by simpa [h] using hX,h⟩)

/-- On one open neighborhood supplied by the original triple-zero germ, the
complex cubic vanishes on the cone and the ideal is stable under all field words. -/
theorem physical_net_cone {d : V} (f : BasedFrame d) (pos : ∀ i, 0 < d i)
    (inj : Function.Injective d) (ord : 0 < netRatio (fun i => (d i)⁻¹))
    (zero : ∀ᶠ y in 𝓝 f.point, ∀ i, principalTwist f.axes i y = 0) :
    ∃ F J L, physicalPrincipalNet f F J L ∧
      let ρ := netRatio (fun i => (d i)⁻¹)
      let e := normalizedNetField L (Real.sqrt ρ) (Real.sqrt (ρ+1))
      let B := normalizedNetBends L (Real.sqrt ρ) (Real.sqrt (ρ+1))
      let S := netNineState e B
      ∃ U : Set V, IsOpen U ∧ F.base.coords ∈ U ∧ follows U S e netEvolutionFields ∧
        netConeCubic (X : Fin 9 → MvPolynomial (Fin 9) ℂ) ∈ vanishingIdeal (netPatchCone U S) ∧
        ∀ p ∈ vanishingIdeal (netPatchCone U S), ∀ w, netFieldWord w p ∈ vanishingIdeal (netPatchCone U S) := by
  obtain ⟨F,J,L,net,U,op,mem,h,reg⟩ := physical_net_transport_patch f pos inj ord zero
  refine ⟨F,J,L,net,U,op,mem,h,net_cubic_mem_patch_ideal (fun y hy => (reg y hy).2),?_⟩
  exact fun p hp w => net_patch_words_vanish op (fun y hy j => ((reg y hy).1 j).differentiableAt (by decide)) h hp w
end
end Ericksen.OneTwist
