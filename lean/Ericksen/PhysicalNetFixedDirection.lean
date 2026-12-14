import Ericksen.NetDirectedBranches
namespace Ericksen.OneTwist
open Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Compatibility Ericksen.Plane
noncomputable section

/-- Four directed bends vanish in a single proper labeling through the original mark. -/
def netFourZero (L : Fin 3 → V → ℝ) (p : V) : Prop :=
  ∀ᶠ x in 𝓝 p,netBends L x 2=0 ∧ netBends L x 4=0 ∧ netBends L x 3=0 ∧ netBends L x 5=0

/-- Every ordered positive simple physical net admits a signed labeling whose
axial row and axial column vanish throughout one neighborhood. -/
theorem physical_net_four_zero_label {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (lo : d 2<d 1) (hi : d 1<d 0)
    (net : physicalPrincipalNet f F J L) :
    ∃ σ : Equiv.Perm (Fin 3),netFourZero (netLabelLengths σ L) (netLabelChart σ F).base.coords := by
  classical
  let Z:=netZeroRate L F.base.coords
  have ord:=net_ratio_positive_of_order (fun i=>inv_pos.mpr (pos i))
    ((inv_lt_inv₀ (pos 0) (pos 1)).mpr hi) ((inv_lt_inv₀ (pos 1) (pos 2)).mpr lo)
  have an:=(physical_net_chart_analytic pos inj net ord).self_of_nhds.1
  have eq (σ : Equiv.Perm (Fin 3)) (i j : Fin 3) :
      netZeroRate (netLabelLengths σ L) (netLabelChart σ F).base.coords i j ↔ Z (σ i) (σ j) :=
    net_label_zero_iff σ (net.2.2.2.mono fun _ h a=>(h.1 a).differentiableAt (by decide)) i j
  by_cases mixed : ∃ i j k,i≠j ∧ i≠k ∧ j≠k ∧ Z i j ∧ ¬Z i k
  · obtain ⟨i,j,k,ij,ik,jk,z,nz⟩:=mixed
    obtain ⟨σ,a,b,c⟩:=net_label_triple ij ik jk
    apply Exists.intro σ
    apply net_mixed_row_four (fun i=>pos (σ i)) (inj.comp σ.injective) (physical_net_relabel net σ) (net_label_lengths_analytic σ an)
    · apply (eq σ 2 0).mpr;simpa [a,b] using z
    · intro h;apply nz;simpa [a,c] using (eq σ 2 1).mp h
  · have fill {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (h : Z i j) : Z i k := by
      by_cases e : j=k
      · exact e ▸ h
      · by_contra nz;exact mixed ⟨i,j,k,ij,ik,e,h,nz⟩
    obtain ⟨i,j,ij,z⟩:=net_zero_rate_of_zero_bend (physical_net_fixed_zero_bend pos inj lo hi net)
    obtain ⟨σ,a,b⟩:=net_label_pair ij
    let Z':=netZeroRate (netLabelLengths σ L) (netLabelChart σ F).base.coords
    have fill' {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (h : Z' i j) : Z' i k :=
      (eq σ i k).mpr (fill (σ.injective.ne ij) (σ.injective.ne ik) ((eq σ i j).mp h))
    have q : Z' 2 0:=(eq σ 2 0).mpr (by simpa [a,b] using z)
    obtain ⟨row0,row1⟩:=net_empty_row_zeros (fun i=>pos (σ i)) (inj.comp σ.injective)
      (physical_net_relabel net σ) (net_label_lengths_analytic σ an) q (fill' (by decide) (by decide) q)
    have u : Z' 0 2:=row0.elim id (fill' (by decide) (by decide))
    have v : Z' 0 1:=fill' (by decide) (by decide) u
    have s : Z' 1 0:=row1.elim (fill' (by decide) (by decide)) id
    refine ⟨σ,?_⟩
    filter_upwards [q,s,u,v] with x hq hs hu hv
    exact ⟨neg_eq_zero.mpr hq,hs,hu,neg_eq_zero.mpr hv⟩

/-- One original spatial principal director is constant on a neighborhood of
the original mark, for every ordered positive simple physical principal net. -/
theorem physical_net_fixed_direction {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (lo : d 2<d 1) (hi : d 1<d 0)
    (net : physicalPrincipalNet f F J L) :
    ∃ i,∀ᶠ y in 𝓝 f.point,principalColumn f.axes i y=principalColumn f.axes i f.point := by
  obtain ⟨σ,z⟩:=physical_net_four_zero_label pos inj lo hi net
  have axis:=physical_net_axis_of_four_zero (physical_net_relabel net σ) z
  refine ⟨σ 0,?_⟩
  filter_upwards [axis] with y h
  rw [net_label_director,net_label_director] at h
  have nz : (netLabelMatrix σ).det≠0:=by intro e;simpa [e] using net_label_sign_square σ
  exact (smul_right_injective _ nz) h

/-- Three identically vanishing principal twists on a physical simple-spectrum
frame give a fixed director without supplying principal coordinates as data. -/
theorem zero_twist_fixed_spatial_director {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (lo : d 2<d 1) (hi : d 1<d 0)
    (zero : ∀ᶠ y in 𝓝 f.point,∀ i,principalTwist f.axes i y=0) :
    ∃ i,∀ᶠ y in 𝓝 f.point,principalColumn f.axes i y=principalColumn f.axes i f.point := by
  obtain ⟨F,J,L,net⟩:=physical_normalized_net f pos inj zero
  exact physical_net_fixed_direction pos inj lo hi net
end
end Ericksen.OneTwist
