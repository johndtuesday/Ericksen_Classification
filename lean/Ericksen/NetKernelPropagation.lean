import Ericksen.NetKernelVariationalRows
namespace Ericksen.OneTwist
open Set Filter Topology Ericksen.Local Ericksen.Local.Cartesian
open scoped ContDiff
open Ericksen.Frame Ericksen.Plane
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Under a determined state law with log-length factors, every state-kernel
velocity at a single point gives an affine trial whose state and length
errors vanish on a real neighborhood. Rank may vary there. -/
theorem net_kernel_trial_propagates {T : V → E × V} {p : V} (B : Fin 3 → E → E × V)
    (sm : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ T x) (sb : ∀ i,ContDiff ℝ ∞ (B i))
    (rows : ∀ᶠ x in 𝓝 p,∀ i,fderiv ℝ T x (basisVector i)=Real.exp ((T x).2 i) • B i (T x).1)
    (v : V) (ker : (fderiv ℝ T p v).1=0) :
    let ℓ := (fderiv ℝ T p v).2
    ∀ᶠ x in 𝓝 p, fderiv ℝ T x (netAffineTrial p v ℓ x)=(0,ℓ) := by
  intro ℓ
  let Z:=netTrialError T p v ℓ
  let G := fun q : (V × V) × (E × V) => ∑ i : Fin 3,
    (q.1.2 i * Real.exp ((T q.1.1).2 i)) •
      (q.2.2 i • B i (T q.1.1).1 + fderiv ℝ (B i) (T q.1.1).1 q.2.1)
  let P:= {x | ContDiffAt ℝ ∞ T x ∧ ∀ᶠ y in 𝓝 x, ∀ i,
    fderiv ℝ T y (basisVector i)=Real.exp ((T y).2 i) • B i (T y).1}
  have nearP : P ∈ 𝓝 p := sm.and rows.eventually_nhds
  have zero : Z p=0 := by
    apply sub_eq_zero.mpr
    rw [net_affine_trial_base]
    exact Prod.ext ker rfl
  have smooth : ContDiffAt ℝ 1 G ((p,0),0) := by
    let q : (V × V) × (E × V) := ((p,0),0)
    have st : ContDiffAt ℝ ∞ (fun a : (V × V) × (E × V)=>T a.1.1) q :=
      sm.self_of_nhds.comp q (contDiffAt_fst.comp q contDiffAt_fst)
    have dz : ContDiffAt ℝ ∞ (fun a : (V × V) × (E × V)=>a.2.1) q := contDiffAt_fst.comp q contDiffAt_snd
    apply ContDiffAt.of_le (n:=∞) _ (by simp)
    apply ContDiffAt.sum; intro i _
    have vel := contDiffAt_pi.mp (contDiffAt_snd.comp q contDiffAt_fst :
      ContDiffAt ℝ ∞ (fun a : (V × V) × (E × V)=>a.1.2) q) i
    have err := contDiffAt_pi.mp (contDiffAt_snd.comp q contDiffAt_snd :
      ContDiffAt ℝ ∞ (fun a : (V × V) × (E × V)=>a.2.2) q) i
    exact (vel.mul (contDiffAt_pi.mp st.snd i).exp).smul
      ((err.smul ((sb i).contDiffAt.comp q st.fst)).add
      ((((sb i).fderiv_right (m:=∞) (by simp)).contDiffAt.comp q st.fst).clm_apply dz))
  have prop := RealRank.homogeneous_germ P p nearP Z G zero (fun x hx=>
    (((hx.1.fderiv_right (m:=∞) (by simp)).differentiableAt (by decide)).clm_apply
      (net_affine_trial_jet p v ℓ x).differentiableAt).sub_const _) (fun x hx w=>by
    conv_lhs => rw [←basis_sum w,map_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [map_smul,net_trial_error_column i (hx.1.of_le (by decide))
      ((sb i).differentiable (by decide) _) (hx.2.mono fun _ h=>h i),smul_smul]
    ) (fun x _ w=>by simp [G]) smooth
  exact prop.mono fun x hx=>sub_eq_zero.mp hx
end
end Ericksen.OneTwist
