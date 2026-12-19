/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Instances.AddCircle.Defs
import PoincareCore.Part216
import PoincareCore.Part217
import PoincareCore.Part218
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => NormedAddCommGroup
local notation:max "Qd" => NormedSpace
local notation:max "Qe" => ContinuousOn
local notation:max "Qf" => IsCompact
local notation:max "Qg" => AddCircle
local notation:max "Qh" => Continuous
local notation:max "Qi" => FundamentalGroup
local notation:max "Qj" => DecidableEq
local notation:max "Qk" => EuclideanSpace
local notation:max "Ql" => DiscreteTopology
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.Nested
private abbrev E2 := Qk Real (Fin 2)
private abbrev E3 := Qk Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
def zKH (i : Fin 3) : Set S2 :=
  ![dr2, dr3, height ⁻¹' {(13/10 : Real)}] i
theorem zyy (i : Fin 3) :
    ∃ γ : S1 → S2, ContMDiff (𝓡 1) (𝓡 2) ∞ γ ∧ Injective γ ∧
      (∀ x, Injective (mfderiv (𝓡 1) (𝓡 2) γ x)) ∧ range γ=zKH i := by
  have o9 : dr2 ⊆ height ⁻¹' {(1 : Real)} := by
    rw [ezD]
    exact subset_union_left
  have hinner : dr3 ⊆ height ⁻¹' {(1 : Real)} := by
    rw [ezD]
    exact subset_union_right
  fin_cases i
  · obtain ⟨p, hp⟩ := qu8.nonempty
    obtain ⟨γ, hg, hi, hd, hr⟩ := f3c
      bYb 1 mrv p (o9 hp)
    exact ⟨γ, hg, hi, hd, hr.trans (zKr hp)⟩
  · obtain ⟨p, hp⟩ := qu9.nonempty
    obtain ⟨γ, hg, hi, hd, hr⟩ := f3c
      bYb 1 mrv p (hinner hp)
    exact ⟨γ, hg, hi, hd, hr.trans (zKs hp)⟩
  · exact zKI
end Poincare.Manifold.kG.Saddle.Nested
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff BigOperators
namespace Poincare.Manifold.kG
private abbrev E3 := Qk Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
def f38 (v : E3) (A : Finset Real) (f : S2 -> E3) : Nat :=
  ∑ c ∈ A, Nat.card (ConnectedComponents ((fun p => inner Real v (f p)) ⁻¹' {c}))
theorem zVp
    {f : S2 -> E3} (hf : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    (v : E3) (c : Real)
    (hc : ∀ p, inner Real v (f p) = c ->
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (f q)) p ≠ 0) :
    Finite (ConnectedComponents ((fun p => inner Real v (f p)) ⁻¹' {c})) := by
  have hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ (fun p => inner Real v (f p)) :=
    (innerSL Real v).contMDiff.comp hf.contMDiff
  exact Poincare.Geometry.Manifold.ahV.kFo
    (n := 1) hh c ((isClosed_singleton.preimage hh.continuous).isCompact) hc
namespace aAp
variable {f : S2 -> E3} {v : E3} {c R : Real}
theorem zVl (S : aAp f v c R) (A : Finset Real)
    (hcA : c ∈ A) (hsep : ∀ k ∈ A, k ≠ c -> R < |k - c|)
    (l7 : ∀ k ∈ A, ∀ p, inner Real v (f p) = k ->
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (f q)) p ≠ 0) :
    f38 v A S.ayM + f38 v A S.ay8 + 1 =
      f38 v A f := by
  classical
  let count := fun (g : S2 -> E3) (k : Real) =>
    Nat.card (ConnectedComponents ((fun p => inner Real v (g p)) ⁻¹' {k}))
  have hfinite (k : Real) (hk : k ∈ A) :
      Finite (ConnectedComponents ((fun p => inner Real v (f p)) ⁻¹' {k})) :=
    zVp S.f3q v k (l7 k hk)
  let := hfinite c hcA
  have agO : count S.ayM c + count S.ay8 c + 1 = count f c :=
    S.zTF.2.2.1
  have abZ (k : Real) (hk : k ∈ A.erase c) :
      count S.ayM k + count S.ay8 k = count f k := by
    have hkA := Finset.mem_of_mem_erase hk
    let := hfinite k hkA
    exact (S.zU8 (hsep k hkA (Finset.ne_of_mem_erase hk))).2.2
  have hrest : (∑ k ∈ A.erase c, count S.ayM k) +
      (∑ k ∈ A.erase c, count S.ay8 k) = ∑ k ∈ A.erase c, count f k := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl abZ
  have hsum (g : S2 -> E3) : f38 v A g =
      (∑ k ∈ A.erase c, count g k) + count g c :=
    (Finset.sum_erase_add A (count g) hcA).symm
  rw [hsum S.ayM, hsum S.ay8, hsum f]
  omega
end aAp
end Poincare.Manifold.kG
end
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.beu
private abbrev E3 := Qk Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private instance : ConnectedSpace S2 := isConnected_iff_connectedSpace.mp
  (isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num [E3]) (0 : E3) zero_le_one)
variable {v : E3} {A : Finset Real} {f : S2 → E3}
theorem zVm (tree : beu v A f)
    {g : S2 → E3} (hg : g ∈ tree.leaves) (p : S2) :
    range (fun q => inner Real v (g q)) ⊆
      connectedComponentIn (A : Set Real)ᶜ (inner Real v (g p)) := by
  have afe : Qh (fun q => inner Real v (g q)) :=
    (innerSL Real v).continuous.comp (tree.bhS hg).contMDiff.continuous
  apply (isPreconnected_range afe).subset_connectedComponentIn (mem_range_self p)
  rintro y ⟨q, rfl⟩ hy
  exact tree.qzV hg _ hy q rfl
private theorem zVn
    {h : S2 → Real} {B : Set Real}
    (bCO : ∀ p q, mfderiv (𝓡 2) 𝓘(Real, Real) h p = 0 →
      mfderiv (𝓡 2) 𝓘(Real, Real) h q = 0 →
      h q ∈ connectedComponentIn Bᶜ (h p) → p = q) (b : Real) :
    {p : S2 | mfderiv (𝓡 2) 𝓘(Real, Real) h p = 0 ∧
      h p ∈ connectedComponentIn Bᶜ b}.Subsingleton := by
  intro p hp q hq
  apply bCO p q hp.1 hq.1
  rw [← connectedComponentIn_eq hp.2]
  exact hq.2
theorem zVo (tree : beu v A f)
    {g : S2 → E3} (hg : g ∈ tree.leaves) {h : S2 → Real}
    (bCO : ∀ p q, mfderiv (𝓡 2) 𝓘(Real, Real) h p = 0 →
      mfderiv (𝓡 2) 𝓘(Real, Real) h q = 0 →
      h q ∈ connectedComponentIn (A : Set Real)ᶜ (h p) → p = q) :
    ∃ b ∈ (A : Set Real)ᶜ,
      range (fun q => inner Real v (g q)) ⊆ connectedComponentIn (A : Set Real)ᶜ b ∧
      IsConnected (connectedComponentIn (A : Set Real)ᶜ b) ∧
      {p : S2 | mfderiv (𝓡 2) 𝓘(Real, Real) h p = 0 ∧
        h p ∈ connectedComponentIn (A : Set Real)ᶜ b}.Subsingleton := by
  let p : S2 := Classical.choice inferInstance
  have hp : inner Real v (g p) ∈ (A : Set Real)ᶜ := by
    intro hmem
    exact tree.qzV hg _ hmem p rfl
  exact ⟨inner Real v (g p), hp, tree.zVm hg p,
    isConnected_connectedComponentIn_iff.mpr hp,
    zVn bCO _⟩
end Poincare.Manifold.kG.beu
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Reverse
private abbrev E3 := Qk Real (Fin 3)
open Poincare.Geometry.Euclidean
theorem iJv {r : Real} (hr : 1 < r) : brB r < 0 := by
  apply div_neg_of_neg_of_pos
  · nlinarith
  · linarith
theorem dWF
    {v : E3} (hv : ‖v‖ = 1) (b s : Real) (hs : s ≠ 0)
    (A : Diffeomorph 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞)
    {y : E3} (hy : y ∈ agE hv b s hs A '' ah3 v) :
    0 ≤ (inner Real v y - b) / s ∧
      (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ A '' closedBall 0 1 ∧
      |inner Real v y - b| ≤ 2 * |s| := by
  obtain ⟨z, ⟨p, hp, rfl⟩, rfl⟩ := hy
  rw [bKP, dxg,
    add_sub_cancel_left, mul_div_cancel_left₀ _ hs]
  refine ⟨?_, mem_image_of_mem A (mem_closedBall_zero_iff.mpr
    (iIK v hv p)), ?_⟩
  · rw [inner_smul_right]
    exact mul_nonneg (ciu v p).le hp
  · rw [abs_mul]
    nlinarith [mtA v hv p, abs_nonneg s]
theorem j8E
    {v : E3} (hv : ‖v‖ = 1) (b s : Real) (hs : s ≠ 0)
    (A : Diffeomorph 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞)
    (q : Hemisphere.Plane v) (hq : ‖q‖ = 1) (t : Real) :
    eAx hv A (q, t) ∈
        agE hv b s hs A '' ah3 v ↔
      (t - b) / s ∈ Icc (0 : Real) 1 := by
  let x : E3 := ((t - b) / s) • v + (q : E3)
  have r8 : (Hemisphere.Plane v).orthogonalProjectionOnto x = q := by simp [x]
  have ju : inner Real v x = (t - b) / s := by
    simp [x, inner_add_right, inner_smul_right, hv,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp q.property]
  have hmap : agE hv b s hs A x = eAx hv A (q, t) := by
    rw [bgG, ju, r8, eZf]
    congr 2
    field_simp
    ring
  have hmem : agE hv b s hs A x ∈
      agE hv b s hs A '' ah3 v ↔
        x ∈ ah3 v := by
    constructor
    · rintro ⟨z, hz, he⟩
      exact (agE hv b s hs A).injective he ▸ hz
    · exact mem_image_of_mem _
  rw [← hmap, hmem, j8o hv
    (by rw [r8, hq]), ju]
theorem zUA
    {v : E3} (hv : ‖v‖ = 1) (b s : Real) (hs : s ≠ 0)
    (A : Diffeomorph 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞)
    {y : E3} (hy : y ∈ agE hv b s hs A '' ah3 v)
    (hzero : inner Real v y = b) :
    (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ A '' sphere 0 1 := by
  obtain ⟨z, ⟨p, hp, rfl⟩, rfl⟩ := hy
  rw [bKP] at hzero
  have ht : inner Real v (aKu v p • (p : E3)) = 0 := by
    have hm : s * inner Real v (aKu v p • (p : E3)) = 0 := by linarith
    exact (mul_eq_zero.mp hm).resolve_left hs
  rw [dxg]
  exact mem_image_of_mem A (mem_sphere_zero_iff_norm.mpr
    (qyt v hv p (by rw [ht]; norm_num)))
theorem zUv
    {v : E3} (hv : ‖v‖ = 1) (b s d : Real) (hs : s ≠ 0) (hd : d ≠ 0)
    (atY : s * d < 0)
    (A : Diffeomorph 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞) :
    ∃ F : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
      F '' sphere (0 : E3) 1 =
        (agE hv b d hd A '' ah3 v) ∪
        (agE hv b s hs A '' ah3 v) := by
  let Z : Set E3 := (fun z : Real × Hemisphere.Plane v => z.1 • v + (A z.2 : E3)) ''
    (Icc b b ×ˢ sphere (0 : Hemisphere.Plane v) 1)
  have hZ (k : Real) (hk : k ≠ 0) :
      Z ⊆ agE hv b k hk A '' ah3 v := by
    rintro _ ⟨⟨t, q⟩, ⟨ht, hq⟩, rfl⟩
    have htb : t = b := le_antisymm ht.2 ht.1
    subst t
    simpa only [eZf] using
      (j8E hv b k hk A q
        (mem_sphere_zero_iff_norm.mp hq) b).mpr (by simp)
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · have akF : 0 < d := by nlinarith
    obtain ⟨F, hF⟩ := j7c hv b b le_rfl
      (-s) d (neg_pos.mpr hneg) akF A
    refine ⟨F, ?_⟩
    change F '' sphere (0 : E3) 1 = _ at hF
    simp only [neg_neg] at hF
    change F '' sphere (0 : E3) 1 =
      ((agE hv b s hs A '' ah3 v) ∪ Z) ∪
        (agE hv b d hd A '' ah3 v) at hF
    rw [union_eq_left.mpr (hZ s hs), union_comm] at hF
    exact hF
  · have cmm : d < 0 := by nlinarith
    obtain ⟨F, hF⟩ := j7c hv b b le_rfl
      (-d) s (neg_pos.mpr cmm) hpos A
    refine ⟨F, ?_⟩
    simp only [neg_neg] at hF
    change F '' sphere (0 : E3) 1 =
      ((agE hv b d hd A '' ah3 v) ∪ Z) ∪
        (agE hv b s hs A '' ah3 v) at hF
    rw [union_eq_left.mpr (hZ d hd)] at hF
    exact hF
end Poincare.Manifold.kG.Reverse
end
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.aAp
private abbrev E2 := Qk Real (Fin 2)
private abbrev E3 := Qk Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 -> E3} {v : E3} {c R : Real} (S : aAp f v c R)
def dGX : Set Real :=
  (fun x : E2 => inner Real v (S.aKt x)) '' closedBall 0 1
def dGW : Set Real :=
  (fun x : E2 => inner Real v (S.aKs x)) '' closedBall 0 1
theorem zVa : Qf S.dGX :=
  (isCompact_closedBall (0 : E2) 1).image
    ((innerSL Real v).continuous.comp S.gOd.continuous)
theorem zVb : Qf S.dGW :=
  (isCompact_closedBall (0 : E2) 1).image
    ((innerSL Real v).continuous.comp S.gOe.continuous)
theorem zVc {A : Set Real}
    (hsep : ∀ k ∈ A, k ≠ c -> R < |k - c|) : Disjoint A S.dGX := by
  apply Set.disjoint_left.mpr
  rintro k hk ⟨x, _, hx⟩
  by_cases hkc : k = c
  · exact S.mwL x (hx.trans hkc)
  · exact S.j8G (hsep k hk hkc) x hx
theorem zVd {A : Set Real}
    (hsep : ∀ k ∈ A, k ≠ c -> R < |k - c|) : Disjoint A S.dGW := by
  apply Set.disjoint_left.mpr
  rintro k hk ⟨x, _, hx⟩
  by_cases hkc : k = c
  · exact S.mwM x (hx.trans hkc)
  · exact S.j8H (hsep k hk hkc) x hx
end Poincare.Manifold.kG.aAp
end
end
section
open Set Metric unitInterval
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
private theorem abvL
    (r : C(Q, Ioo (-1 : ℝ) 1)) (hr : ∀ u, (r u : ℝ) ≠ 0) :
    ∃ R : C(D, Ioo (-1 : ℝ) 1),
      (∀ u : Q, R ⟨u, sphere_subset_closedBall u.property⟩ = r u) ∧
      (∀ x, (R x : ℝ) ≠ 0) := by
  let : ConnectedSpace Q :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere (by simp) 0 zero_le_one)
  have hc : Qh (fun u => (r u : ℝ)) := continuous_subtype_val.comp r.continuous
  have hsign : (∀ u, 0 < (r u : ℝ)) ∨ (∀ u, (r u : ℝ) < 0) := by
    by_cases hp : ∀ u, 0 < (r u : ℝ)
    · exact Or.inl hp
    · push Not at hp
      obtain ⟨a, ha⟩ := hp
      right
      intro b
      by_contra hb
      have hb' : 0 ≤ (r b : ℝ) := le_of_not_gt hb
      obtain ⟨u, hu⟩ := intermediate_value_univ a b hc ⟨ha, hb'⟩
      exact hr u hu
  rcases hsign with hp | hn
  · let p : C(Q, Ioo (0 : ℝ) 1) :=
      ⟨fun u => ⟨r u, hp u, (r u).property.2⟩, hc.subtype_mk _⟩
    let : ContractibleSpace (Ioo (0 : ℝ) 1) :=
      (convex_Ioo (0 : ℝ) 1).contractibleSpace ⟨1 / 2, by constructor <;> norm_num⟩
    obtain ⟨R, hR⟩ := ContinuousMap.kl6 p
    let j : C(Ioo (0 : ℝ) 1, Ioo (-1 : ℝ) 1) :=
      ⟨fun t => ⟨t, by constructor <;> linarith [t.property.1, t.property.2]⟩, by fun_prop⟩
    refine ⟨j.comp R, ?_, fun x => ne_of_gt (R x).property.1⟩
    intro u
    change j (R _) = r u
    rw [hR]
    rfl
  · let p : C(Q, Ioo (-1 : ℝ) 0) :=
      ⟨fun u => ⟨r u, (r u).property.1, hn u⟩, hc.subtype_mk _⟩
    let : ContractibleSpace (Ioo (-1 : ℝ) 0) :=
      (convex_Ioo (-1 : ℝ) 0).contractibleSpace ⟨-1 / 2, by constructor <;> norm_num⟩
    obtain ⟨R, hR⟩ := ContinuousMap.kl6 p
    let j : C(Ioo (-1 : ℝ) 0, Ioo (-1 : ℝ) 1) :=
      ⟨fun t => ⟨t, by constructor <;> linarith [t.property.1, t.property.2]⟩, by fun_prop⟩
    refine ⟨j.comp R, ?_, fun x => ne_of_lt (R x).property.2⟩
    intro u
    change j (R _) = r u
    rw [hR]
    rfl
theorem j3.abuY
    {X : Type*} [Qb X] {F U : Set X}
    (G : (F × Ioo (-1 : ℝ) 1) ≃ₜ U)
    (hzero : ∀ z, (G z : X) ∈ F ↔ (z.2 : ℝ) = 0)
    (gamma : C(Q, F)) (A : C(I × Q, U))
    (hbase : ∀ u, A (0, u) = G (gamma u, ⟨0, by norm_num⟩))
    (o9 : ∀ u, (A (1, u) : X) ∉ F)
    (aag : gamma.Nullhomotopic) :
    ∃ fill : C(D, U),
      (∀ u : Q, fill ⟨u, sphere_subset_closedBall u.property⟩ = A (1, u)) ∧
      ∀ x : D, (fill x : X) ∉ F := by
  let B : C(I × Q, F × Ioo (-1 : ℝ) 1) :=
    ⟨fun z => G.symm (A z), G.symm.continuous.comp A.continuous⟩
  let beta : C(Q, F) := ⟨fun u => (B (1, u)).1, by fun_prop⟩
  let H : ContinuousMap.Homotopy gamma beta :=
    { toContinuousMap := ⟨fun z => (B z).1, continuous_fst.comp B.continuous⟩
      map_zero_left := by
        intro u
        change (G.symm (A (0, u))).1 = gamma u
        rw [hbase, G.symm_apply_apply]
      map_one_left := fun _ => rfl }
  have aam : beta.Nullhomotopic := by
    obtain ⟨y, hy⟩ := aag
    exact ⟨y, (ContinuousMap.Homotopic.symm ⟨H⟩).trans hy⟩
  obtain ⟨kl7, abvM⟩ := aam.egF beta
  let r : C(Q, Ioo (-1 : ℝ) 1) := ⟨fun u => (B (1, u)).2, by fun_prop⟩
  have hr (u : Q) : (r u : ℝ) ≠ 0 := by
    intro hu
    apply o9 u
    have hh := (hzero (B (1, u))).mpr hu
    change (G (G.symm (A (1, u))) : X) ∈ F at hh
    simpa only [G.apply_symm_apply] using hh
  obtain ⟨kl8, abvN, ahb⟩ := abvL r hr
  let fill : C(D, U) :=
    ⟨fun x => G (kl7 x, kl8 x),
      G.continuous.comp (kl7.continuous.prodMk kl8.continuous)⟩
  refine ⟨fill, ?_, ?_⟩
  · intro u
    change G (kl7 _, kl8 _) = A (1, u)
    rw [abvM, abvN]
    exact G.apply_symm_apply (A (1, u))
  · intro x hx
    exact ahb x ((hzero (kl7 x, kl8 x)).mp hx)
end PoincareMT.aY
end
section
open Set Metric unitInterval NormedSpace amA
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "D" => closedBall (0 : V2) 1
theorem j3.abvF
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {K Y F : Set X}
    (hK : j3 e K) (hY : IsOpen Y) (hF : Qf F)
    (hne : F.Nonempty) (j8 : Y ∩ frontier K = F)
    (gamma : C(Q, F)) (f : C(D, Y))
    (hf : ∀ u : Q, (f ⟨u, sphere_subset_closedBall u.property⟩ : X) = (gamma u : X)) :
    ∃ H : C(I × D, Y),
      (∀ x : D, H (0, x) = f x) ∧
      (∀ (t : I) (u : Q),
        (H (t, ⟨u, sphere_subset_closedBall u.property⟩) : X) = (gamma u : X)) ∧
      ∀ x : D, (1 / 2 : ℝ) < ‖(x : V2)‖ → ‖(x : V2)‖ < 1 →
        (H (1, x) : X) ∈ interior K := by
  obtain ⟨V, _, _, hVY, G, hbase, kH, hzero⟩ :=
    hK.m0Z hY hF hne j8
  let height : I → Ioo (-1 : ℝ) 1 := fun s =>
    ⟨(s : ℝ) / 2, by constructor <;> linarith [s.property.1, s.property.2]⟩
  have ju : Continuous height := by fun_prop
  let c : C(Q × I, Y) :=
    ⟨fun z => ⟨G (gamma z.1, height z.2), hVY (G (gamma z.1, height z.2)).property⟩,
      (continuous_subtype_val.comp (G.continuous.comp
        ((gamma.continuous.comp continuous_fst).prodMk
          (ju.comp continuous_snd)))).subtype_mk _⟩
  have hc (u : Q) : c (u, 0) = f ⟨u, sphere_subset_closedBall u.property⟩ := by
    apply Subtype.ext
    change (G (gamma u, height 0) : X) = _
    have hh : height 0 = (⟨0, by norm_num⟩ : Ioo (-1 : ℝ) 1) := by
      apply Subtype.ext
      norm_num [height]
    rw [hh]
    exact (hbase (gamma u)).trans (hf u).symm
  obtain ⟨H, hH0, hHr, cQ2⟩ := abvK f c hc
  refine ⟨H, hH0, fun t u => (congrArg Subtype.val (hHr t u)).trans (hf u), ?_⟩
  intro x hx0 hx1
  obtain ⟨⟨r, u⟩, rfl⟩ := gbk V2 x
  rw [iWj] at hx0 hx1
  rw [cQ2 r u hx0.le]
  have ahb : 0 < (cWu 1 r : ℝ) := by
    change 0 < max 0 (min ((r : ℝ) - cpP 1) (1 - (r : ℝ)))
    apply lt_max_of_lt_right
    apply lt_min
    · norm_num [cpP]
      linarith
    · linarith
  have hpos : 0 < (height (cWu 1 r) : ℝ) := by
    change 0 < (cWu 1 r : ℝ) / 2
    positivity
  have hmem : (c (u, cWu 1 r) : X) ∈ K :=
    (kH (gamma u, height (cWu 1 r))).mpr hpos.le
  have gvQ : (c (u, cWu 1 r) : X) ∉ F := by
    intro hh
    exact (ne_of_gt hpos) ((hzero (gamma u, height (cWu 1 r))).mp hh)
  have feW : (c (u, cWu 1 r) : X) ∉ frontier K := by
    intro hh
    exact gvQ (j8.subset ⟨(c (u, cWu 1 r)).property, hh⟩)
  exact (mem_interior_iff_notMem_frontier hmem).mpr feW
end PoincareMT.aY
end
section
open Set amA
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem abxD
    {X ι κ : Type*} [Qb X] [T2Space X] [Finite κ]
    {e : ι → Qa X V3} {R K : Set X}
    (hR : j3 e R) (beF : IsConnected R)
    (j6 : bKn R)
    (hK : j3 e K) (hKc : Qf K) (a89 : IsConnected K) (hKR : K ⊆ R)
    (S : κ → Set X) (hSc : ∀ i, Qf (S i))
    (b6w : ∀ i, IsConnected (S i))
    (hdisjoint : Pairwise fun i j => Disjoint (S i) (S j))
    (aVG : ∀ i, S i ⊆ interior R)
    (cW : frontier K = frontier R ∪ ⋃ i, S i)
    (hrel : frontier ((Subtype.val : R → X) ⁻¹' K) =
      (Subtype.val : R → X) ⁻¹' (⋃ i, S i))
    (aHb : (Subtype.val : R → X) ⁻¹' frontier R ⊆
      interior ((Subtype.val : R → X) ⁻¹' K)) :
    ∃ (L : Set X) (J : Finset κ), J.Nonempty ∧
      Qf L ∧ IsConnected L ∧ K ⊆ L ∧ L ⊆ R ∧ j3 e L ∧
      frontier L = frontier R ∪ (⋃ i ∈ J, S i) ∧
      frontier ((Subtype.val : R → X) ⁻¹' L) =
        (Subtype.val : R → X) ⁻¹' (⋃ i ∈ J, S i) ∧
      IsConnected (((Subtype.val : R → X) ⁻¹' L)ᶜ) ∧
      ∀ P : Set X, (Subtype.val : R → X) ⁻¹' P ⊆
          interior ((Subtype.val : R → X) ⁻¹' K) →
        (Subtype.val : R → X) ⁻¹' P ⊆
          interior ((Subtype.val : R → X) ⁻¹' L) := by
  classical
  let : ConnectedSpace R := isConnected_iff_connectedSpace.mp beF
  let F : Set X := ⋃ i, S i
  let k : Set R := (Subtype.val : R → X) ⁻¹' K
  let SR : κ → Set R := fun i => (Subtype.val : R → X) ⁻¹' S i
  obtain ⟨L, x, hx, hLc, bQU, hKL, hLR, hUopen, dhF, hpre, hbound, hmono⟩ :=
    abt9 hR beF j6 hKc a89 hKR
  let U := connectedComponentIn kᶜ x
  have hUF : frontier U ⊆ (Subtype.val : R → X) ⁻¹' F := by
    rw [hpre, frontier_compl] at hbound
    exact hbound.trans hrel.subset
  have hUne : (frontier U).Nonempty := by
    apply nonempty_frontier_iff.mpr
    refine ⟨⟨x, mem_connectedComponentIn hx⟩, ?_⟩
    intro hUU
    obtain ⟨y, hy⟩ := a89.nonempty
    have hyU : (⟨y, hKR hy⟩ : R) ∈ U := by
      rw [hUU]
      trivial
    exact connectedComponentIn_subset kᶜ x hyU hy
  have hFne : F.Nonempty := by
    obtain ⟨y, hy⟩ := hUne
    exact ⟨y.val, hUF hy⟩
  have bzV : F ⊆ interior R := iUnion_subset aVG
  have j8 : interior R ∩ frontier K = F := by
    rw [cW]
    ext y
    constructor
    · rintro ⟨hyR, hyB | hyF⟩
      · exact False.elim (hyB.2 hyR)
      · exact hyF
    · intro hy
      exact ⟨bzV hy, Or.inr hy⟩
  obtain ⟨C, hC, hFC, rhn, H, hbase, kH, _⟩ :=
    hK.m0Z isOpen_interior
      (isCompact_iUnion hSc) hFne j8
  obtain ⟨G, _, hGb, hGs⟩ := abvP H
    (rhn.trans interior_subset) hbase kH
  have abDg (i : κ) : IsConnected (SR i) := by
    have hrange : S i ⊆ range (Subtype.val : R → X) := by
      simpa only [Subtype.range_coe] using (aVG i).trans interior_subset
    refine ⟨?_, Topology.IsInducing.subtypeVal.isPreconnected_image.mp ?_⟩
    · obtain ⟨y, hy⟩ := (b6w i).nonempty
      exact ⟨⟨y, interior_subset (aVG i hy)⟩, hy⟩
    · change IsPreconnected ((Subtype.val : R → X) ''
        ((Subtype.val : R → X) ⁻¹' S i))
      rw [image_preimage_eq_of_subset hrange]
      exact (b6w i).isPreconnected
  have abDh (i : κ) : IsClosed (SR i) :=
    (hSc i).isClosed.preimage continuous_subtype_val
  have abDi : Pairwise fun i j => Disjoint (SR i) (SR j) :=
    fun _ _ hij => (hdisjoint hij).preimage Subtype.val
  have acg : (Subtype.val : R → X) ⁻¹' F = ⋃ i, SR i := by
    simp only [F, SR, preimage_iUnion]
  have hopen (i : κ) :
      IsOpen ((Subtype.val : ((Subtype.val : R → X) ⁻¹' F) → R) ⁻¹' SR i) := by
    rw [acg]
    exact Set.abxX SR abDh abDi i
  obtain ⟨J, bWx, c0l, dPC⟩ :=
    abvQ G (hC.preimage continuous_subtype_val)
      hGb hGs SR acg abDg hopen hx hUF hUne
  have rhp : frontier ((Subtype.val : R → X) ⁻¹' L) =
      (Subtype.val : R → X) ⁻¹' (⋃ i ∈ J, S i) := by
    rw [hpre, frontier_compl]
    simpa only [SR, preimage_iUnion] using c0l
  have rhq : (⋃ i ∈ J, S i) ⊆ F := by
    intro y hy
    obtain ⟨i, _, hyi⟩ := mem_iUnion₂.mp hy
    exact mem_iUnion.mpr ⟨i, hyi⟩
  have eBp : (⋃ i ∈ J, S i) ⊆ frontier K := by
    rw [cW]
    exact rhq.trans subset_union_right
  have hlocal : ∀ y ∈ (⋃ i ∈ J, S i), ∃ V : Set X, IsOpen V ∧ y ∈ V ∧
      ∀ z ∈ V, z ∈ L ↔ z ∈ K := by
    intro y hy
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp hy
    obtain ⟨V0, hV0, hSV, _, aap⟩ := dPC i hi
    obtain ⟨W, hW, hWV⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp hV0
    have hyR : y ∈ R := interior_subset (aVG i hyi)
    have hyW : y ∈ W := by
      change (⟨y, hyR⟩ : R) ∈ (Subtype.val : R → X) ⁻¹' W
      rw [hWV]
      exact hSV hyi
    refine ⟨W ∩ C, hW.inter hC, ⟨hyW, hFC (mem_iUnion.mpr ⟨i, hyi⟩)⟩, ?_⟩
    intro z hz
    have hzR : z ∈ R := interior_subset (rhn hz.2)
    have hzV : (⟨z, hzR⟩ : R) ∈ V0 := by
      rw [← hWV]
      exact hz.1
    exact (Set.ext_iff.mp hpre (⟨z, hzR⟩ : R)).trans (aap _ hzV)
  obtain ⟨ccQ, brD⟩ := hR.abtQ hK hLc.isClosed hLR
    (rhq.trans bzV) eBp (hmono (frontier R) aHb) rhp hlocal
  refine ⟨L, J, bWx, hLc, bQU, hKL, hLR, ccQ, brD, rhp, ?_, hmono⟩
  rw [hpre, compl_compl]
  exact dhF
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
theorem Stage.abab
    {M ι : Type*} [Qb M]
    {e : ι → Qa M V3}
    {S : SimplicialComplex ℝ (V1 × V2)} {f : (V1 × V2) → M}
    {r : M → ℝ} {C : Set M} (st : Stage e S f r C)
    (hS : S.space = afx.source)
    {R : Set M} {N : Set st.Carrier} (hN : Qf N)
    (heN : PoincareMT.aY.j3 st.charts N) (hNR : N ⊆ st.projection ⁻¹' R)
    {j : (V1 × V2) → st.Carrier}
    (hj : e5 st.charts j afx.source)
    (bQV : Topology.IsEmbedding (fun x : afx.source ↦ j x))
    (hjB : MapsTo j afx.source (frontier N))
    (apy : ∀ (b : Bool) (u : Q2),
      j (afx.endpoint b, u) = st.aRB hS b u)
    (cW : ∀ (b : Bool) (u : Q2),
      f (afx.endpoint b, u) ∈ frontier R) :
    ∃ k : (V1 × V2) → st.Carrier,
      e5 st.charts k afx.source ∧
      Topology.IsEmbedding (fun x : afx.source ↦ k x) ∧
      MapsTo k afx.source (st.projection ⁻¹' R) ∧
      (∀ (b : Bool) (u : Q2), k (afx.endpoint b, u) = st.aRB hS b u) ∧
      ∀ x : afx.source,
        k x ∈ frontier (st.projection ⁻¹' R) ↔ (x : V1 × V2).1 ∈ sphere (0 : V1) 1 := by
  obtain ⟨k, hk, hki, hkN, _, kZ, hfix⟩ :=
    afx.q4H hN heN hj bQV hjB
  have brK (b : Bool) (u : Q2) :
      k (afx.endpoint b, u) = st.aRB hS b u :=
    (hfix b u).trans (apy b u)
  refine ⟨k, hk, hki, fun x hx ↦ hNR (hkN hx), brK, ?_⟩
  intro x
  constructor
  · intro hf
    by_contra hx
    have hxN : k x ∈ interior N :=
      (mem_interior_iff_notMem_frontier (hkN x.property)).mpr
        (fun h ↦ hx ((kZ x).mp h).1)
    exact hf.2 (interior_mono hNR hxN)
  · intro hx
    obtain ⟨b, hb⟩ := (afx.ehS _).mp hx
    have hpair : (x : V1 × V2) = (afx.endpoint b, (x : V1 × V2).2) :=
      Prod.ext hb rfl
    rw [st.bNu R]
    change st.projection (k x) ∈ frontier R
    rw [hpair, brK b ⟨(x : V1 × V2).2, x.property.2⟩, st.e2L]
    exact cW b ⟨(x : V1 × V2).2, x.property.2⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
variable {U V M ι : Type*} [Qc U] [Qd ℝ U]
  [Qc V] [Qd ℝ V] [FiniteDimensional ℝ V]
  [Qb M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C}
structure a9E (step : Step s t)
    (K : SimplicialComplex ℝ V) (j : V → t.Carrier) (R : Set M) (boundary : Set V) where
  source : SimplicialComplex ℝ V
  a9B : source.faces.Finite
  subdivision : source.aqi K
  fixed : SimplicialComplex ℝ V
  iTU : fixed ≤ source
  abfu : ∀ a ∈ source.faces,
    (∀ v ∈ a, v ∈ fixed.vertices) → a ∈ fixed.faces
  gVb : boundary ⊆ fixed.space
  mWd : ∀ x ∈ fixed.space, ∀ y ∈ K.space,
    step.projection (step.inclusion (j x)) = step.projection (step.inclusion (j y)) → x = y
  length : ℕ
  face : Fin length → Finset V
  mWQ : Function.Injective face
  cMC : range face = source.faces \ fixed.faces
  prior : ℕ → SimplicialComplex ℝ V
  abfv : Monotone prior
  fvU : ∀ k, prior k ≤ source
  lJL : prior 0 = fixed
  q7n : prior length = source
  fkX : ∀ i : Fin length,
    (prior (i.val + 1)).space = (prior i.val).space ∪ convexHull ℝ (face i : Set V)
  q7s : ∀ i : Fin length,
    intrinsicFrontier ℝ (convexHull ℝ (face i : Set V)) ⊆ (prior i.val).space
  center : source.faces → V
  aCc : ∀ a, center a ∈ source.space
  box : ∀ a, dZe step R (j (center a))
  abfw : ∀ a : source.faces, a.val ∉ fixed.faces →
    (box a).upper.source ⊆ interior (t.projection ⁻¹' R)
  states : ℕ → dZd t source (fun a ↦ (box a).neighborhood) R boundary
  initial : (states 0).map = j
  motions : ∀ i : Fin length,
    c5y step source (prior i.val) (prior (i.val + 1)) (states i.val).map
      (box ⟨face i, (cMC.subset ⟨i, rfl⟩).1⟩).upper
      (box ⟨face i, (cMC.subset ⟨i, rfl⟩).1⟩).lower
      (box ⟨face i, (cMC.subset ⟨i, rfl⟩).1⟩).support
      (fun a ↦ (box a).neighborhood) R
  transition : ∀ i : Fin length,
    (states (i.val + 1)).map = (motions i).ambient 1 ∘ (states i.val).map
  stable : ∀ i k, i ≤ k → k ≤ length →
    EqOn (states k).map (states i).map (prior i).space
  q7l : ∀ k ≤ length, EqOn (states k).map j fixed.space
theorem Step.abeV (step : Step s t)
    {R : Set M} (he : PoincareMT.aY.j3 e R)
    (K : SimplicialComplex ℝ V) (hK : K.faces.Finite)
    {j : V → t.Carrier} (hj : e5 t.charts j K.space)
    (hji : IsEmbedding (fun x : K.space ↦ j x))
    (hjR : MapsTo j K.space (t.projection ⁻¹' R))
    (boundary : Set V) (hb : Qf boundary) (hbK : boundary ⊆ K.space)
    (kZ : ∀ x ∈ K.space,
      j x ∈ frontier (t.projection ⁻¹' R) ↔ x ∈ boundary)
    (lW : InjOn (t.projection ∘ j) boundary) :
    Nonempty (a9E step K j R boundary) := by
  classical
  obtain ⟨P, K₁, A₁, _, hK₁, hsub₁, abfx, hA₁s, hbP, hbA₁, _, _, aiS⟩ :=
    step.abeY K hK hj hji boundary hb hbK R kZ lW
  have hj₁ : e5 t.charts j K₁.space := by
    simpa only [hsub₁.aaN] using hj
  have hjR₁ : MapsTo j K₁.space (t.projection ⁻¹' R) := by
    simpa only [hsub₁.aaN] using hjR
  have iUm : ∀ x ∈ K₁.space,
      j x ∈ frontier (t.projection ⁻¹' R) ↔ x ∈ boundary := by
    simpa only [hsub₁.aaN] using kZ
  have abfB : A₁.space = K₁.space ∩ P.space := by
    simpa only [hsub₁.aaN] using hA₁s
  obtain ⟨K₂, A₂, hK₂, cmA, q7t, q7u, kL, center, box, alI, lU⟩ :=
    step.abfC he K₁ A₁ P hK₁ abfx abfB hbP
      hj₁ hjR₁ iUm
  obtain ⟨n, face, hfi, hfr, aeP⟩ := K₂.abfD A₂ hK₂
  obtain ⟨prior, hmono, hprefix, hzero, hlast, hsucc, cW⟩ :=
    K₂.abfE A₂ hK₂ q7t face hfr aeP
  have n8 (i : Fin n) : face i ∈ K₂.faces := (hfr.subset ⟨i, rfl⟩).1
  let dZg (i : Fin n) : K₂.faces := ⟨face i, n8 i⟩
  let N (a : K₂.faces) : Set t.Carrier := (box a).neighborhood
  have oD : K₂.space = K.space := cmA.aaN.trans hsub₁.aaN
  let initial : dZd t K₂ N R boundary :=
    { map := j
      bnz := by simpa only [oD] using hj
      embedding := hji.comp (Homeomorph.setCongr oD).isEmbedding
      region := by simpa only [oD] using hjR
      proper := by simpa only [oD] using kZ
      retained := alI }
  obtain ⟨states, oC, bPs, aBd, hfix⟩ :=
    step.abe5 K₂ hK₂ face n8 prior hmono
      (fun k _ ↦ (hprefix k).2.1) hsucc R boundary
      (fun i ↦ (box (dZg i)).upper) (fun i ↦ (box (dZg i)).lower)
      (fun i ↦ (box (dZg i)).support)
      (fun i ↦ (box (dZg i)).fuQ)
      (fun i ↦ (box (dZg i)).gTI)
      (fun i ↦ (box (dZg i)).finite_support)
      (fun i ↦ (box (dZg i)).abfF)
      (fun i ↦ (box (dZg i)).aTZ)
      (fun i ↦ (box (dZg i)).aTZ.trans
        (box (dZg i)).targets.subset)
      (fun i ↦ lU (dZg i) (hfr.subset ⟨i, rfl⟩).2)
      N (fun a ↦ (box a).a5x)
      (fun i ↦ (box (dZg i)).iTW) initial
  choose motion aR1 using (fun i : Fin n ↦ bPs i.val i.isLt)
  refine ⟨{
    source := K₂
    a9B := hK₂
    subdivision := cmA.trans hsub₁
    fixed := A₂
    iTU := q7t
    abfu := kL
    gVb := hbA₁.trans q7u.symm.subset
    mWd := fun x hx y hy hxy ↦ aiS x (q7u.subset hx) y hy hxy
    length := n
    face := face
    mWQ := hfi
    cMC := hfr
    prior := prior
    abfv := hmono
    fvU := fun k ↦ (hprefix k).2.1
    lJL := hzero
    q7n := hlast
    fkX := hsucc
    q7s := cW
    center := fun a ↦ center a
    aCc := fun a ↦ cmA.aaN.symm.subset (center a).property
    box := box
    abfw := lU
    states := states
    initial := congrArg dZd.map oC
    motions := motion
    transition := aR1
    stable := aBd
    q7l := ?_ }⟩
  intro k hk x hx
  exact hfix k hk (hzero.symm ▸ hx)
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace Geometry.aaU
variable {U E V M ι : Type*}
  [Qc U] [Qd ℝ U]
  [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
  [Qc V] [Qd ℝ V] [FiniteDimensional ℝ V]
  [Qb M]
  {e : ι → Qa M E} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K K₀ K₁ : SimplicialComplex ℝ V} {j ajg : V → t.Carrier}
  {Q : Qa t.Carrier E} {B : Qa s.Carrier E}
  {J : SimplicialComplex ℝ E} {N : K.faces → Set t.Carrier} {R : Set M}
theorem c5y.iTV
    (motion : c5y step K K₀ K₁ j Q B J N R)
    (hK : K.faces.Finite) (hK₀ : K₀ ≤ K)
    {face : Finset V} (n8 : face ∈ K.faces)
    (hsucc : K₁.space = K₀.space ∪ convexHull ℝ (face : Set V))
    (hj : e5 t.charts j K.space) (hji : InjOn j K.space)
    (hQ : ∀ k, (t.charts k).symm.trans Q ∈ jz E)
    (hval : ∀ z, Q z = B (step.projection (step.inclusion z)))
    (hmaps : MapsTo (step.projection ∘ step.inclusion) Q.source B.source)
    (hJ : J.faces.Finite) (hJQ : J.space ⊆ Q.target)
    (hold : EqOn ajg j K₀.space)
    (hnext : EqOn ajg (motion.ambient 1 ∘ j) K₁.space)
    {x y : V} (hx : x ∈ convexHull ℝ (face : Set V)) (ajL : x ∉ K₀.space)
    (hxQ : j x ∈ Q.source) (hxJ : Q (j x) ∈ J.space)
    (old : K₀.faces) (hy : y ∈ convexHull ℝ (old.val : Set V))
    (hxy : step.projection (step.inclusion (ajg x)) =
      step.projection (step.inclusion (ajg y))) :
    ∃ a b : Finset E,
      a ∈ motion.aJV.faces ∧ a ∉ motion.aH3.faces ∧
      b ∈ (motion.targets old).faces ∧
      Q (ajg x) ∈ intrinsicInterior ℝ
        (convexHull ℝ (motion.coordinates.map 1 '' (a : Set E))) ∧
      B (step.projection (step.inclusion (ajg y))) ∈
        intrinsicInterior ℝ (convexHull ℝ (b : Set E)) ∧
      a.card ≤ face.card ∧ b.card ≤ old.val.card ∧
      affineSpan ℝ (motion.coordinates.map 1 '' (a : Set E) ∪ (b : Set E)) = ⊤ ∧
      Module.finrank ℝ ((affineSpan ℝ (motion.coordinates.map 1 '' (a : Set E)) ⊓
        affineSpan ℝ (b : Set E)).direction) + Module.finrank ℝ E =
        (a.card - 1) + (b.card - 1) := by
  have aPb : x ∈ K₁.space := hsucc.symm.subset (Or.inr hx)
  have hxK : x ∈ K.space := K.convexHull_subset_space n8 hx
  let w := Q (ajg x)
  have c35 : w = motion.coordinates.map 1 (Q (j x)) :=
    motion.c48 hJQ hnext aPb hxQ hxJ
  have hwJ : w ∈ J.space := by
    rw [c35]
    exact (motion.coordinates.carrier 1).subset
      (mem_image_of_mem (motion.coordinates.map 1) hxJ)
  have dIG : ajg x = Q.symm (motion.coordinates.map 1 (Q (j x))) :=
    (hnext aPb).trans (motion.dgU 1 hxQ)
  have cVN : ajg x ∈ Q.source := by
    rw [dIG]
    apply Q.map_target
    rw [← c35]
    exact hJQ hwJ
  have hsource : w ∈ motion.coordinates.map 1 '' motion.source.space := by
    refine ⟨Q (j x), ?_, c35.symm⟩
    rw [motion.ayU]
    exact ⟨⟨j x, ⟨mem_image_of_mem j aPb, hxQ⟩, rfl⟩, hxJ⟩
  have hfree : w ∉ motion.eDv.space := by
    intro aZh
    have nT : motion.coordinates.map 1 w = w :=
      motion.coordinates.a4Q 1 w aZh
    have aap : Q (j x) = w := (motion.coordinates.map 1).injective
      (c35.symm.trans nT.symm)
    rw [motion.ci5] at aZh
    obtain ⟨⟨z, ⟨⟨cwP, fvT, rfl⟩, dIH⟩, hvalue⟩, _⟩ := aZh
    have hjx : j x = j cwP := Q.injOn hxQ dIH (aap.trans hvalue.symm)
    have hxx : x = cwP := hji hxK (SimplicialComplex.zV hK₀ fvT) hjx
    exact ajL (hxx.symm ▸ fvT)
  have agh : w = B (step.projection (step.inclusion (ajg y))) := by
    change Q (ajg x) = B (step.projection (step.inclusion (ajg y)))
    rw [hval, hxy]
  have htarget : w ∈ (motion.targets old).space := by
    rw [motion.dII hold old]
    refine ⟨⟨step.projection (step.inclusion (ajg y)), ?_, agh.symm⟩, hwJ⟩
    refine ⟨mem_image_of_mem ((step.projection ∘ step.inclusion) ∘ ajg) hy, ?_⟩
    have hyB := hmaps cVN
    change step.projection (step.inclusion (ajg x)) ∈ B.source at hyB
    rwa [hxy] at hyB
  obtain ⟨a, b, ha, ha0, hb, hwa, hwb, hspan, cpK, hrank⟩ :=
    motion.f9L old hsource hfree htarget
  obtain ⟨_, _, _, _, hbound⟩ := motion.e3a hK n8 hsucc hj hQ hJ hJQ
  refine ⟨a, b, ha, ha0, hb, hwa, ?_, (hbound a ha ha0).2, cpK, hspan, hrank⟩
  rw [← agh]
  exact hwb
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set
namespace Geometry
theorem abe9
    {X Y : Type*} {n : ℕ} (P : ℕ → Set X) (F : Fin n → Set X)
    (hsucc : ∀ i : Fin n, P (i.val + 1) = P i.val ∪ F i)
    (g : X → Y) (hzero : InjOn g (P 0)) (n8 : ∀ i, InjOn g (F i))
    {x y : X} (hx : x ∈ P n) (hy : y ∈ P n) (hne : x ≠ y) (hxy : g x = g y) :
    ∃ (i : Fin n) (x' y' : X),
      ((x' = x ∧ y' = y) ∨ (x' = y ∧ y' = x)) ∧
      x' ∈ F i ∧ x' ∉ P i.val ∧ y' ∈ P i.val ∧ g x' = g y' := by
  have c7f : ∀ m, m ≤ n → ∀ x y, x ∈ P m → y ∈ P m → x ≠ y → g x = g y →
      ∃ (i : Fin n) (x' y' : X), i.val < m ∧
        ((x' = x ∧ y' = y) ∨ (x' = y ∧ y' = x)) ∧
        x' ∈ F i ∧ x' ∉ P i.val ∧ y' ∈ P i.val ∧ g x' = g y' := by
    intro m
    induction m with
    | zero =>
      intro _ x y hx hy hne heq
      exact False.elim (hne (hzero hx hy heq))
    | succ m ih =>
      intro hmn x y hx hy hne heq
      let i : Fin n := ⟨m, by omega⟩
      have hx' : x ∈ P m ∪ F i := (hsucc i).subset hx
      have hy' : y ∈ P m ∪ F i := (hsucc i).subset hy
      by_cases ajL : x ∈ P m
      · by_cases aZ5 : y ∈ P m
        · obtain ⟨k, a, b, hkm, hab⟩ := ih (by omega) x y ajL aZ5 hne heq
          exact ⟨k, a, b, by omega, hab⟩
        · exact ⟨i, y, x, Nat.lt_succ_self _, Or.inr ⟨rfl, rfl⟩,
            hy'.resolve_left aZ5, aZ5, ajL, heq.symm⟩
      · by_cases aZ5 : y ∈ P m
        · exact ⟨i, x, y, Nat.lt_succ_self _, Or.inl ⟨rfl, rfl⟩,
            hx'.resolve_left ajL, ajL, aZ5, heq⟩
        · exact False.elim (hne (n8 i (hx'.resolve_left ajL) (hy'.resolve_left aZ5) heq))
  obtain ⟨i, x', y', _, h⟩ := c7f n le_rfl x y hx hy hne hxy
  exact ⟨i, x', y', h⟩
end Geometry
end
section
open Set Metric Geometry wZ
namespace PoincareMT.aY.dO.Annuli
local notation "Q" => sphere (0 : Fin 2 → ℝ) 1
local notation "Cyl" => Set.prod Q (Icc (-1 : ℝ) 1)
local notation "Ann" => m9 8 1
local notation "Band" => m9 1 (1 / 8 : ℝ)
variable {E : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
theorem abei {A S B M₀ M₁ : Set E}
    (a : Band ≃ₜ A) (c : Ann ≃ₜ S) (b : Band ≃ₜ B)
    (ha : a.f8) (hc : c.f8) (hb : b.f8)
    (hdis : Disjoint A B) (σ τ : ℝ) (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (hac : ∀ x : Band, (a x : E) ∈ S ↔ depth 1 x = σ / 8)
    (hca : ∀ x : Ann, (c x : E) ∈ A ↔ depth 8 x = -1)
    (hcb : ∀ x : Ann, (c x : E) ∈ B ↔ depth 8 x = 1)
    (hbc : ∀ x : Band, (b x : E) ∈ S ↔ depth 1 x = τ / 8)
    (hM₀ : M₀ ⊆ A) (hM₁ : M₁ ⊆ B)
    (haM : ∀ x : Band, (a x : E) ∈ M₀ ↔ depth 1 x = 0)
    (hbM : ∀ x : Band, (b x : E) ∈ M₁ ↔ depth 1 x = 0) :
    ∃ (T : Set E) (H : Ann ≃ₜ T), H.f8 ∧
      S ⊆ T ∧ T ⊆ (A ∪ S) ∪ B ∧ M₀ ⊆ T ∧ M₁ ⊆ T ∧
      (∀ x, (H x : E) ∈ M₀ ↔ depth 8 x = -1) ∧
      ∀ x, (H x : E) ∈ M₁ ↔ depth 8 x = 1 := by
  obtain ⟨D, hD, hDv⟩ := gU3
  obtain ⟨C, hC, hCv⟩ := egG
  have hDi (x : Cyl) : depth 1 (D.symm x) = x.val.2 / 8 := by
    have h := hDv (D.symm x)
    rw [D.apply_symm_apply] at h
    linarith
  have hCi (x : Cyl) : depth 8 (C.symm x) = x.val.2 := by
    have h := hCv (C.symm x)
    rw [C.apply_symm_apply] at h
    exact h.symm
  refine abeN (D.symm.trans a) (C.symm.trans c)
    (D.symm.trans b) (hD.symm.trans ha) (hC.symm.trans hc) (hD.symm.trans hb)
    hdis σ τ hσ hτ ?_ ?_ ?_ ?_ hM₀ hM₁ ?_ ?_
  · intro x
    change (a (D.symm x) : E) ∈ S ↔ _
    rw [hac, hDi]
    constructor <;> intro h <;> linarith
  · intro x
    change (c (C.symm x) : E) ∈ A ↔ _
    rw [hca, hCi]
  · intro x
    change (c (C.symm x) : E) ∈ B ↔ _
    rw [hcb, hCi]
  · intro x
    change (b (D.symm x) : E) ∈ S ↔ _
    rw [hbc, hDi]
    constructor <;> intro h <;> linarith
  · intro x
    change (a (D.symm x) : E) ∈ M₀ ↔ _
    rw [haM, hDi]
    constructor <;> intro h <;> linarith
  · intro x
    change (b (D.symm x) : E) ∈ M₁ ↔ _
    rw [hbM, hDi]
    constructor <;> intro h <;> linarith
end PoincareMT.aY.dO.Annuli
end
section
open Set Topology
namespace PoincareMT.aY.dO.Annuli
theorem abbi
    {E X : Type*} [Qb E] {f : E → X} {K S : Set E}
    (hKS : K ⊆ S) (hK : IsClosed K) (hG : Qf (aac f S))
    (p : aac f S → aac f S) (hp : Qh p)
    (hvalue : ∀ x, f (p x) = f x) (hfree : ∀ x, (p x : E) ≠ x)
    (hunique : ∀ (x : aac f S) (y : E), y ∈ S →
      f x = f y → (x : E) ≠ y → y = (p x : E)) :
    Qf (aac f K) := by
  let G := aac f S
  let : CompactSpace G := isCompact_iff_compactSpace.mp hG
  let A : Set G := {x | (x : E) ∈ K ∧ (p x : E) ∈ K}
  have hA : IsClosed A := (hK.preimage continuous_subtype_val).inter
    (hK.preimage (continuous_subtype_val.comp hp))
  have heq : (Subtype.val : G → E) '' A = aac f K := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hz.1, p z, hz.2, (hvalue z).symm, Ne.symm (hfree z)⟩
    · rintro ⟨hx, y, hy, hxy, hne⟩
      let z : G := ⟨x, hKS hx, y, hKS hy, hxy, hne⟩
      have bx2 := hunique z y (hKS hy) hxy hne
      exact ⟨z, ⟨hx, bx2 ▸ hy⟩, rfl⟩
  rw [← heq]
  exact hA.isCompact.image continuous_subtype_val
theorem mTQ
    {E Y X : Type*} [Qb E] [Qb Y]
    {f : E → X} {g : Y → X} {K S : Set E} {T : Set Y}
    (hKS : K ⊆ S) (hK : IsClosed K) (hG : Qf (aac f S))
    (p : aac f S → aac f S) (hp : Qh p)
    (hvalue : ∀ x, f (p x) = f x) (hfree : ∀ x, (p x : E) ≠ x)
    (hunique : ∀ (x : aac f S) (y : E), y ∈ S →
      f x = f y → (x : E) ≠ y → y = (p x : E))
    (j : K → Y) (hj : Qh j)
    (hnew : aac g T =
      j '' {x : K | ∃ y : K, f x = f y ∧ (x : E) ≠ y}) :
    Qf (aac g T) := by
  have hcompact := abbi hKS hK hG p hp hvalue hfree hunique
  let : CompactSpace (aac f K) := isCompact_iff_compactSpace.mp hcompact
  have hsub : aac f K ⊆ K := fun _ hx ↦ hx.1
  let J : aac f K → Y := j ∘ Set.inclusion hsub
  have hJ : Qh J := hj.comp (continuous_inclusion hsub)
  have hrange : range J = aac g T := by
    rw [hnew]
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨y, hy, hxy, hne⟩ := x.property.2
      exact ⟨⟨x, x.property.1⟩, ⟨⟨y, hy⟩, hxy, hne⟩, rfl⟩
    · rintro ⟨x, ⟨y, hxy, hne⟩, rfl⟩
      exact ⟨⟨x, x.property, y, y.property, hxy, hne⟩, rfl⟩
  rw [← hrange]
  exact isCompact_range hJ
end PoincareMT.aY.dO.Annuli
end
section
open Set Topology
namespace PoincareMT.aY.dO.Annuli
theorem iSI
    {E Y X : Type*} [Qb E] [Qb Y] [T2Space Y]
    {f : E → X} {g : Y → X} {K S B : Set E} {T C : Set Y}
    (hKS : K ⊆ S) (hK : Qf K) (hB : IsClosed B) (hC : IsClosed C)
    (j : K → Y) (hj : Function.Injective j) (hc : Qh j)
    (hmaps : ∀ x, j x ∈ T) (aas : ∀ x, g (j x) = f x)
    (e2R : S ⊆ K ∪ B) (dgM : T ⊆ range j ∪ C)
    (kS : ∀ x : K, j x ∈ C → (x : E) ∈ B)
    (kO : ∀ x : K, (x : E) ∈ aac f S → (x : E) ∉ B)
    (hnew : aac g T =
      j '' {x : K | ∃ y : K, f x = f y ∧ (x : E) ≠ y}) :
    ∃ (U : Set E) (V : Set Y) (H : U ≃ₜ V),
      U ⊆ K ∧ V ⊆ T ∧
      IsOpen ((Subtype.val : S → E) ⁻¹' U) ∧
      IsOpen ((Subtype.val : T → Y) ⁻¹' V) ∧
      (∀ x : U, ∃ hx : (x : E) ∈ K, (H x : Y) = j ⟨x, hx⟩) ∧
      (∀ x : U, g (H x) = f x) ∧
      (∀ x : K, (x : E) ∈ aac f S → (x : E) ∈ U) ∧
      aac g T ⊆ V := by
  let U : Set E := S \ B
  have hUK : U ⊆ K := fun x hx ↦ (e2R hx.1).resolve_right hx.2
  let J : U → Y := fun x ↦ j ⟨x, hUK x.property⟩
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hj' : IsClosedEmbedding j := hc.isClosedEmbedding hj
  have hJ : IsEmbedding J := hj'.isEmbedding.comp (IsEmbedding.inclusion hUK)
  have ajN : IsClosed (j '' ((Subtype.val : K → E) ⁻¹' B)) :=
    hj'.isClosedMap _ (hB.preimage continuous_subtype_val)
  have hrange : range J = T \ (C ∪ j '' ((Subtype.val : K → E) ⁻¹' B)) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨hmaps _, ?_⟩
      rintro (hc' | ⟨z, hz, heq⟩)
      · exact x.property.2 (kS _ hc')
      · have heq' : z = ⟨x, hUK x.property⟩ := hj heq
        exact x.property.2 ((congrArg (fun t : K ↦ (t : E) ∈ B) heq').mp hz)
    · rintro ⟨hy, hoff⟩
      rcases dgM hy with ⟨x, rfl⟩ | hc'
      · have hxB : (x : E) ∉ B := fun hx ↦ hoff (Or.inr ⟨x, hx, rfl⟩)
        exact ⟨⟨x, hKS x.property, hxB⟩, rfl⟩
      · exact False.elim (hoff (Or.inl hc'))
  refine ⟨U, range J, hJ.toHomeomorph, hUK, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact hmaps _
  · have heq : (Subtype.val : S → E) ⁻¹' U =
        ((Subtype.val : S → E) ⁻¹' B)ᶜ := by
      ext x
      exact and_iff_right x.property
    rw [heq]
    exact (hB.preimage continuous_subtype_val).isOpen_compl
  · have heq : (Subtype.val : T → Y) ⁻¹' range J =
        ((Subtype.val : T → Y) ⁻¹' (C ∪ j '' ((Subtype.val : K → E) ⁻¹' B)))ᶜ := by
      rw [hrange]
      ext x
      exact and_iff_right x.property
    rw [heq]
    exact ((hC.union ajN).preimage continuous_subtype_val).isOpen_compl
  · intro x
    exact ⟨hUK x.property, rfl⟩
  · intro x
    exact aas _
  · intro x hx
    exact ⟨hKS x.property, kO x hx⟩
  · intro y hy
    obtain ⟨x, ⟨z, hxz, hne⟩, rfl⟩ := hnew.subset hy
    have hx : (x : E) ∈ U := ⟨hKS x.property,
      kO x ⟨hKS x.property, z, hKS z.property, hxz, hne⟩⟩
    exact ⟨⟨x, hx⟩, rfl⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli.asJ
variable {E X : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E] {f : E → X} {S : Set E}
theorem q5l (M : asJ f S) :
    Nat.card (ConnectedComponents (aac f S)) = Nat.card M.Index := by
  have h := (fvD M.pieces
    (fun i ↦ (M.f9f i).isClosed) M.disjoint
    (M.cover.symm.trans M.space) M.cwY (∅ : Set E)).2
  simpa only [preimage_empty, image_empty, compl_empty, Set.disjoint_empty,
    ofPred_true, Set.ncard_univ] using h
theorem q5m (M : asJ f S)
    (h : 0 < Nat.card (ConnectedComponents (aac f S))) :
    Nonempty M.Index := by
  rw [M.q5l] at h
  exact Nat.card_pos_iff.mp h |>.1
theorem abbx (M : asJ f S) :
    Nat.card (ConnectedComponents (aac f S)) = 0 ↔ InjOn f S := by
  rw [M.q5l, ← q5n]
  constructor
  · intro h
    have hempty : IsEmpty M.Index := (Nat.card_eq_zero.mp h).resolve_right
      (fun hinf ↦ hinf.false)
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨i, _⟩ := mem_iUnion.mp (M.cover.subset (M.space.symm.subset hx))
    exact hempty.false i
  · intro h
    have hempty : IsEmpty M.Index := ⟨fun i ↦ by
      obtain ⟨x, hx⟩ := (M.cwY i).nonempty
      exact Set.notMem_empty x (h ▸ M.aDw i hx)⟩
    exact Nat.card_eq_zero.mpr (Or.inl hempty)
theorem q5o [Qb X] [T2Space X]
    (M : asJ f S) (hS : Qf S) (hf : Qe f S)
    (hzero : Nat.card (ConnectedComponents (aac f S)) = 0) :
    IsEmbedding (fun x : S ↦ f x) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hi := M.abbx.mp hzero
  exact (hf.domRestrict.isClosedEmbedding
    (fun x y h ↦ Subtype.ext (hi x.property y.property h))).isEmbedding
end PoincareMT.aY.dO.Annuli.asJ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
namespace PoincareMT.aY.dO
variable {E : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E]
theorem abjl {U : Set E} {a b : E}
    (hU : c8 ℝ U {a, b}) (hab : a ≠ b)
    {p : E → E} (hp : Qe p U) (hpU : MapsTo p U U) :
    ∃ x ∈ U, p x = x := by
  classical
  obtain ⟨alpha, _, _, _⟩ := hU.aDH hab
  let q : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 :=
    fun t => alpha.symm ⟨p (alpha t), hpU (alpha t).property⟩
  have hq : Qh q := alpha.symm.continuous.comp
    ((hp.comp_continuous (continuous_subtype_val.comp alpha.continuous)
      fun t => (alpha t).property).subtype_mk _)
  let Q : ℝ → ℝ := fun t => if ht : t ∈ Icc (0 : ℝ) 1 then q ⟨t, ht⟩ else 0
  have bwP (t : Icc (0 : ℝ) 1) : Q t = q t := by
    dsimp only [Q]
    rw [dif_pos t.property]
  have hQ : Qe Q (Icc (0 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_subtype_val.comp hq using 1
    ext t
    exact bwP t
  have hQI : MapsTo Q (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
    intro t ht
    rw [bwP ⟨t, ht⟩]
    exact (q ⟨t, ht⟩).property
  obtain ⟨t, ht, hfix⟩ := exists_mem_Icc_isFixedPt_of_mapsTo hQ zero_le_one hQI
  have hqt : q ⟨t, ht⟩ = ⟨t, ht⟩ := Subtype.ext ((bwP ⟨t, ht⟩).symm.trans hfix)
  refine ⟨alpha ⟨t, ht⟩, (alpha ⟨t, ht⟩).property, ?_⟩
  have h := congrArg (fun z => (alpha z : E)) hqt
  change (alpha (alpha.symm _) : E) = _ at h
  simpa only [alpha.apply_symm_apply] using h
theorem q51
    {U V : Set E} {a b : E} (hU : c8 ℝ U {a, b})
    (hV : c8 ℝ V {a, b}) (hab : a ≠ b)
    (hinter : U ∩ V = {a, b}) {p : E → E}
    (hp : Qe p (U ∪ V)) (ffo : MapsTo p (U ∪ V) (U ∪ V))
    (hinv : ∀ x ∈ U ∪ V, p (p x) = x)
    (hfree : ∀ x ∈ U ∪ V, p x ≠ x) (hpa : p a = b) (hpb : p b = a) :
    p '' U = V ∧ p '' V = U := by
  have kH {S T : Set E} (hS : c8 ℝ S {a, b})
      (hT : c8 ℝ T {a, b}) (hST : S ∪ T = U ∪ V)
      (abjm : S ∩ T = {a, b}) : MapsTo p S T := by
    have hSc : S ⊆ U ∪ V := subset_union_left.trans hST.subset
    have kO : Disjoint (p '' (S \ {a, b})) ({a, b} : Set E) := by
      rw [disjoint_left]
      rintro y ⟨x, hx, rfl⟩ (ha | hb)
      · have heq : x = b := (hinv x (hSc hx.1)).symm.trans ((congrArg p ha).trans hpa)
        exact hx.2 (Or.inr heq)
      · have heq : x = a := (hinv x (hSc hx.1)).symm.trans ((congrArg p hb).trans hpb)
        exact hx.2 (Or.inl heq)
    have hconn := hS.bnp.image p (hp.mono (sdiff_subset.trans hSc))
    have hcover : p '' (S \ {a, b}) ⊆ S ∪ T := by
      rintro _ ⟨x, hx, rfl⟩
      exact hST.symm.subset (ffo (hSc hx.1))
    have hchoose : p '' (S \ {a, b}) ⊆ S ∨ p '' (S \ {a, b}) ⊆ T := by
      by_cases hs : p '' (S \ {a, b}) ⊆ S
      · exact Or.inl hs
      · right
        obtain ⟨x, hx, hxs⟩ := not_subset.mp hs
        intro y hy
        by_contra hyt
        obtain ⟨z, hz, hzST⟩ := isPreconnected_closed_iff.mp hconn.isPreconnected S T
          hS.isCompact.isClosed hT.isCompact.isClosed hcover
          ⟨y, hy, (hcover hy).resolve_right hyt⟩ ⟨x, hx, (hcover hx).resolve_left hxs⟩
        exact disjoint_left.mp kO hz (abjm.subset hzST)
    have hext {Z : Set E} (hZ : c8 ℝ Z {a, b})
        (hsub : p '' (S \ {a, b}) ⊆ Z) : MapsTo p S Z := by
      intro x hx
      by_cases hm : x ∈ ({a, b} : Set E)
      · rcases hm with rfl | rfl
        · exact hpa ▸ hZ.1 (Or.inr rfl)
        · exact hpb ▸ hZ.1 (Or.inl rfl)
      · exact hsub ⟨x, ⟨hx, hm⟩, rfl⟩
    rcases hchoose with aap | abZ
    · obtain ⟨x, hx, hfix⟩ := abjl hS hab
        (hp.mono hSc) (hext hS aap)
      exact (hfree x (hSc hx) hfix).elim
    · exact hext hT abZ
  have hUV := kH hU hV rfl hinter
  have hVU := kH hV hU (union_comm V U) ((inter_comm V U).trans hinter)
  constructor
  · apply Subset.antisymm (image_subset_iff.mpr hUV)
    intro x hx
    exact ⟨p x, hVU hx, hinv x (Or.inr hx)⟩
  · apply Subset.antisymm (image_subset_iff.mpr hVU)
    intro x hx
    exact ⟨p x, hUV hx, hinv x (Or.inl hx)⟩
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
theorem anM.mUm
    [T2Space X] (M : anM e f R)
    (hf : e5 e f D2) (lU : MapsTo f D2 R)
    (afW : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2)
    (i : M.Index) (hself : M.mate i = i) :
    ∃ (a b : V2) (U V : Set V2) (alpha : I01 ≃ₜ U) (beta : I01 ≃ₜ V),
      a ≠ b ∧ c8 ℝ U {a, b} ∧ c8 ℝ V {a, b} ∧
      U ∪ V = M.pieces i ∧ U ∩ V = {a, b} ∧
      alpha.f8 ∧ beta.f8 ∧
      (alpha 0 : V2) = a ∧ (alpha 1 : V2) = b ∧
      (beta 0 : V2) = b ∧ (beta 1 : V2) = a ∧
      (∀ u : I01, ∃ hx : (alpha u : V2) ∈ aac f D2,
        (beta u : V2) = (M.ae4 ⟨alpha u, hx⟩ : V2)) ∧
      (∀ u : I01, f (alpha u) = f (beta u)) ∧
      (∀ u v : I01, f (alpha u) = f (alpha v) ↔
        u = v ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)) ∧
      f '' U = f '' M.pieces i ∧ f '' V = f '' M.pieces i := by
  classical
  obtain ⟨n, P, hPi, hP, hPs, _⟩ : ∃ (n : ℕ) (P : Polygon V2 (n + 3)),
      Function.Injective P ∧ P.vH ∧ P.boundary ℝ = M.pieces i ∧
      Disjoint (M.pieces i) Q2 := by
    rcases M.models i with hball | agL
    · exact ((M.kkH hf lU afW i hball).1 hself).elim
    · exact agL
  obtain ⟨p, hp, anH⟩ := M.dI9
  have hsub := M.aDw i
  have cV7 (x : V2) (hx : x ∈ aac f D2) :
      p x = (M.ae4 ⟨x, hx⟩ : V2) := (anH ⟨x, hx⟩).symm
  have hpM : MapsTo p (M.pieces i) (M.pieces i) := by
    intro x hx
    rw [cV7 x (hsub hx)]
    simpa only [hself] using M.bU3 i ⟨x, hsub hx⟩ hx
  have hinv (x : V2) (hx : x ∈ M.pieces i) : p (p x) = x := by
    calc
      p (p x) = p (M.ae4 ⟨x, hsub hx⟩) := congrArg p (cV7 x (hsub hx))
      _ = (M.ae4 (M.ae4 ⟨x, hsub hx⟩) : V2) := (anH _).symm
      _ = x := congrArg Subtype.val (M.gVD ⟨x, hsub hx⟩)
  have hfree (x : V2) (hx : x ∈ M.pieces i) : p x ≠ x := by
    rw [cV7 x (hsub hx)]
    exact M.dg7 ⟨x, hsub hx⟩
  obtain ⟨a, ha⟩ := (M.connected i).nonempty
  let b := p a
  have hb : b ∈ M.pieces i := hpM ha
  have hab : a ≠ b := (hfree a ha).symm
  obtain ⟨U, V, hU, hV, hUV, hinter⟩ := P.e1m hP hPi
    (hPs.symm ▸ ha) (hPs.symm ▸ hb) hab
  have hcover : U ∪ V = M.pieces i := hUV.trans hPs
  have hUG : U ⊆ aac f D2 := subset_union_left.trans (hcover.subset.trans hsub)
  have hVG : V ⊆ aac f D2 := subset_union_right.trans (hcover.subset.trans hsub)
  have hswap : p '' U = V ∧ p '' V = U := q51
    hU hV hab hinter (hp.continuousOn.mono (hcover.subset.trans hsub))
    (by simpa only [hcover] using hpM) (by simpa only [hcover] using hinv)
    (by simpa only [hcover] using hfree) rfl (hinv a ha)
  have hmem (x : aac f D2) :
      (x : V2) ∈ U ↔ (M.ae4 x : V2) ∈ V := by
    rw [← cV7 x x.property]
    constructor
    · intro hx
      exact hswap.1.subset ⟨x, hx, rfl⟩
    · intro hx
      have hpx := hswap.2.subset (mem_image_of_mem p hx)
      have hxx : p (p x) = (x : V2) := by
        calc
          p (p x) = p (M.ae4 x) := congrArg p (anH x).symm
          _ = (M.ae4 (M.ae4 x) : V2) := (anH _).symm
          _ = x := congrArg Subtype.val (M.gVD x)
      exact hxx ▸ hpx
  let d := M.ae4.aqz hUG hVG hmem
  have htri := hU
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := htri
  have hd : d.f8 := M.dI9.aqz hUG hVG hmem K hK hKs
  obtain ⟨alpha, aal, ha0, ha1⟩ := hU.aDH hab
  change (alpha (0 : I01) : V2) = a at ha0
  change (alpha (1 : I01) : V2) = b at ha1
  let beta := alpha.trans d
  have aam : beta.f8 := aal.trans hd
  have ehZ (u : I01) : (beta u : V2) = p (alpha u) :=
    (cV7 (alpha u) (hUG (alpha u).property)).symm
  have hb0 : (beta 0 : V2) = b := by rw [ehZ, ha0]
  have hb1 : (beta 1 : V2) = a := by rw [ehZ, ha1]; exact hinv a ha
  have caH (u : I01) : f (alpha u) = f (beta u) :=
    (M.cMq ⟨alpha u, hUG (alpha u).property⟩).symm
  have j6 : f (alpha (0 : I01)) = f (alpha (1 : I01)) := by
    rw [caH, hb0, ha1]
  have abD (u v : I01) : f (alpha u) = f (alpha v) ↔
      u = v ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
    constructor
    · intro huv
      by_cases heq : (alpha u : V2) = (alpha v : V2)
      · exact Or.inl (alpha.injective (Subtype.ext heq))
      · have hvp := M.dub ⟨alpha u, hUG (alpha u).property⟩ (alpha v)
          (hUG (alpha v).property).1 huv heq
        have hvV : (alpha v : V2) ∈ V := hvp ▸ (hmem ⟨alpha u,
          hUG (alpha u).property⟩).mp (alpha u).property
        rcases hinter.subset ⟨(alpha v).property, hvV⟩ with hv0 | hv1
        · have hv : v = 0 := alpha.injective (Subtype.ext (hv0.trans ha0.symm))
          have hu : u = 1 := by
            have h := congrArg p hvp
            rw [← cV7 (alpha u) (hUG (alpha u).property),
              hinv _ (hcover.subset (Or.inl (alpha u).property)), hv0] at h
            exact alpha.injective (Subtype.ext (h.symm.trans ha1.symm))
          exact Or.inr (Or.inr ⟨hu, hv⟩)
        · have hv : v = 1 := alpha.injective (Subtype.ext (hv1.trans ha1.symm))
          have hu : u = 0 := by
            have h := congrArg p hvp
            rw [← cV7 (alpha u) (hUG (alpha u).property),
              hinv _ (hcover.subset (Or.inl (alpha u).property)), hv1] at h
            have h' : a = (alpha u : V2) := (hinv a ha).symm.trans h
            exact alpha.injective (Subtype.ext (h'.symm.trans ha0.symm))
          exact Or.inr (Or.inl ⟨hu, hv⟩)
    · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · exact j6
      · exact j6.symm
  have aar : f '' U = f '' V := by
    rw [← hswap.1, image_image]
    apply image_congr
    intro x hx
    rw [cV7 x (hUG hx)]
    exact (M.cMq ⟨x, hUG hx⟩).symm
  refine ⟨a, b, U, V, alpha, beta, hab, hU, hV, hcover, hinter, aal, aam,
    ha0, ha1, hb0, hb1, fun u => ⟨hUG (alpha u).property, rfl⟩, caH, abD, ?_, ?_⟩
  · rw [← hcover, image_union, ← aar, union_self]
  · rw [← hcover, image_union, aar, union_self]
end PoincareMT.aY.dO
end
section
open Set Geometry wZ Topology
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "A2" => m9 8 1
local notation "I" => Icc (0 : ℝ) 1
theorem mSI
    {R B S₀ S₁ Q A₀ A₁ : Set V3}
    (hR : Qf R)
    (he : j3 (fun _ : Unit ↦ (Homeomorph.refl V3).toOpenPartialHomeomorph) R)
    (hB : c8 P2 B S₀) (hBR : B ⊆ R)
    (a₀ : A2 ≃ₜ A₀) (a₁ : A2 ≃ₜ A₁)
    (ha₀ : a₀.f8) (ha₁ : a₁.f8)
    (hA₀ : A₀ ⊆ frontier R) (hA₁ : A₁ ⊆ frontier R)
    (ehv : bNA a₀ 1 = S₀)
    (ehw : bNA a₁ 1 = S₁)
    (ehx : bNA a₀ (-1) = Q)
    (ehy : bNA a₁ (-1) = Q) :
    ∃ bpq : Set V3, c8 P2 bpq S₁ ∧
      bpq ⊆ R ∧ bpq ∩ frontier R = S₁ := by
  have dg8 : R.Nonempty :=
    hB.bnp.nonempty.mono (sdiff_subset.trans hBR)
  obtain ⟨s, L, HB, c, D, H, _hL, hHB, hc, hci, hcR, hbase, cW,
    hH, blO, eVv, aSe⟩ := aa76 hR dg8 he
  let E := s → ℝ × V3
  obtain ⟨U₀, u₀, hU₀, hu₀, dY0⟩ := q3c HB hHB a₀ ha₀ hA₀
  obtain ⟨U₁, u₁, hU₁, hu₁, ehL⟩ := q3c HB hHB a₁ ha₁ hA₁
  have ehM (p : A2) : (u₀ p : E) ∈ L.space := hU₀ (u₀ p).property
  have ehN (p : A2) : (u₁ p : E) ∈ L.space := hU₁ (u₁ p).property
  obtain ⟨T₀, b₀, hb₀, cMs⟩ := kiG hc hci hU₀ u₀ hu₀ true
  obtain ⟨T₁, b₁, hb₁, dIU⟩ := kiG hc hci hU₁ u₁ hu₁ false
  obtain ⟨f, hf, aeh⟩ := hH
  have hfi : InjOn f R := by
    intro x hx y hy hxy
    have hh : H ⟨x, hx⟩ = H ⟨y, hy⟩ := Subtype.ext
      ((aeh ⟨x, hx⟩).trans (hxy.trans (aeh ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (H.injective hh)
  let B₀ := f '' B
  let S' := f '' S₀
  let Q' := bNA b₀ (-1)
  have hB₀ : c8 P2 B₀ S' := hB.aqT hf hBR hfi
  have eC9 : B₀ ⊆ D := by
    rintro z ⟨x, hx, rfl⟩
    rw [← aeh ⟨x, hBR hx⟩]
    exact (H ⟨x, hBR hx⟩).property
  have kF (p : A2) : c ((u₀ p : E), (1 / 2 : ℝ)) = f (a₀ p) := by
    rw [dY0]
    rw [← eVv (HB.symm ⟨a₀ p, hA₀ (a₀ p).property⟩), aeh]
    simp only [HB.apply_symm_apply]
  have hzero (p : A2) : c ((u₁ p : E), 0) = a₁ p := by
    rw [ehL, hbase, HB.apply_symm_apply]
  have f85 : bNA b₀ 1 = S' := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      change depth 8 (p : P2) = 1 at hp
      refine ⟨a₀ p, ehv.subset ⟨p, hp, rfl⟩, ?_⟩
      change f (a₀ p) = (b₀ p : V3)
      rw [cMs]
      have hh : buu true p = (1 / 2 : ℝ) := by
        simp only [buu, if_true, hp]
        norm_num
      rw [hh, kF]
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨p, hp, hpx⟩ := ehv.symm.subset hx
      change depth 8 (p : P2) = 1 at hp
      refine ⟨p, hp, ?_⟩
      change (b₀ p : V3) = f x
      change (a₀ p : V3) = x at hpx
      rw [cMs]
      have hh : buu true p = (1 / 2 : ℝ) := by
        simp only [buu, if_true, hp]
        norm_num
      rw [hh, kF, hpx]
  have f86 : bNA b₁ 1 = S₁ := by
    have hv (p : A2) (hp : depth 8 (p : P2) = 1) : (b₁ p : V3) = a₁ p := by
      rw [dIU]
      have hh : buu false p = 0 := by
        simp only [buu, Bool.false_eq_true, if_false, hp]
        norm_num
      rw [hh, hzero]
    rw [← ehw]
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, (hv p hp).symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, hv p hp⟩
  have iSg : bNA b₁ (-1) = Q' := by
    have ae5 (p q : A2) (hp : depth 8 (p : P2) = -1)
        (hq : depth 8 (q : P2) = -1) (hpq : (a₀ p : V3) = a₁ q) :
        (b₀ p : V3) = b₁ q := by
      rw [cMs, dIU]
      apply (kiH hci
        (fun p ↦ (u₀ p : E)) (fun q ↦ (u₁ q : E)) ehM ehN p q).mpr
      refine ⟨?_, hp, hq⟩
      rw [dY0, ehL]
      exact congrArg (fun z : frontier R ↦ (HB.symm z : E)) (Subtype.ext hpq)
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hqQ : (a₁ q : V3) ∈ Q := ehy.subset ⟨q, hq, rfl⟩
      obtain ⟨p, hp, hpq⟩ := ehx.symm.subset hqQ
      exact ⟨p, hp, ae5 p q hp hq hpq⟩
    · rintro ⟨p, hp, rfl⟩
      have hpQ : (a₀ p : V3) ∈ Q := ehx.subset ⟨p, hp, rfl⟩
      obtain ⟨q, hq, hqp⟩ := ehy.symm.subset hpQ
      exact ⟨q, hq, (ae5 p q hp hq hqp.symm).symm⟩
  have mSL : B₀ ∩ T₀ = S' := by
    apply Subset.antisymm
    · rintro z ⟨hzB, hzT⟩
      obtain ⟨p, hp⟩ := b₀.surjective ⟨z, hzT⟩
      have hv : (b₀ p : V3) = z := congrArg Subtype.val hp
      have hzD : (b₀ p : V3) ∈ D := hv.symm ▸ eC9 hzB
      rw [cMs] at hzD
      have crD := (kiI aSe
        (fun p ↦ (u₀ p : E)) ehM p).1.mp hzD
      exact f85.subset ⟨p, crD, hv⟩
    · intro z hz
      exact ⟨hB₀.1 hz, dYX b₀ 1 (f85.symm.subset hz)⟩
  have mSM (z : V3) (hz : z ∈ T₁) : z ∉ D := by
    obtain ⟨p, hp⟩ := b₁.surjective ⟨z, hz⟩
    have hv : (b₁ p : V3) = z := congrArg Subtype.val hp
    rw [← hv, dIU]
    exact (kiI aSe
      (fun p ↦ (u₁ p : E)) ehN p).2
  have iSh : T₀ ∩ T₁ = Q' := by
    apply Subset.antisymm
    · rintro z ⟨hz₀, hz₁⟩
      obtain ⟨p, hp⟩ := b₀.surjective ⟨z, hz₀⟩
      obtain ⟨q, hq⟩ := b₁.surjective ⟨z, hz₁⟩
      have hpz : (b₀ p : V3) = z := congrArg Subtype.val hp
      have hqz : (b₁ q : V3) = z := congrArg Subtype.val hq
      have hpq := hpz.trans hqz.symm
      rw [cMs, dIU] at hpq
      have rP := (kiH hci
        (fun p ↦ (u₀ p : E)) (fun q ↦ (u₁ q : E)) ehM ehN p q).mp hpq
      exact ⟨p, rP.2.1, hpz⟩
    · intro z hz
      exact ⟨dYX b₀ (-1) hz,
        dYX b₁ (-1) (iSg.symm.subset hz)⟩
  have mSN : c8 P2 (B₀ ∪ T₀) Q' := by
    apply kgd hB₀ mSL
      (by norm_num) (by norm_num) b₀ hb₀ ?_ (dYX b₀ (-1)) ?_
    · intro p
      rw [← f85]
      exact (fvm b₀ 1 p).symm
    · intro p
      exact (fvm b₀ (-1) p).symm
  have mSO : (B₀ ∪ T₀) ∩ T₁ = Q' := by
    apply Subset.antisymm
    · rintro z ⟨hzB | hzT, hz₁⟩
      · exact (mSM z hz₁ (eC9 hzB)).elim
      · exact iSh.subset ⟨hzT, hz₁⟩
    · intro z hz
      have hh := iSh.symm.subset hz
      exact ⟨Or.inr hh.1, hh.2⟩
  have hball : c8 P2 ((B₀ ∪ T₀) ∪ T₁) S₁ := by
    apply q3n mSN mSO
      (by norm_num) (by norm_num) b₁ hb₁ ?_
      (f86 ▸ dYX b₁ 1) ?_
    · intro p
      rw [← iSg]
      exact (fvm b₁ (-1) p).symm
    · intro p
      rw [← f86]
      exact (fvm b₁ 1 p).symm
  have mSP : T₀ ⊆ R := by
    intro z hz
    obtain ⟨p, hp⟩ := b₀.surjective ⟨z, hz⟩
    have hv : (b₀ p : V3) = z := congrArg Subtype.val hp
    rw [← hv, cMs]
    exact hcR ⟨ehM p, (dIV true p).1⟩
  have mSQ : T₁ ⊆ R := by
    intro z hz
    obtain ⟨p, hp⟩ := b₁.surjective ⟨z, hz⟩
    have hv : (b₁ p : V3) = z := congrArg Subtype.val hp
    rw [← hv, dIU]
    exact hcR ⟨ehN p, (dIV false p).1⟩
  refine ⟨(B₀ ∪ T₀) ∪ T₁, hball, ?_, ?_⟩
  · exact union_subset (union_subset (eC9.trans (blO.trans interior_subset)) mSP) mSQ
  · apply Subset.antisymm
    · rintro z ⟨(hzB | hz₀) | hz₁, avH⟩
      · exact ((mem_interior_iff_notMem_frontier
          (interior_subset (blO (eC9 hzB)))).mp (blO (eC9 hzB)) avH).elim
      · obtain ⟨p, hp⟩ := b₀.surjective ⟨z, hz₀⟩
        have hv : (b₀ p : V3) = z := congrArg Subtype.val hp
        rw [← hv, cMs] at avH
        exact ((q3q cW
          (fun p ↦ (u₀ p : E)) ehM p).1 avH).elim
      · obtain ⟨p, hp⟩ := b₁.surjective ⟨z, hz₁⟩
        have hv : (b₁ p : V3) = z := congrArg Subtype.val hp
        rw [← hv, dIU] at avH
        have crD := (q3q cW
          (fun p ↦ (u₁ p : E)) ehN p).2.mp avH
        exact f86.subset ⟨p, crD, hv⟩
    · intro z hz
      refine ⟨hball.1 hz, ?_⟩
      exact hA₁ (dYX a₁ 1 (ehw.symm.subset hz))
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
theorem aa3D
    {M ι : Type*} [Qb M] [T2Space M]
    {e : ι → Qa M V3} {R wS : Set M}
    (he : PoincareMT.aY.j3 e R) (hF : wS ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' wS))
    (f : C(D2, R)) (gamma : C(Q2, wS))
    (hpair : ∀ x : Q2,
      (f ⟨x, sphere_subset_closedBall x.property⟩ : M) = (gamma x : M))
    (J : Subgroup (Qi wS (gamma ajf)))
    (abY : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (acZ.map gamma.continuous)) ∉ J) :
    ∃ (g : V2 → M) (S : SimplicialComplex ℝ V2) (r : M → ℝ) (C : Set M)
      (s0 st : Stage e S g r C), S.space = D2 ∧
      IsOpenEmbedding s0.projection ∧ Reaches s0 st ∧
      Nonempty (aSq st R wS (gamma ajf) J) := by
  obtain ⟨g, rim, hg, hgR, hgr, eta, hout⟩ :=
    q0w he wS hF hopen f gamma hpair J abY
  obtain ⟨S, r, C, s0, st, hS, hs0, hreach, j, aWJ, q, hj, hji, hjR, blP,
    cLj, iPS⟩ := aa3A he hF hg hgR rim hgr
      (eta.evalAt ajf) J hout
  exact ⟨g, S, r, C, s0, st, hS, hs0, hreach,
    ⟨{ map := j
       rim := aWJ
       afd := hj
       embedding := hji
       inside := hjR
       brW := blP
       bYU := cLj
       aFh := q
       outside := iPS }⟩⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
variable {M ι : Type*} [Qb M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
set_option maxHeartbeats 800000 in
theorem Step.abmb
    {s t : Stage e S f r C} (step : Step s t)
    {K : SimplicialComplex ℝ V2} (hK : K.faces.Finite)
    (Rim : SimplicialComplex ℝ V2) (bgg : Rim.space = Metric.sphere (0 : V2) 1)
    {n : ℕ} (order : Fin n → K.faces) (horder : Function.Bijective order)
    (aeP : ∀ i k, (order k).val ⊂ (order i).val → k < i)
    (P : ℕ → SimplicialComplex ℝ V2)
    (hP : ∀ k, P k ≤ K ∧
      (P k).faces = {a | ∃ i : Fin n, i.val < k ∧ (order i).val = a})
    (hsucc : ∀ i : Fin n, (P (i.val + 1)).space = (P i.val).space ∪
      convexHull ℝ ((order i).val : Set V2))
    (boundary : Fin n → Bool)
    (fq : ∀ i, boundary i = true ↔ (order i).val ∈ Rim.faces)
    (Q : Fin n → Qa t.Carrier V3)
    (B : Fin n → Qa s.Carrier V3)
    (J : Fin n → SimplicialComplex ℝ V3)
    (hQ : ∀ i k, (t.charts k).symm.trans (Q i) ∈ jz V3)
    (hB : ∀ i k, (s.charts k).symm.trans (B i) ∈ jz V3)
    (hval : ∀ i z, Q i z = B i (step.projection (step.inclusion z)))
    (hmaps : ∀ i, MapsTo (step.projection ∘ step.inclusion) (Q i).source (B i).source)
    (U : K.faces → Set t.Carrier) (hUQ : ∀ i, U (order i) ⊆ (Q i).source)
    {R wS : Set M} (states : ℕ → e2h t K U R wS)
    (motions : ∀ i : Fin n,
      bBs step K (P i.val) (P (i.val + 1)) (states i.val).map
        (Q i) (B i) (J i) U R wS (boundary i))
    (bW0 : ∀ i : Fin n,
      (states (i.val + 1)).map = (motions i).ambient 1 ∘ (states i.val).map)
    (aBd : ∀ i k, i ≤ k → k ≤ n →
      EqOn (states k).map (states i).map (P i).space)
    (hcell : ∀ a : K.faces, InjOn ((step.projection ∘ step.inclusion) ∘ (states n).map)
      (convexHull ℝ (a.val : Set V2)))
    {x y : V2} (hx : x ∈ K.space) (hy : y ∈ K.space) (hne : x ≠ y)
    (hxy : step.projection (step.inclusion ((states n).map x)) =
      step.projection (step.inclusion ((states n).map y)))
    (hoff : ∀ a ∈ K.faces, a.card ≤ 2 →
      x ∉ convexHull ℝ (a : Set V2) ∧ y ∉ convexHull ℝ (a : Set V2)) :
    ∃ (i k : Fin n) (x' y' : V2) (H : Qa V3 C3),
      k < i ∧ ((x' = x ∧ y' = y) ∨ (x' = y ∧ y' = x)) ∧
      x' ∈ intrinsicInterior ℝ (convexHull ℝ ((order i).val : Set V2)) ∧
      y' ∈ intrinsicInterior ℝ (convexHull ℝ ((order k).val : Set V2)) ∧
      (order i).val.card = 3 ∧ (order k).val.card = 3 ∧ boundary i = false ∧
      (states n).map x' ∈ (Q i).source ∧
      step.projection (step.inclusion ((states n).map y')) ∈ (B i).source ∧
      Q i ((states n).map x') = B i (step.projection (step.inclusion ((states n).map y'))) ∧
      Q i ((states n).map x') ∈ H.source ∧ H.source ⊆ (B i).target ∧
      H (Q i ((states n).map x')) = 0 ∧
      k7 H H.source ∧
      k7 H.symm H.target ∧
      (∀ z ∈ H.source,
        z ∈ B i '' (((step.projection ∘ step.inclusion) ∘ (states n).map) ''
          convexHull ℝ ((order i).val : Set V2) ∩ (B i).source) ↔ (H z).2 = 0) ∧
      ∀ z ∈ H.source,
        z ∈ B i '' (((step.projection ∘ step.inclusion) ∘ (states n).map) ''
          convexHull ℝ ((order k).val : Set V2) ∩ (B i).source) ↔ (H z).1.1 = 0 := by
  classical
  obtain ⟨i, k, x', y', hki, hswap, aGG, bzl, ajL, dFk, hpair⟩ :=
    SimplicialComplex.gTF hK order horder aeP P
      (fun l => (hP l).2) hcell hx hy hne hxy
  have hcard (a : Finset V2) (ha : a ∈ K.faces) : a.card ≤ 3 := by
    have h := (K.indep ha).card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    simpa only [Fintype.card_coe, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin] using h
  have abo {z : V2} (hz : z = x ∨ z = y) {a : Finset V2}
      (ha : a ∈ K.faces) (hza : z ∈ convexHull ℝ (a : Set V2)) : a.card = 3 := by
    have hu := hcard a ha
    have hn : ¬ a.card ≤ 2 := by
      intro cQ
      rcases hz with rfl | rfl
      · exact (hoff a ha cQ).1 hza
      · exact (hoff a ha cQ).2 hza
    omega
  have hi3 := abo (hswap.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
    (order i).property (intrinsicInterior_subset aGG)
  have hk3 := abo (hswap.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2))
    (order k).property (intrinsicInterior_subset bzl)
  have hfalse : boundary i = false := by
    cases hbi : boundary i with
    | false => rfl
    | true =>
      have hint : interior Rim.space = ∅ := by rw [bgg, interior_sphere']
      have hbound := Rim.fsQ hint ((fq i).mp hbi)
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hbound
      omega
  let motion := motions i
  let old : (P i.val).faces := ⟨(order k).val, dFk⟩
  let jf := (states n).map
  let jp := (states i.val).map
  let lower : V2 → s.Carrier := (step.projection ∘ step.inclusion) ∘ jf
  let p := Q i (jf x')
  have hinj : InjOn jp K.space := by
    intro z hz w hw he
    have hzw : (⟨z, hz⟩ : K.space) = ⟨w, hw⟩ :=
      (states i.val).embedding.injective he
    exact congrArg Subtype.val hzw
  have hold := aBd i.val n i.isLt.le le_rfl
  have hnext : EqOn jf (motion.ambient 1 ∘ jp) (P (i.val + 1)).space := by
    intro z hz
    exact (aBd (i.val + 1) n (by omega) le_rfl hz).trans
      (congrFun (bW0 i) z)
  have hjQ : MapsTo jp (convexHull ℝ ((order i).val : Set V2)) (Q i).source :=
    fun z hz => hUQ i ((states i.val).retained (order i) hz)
  obtain ⟨A, qA, qB, a, b, hA, _hAfaces, hAs, hqA, kk7, hqB, mYI,
    ha, hb, agh, hpa, hpb, _hqAx, _hqBy, _hqAint, _hqBint, hjoin,
    hcases, abnM, abnN⟩ :=
    motion.abmx hK (hP i.val).1 (hP (i.val + 1)).1
      (order i).property hi3 (hsucc i) (states i.val).bnz hinj
      (states n).bnz (hQ i) hjQ (hB i) (hval i) (hmaps i) hfalse
      hold hnext old hk3 (hcell (order k)) aGG ajL bzl hpair
  obtain ⟨hxQ, hyB, _hcommon, _hpC, _hpA, aSL, _hpL⟩ :=
    motion.iUG (hP i.val).1 (order i).property (hsucc i)
      hinj hjQ (hval i) (hmaps i) hold hnext old (intrinsicInterior_subset aGG)
      ajL (intrinsicInterior_subset bzl) hpair
  have aMk : p ∈ interior motion.support.space := by
    have aPb : x' ∈ (P (i.val + 1)).space :=
      (hsucc i).symm.subset (Or.inr (intrinsicInterior_subset aGG))
    have hc := motion.ehh x' aPb ajL
    have he := motion.c48 hnext aPb
      (hjQ (intrinsicInterior_subset aGG)) (interior_subset hc)
    have himage := ((motion.coordinates.map 1).image_interior motion.support.space).trans
      (congrArg interior (motion.coordinates.carrier 1))
    change Q i (jf x') ∈ interior motion.support.space
    rw [he]
    exact himage.subset (mem_image_of_mem (motion.coordinates.map 1) hc)
  let O := interior motion.support.space ∩ motion.bQZ.spaceᶜ
  have hO : IsOpen O := isOpen_interior.inter
    (motion.bQZ.adC motion.f9N).isClosed.isOpen_compl
  have hpO : p ∈ O := ⟨aMk, aSL⟩
  have aUl (u : Finset V3) (hu : u ∈ A.faces) : u.card ≤ 3 := by
    obtain ⟨T, hT, hTs, hTa⟩ := hqA
    have hTi : InjOn qA T.space := kk7.mono hTs.subset
    exact A.dta T hT hu
      ((A.convexHull_subset_space hu).trans hTs.symm.subset) (fun c hc => by
        simpa [Module.finrank_prod] using hTa.cwR hTi hc)
  have a34 (u : Finset V3) (hu : u ∈ (motion.targets old).faces) : u.card ≤ 3 :=
    (motion.eDw old u hu).trans_eq hk3
  have hmax {L : SimplicialComplex ℝ V3} {a : Finset V3}
      (hbound : ∀ c ∈ L.faces, c.card ≤ 3) (ha3 : a.card = 3) :
      ∀ c ∈ L.faces, a ⊆ c → c = a := by
    intro c hc hac
    exact (Finset.eq_of_subset_of_card_le hac (by have h := hbound c hc; omega)).symm
  have u6 (L N : SimplicialComplex ℝ V3) (hN : N.faces.Finite)
      {a b : Finset V3} (ha : a ∈ L.faces) (hb : b ∈ N.faces)
      (ha2 : a.card = 2) (hb3 : b.card = 3)
      (hbmax : ∀ c ∈ N.faces, b ⊆ c → c = b)
      (hpa : p ∈ intrinsicInterior ℝ (convexHull ℝ (a : Set V3)))
      (hpb : p ∈ intrinsicInterior ℝ (convexHull ℝ (b : Set V3)))
      (hjoin : affineSpan ℝ ((a : Set V3) ∪ (b : Set V3)) = ⊤)
      (k9 : ∃ u v : Finset V3, u ∈ L.faces ∧ v ∈ L.faces ∧
        u.card = 3 ∧ v.card = 3 ∧ a ⊆ u ∧ a ⊆ v ∧ u ≠ v ∧
        (∀ z ∈ L.faces, a ⊆ z → z ⊆ u ∨ z ⊆ v) ∧
        ∃ W : Set V3, IsOpen W ∧ p ∈ W ∧
          ∀ x ∈ W, x ∈ L.space ↔
            x ∈ convexHull ℝ (u : Set V3) ∪ convexHull ℝ (v : Set V3)) :
      ∃ H : Qa V3 C3,
        p ∈ H.source ∧ H.source ⊆ O ∧ H p = 0 ∧
        k7 H H.source ∧
        k7 H.symm H.target ∧
        (∀ z ∈ H.source, z ∈ L.space ↔ (H z).1.1 = 0) ∧
        ∀ z ∈ H.source, z ∈ N.space ↔ (H z).2 = 0 := by
    obtain ⟨c, d, hc, hd, hc3, hd3, hac, had, hcd, _hexhaust, W, hW, hpW, hLW⟩ := k9
    obtain ⟨V, hV, hpV, hNV⟩ := N.eZ0 hN hb hbmax hpb
    obtain ⟨ell, hell, adH⟩ :=
      (affineSpan ℝ (b : Set V3)).mOk
        (by rw [N.bzb hb hb3]; simp)
        (convexHull_subset_affineSpan (s := (b : Set V3)) (intrinsicInterior_subset hpb))
    let height : V3 → ℝ := fun z => ell (z - p)
    have g86 : ∃ z ∈ a, height z ≠ 0 := by
      by_contra hn
      have hzero : ∀ z ∈ a, height z = 0 := by
        intro z hz
        exact not_not.mp (fun he => hn ⟨z, hz, he⟩)
      have hle : affineSpan ℝ ((a : Set V3) ∪ (b : Set V3)) ≤
          affineSpan ℝ (b : Set V3) := affineSpan_le.mpr (union_subset
        (fun z hz => (adH z).mpr (hzero z hz)) (subset_affineSpan ℝ _))
      rw [hjoin] at hle
      have htop : affineSpan ℝ (b : Set V3) = ⊤ := top_le_iff.mp hle
      have hrank := N.bzb hb hb3
      rw [htop, AffineSubspace.direction_top, finrank_top] at hrank
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrank
      omega
    have bj3 : ∃ u v : V3, u ≠ v ∧ a = {u, v} ∧
        height u < 0 ∧ 0 < height v ∧ p ∈ segment ℝ u v := by
      obtain ⟨u, v, huv, dZC⟩ := Finset.card_eq_two.mp ha2
      obtain ⟨w, hw, hsum, hvalue⟩ :=
        (L.indep ha).e0Y hpa
      have hwu := hw u (dZC.symm ▸ Finset.mem_insert_self _ _)
      have hwv := hw v (dZC.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hsum' : w u + w v = 1 := by simpa only [dZC, Finset.sum_pair huv] using hsum
      have z8 : w u * ell u + w v * ell v = ell p := by
        simpa only [dZC, Finset.sum_pair huv, map_add, map_smul, smul_eq_mul] using
          congrArg ell hvalue
      have bqz : w u * height u + w v * height v = 0 := by
        dsimp only [height]
        simp only [map_sub]
        calc
          w u * (ell u - ell p) + w v * (ell v - ell p) =
              (w u * ell u + w v * ell v) - (w u + w v) * ell p := by ring
          _ = 0 := by rw [z8, hsum', one_mul, sub_self]
      have hn : height u ≠ 0 ∨ height v ≠ 0 := by
        obtain ⟨z, hz, hzero⟩ := g86
        simp only [dZC, Finset.mem_insert, Finset.mem_singleton] at hz
        exact hz.elim (fun he => Or.inl (he ▸ hzero)) (fun he => Or.inr (he ▸ hzero))
      have b7h : p ∈ segment ℝ u v := by
        simpa only [dZC, Finset.coe_pair, convexHull_pair] using intrinsicInterior_subset hpa
      by_cases hu : height u < 0
      · have hv : 0 < height v := by
          by_contra h
          have h0 := mul_nonpos_of_nonneg_of_nonpos hwv.le (le_of_not_gt h)
          have h1 := mul_neg_of_pos_of_neg hwu hu
          linarith
        exact ⟨u, v, huv, dZC, hu, hv, b7h⟩
      · have hv : height v < 0 := by
          by_contra h
          have hu0 : 0 ≤ height u := le_of_not_gt hu
          have hv0 : 0 ≤ height v := le_of_not_gt h
          rcases hn with hn | hn
          · have h1 := mul_pos hwu (lt_of_le_of_ne hu0 (Ne.symm hn))
            have h0 := mul_nonneg hwv.le hv0
            linarith
          · have h1 := mul_pos hwv (lt_of_le_of_ne hv0 (Ne.symm hn))
            have h0 := mul_nonneg hwu.le hu0
            linarith
        have hu' : 0 < height u := by
          by_contra h
          have h0 := mul_nonpos_of_nonneg_of_nonpos hwu.le (le_of_not_gt h)
          have h1 := mul_neg_of_pos_of_neg hwv hv
          linarith
        exact ⟨v, u, huv.symm, dZC.trans (Finset.pair_comm _ _), hv, hu',
          (segment_symm ℝ u v) ▸ b7h⟩
    obtain ⟨u, v, _huv, dZC, hu, hv, b7h⟩ := bj3
    have o8 : height v - height u ≠ 0 := (sub_pos.mpr (hu.trans hv)).ne'
    have rbr : ell v - ell u = height v - height u := by
      dsimp only [height]
      simp only [map_sub]
      ring
    let axis : V3 := (height v - height u)⁻¹ • (v - u)
    have rbs : ell axis = 1 := by
      rw [show axis = (height v - height u)⁻¹ • (v - u) from rfl]
      rw [map_smul, map_sub, rbr]
      exact inv_mul_cancel₀ o8
    have hker : Module.finrank ℝ ell.ker = 2 := by
      have h := Module.Dual.finrank_ker_add_one_of_ne_zero hell
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
      omega
    let coords : C2 ≃ₗ[ℝ] ell.ker := LinearEquiv.ofFinrankEq _ _ (by
      simp [Module.finrank_prod, hker])
    let linear : C3 →ₗ[ℝ] V3 :=
      (ell.ker.subtype.comp coords.toLinearMap).comp (LinearMap.fst ℝ C2 ℝ) +
        (LinearMap.snd ℝ C2 ℝ).smulRight axis
    have aj7 (z : C3) : linear z = (coords z.1 : V3) + z.2 • axis := rfl
    have ju (z : C3) : ell (linear z) = z.2 := by
      have he0 : ell (coords z.1 : V3) = 0 := (coords z.1).property
      rw [aj7, map_add, map_smul, he0, rbs]
      simp
    have hli : Function.Injective linear := by
      intro z w he
      have hlast : z.2 = w.2 := (ju z).symm.trans ((congrArg ell he).trans (ju w))
      have fO : (coords z.1 : V3) = coords w.1 := by
        have hsum : (coords z.1 : V3) + w.2 • axis = (coords w.1 : V3) + w.2 • axis := by
          simpa only [aj7, hlast] using he
        exact add_right_cancel hsum
      exact Prod.ext (coords.injective (Subtype.ext fO)) hlast
    have hls : Function.Surjective linear := by
      intro z
      let w : ell.ker := ⟨z - ell z • axis, by
        change ell (z - ell z • axis) = 0
        rw [map_sub, map_smul, rbs]
        simp⟩
      refine ⟨(coords.symm w, ell z), ?_⟩
      rw [aj7, coords.apply_symm_apply]
      change z - ell z • axis + ell z • axis = z
      abel
    let equiv := (LinearEquiv.ofBijective linear ⟨hli, hls⟩).toContinuousLinearEquiv
    let F := equiv.toLinearEquiv.toAffineEquiv.toContinuousAffineEquiv.trans
      (ContinuousAffineEquiv.constVAdd ℝ V3 p)
    have hF (z : C3) : F z = linear z + p := add_comm _ _
    have avB : F 0 = p := by rw [hF, map_zero, zero_add]
    have bph (z : C3) : height (F z) = z.2 := by
      change ell (F z - p) = z.2
      rw [hF, add_sub_cancel_right, ju]
    obtain ⟨t₀, _ht₀, rbt⟩ := (segment_eq_image_lineMap ℝ u v).subset b7h
    have bGc : u + t₀ • (v - u) = p := by
      rw [AffineMap.lineMap_apply_module] at rbt
      calc
        u + t₀ • (v - u) = (1 - t₀) • u + t₀ • v := by module
        _ = p := rbt
    have dB4 : t₀ * (height v - height u) = -height u := by
      have h := congrArg ell bGc
      rw [map_add, map_smul, map_sub, rbr] at h
      change ell u + t₀ * (height v - height u) = ell p at h
      have oWZ : height u = ell u - ell p := map_sub ell u p
      linarith
    have eAK : t₀ = -height u * (height v - height u)⁻¹ := by
      rw [← div_eq_mul_inv]
      exact (eq_div_iff o8).mpr dB4
    have gVX (z : ℝ) : F ((0, 0), z) = z • axis + p := by
      rw [hF, aj7]
      change (coords (0 : C2) : V3) + z • axis + p = z • axis + p
      rw [map_zero]
      change (0 : V3) + z • axis + p = z • axis + p
      rw [zero_add]
    have rbu : F ((0, 0), height u) = u := by
      rw [gVX, ← bGc, eAK]
      dsimp only [axis]
      module
    have hFv0 : F ((0, 0), height v) = v := by
      calc
        F ((0, 0), height v) = F ((0, 0), height u) + (height v - height u) • axis := by
          rw [gVX, gVX]
          module
        _ = u + (v - u) := by
          rw [rbu]
          dsimp only [axis]
          rw [smul_smul, mul_inv_cancel₀ o8, one_smul]
        _ = v := by abel
    have hFu : F.symm u = ((0, 0), height u) :=
      (congrArg F.symm rbu).symm.trans (F.symm_apply_apply _)
    have hFv : F.symm v = ((0, 0), height v) :=
      (congrArg F.symm hFv0).symm.trans (F.symm_apply_apply _)
    obtain ⟨w, hwa, hwc⟩ := Finset.exists_eq_insert_iff.mpr ⟨hac, by omega⟩
    obtain ⟨z, hza, hzd⟩ := Finset.exists_eq_insert_iff.mpr ⟨had, by omega⟩
    have mJ (t₀ : ℝ) : F ((0, 0), t₀) ∈ affineSpan ℝ (a : Set V3) := by
      rw [dZC, Finset.coe_pair]
      apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
      refine ⟨(t₀ - height u) / (height v - height u), ?_⟩
      apply F.symm.injective
      have w8 : F.symm (AffineMap.lineMap u v ((t₀ - height u) / (height v - height u))) =
          AffineMap.lineMap (F.symm u) (F.symm v) ((t₀ - height u) / (height v - height u)) :=
        F.symm.toAffineEquiv.apply_lineMap _ _ _
      rw [w8, hFu, hFv, F.symm_apply_apply]
      ext <;> simp only [AffineMap.lineMap_apply_module, Prod.smul_fst,
        Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul, mul_zero, add_zero]
      field_simp [o8]
      ring
    have hnonzero {c : Finset V3} (hc : c ∈ L.faces) {w : V3}
        (hwa : w ∉ a) (hwc : insert w a = c) : (F.symm w).1 ≠ 0 := by
      intro hw
      have efu : w ∈ affineSpan ℝ (a : Set V3) := by
        have he : F ((0, 0), (F.symm w).2) = w := by
          change F ((0 : C2), (F.symm w).2) = w
          rw [← hw]
          exact F.apply_symm_apply w
        exact he ▸ mJ (F.symm w).2
      have hwc' : w ∈ c := hwc ▸ Finset.mem_insert_self w a
      have cAX : a ⊆ c := hwc ▸ Finset.subset_insert w a
      have himage : Subtype.val '' {v : c | (v : V3) ∈ a} = (a : Set V3) := by
        ext v
        constructor
        · rintro ⟨q, hq, rfl⟩
          exact hq
        · intro hv
          exact ⟨⟨v, cAX hv⟩, hv, rfl⟩
      exact hwa ((L.indep hc).mem_affineSpan_iff ⟨w, hwc'⟩
        {v : c | (v : V3) ∈ a} |>.mp (himage.symm ▸ efu))
    have hw := hnonzero hc hwa hwc
    have hz := hnonzero hd hza hzd
    have ftm (S : Set V3) : F.symm '' convexHull ℝ S =
        convexHull ℝ (F.symm '' S) := F.symm.toAffineEquiv.toAffineMap.image_convexHull S
    have jU (w : V3) : F.symm '' convexHull ℝ (↑(insert w a) : Set V3) =
        convexHull ℝ ({((0, 0), height u), ((0, 0), height v), F.symm w} : Set C3) := by
      rw [ftm]
      simp only [Finset.coe_insert, dZC, Finset.coe_singleton, image_insert_eq,
        image_singleton, hFu, hFv]
      rw [insert_comm (F.symm w) ((0, 0), height u),
        pair_comm (F.symm w) ((0, 0), height v)]
    have hcda : c ∩ d = a := by
      have hle : (c ∩ d).card ≤ 2 := by
        by_contra hn
        have he : c ∩ d = c :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have e1R : c ⊆ d := he ▸ Finset.inter_subset_right
        exact hcd (Finset.eq_of_subset_of_card_le e1R (by omega))
      exact (Finset.eq_of_subset_of_card_le (Finset.subset_inter hac had) (by omega)).symm
    have iN6 : F.symm '' convexHull ℝ (a : Set V3) ⊆ {q : C3 | q.1 = 0} := by
      rw [ftm]
      simp only [dZC, Finset.coe_pair, image_insert_eq, image_singleton, hFu, hFv]
      apply convexHull_min
      · rintro q (rfl | rfl) <;> rfl
      · exact (convex_singleton (0 : C2)).linear_preimage (LinearMap.fst ℝ C2 ℝ)
    have wL {c : Finset V3} {q : C3}
        (hq : q ∈ F.symm '' convexHull ℝ (c : Set V3)) :
        F q ∈ convexHull ℝ (c : Set V3) := by
      obtain ⟨v, hv, rfl⟩ := hq
      simpa only [F.apply_symm_apply] using hv
    have hinter (q : C3)
        (hqc : q ∈ convexHull ℝ ({(0, height u), (0, height v), F.symm w} : Set C3))
        (hqd : q ∈ convexHull ℝ ({(0, height u), (0, height v), F.symm z} : Set C3)) :
        q.1 = 0 := by
      have hcq : F q ∈ convexHull ℝ (c : Set V3) := hwc ▸ wL ((jU w).symm.subset hqc)
      have hdq : F q ∈ convexHull ℝ (d : Set V3) := hzd ▸ wL ((jU z).symm.subset hqd)
      have haq : F q ∈ convexHull ℝ (a : Set V3) := by
        rw [← hcda, Finset.coe_inter, ← L.convexHull_inter_convexHull hc hd]
        exact ⟨hcq, hdq⟩
      exact iN6 ⟨F q, haq, F.symm_apply_apply q⟩
    let V₀ := O ∩ (W ∩ V)
    have hV₀ : IsOpen V₀ := hO.inter (hW.inter hV)
    obtain ⟨T, aGz, hTO, hT0, aw1, iN7, eBX⟩ :=
      mHI hw hz hu hv
        (F.symm w).2 (F.symm z).2 hinter (F.symm.toHomeomorph.isOpenMap _ hV₀)
        ⟨p, ⟨hpO, hpW, hpV⟩, by
          change F.symm p = 0
          rw [← avB, F.symm_apply_apply]⟩
    let H := F.symm.toHomeomorph.toOpenPartialHomeomorph.trans T
    have hsource (q : V3) : q ∈ H.source ↔ F.symm q ∈ T.source := by
      change q ∈ univ ∩ F.symm ⁻¹' T.source ↔ _
      exact and_iff_right (mem_univ q)
    have hlocal {q : V3} (hq : q ∈ H.source) : q ∈ V₀ := by
      obtain ⟨v, hv, he⟩ := hTO ((hsource q).mp hq)
      exact F.symm.injective he ▸ hv
    refine ⟨H, (hsource p).mpr (by rw [← avB, F.symm_apply_apply]; exact aGz),
      fun _ hq => (hlocal hq).1, ?_, ?_, ?_, ?_, ?_⟩
    · change T (F.symm p) = 0
      rw [← avB, F.symm_apply_apply, hT0]
    · exact aw1.1.comp
        (adV F.symm.toContinuousAffineMap isOpen_univ)
    · exact ((adV F.toContinuousAffineMap isOpen_univ).comp
        aw1.2).mono H.open_target (fun _ hq => ⟨hq.1, mem_univ _⟩)
    · intro q hq
      change q ∈ L.space ↔ (T (F.symm q)).1.1 = 0
      rw [hLW q (hlocal hq).2.1, ← eBX _ ((hsource q).mp hq)]
      have hmem (c : Finset V3) : F.symm q ∈ F.symm '' convexHull ℝ (c : Set V3) ↔
          q ∈ convexHull ℝ (c : Set V3) := F.symm.injective.mem_set_image
      change q ∈ convexHull ℝ (c : Set V3) ∪ convexHull ℝ (d : Set V3) ↔
        F.symm q ∈ convexHull ℝ ({((0, 0), height u), ((0, 0), height v), F.symm w} : Set C3) ∪
          convexHull ℝ ({((0, 0), height u), ((0, 0), height v), F.symm z} : Set C3)
      rw [← jU w, ← jU z, hwc, hzd]
      exact (or_congr (hmem c) (hmem d)).symm
    · intro q hq
      change q ∈ N.space ↔ (T (F.symm q)).2 = 0
      rw [iN7 _ ((hsource q).mp hq)]
      have oW : height q = (F.symm q).2 := by
        simpa only [F.apply_symm_apply] using bph (F.symm q)
      exact (hNV q (hlocal hq).2.2).trans ((adH q).trans (by rw [← oW]))
  have lC : ∃ H : Qa V3 C3,
      p ∈ H.source ∧ H.source ⊆ O ∧ H p = 0 ∧
      k7 H H.source ∧ k7 H.symm H.target ∧
      (∀ z ∈ H.source, z ∈ A.space ↔ (H z).2 = 0) ∧
      ∀ z ∈ H.source, z ∈ (motion.targets old).space ↔ (H z).1.1 = 0 := by
    rcases hcases with ⟨ha3, hb3⟩ | ⟨ha2, hb3⟩ | ⟨ha3, hb2⟩
    · exact SimplicialComplex.mWE (by simp)
        A (motion.targets old) hA (motion.cMA old) ha hb ha3 hb3
        (hmax aUl ha3) (hmax a34 hb3) hjoin hpa hpb hO hpO
    · obtain ⟨H, hpH, hHO, hH0, apQ, dgK, hHA, hHB⟩ :=
        u6 A (motion.targets old) (motion.cMA old) ha hb ha2 hb3
          (hmax a34 hb3) hpa hpb hjoin (abnM ha2)
      let perm : C3 ≃ₗ[ℝ] C3 :=
        { toFun := fun z => ((z.2, z.1.2), z.1.1)
          invFun := fun z => ((z.2, z.1.2), z.1.1)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let E := perm.toContinuousLinearEquiv.toLinearEquiv.toAffineEquiv.toContinuousAffineEquiv
      let H' := H.trans E.toHomeomorph.toOpenPartialHomeomorph
      have hsrc : H'.source = H.source := by
        change H.source ∩ H ⁻¹' univ = H.source
        simp only [preimage_univ, inter_univ]
      refine ⟨H', hsrc.symm.subset hpH, hsrc.subset.trans hHO, ?_, ?_, ?_, ?_, ?_⟩
      · change E (H p) = 0
        rw [hH0]
        rfl
      · exact ((adV E.toContinuousAffineMap isOpen_univ).comp
          apQ).mono H'.open_source (fun _ hz => ⟨hsrc.subset hz, mem_univ _⟩)
      · exact dgK.comp
          (adV E.symm.toContinuousAffineMap isOpen_univ)
      · intro z hz
        exact hHA z (hsrc.subset hz)
      · intro z hz
        exact hHB z (hsrc.subset hz)
    · obtain ⟨H, hpH, hHO, hH0, apQ, dgK, hHB, hHA⟩ :=
        u6 (motion.targets old) A hA hb ha hb2 ha3 (hmax aUl ha3) hpb hpa
          (by simpa only [union_comm] using hjoin) (abnN hb2)
      exact ⟨H, hpH, hHO, hH0, apQ, dgK, hHA, hHB⟩
  obtain ⟨H, hpH, hHO, hH0, apQ, dgK, hHA, hHB⟩ := lC
  have aaD (z : V3) (hz : z ∈ O) : z ∈ A.space ↔
      z ∈ B i '' (lower '' convexHull ℝ ((order i).val : Set V2) ∩ (B i).source) := by
    constructor
    · intro hzA
      obtain ⟨w, hw, hwz⟩ := hAs.subset hzA
      rw [motion.ayU] at hw
      obtain ⟨⟨v, ⟨⟨q, cMD, rfl⟩, hqQ⟩, hqw⟩, hwC⟩ := hw
      have bEZ : q ∉ (P i.val).space := by
        intro d6A
        have aZh : w ∈ motion.bQZ.space := by
          rw [motion.ci5]
          exact ⟨⟨jp q, ⟨mem_image_of_mem jp d6A, hqQ⟩, hqw⟩, hwC⟩
        exact hz.2 ((motion.coordinates.a4Q 1 w aZh).symm.trans hwz ▸ aZh)
      have aRd : q ∈ convexHull ℝ ((order i).val : Set V2) :=
        ((hsucc i).subset cMD).resolve_left bEZ
      have biv : Q i (jf q) = z := by
        have hc := motion.c48 hnext cMD hqQ
          (hqw.symm ▸ hwC)
        exact hc.trans ((congrArg (motion.coordinates.map 1) hqw).trans hwz)
      have mWP : jf q ∈ (Q i).source := by
        rw [hnext cMD]
        exact hUQ i (motion.retained 1 (order i) aRd)
      refine ⟨lower q, ⟨mem_image_of_mem lower aRd, (hmaps i) mWP⟩, ?_⟩
      exact (hval i (jf q)).symm.trans biv
    · rintro ⟨v, ⟨⟨q, aRd, rfl⟩, _hqB⟩, hqz⟩
      have cMD : q ∈ (P (i.val + 1)).space := (hsucc i).symm.subset (Or.inr aRd)
      have hqQ := hjQ aRd
      have dZD : motion.coordinates.map 1 (Q i (jp q)) ∈ (Q i).target :=
        (motion.coordinates.mHl motion.cVO 1 _).mpr
          ((Q i).map_source hqQ)
      have biv : motion.coordinates.map 1 (Q i (jp q)) = z := by
        calc
          motion.coordinates.map 1 (Q i (jp q)) =
              Q i ((Q i).symm (motion.coordinates.map 1 (Q i (jp q)))) :=
            ((Q i).right_inv dZD).symm
          _ = Q i (motion.ambient 1 (jp q)) :=
            congrArg (Q i) (motion.dgU 1 hqQ).symm
          _ = Q i (jf q) := congrArg (Q i) (hnext cMD).symm
          _ = B i (lower q) := hval i (jf q)
          _ = z := hqz
      have hqc : Q i (jp q) ∈ motion.support.space :=
        (motion.coordinates.mHl (Subset.rfl) 1 _).mp
          (biv.symm ▸ interior_subset hz.1)
      apply hAs.symm.subset
      refine ⟨Q i (jp q), ?_, biv⟩
      rw [motion.ayU]
      exact ⟨⟨jp q, ⟨mem_image_of_mem jp cMD, hqQ⟩, rfl⟩, hqc⟩
  have abnQ (z : V3) (hz : z ∈ O) : z ∈ (motion.targets old).space ↔
      z ∈ B i '' (lower '' convexHull ℝ ((order k).val : Set V2) ∩ (B i).source) := by
    rw [motion.dII hold old]
    exact and_iff_left (interior_subset hz.1)
  refine ⟨i, k, x', y', H, hki, hswap, aGG, bzl, hi3, hk3, hfalse,
    hxQ, hyB, agh, hpH, fun z hz => motion.gac
      (interior_subset (hHO hz).1), hH0, apQ, dgK, ?_, ?_⟩
  · intro z hz
    exact (aaD z (hHO hz)).symm.trans (hHA z hz)
  · intro z hz
    exact (abnQ z (hHO hz)).symm.trans (hHB z hz)
end Geometry.aaU
end
section
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "I" => Icc (0 : ℝ) 1
open Classical in
theorem mEd
    {E X ι κ : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qb X]
    {e : ι → Qa X V3} {R C A : Set X}
    (hAC : A ⊆ interior C) (hAR : A ⊆ R) (hAF : (A ∩ frontier R).Finite)
    (S : Fin 2 → Set X) (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (F : X → E) (hF : Qh F) (H : C ≃ₜ K.space)
    (hH : ∀ x : C, (H x : E) = F x) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (abw : e5 e (fun z => (g z : X)) K.space)
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K)
    (kL : ∀ i t, t ∈ K.faces → (∀ v ∈ t, v ∈ (M i).vertices) → t ∈ (M i).faces)
    (reg fr arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (afn : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (aer : ∀ i z, z ∈ K.space → (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (B : (M arc).vertices → Qa X V3)
    (hB : ∀ p : (M arc).vertices,
      MapsTo (fun z => (g z : X)) (K.jZ p).space (B p).source ∧
      (K.jZ p).n9 (fun z => B p (g z)) ∧
      (∀ y ∈ (B p).source, y ∈ A ↔ y ∈ R ∧ B p y 0 = 0 ∧ B p y 1 = 0) ∧
      ∀ i y, y ∈ (B p).source → (y ∈ S i ↔ y ∈ R ∧ B p y i.castSucc = 0))
    (wD : ∀ v, (B v).source ⊆ interior R ∨
      (∀ y ∈ (B v).source, y ∈ R ↔ 0 ≤ B v y 2) ∧
      ∀ y ∈ (B v).source, y ∈ frontier R ↔ B v y 2 = 0)
    (aGs : I ≃ₜ (M arc).space) (bNg : aGs.f8)
    (kS : (M arc).space ∩ (M fr).space =
      {(aGs ⟨0, ⟨le_rfl, zero_le_one⟩⟩ : E),
        (aGs ⟨1, ⟨zero_le_one, le_rfl⟩⟩ : E)}) :
    ∃ iG : ↥(oN ×ˢ I) ≃ₜ ((M reg).ai9 (M arc)).space,
      iG.f8 ∧
      (∀ t : I, (iG ⟨((0, 0), t), axu 0 false
        (left_mem_segment ℝ _ _), t.property⟩ : E) = aGs t) ∧
      (∀ i (x : ↥(oN ×ˢ I)),
        (x : P2 × ℝ).1 ∈ alP i ↔ (iG x : E) ∈ (M (sheet i)).space) ∧
      ∀ x : ↥(oN ×ˢ I),
        (iG x : E) ∈ (M fr).space ↔ (x : P2 × ℝ).2 = 0 ∨ (x : P2 × ℝ).2 = 1 := by
  classical
  obtain ⟨n, p, t, hsub, hp, ht, ht0, ht1, am4, u6, hcover, hmid, abnY⟩ :=
    abnt K (M arc) (M fr) (hMK arc) (hMK fr)
      (kL arc) (kL fr) aGs bNg kS
  choose axis afzR aIK using abnY
  obtain ⟨hp0, hp1, ae0⟩ := ablY K (M arc) (M fr)
    (hMK arc) (hMK fr) aGs kS p t hp ht ht0 ht1 am4 hsub axis aIK
  have agu (i : Fin (n + 2)) : p i ∈ (M arc).vertices :=
    am4.symm.subset (mem_range_self i)
  let v : Fin (n + 2) → (M arc).vertices := fun i => ⟨p i, agu i⟩
  have hfinite : ((M arc).space ∩ (M fr).space).Finite := by
    rw [kS]
    exact (finite_singleton _).insert _
  have hFr (i : Fin (n + 2)) : (g (p i) : X) ∈ frontier R ↔
      i = 0 ∨ i = Fin.last (n + 1) := by
    have hiK := K.vertices_subset_space (hMK arc (agu i))
    constructor
    · intro hi
      exact (ae0 i).mp ((dZA
        (hMK arc) (hMK fr) hfinite ((M arc).vertices_subset_space (agu i))
          ((hfr _ hiK).mpr hi)).2)
    · intro hi
      exact (hfr _ hiK).mp ((M fr).vertices_subset_space ((ae0 i).mpr hi))
  have hcard (j : Fin (n + 1)) : ({p j.castSucc, p j.succ} : Finset E).card = 2 := by
    apply Finset.card_pair
    intro he
    have hh := congrArg Fin.val (hp he)
    change j.val = j.val + 1 at hh
    omega
  let Edge := {s : Finset E // s ∈ (M arc).faces ∧ s.card = 2}
  let edge : Fin (n + 1) → Edge := fun j => ⟨{p j.castSucc, p j.succ}, u6 j, hcard j⟩
  obtain ⟨G, eta, hG, hcenter, hQ⟩ := mEc
    hAC hAR hAF S K F hF H hH g hg abw M hMK kL reg fr arc sheet hreg hfr afn aer B hB
  let D := fun i : Fin (n + 2) => ((M reg).m6 {p i}).space
  let J := fun j : Fin (n + 1) => (K.m6 (edge j)).space
  let joint : ∀ j : Fin (n + 1), oN ≃ₜ J j := fun j => G (edge j)
  let left := fun j : Fin (n + 1) => eta (edge j) (v j.castSucc) (Finset.mem_insert_self _ _)
  let right := fun j : Fin (n + 1) => eta (edge j) (v j.succ)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨axW, abz, acH, eiD⟩ := K.mYW
    (M arc) (hMK arc) (kL arc) p hp agu u6 hcover
  have hDV (i : Fin (n + 2)) : D i ⊆ (K.m6 {p i}).space :=
    (K.aQO (M reg) (hMK reg) {p i}).symm.subset.trans
      inter_subset_left
  have eh1 (i : Fin (n + 2)) :
      ∃ map : ↥(oN ×ˢ Icc (t i.castSucc : ℝ) (t i.succ : ℝ)) ≃ₜ D i,
        map.f8 ∧
        (∀ (j : Fin (n + 1)), j.castSucc = i → ∀ x : oN,
          (map ⟨(x, (t i.succ : ℝ)), x.property, (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : E) =
            joint j (azU (left j) x)) ∧
        (∀ (j : Fin (n + 1)), j.succ = i → ∀ x : oN,
          (map ⟨(x, (t i.castSucc : ℝ)), x.property, le_rfl, (ht Fin.castSucc_lt_succ).le⟩ : E) =
            joint j (azU (right j) x)) ∧
        (∀ u : Icc (t i.castSucc : ℝ) (t i.succ : ℝ),
          (map ⟨((0, 0), u), axu 0 false
            (left_mem_segment ℝ _ _), u.property⟩ : E) = aGs ⟨u, hsub i u.property⟩) ∧
        (∀ k (x : ↥(oN ×ˢ Icc (t i.castSucc : ℝ) (t i.succ : ℝ))),
          (x : P2 × ℝ).1 ∈ alP k ↔ (map x : E) ∈ (M (sheet k)).space) ∧
        ∀ x : ↥(oN ×ˢ Icc (t i.castSucc : ℝ) (t i.succ : ℝ)),
          (map x : E) ∈ (M fr).space ↔ (x : P2 × ℝ).2 = 0 ∨ (x : P2 × ℝ).2 = 1 := by
    have hmarks := (gaF S K (fun z => (g z : X))
      M hMK reg arc sheet hreg afn aer (v i) (B (v i))
      (hB (v i)).1 (hB (v i)).2.2.1 (hB (v i)).2.2.2).1
    have cD6 (map : ↥(oN ×ˢ Icc (t i.castSucc : ℝ) (t i.succ : ℝ)) ≃ₜ D i)
        (hmem : ∀ eps delta (x : ↥(oN ×ˢ Icc (t i.castSucc : ℝ) (t i.succ : ℝ))),
          (x : P2 × ℝ).1 ∈ ahI eps delta ↔
            (map x : E) ∈ D i ∩ {z | ∀ k : Fin 2,
              if (![eps, delta] k) then 0 ≤ B (v i) (g z) k.castSucc
                else B (v i) (g z) k.castSucc ≤ 0}) :
        ∀ k (x : ↥(oN ×ˢ Icc (t i.castSucc : ℝ) (t i.succ : ℝ))),
          (x : P2 × ℝ).1 ∈ alP k ↔ (map x : E) ∈ (M (sheet k)).space := by
      intro k x
      exact (kjB map
        (fun k z => B (v i) (g z) k.castSucc) hmem k x).trans
          (hmarks k (map x) (map x).property).symm
    have eiI (map : ↥(oN ×ˢ Icc (t i.castSucc : ℝ) (t i.succ : ℝ)) ≃ₜ D i)
        (foot : oN ≃ₜ ↥((K.m6 {p i}).space ∩ (M fr).space))
        (u : Icc (t i.castSucc : ℝ) (t i.succ : ℝ))
        (aas : ∀ x : oN, (map ⟨(x, u), x.property, u.property⟩ : E) = foot x)
        (x : ↥(oN ×ˢ Icc (t i.castSucc : ℝ) (t i.succ : ℝ))) :
        (map x : E) ∈ (M fr).space ↔ (x : P2 × ℝ).2 = u := by
      have hmem : (map x : E) ∈ (M fr).space ↔
          (map x : E) ∈ (K.m6 {p i}).space ∩ (M fr).space :=
        ⟨fun hx => ⟨hDV i (map x).property, hx⟩, fun hx => hx.2⟩
      exact hmem.trans (f9u u.property map foot aas x)
    by_cases hi0 : i = 0
    · subst i
      obtain ⟨foot, map, bSu, hmap, aFL, hAx, dJA⟩ :=
        rbz hAC hAR hAF S K F hF H hH g hg abw
          M hMK kL reg fr arc sheet hreg hfr afn aer B hB
          (edge 0) (u6 0) (hcard 0) (v 0) (Finset.mem_insert_self _ _)
          (wD (v 0)) ((hFr 0).mpr (Or.inl rfl)) (joint 0) (hG (edge 0)) (left 0)
          (hQ (edge 0) (v 0) (Finset.mem_insert_self _ _)) (hcenter (edge 0)) aGs bNg
          (t (0 : Fin (n + 2)).castSucc) (t (0 : Fin (n + 2)).succ)
          (ht Fin.castSucc_lt_succ) (hsub 0) (axis 0) (aIK 0) true (hmid 0).symm
      refine ⟨map, hmap, ?_, ?_, hAx, cD6 map dJA, ?_⟩
      · intro j hj x
        have hj0 : j = 0 := Fin.ext (congrArg (fun z : Fin (n + 2) => z.val) hj)
        subst j
        exact aFL true x
      · intro j hj x
        have hh := congrArg Fin.val hj
        change j.val + 1 = 0 at hh
        omega
      · intro x
        have hh := eiI map foot ⟨t (0 : Fin (n + 2)).castSucc, le_rfl,
          (ht Fin.castSucc_lt_succ).le⟩ (aFL false) x
        have hmax : (t (0 : Fin (n + 2)).succ : ℝ) < 1 := by
          have hh : (t (0 : Fin (n + 2)).succ : ℝ) < t (Fin.last (n + 2)) :=
            ht (show (0 : Fin (n + 2)).succ < Fin.last (n + 2) from by
            change 1 < n + 2
            omega)
          simpa only [ht1] using hh
        have hne : (x : P2 × ℝ).2 ≠ 1 := (x.property.2.2.trans_lt hmax).ne
        change (map x : E) ∈ (M fr).space ↔ (x : P2 × ℝ).2 = (t 0 : ℝ) at hh
        rw [ht0] at hh
        exact hh.trans ⟨Or.inl, fun hx => hx.resolve_right hne⟩
    by_cases iVr : i = Fin.last (n + 1)
    · subst i
      let j : Fin (n + 1) := Fin.last n
      have hj : j.succ = Fin.last (n + 1) := Fin.ext rfl
      have gaP : j.castSucc.succ = (Fin.last (n + 1)).castSucc := Fin.ext rfl
      obtain ⟨foot, map, bSu, hmap, aFL, hAx, dJA⟩ :=
        rbz hAC hAR hAF S K F hF H hH g hg abw
          M hMK kL reg fr arc sheet hreg hfr afn aer B hB
          (edge j) (u6 j) (hcard j) (v (Fin.last (n + 1)))
          (by change p (Fin.last (n + 1)) ∈ ({p j.castSucc, p j.succ} : Finset E); rw [← hj]; simp)
          (wD (v _)) ((hFr _).mpr (Or.inr rfl)) (joint j) (hG (edge j)) (right j)
          (by simpa only [hj] using (hQ (edge j) (v j.succ)
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
          (hcenter (edge j)) aGs bNg
          (t (Fin.last (n + 1)).castSucc) (t (Fin.last (n + 1)).succ)
          (ht Fin.castSucc_lt_succ) (hsub _) (axis _) (aIK _) false
          (by simpa only [edge, Bool.false_eq_true, ↓reduceIte, gaP] using (hmid j).symm)
      refine ⟨map, hmap, ?_, ?_, hAx, cD6 map dJA, ?_⟩
      · intro k hk x
        have hh := congrArg Fin.val hk
        change k.val = n + 1 at hh
        have eoE := k.isLt
        omega
      · intro k hk x
        have hkj : k = j := by
          apply Fin.ext
          have hh := congrArg Fin.val hk
          change k.val + 1 = n + 1 at hh
          change k.val = n
          omega
        subst k
        exact aFL false x
      · intro x
        have hh := eiI map foot ⟨t (Fin.last (n + 1)).succ,
          (ht Fin.castSucc_lt_succ).le, le_rfl⟩ (aFL true) x
        have hmin : 0 < (t (Fin.last (n + 1)).castSucc : ℝ) := by
          have hh : (t 0 : ℝ) < t (Fin.last (n + 1)).castSucc :=
            ht (show (0 : Fin (n + 3)) < (Fin.last (n + 1)).castSucc from by
            change 0 < n + 1
            omega)
          simpa only [ht0] using hh
        have hne : (x : P2 × ℝ).2 ≠ 0 := (hmin.trans_le x.property.2.1).ne'
        change (map x : E) ∈ (M fr).space ↔
          (x : P2 × ℝ).2 = (t (Fin.last (n + 2)) : ℝ) at hh
        rw [ht1] at hh
        exact hh.trans ⟨Or.inr, fun hx => hx.resolve_left hne⟩
    · have iy8 : 0 < i.val := by
        by_contra hn
        apply hi0
        apply Fin.ext
        change i.val = 0
        omega
      have rbi : i.val < n + 1 := by
        by_contra hn
        apply iVr
        apply Fin.ext
        change i.val = n + 1
        have hh := i.isLt
        omega
      let j : Fin (n + 1) := ⟨i.val - 1, by omega⟩
      let k : Fin (n + 1) := ⟨i.val, rbi⟩
      have hj : j.succ = i := Fin.ext (by simp [j]; omega)
      have hk : k.castSucc = i := Fin.ext rfl
      have gaP : j.castSucc.succ = i.castSucc := Fin.ext (by simp [j]; omega)
      have iyf : k.castSucc.succ = i.succ := Fin.ext rfl
      let ends : Bool → Fin (n + 1) := fun side => if side then k else j
      let signs : Bool → Fin 2 → Bool := fun side => if side then left k else right j
      have hvs (side : Bool) : (v i : E) ∈ (edge (ends side) : Finset E) := by
        cases side
        · change p i ∈ ({p j.castSucc, p j.succ} : Finset E)
          rw [← hj]
          simp
        · change p i ∈ ({p k.castSucc, p k.succ} : Finset E)
          rw [← hk]
          simp
      have hQs (side : Bool) : ∀ eps delta (x : oN),
          (x : P2) ∈ ahI eps delta ↔
            (joint (ends side) x : E) ∈ a8p (J (ends side))
              (fun l z => B (v i) (g z) l.castSucc) (signs side) eps delta := by
        cases side
        · change ∀ eps delta (x : oN), (x : P2) ∈ ahI eps delta ↔
            (joint j x : E) ∈ a8p (J j)
              (fun l z => B (v i) (g z) l.castSucc) (right j) eps delta
          simpa only [hj] using (hQ (edge j) (v j.succ)
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        · change ∀ eps delta (x : oN), (x : P2) ∈ ahI eps delta ↔
            (joint k x : E) ∈ a8p (J k)
              (fun l z => B (v i) (g z) l.castSucc) (left k) eps delta
          simpa only [hk] using
            (hQ (edge k) (v k.castSucc) (Finset.mem_insert_self _ _))
      have hdisj : Disjoint (J j) (J k) := eiD j k (by
        intro he
        have hh := congrArg Fin.val he
        change i.val - 1 = i.val at hh
        omega)
      obtain ⟨map, hmap, aFL, hAx, dJA⟩ :=
        abnZ hAC hAR hAF S K F hF H hH g hg abw
          M hMK kL reg fr arc sheet hreg hfr afn aer B hB
          (v i) (fun hx => (hFr i).mp hx |>.elim hi0 iVr) (wD (v i))
          (fun side => edge (ends side)) (fun side => u6 (ends side))
          (fun side => hcard (ends side)) hvs hdisj
          (fun side => joint (ends side)) (fun side => hG (edge (ends side))) signs hQs
          (fun side => hcenter (edge (ends side))) aGs bNg
          (t i.castSucc) (t i.succ) (ht Fin.castSucc_lt_succ) (hsub i) (axis i) (aIK i)
          (by intro side; cases side
              · simpa only [ends, edge, Bool.false_eq_true, ↓reduceIte, gaP] using (hmid j).symm
              · simpa only [ends, edge, ↓reduceIte, iyf] using (hmid k).symm)
      refine ⟨map, hmap, ?_, ?_, hAx, cD6 map dJA, ?_⟩
      · intro l hl x
        have hlk : l = k := Fin.ext (congrArg (fun z : Fin (n + 2) => z.val) hl)
        subst l
        exact aFL true x
      · intro l hl x
        have hlj : l = j := by
          apply Fin.ext
          have hh := congrArg Fin.val hl
          change l.val + 1 = i.val at hh
          change l.val = i.val - 1
          omega
        subst l
        exact aFL false x
      · intro x
        have hnot : p i ∉ (M fr).vertices := fun hx => ((ae0 i).mp hx).elim hi0 iVr
        have kO : (K.m6 {p i}).space ∩ (M fr).space = ∅ := by
          rw [K.aQO (M fr) (hMK fr) {p i}]
          exact (M fr).bh1
            (Finset.singleton_nonempty _) hnot
        have hmin : 0 < (t i.castSucc : ℝ) := by
          have hh : (t 0 : ℝ) < t i.castSucc := ht (show (0 : Fin (n + 3)) < i.castSucc from iy8)
          simpa only [ht0] using hh
        have hmax : (t i.succ : ℝ) < 1 := by
          have hh : (t i.succ : ℝ) < t (Fin.last (n + 2)) := ht (show i.succ < Fin.last (n + 2) from by
            change i.val + 1 < n + 2
            omega)
          simpa only [ht1] using hh
        exact iff_of_false
          (fun hx => (kO.subset ⟨hDV i (map x).property, hx⟩).elim)
          (fun hx => hx.elim (hmin.trans_le x.property.2.1).ne'
            (x.property.2.2.trans_lt hmax).ne)
  choose maps abn0 clP a6x abn1 abn2 abn3 using eh1
  have abn4 (j : Fin (n + 1)) : D j.castSucc ∩ D j.succ = J j := by
    apply Subset.antisymm
    · intro z hz
      exact (axW j).subset ⟨hDV j.castSucc hz.1, hDV j.succ hz.2⟩
    · intro z hz
      constructor
      · obtain ⟨x, hx⟩ := ((azU (left j)).trans (joint j)).surjective ⟨z, hz⟩
        have hval := (clP j.castSucc j rfl x).trans (congrArg Subtype.val hx)
        have hzD := (maps j.castSucc ⟨(x, (t j.castSucc.succ : ℝ)), x.property,
          (ht Fin.castSucc_lt_succ).le, le_rfl⟩).property
        rwa [hval] at hzD
      · obtain ⟨x, hx⟩ := ((azU (right j)).trans (joint j)).surjective ⟨z, hz⟩
        have hval := (a6x j.succ j rfl x).trans (congrArg Subtype.val hx)
        have hzD := (maps j.succ ⟨(x, (t j.succ.castSucc : ℝ)), x.property,
          le_rfl, (ht Fin.castSucc_lt_succ).le⟩).property
        rwa [hval] at hzD
  have abn5 (i j : Fin (n + 2)) (hij : i.val + 1 < j.val) : Disjoint (D i) (D j) :=
    (acH i j hij).mono (hDV i) (hDV j)
  have htr : StrictMono (fun i => (t i : ℝ)) := fun _ _ hij => ht hij
  obtain ⟨frame, iG, gBl, ajU, br1⟩ := abl3
    (fun i => (t i : ℝ)) htr D J joint (fun j => hG (edge j)) left right (fun _ => true)
    maps abn0 abn4 abn5 (fun j => clP j.castSucc j rfl)
      (fun j => a6x j.succ j rfl)
  have axH : oN ×ˢ Icc (t 0 : ℝ) (t (Fin.last (n + 2)) : ℝ) =
      oN ×ˢ I := by rw [ht0, ht1]
  have bGD : (⋃ i, D i) = ((M reg).ai9 (M arc)).space := by
    rw [(M reg).cVy, am4]
    ext z
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      exact mem_iUnion₂.mpr ⟨p i, mem_range_self i, hi⟩
    · intro hz
      obtain ⟨q, ⟨i, rfl⟩, hi⟩ := mem_iUnion₂.mp hz
      exact mem_iUnion.mpr ⟨i, hi⟩
  let result := (Homeomorph.setCongr axH.symm).trans (iG.trans (Homeomorph.setCongr bGD))
  have abn6 : result.f8 := ajU.setCongr axH bGD
  have mYY (i : Fin (n + 2))
      (x : ↥(oN ×ˢ Icc (t i.castSucc : ℝ) (t i.succ : ℝ))) :
      (result ⟨x, x.property.1, hsub i x.property.2⟩ : E) =
        maps i (dJz (azU (frame i))
          (t i.castSucc) (t i.succ) x) := br1 i x
  have mYZ (u : I) : ∃ i : Fin (n + 2), (u : ℝ) ∈ Icc (t i.castSucc : ℝ) (t i.succ : ℝ) := by
    apply htr.monotone.bpv
    simpa only [ht0, ht1] using u.property
  refine ⟨result, abn6, ?_, ?_, ?_⟩
  · intro u
    obtain ⟨i, hi⟩ := mYZ u
    let x : ↥(oN ×ˢ Icc (t i.castSucc : ℝ) (t i.succ : ℝ)) :=
      ⟨((0, 0), u), axu 0 false (left_mem_segment ℝ _ _), hi⟩
    have hz : azU (frame i) ⟨(0, 0),
        axu 0 false (left_mem_segment ℝ _ _)⟩ =
      ⟨(0, 0), axu 0 false (left_mem_segment ℝ _ _)⟩ :=
        Subtype.ext (e0i _)
    have abn7 := raJ
      (azU (frame i)) (t i.castSucc) (t i.succ) hz ⟨u, hi⟩
    exact (mYY i x).trans ((congrArg (fun z => (maps i z : E)) abn7).trans
      (abn1 i ⟨u, hi⟩))
  · intro k x
    obtain ⟨i, hi⟩ := mYZ ⟨(x : P2 × ℝ).2, x.property.2⟩
    let y : ↥(oN ×ˢ Icc (t i.castSucc : ℝ) (t i.succ : ℝ)) :=
      ⟨x, x.property.1, hi⟩
    let r := dJz (azU (frame i))
      (t i.castSucc) (t i.succ) y
    have hmem : (x : P2 × ℝ).1 ∈ alP k ↔ (r : P2 × ℝ).1 ∈ alP k :=
      (mEb (frame i) k (x : P2 × ℝ).1).symm
    exact hmem.trans ((abn2 i k r).trans (by rw [← mYY i y]))
  · intro x
    obtain ⟨i, hi⟩ := mYZ ⟨(x : P2 × ℝ).2, x.property.2⟩
    let y : ↥(oN ×ˢ Icc (t i.castSucc : ℝ) (t i.succ : ℝ)) :=
      ⟨x, x.property.1, hi⟩
    rw [mYY i y]
    exact abn3 i (dJz
      (azU (frame i)) (t i.castSucc) (t i.succ) y)
end PoincareMT.aY.dO
end
section
open Set Metric
namespace PoincareMT.aY.dO.aef
local notation "V2" => (Fin 2 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
def rcA {I : Type*} (U : I → Set V2) (K : Set V2)
    (mate : I → I) (avi : Function.Involutive mate) :
    Equiv.Perm {i // U i ⊆ K ∧ U (mate i) ⊆ K} where
  toFun i := ⟨mate i.val, i.property.2, by simpa only [avi i.val] using i.property.1⟩
  invFun i := ⟨mate i.val, i.property.2, by simpa only [avi i.val] using i.property.1⟩
  left_inv i := Subtype.ext (avi i.val)
  right_inv i := Subtype.ext (avi i.val)
theorem abqf {I : Type*} (U : I → Set V2) (K : Set V2)
    (mate : I → I) (avi : Function.Involutive mate) :
    Function.Involutive (rcA U K mate avi) :=
  fun i ↦ Subtype.ext (avi i.val)
theorem bnA.abqm
    {X : Type*} {f g : V2 → X} {K : Set V2} {j : K → V2}
    (facts : bnA f g K j)
    (p : aac f D2 → aac f D2)
    (hvalue : ∀ x : aac f D2, f (p x) = f x)
    (hfree : ∀ x : aac f D2, (p x : V2) ≠ x)
    (q : aac g D2 → aac g D2)
    (hunique : ∀ (x : aac g D2) (y : V2), y ∈ D2 →
      g x = g y → (x : V2) ≠ y → y = (q x : V2))
    (x : aac f D2) (hxK : (x : V2) ∈ K) (hpK : (p x : V2) ∈ K) :
    ∃ hx : j ⟨x, hxK⟩ ∈ aac g D2,
      (q ⟨j ⟨x, hxK⟩, hx⟩ : V2) = j ⟨p x, hpK⟩ := by
  have hval : g (j ⟨x, hxK⟩) = g (j ⟨p x, hpK⟩) := by
    rw [facts.keep, facts.keep]
    exact (hvalue x).symm
  have hne : j ⟨x, hxK⟩ ≠ j ⟨p x, hpK⟩ := by
    intro h
    exact hfree x (congrArg Subtype.val (facts.injective h)).symm
  have hx : j ⟨x, hxK⟩ ∈ aac g D2 :=
    ⟨facts.mapsTo _, _, facts.mapsTo _, hval, hne⟩
  exact ⟨hx, (hunique ⟨_, hx⟩ _ (facts.mapsTo _) hval hne).symm⟩
theorem bnA.abqg
    {X I : Type*} {f g : V2 → X} {K : Set V2} {j : K → V2}
    (facts : bnA f g K j)
    (U : I → Set V2) (mate : I → I)
    (hcover : ⋃ i, U i = aac f D2)
    (p : aac f D2 → aac f D2)
    (hvalue : ∀ x : aac f D2, f (p x) = f x)
    (hfree : ∀ x : aac f D2, (p x : V2) ≠ x)
    (avi : ∀ (i : I) (x : aac f D2),
      (x : V2) ∈ U i → (p x : V2) ∈ U (mate i))
    (q : aac g D2 → aac g D2)
    (hunique : ∀ (x : aac g D2) (y : V2), y ∈ D2 →
      g x = g y → (x : V2) ≠ y → y = (q x : V2))
    (i : I) (hpi : U (mate i) ⊆ K)
    (x : aac g D2) (hx : (x : V2) ∈ j '' (Subtype.val ⁻¹' U i)) :
    (q x : V2) ∈ j '' (Subtype.val ⁻¹' U (mate i)) := by
  obtain ⟨a, hai, ha⟩ := hx
  have haG : (a : V2) ∈ aac f D2 := hcover ▸ mem_iUnion.mpr ⟨i, hai⟩
  let aG : aac f D2 := ⟨a, haG⟩
  have hpa : (p aG : V2) ∈ U (mate i) := avi i aG hai
  obtain ⟨hja, hq⟩ := facts.abqm p hvalue hfree q hunique aG a.property (hpi hpa)
  have hax : (⟨j a, hja⟩ : aac g D2) = x := Subtype.ext ha
  rw [hax] at hq
  exact ⟨⟨p aG, hpi hpa⟩, hpa, hq.symm⟩
end PoincareMT.aY.dO.aef
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.aef
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
theorem dhr.rcp
    {X : Type*} [TopologicalSpace X] {f g : V2 → X} {K : Set V2} {j : K → V2}
    (H : dhr f g K j)
    (facts : bnA f g K j)
    (A : Set V2) (hA : IsOpen ((Subtype.val : D2 → V2) ⁻¹' A))
    (he : IsEmbedding (fun x : A ↦ f x)) :
    let B := (fun x : H.source ↦ (H.homeomorph x : V2)) '' (Subtype.val ⁻¹' A)
    B ⊆ D2 ∧ IsOpen ((Subtype.val : D2 → V2) ⁻¹' B) ∧
      IsEmbedding (fun x : B ↦ g x) ∧ g '' B = f '' (H.source ∩ A) := by
  let h : H.source → V2 := fun x ↦ H.homeomorph x
  let U : Set H.source := Subtype.val ⁻¹' A
  have hHD : H.source ⊆ D2 := H.ayI.trans facts.bur
  have hU : IsOpen U := hA.preimage
    (continuous_subtype_val.subtype_mk (fun x ↦ hHD x.property))
  have hh : IsEmbedding h := IsEmbedding.subtypeVal.comp H.homeomorph.isEmbedding
  let E := hh.homeomorphImage U
  have hE (x : U) : (E x : V2) = h x.val := rfl
  have hinc : IsEmbedding (fun x : U ↦ (⟨x.val, x.property⟩ : A)) :=
    (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).codRestrict _ _
  have he' : IsEmbedding (fun x : U ↦ f x.val) := he.comp hinc
  have hnew : IsEmbedding (fun x : h '' U ↦ g x) := by
    have hem := he'.comp E.symm.isEmbedding
    have heq : (fun x : h '' U ↦ f (E.symm x).val) = (fun x : h '' U ↦ g x) := by
      funext x
      have hk := H.keep (E.symm x).val
      change g (h (E.symm x).val) = _ at hk
      rw [← hE, E.apply_symm_apply] at hk
      exact hk.symm
    exact heq ▸ hem
  refine ⟨?_, ?_, hnew, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact H.cKm (H.homeomorph x).property
  · let q : H.source → D2 := fun x ↦
      ⟨H.homeomorph x, H.cKm (H.homeomorph x).property⟩
    have hq : IsOpenMap q :=
      (IsOpenEmbedding.inclusion H.cKm H.dFM).isOpenMap.comp
        H.homeomorph.isOpenMap
    have heq : (Subtype.val : D2 → V2) ⁻¹' (h '' U) = q '' U := by
      ext y
      constructor
      · rintro ⟨x, hx, hxy⟩
        exact ⟨x, hx, Subtype.ext hxy⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
    change IsOpen ((Subtype.val : D2 → V2) ⁻¹' (h '' U))
    rw [heq]
    exact hq _ hU
  · ext z
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, ⟨x.property, hx⟩, (H.keep x).symm⟩
    · rintro ⟨x, ⟨hxS, hxA⟩, rfl⟩
      exact ⟨H.homeomorph ⟨x, hxS⟩, ⟨⟨x, hxS⟩, hxA, rfl⟩, H.keep ⟨x, hxS⟩⟩
theorem rcq {U : Set V2}
    (hU : IsOpen ((Subtype.val : D2 → V2) ⁻¹' U)) : Qf (D2 \ U) := by
  have : CompactSpace D2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have heq : (Subtype.val : D2 → V2) '' ((Subtype.val : D2 → V2) ⁻¹' U)ᶜ = D2 \ U := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hx, hn⟩
      exact ⟨⟨x, hx⟩, hn, rfl⟩
  rw [← heq]
  exact hU.isClosed_compl.isCompact.image continuous_subtype_val
theorem dhr.rcr
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {f g : V2 → X} {K : Set V2}
    {region : Set X} {j : K → V2}
    (H : dhr f g K j)
    (facts : bnA f g K j)
    (hf : Qe f D2) (hg : Qe g D2)
    (ae4 : aac f D2 → aac f D2)
    (hunique : ∀ (x : aac f D2) (y : V2), y ∈ D2 →
      f x = f y → (x : V2) ≠ y → y = (ae4 x : V2))
    (a b : K) (hab : f a = f b) (hne : (a : V2) ≠ b)
    (C : aU6 e f region a b)
    (W0 : Set X) (hW0 : IsOpen W0) (fMi : f a ∈ W0) :
    ∃ C' : aU6 e g region (j a) (j b),
      (C'.chart : X → V3) = C.chart ∧ C'.chart.source ⊆ C.chart.source ∧
        C'.chart.source ⊆ W0 := by
  have hja : j a ∈ D2 := facts.mapsTo a
  have hjb : j b ∈ D2 := facts.mapsTo b
  have eDQ : g (j a) = g (j b) := (facts.keep a).trans (hab.trans (facts.keep b).symm)
  have cF6 : j a ≠ j b := fun h ↦ hne (congrArg Subtype.val (facts.injective h))
  have haD : (a : V2) ∈ aac f D2 :=
    ⟨facts.bur a.property, b, facts.bur b.property, hab, hne⟩
  have hbD : (b : V2) ∈ aac f D2 :=
    ⟨facts.bur b.property, a, facts.bur a.property, hab.symm, hne.symm⟩
  have haS := H.contains a haD
  have hbS := H.contains b hbD
  have hfa : f a ∉ f '' (D2 \ H.source) := by
    rintro ⟨z, ⟨hz, hn⟩, aB0⟩
    have hzK := facts.rct ae4 hunique hja hjb eDQ cF6
      (show z ∈ D2 ∩ f ⁻¹' {g (j a)} from ⟨hz, aB0.trans (facts.keep a).symm⟩)
    have hzD : z ∈ aac f D2 := by
      by_cases hza : z = (a : V2)
      · exact hza ▸ haD
      · exact ⟨hz, a, facts.bur a.property, aB0, hza⟩
    exact hn (H.contains ⟨z, hzK⟩ hzD)
  have hga : f a ∉ g '' (D2 \ H.target) := by
    rintro ⟨z, ⟨hz, hn⟩, aB0⟩
    have hzD : z ∈ aac g D2 := by
      by_cases hza : z = j a
      · exact hza ▸ ⟨hja, j b, hjb, eDQ, cF6⟩
      · exact ⟨hz, j a, hja, aB0.trans (facts.keep a).symm, hza⟩
    exact hn (H.abpP facts hzD)
  have mTR : IsClosed (f '' (D2 \ H.source)) :=
    ((rcq H.c3k).image_of_continuousOn
      (hf.mono sdiff_subset)).isClosed
  have mTS : IsClosed (g '' (D2 \ H.target)) :=
    ((rcq H.dFM).image_of_continuousOn
      (hg.mono sdiff_subset)).isClosed
  let W := W0 ∩ (f '' (D2 \ H.source) ∪ g '' (D2 \ H.target))ᶜ
  have hW : IsOpen W := hW0.inter (mTR.union mTS).isOpen_compl
  have haW : f a ∈ W := ⟨fMi, fun h ↦ h.elim hfa hga⟩
  have gUL (z : V2) (hz : z ∈ D2) (hzW : f z ∈ W) : z ∈ H.source := by
    by_contra hn
    exact hzW.2 (Or.inl ⟨z, ⟨hz, hn⟩, rfl⟩)
  have e2S (z : V2) (hz : z ∈ D2) (hzW : g z ∈ W) : z ∈ H.target := by
    by_contra hn
    exact hzW.2 (Or.inr ⟨z, ⟨hz, hn⟩, rfl⟩)
  let A := C.left ∩ f ⁻¹' W
  let B := C.right ∩ f ⁻¹' W
  let L := (fun z : H.source ↦ (H.homeomorph z : V2)) '' (Subtype.val ⁻¹' A)
  let U := (fun z : H.source ↦ (H.homeomorph z : V2)) '' (Subtype.val ⁻¹' B)
  have hfD : Qh (fun z : D2 ↦ f z) := continuousOn_iff_continuous_domRestrict.mp hf
  have hA : IsOpen ((Subtype.val : D2 → V2) ⁻¹' A) :=
    C.bEg.inter (hW.preimage hfD)
  have hB : IsOpen ((Subtype.val : D2 → V2) ⁻¹' B) :=
    C.bEh.inter (hW.preimage hfD)
  obtain ⟨hLD, hLo, hLe, eMu⟩ := H.rcp facts A hA
    (C.brY.comp (IsEmbedding.inclusion inter_subset_left))
  obtain ⟨hUD, hUo, hUe, mMz⟩ := H.rcp facts B hB
    (C.brZ.comp (IsEmbedding.inclusion inter_subset_left))
  have hmem (z : K) (hzS : (z : V2) ∈ H.source) (hzW : f z ∈ W)
      {B0 : Set V2} (hzB : (z : V2) ∈ B0) :
      j z ∈ (fun z : H.source ↦ (H.homeomorph z : V2)) ''
        (Subtype.val ⁻¹' (B0 ∩ f ⁻¹' W)) :=
    ⟨⟨z, hzS⟩, ⟨hzB, hzW⟩, H.value ⟨z, hzS⟩⟩
  have himage (B0 : Set V2) (hB0 : B0 ⊆ D2) (z : X) (hz : z ∈ W) :
      z ∈ f '' (H.source ∩ (B0 ∩ f ⁻¹' W)) ↔ z ∈ f '' B0 := by
    constructor
    · rintro ⟨u, ⟨_, hu, _⟩, rfl⟩
      exact ⟨u, hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, ⟨gUL u (hB0 hu) hz, hu, hz⟩, rfl⟩
  let T := C.chart.restrOpen W hW
  refine ⟨⟨T, L, U, hLD, hUD, hLo, hUo, ?_, ?_, ?_, hLe, hUe,
    ?_, ?_, ?_, ?_, ?_⟩, rfl, fun _ h ↦ h.1, fun _ h ↦ h.2.1⟩
  · apply disjoint_left.mpr
    rintro z ⟨u, hu, aw6⟩ ⟨v, hv, atL⟩
    have huv : u = v := H.homeomorph.injective (Subtype.ext (aw6.trans atL.symm))
    exact disjoint_left.mp C.disjoint hu.1 (huv.symm ▸ hv.1)
  · rcases C.labels with ⟨haL, hbU⟩ | ⟨haU, hbL⟩
    · exact Or.inl ⟨hmem a haS haW haL, hmem b hbS (hab ▸ haW) hbU⟩
    · exact Or.inr ⟨hmem a haS haW haU, hmem b hbS (hab ▸ haW) hbL⟩
  · exact (facts.keep a).symm ▸ ⟨C.point, haW⟩
  · ext z
    constructor
    · rintro ⟨hzD, hzT, hzW⟩
      let u : H.source := H.homeomorph.symm ⟨z, e2S z hzD hzW⟩
      have aw6 : (H.homeomorph u : V2) = z := congrArg Subtype.val
        (H.homeomorph.apply_symm_apply ⟨z, e2S z hzD hzW⟩)
      have huf : f u = g z := (H.keep u).symm.trans (congrArg g aw6)
      have huT : f u ∈ C.chart.source := huf.symm ▸ hzT
      have huW : f u ∈ W := huf.symm ▸ hzW
      rcases C.aS1.subset
          ⟨facts.bur (H.ayI u.property), huT⟩ with huL | huU
      · exact Or.inl ⟨u, ⟨huL, huW⟩, aw6⟩
      · exact Or.inr ⟨u, ⟨huU, huW⟩, aw6⟩
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · have huT := (C.aS1.symm.subset (Or.inl hu.1)).2
        have hgt : g (H.homeomorph u) ∈ T.source :=
          (H.keep u).symm ▸ (show f u ∈ T.source from ⟨huT, hu.2⟩)
        exact ⟨H.cKm (H.homeomorph u).property, hgt⟩
      · have huT := (C.aS1.symm.subset (Or.inr hu.1)).2
        have hgt : g (H.homeomorph u) ∈ T.source :=
          (H.keep u).symm ▸ (show f u ∈ T.source from ⟨huT, hu.2⟩)
        exact ⟨H.cKm (H.homeomorph u).property, hgt⟩
  · intro k
    apply (amL _).mpr
    exact ((amL _).mp (C.compatible k)).mono
      ((e k).symm.trans T).open_source (fun _ hz ↦ ⟨hz.1, hz.2.1⟩)
  · intro z hz
    rw [eMu, himage C.left C.b7Z z hz.2]
    exact C.blR z hz.1
  · intro z hz
    rw [mMz, himage C.right C.b70 z hz.2]
    exact C.blS z hz.1
  · rcases C.region with hi | ⟨hr, hf'⟩
    · exact Or.inl (fun _ hz ↦ hi hz.1)
    · exact Or.inr ⟨fun z hz ↦ hr z hz.1, fun z hz ↦ hf' z hz.1⟩
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
theorem bG8.abpQ
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3}
    {f : V2 → X} {Z region : Set X} {base : Z} {G : Subgroup (Qi Z base)}
    {c : Bool → P2 → V2} {τ : C3 → X}
    {D : cEH f Z base G c τ (1 / 4)}
    (P : bG8 e D)
    (hf : Qe f D2) (hτc : Qe τ iG)
    (apZ : ∀ i, fF (c i) source)
    (hci : ∀ i, InjOn (c i) source) (hcS : ∀ i, MapsTo (c i) source D2)
    (hdisj : Disjoint (c false '' source) (c true '' source))
    (hτ : InjOn τ iG)
    (kL : D2 ∩ f ⁻¹' (τ '' iG) = (c false '' source) ∪ (c true '' source))
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    (hfZ : ∀ x ∈ D2, f x ∈ Z ↔ x ∈ Q2)
    (ae4 : aac f D2 → aac f D2)
    (hunique : ∀ (x : aac f D2) (y : V2), y ∈ D2 →
      f x = f y → (x : V2) ≠ y → y = (ae4 x : V2))
    (hold : ∀ x ∈ D2, ∀ y ∈ D2, x ≠ y → f x = f y →
      Nonempty (aU6 e f region x y)) :
    (∀ x ∈ D2, ∀ y ∈ D2, x ≠ y → P.gU x = P.gU y →
      ∃ C : aU6 e P.gU region x y,
        P.gU '' D2 ∩ C.chart.source = f '' D2 ∩ C.chart.source) ∧
    (∀ x ∈ D2, ∀ y ∈ D2, x ≠ y → P.gV x = P.gV y →
      ∃ C : aU6 e P.gV region x y,
        P.gV '' D2 ∩ C.chart.source = f '' D2 ∩ C.chart.source) := by
  obtain ⟨c5i, cVW⟩ := P.f8R hτ kL h0 h1 hfZ
  obtain ⟨⟨HU⟩, ⟨HV⟩⟩ := P.abpR
    apZ hci hcS hdisj hτ kL h0 h1 hfZ
  obtain ⟨hWU, hWV⟩ := P.abpS hf hτc hci hcS hdisj hτ kL
    h0 h1 hfZ ae4 hunique
  have transport (g : V2 → X) (K : Set V2) (j : K → V2)
      (facts : bnA f g K j)
      (H : dhr f g K j) (hg : Qe g D2)
      (hW : ∀ x ∈ D2, ∀ y ∈ D2, g x = g y → x ≠ y →
        ∃ W : Set X, IsOpen W ∧ g x ∈ W ∧ g '' D2 ∩ W = f '' D2 ∩ W) :
      ∀ x ∈ D2, ∀ y ∈ D2, x ≠ y → g x = g y →
        ∃ C : aU6 e g region x y,
          g '' D2 ∩ C.chart.source = f '' D2 ∩ C.chart.source := by
    intro x hx y hy hne hxy
    have hrel : (x, y) ∈
        {v : V2 × V2 | v.1 ∈ D2 ∧ v.2 ∈ D2 ∧ g v.1 = g v.2 ∧ v.1 ≠ v.2} :=
      ⟨hx, hy, hxy, hne⟩
    rw [facts.fva] at hrel
    obtain ⟨⟨a, b⟩, ⟨hab, dN4⟩, eDQ⟩ := hrel
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eDQ
    obtain ⟨C⟩ := hold a (facts.bur a.property) b
      (facts.bur b.property) dN4 hab
    obtain ⟨W, hWo, haW, cCD⟩ := hW _ hx _ hy hxy hne
    obtain ⟨C', _, _, hCW⟩ := H.rcr facts hf hg ae4 hunique
      a b hab dN4 C W hWo ((facts.keep a) ▸ haW)
    refine ⟨C', ?_⟩
    calc
      g '' D2 ∩ C'.chart.source = (g '' D2 ∩ W) ∩ C'.chart.source := by
        rw [inter_assoc, inter_eq_right.mpr hCW]
      _ = (f '' D2 ∩ W) ∩ C'.chart.source := by rw [cCD]
      _ = f '' D2 ∩ C'.chart.source := by rw [inter_assoc, inter_eq_right.mpr hCW]
  exact ⟨transport P.gU _ P.fu8 c5i HU P.plU.continuousOn hWU,
    transport P.gV _ P.fu9 cVW HV P.plV.continuousOn hWV⟩
theorem dhr.abkB
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {f g : V2 → X} {K : Set V2}
    {region : Set X} {j : K → V2}
    (H : dhr f g K j)
    (facts : bnA f g K j)
    (hf : Qe f D2) (hg : Qe g D2)
    (ae4 : aac f D2 → aac f D2)
    (hunique : ∀ (x : aac f D2) (y : V2), y ∈ D2 →
      f x = f y → (x : V2) ≠ y → y = (ae4 x : V2))
    (hold : ∀ x ∈ D2, ∀ y ∈ D2, x ≠ y → f x = f y →
      Nonempty (aU6 e f region x y)) :
    ∀ x ∈ D2, ∀ y ∈ D2, x ≠ y → g x = g y →
      Nonempty (aU6 e g region x y) := by
  intro x hx y hy hne hxy
  have hrel : (x, y) ∈
      {v : V2 × V2 | v.1 ∈ D2 ∧ v.2 ∈ D2 ∧ g v.1 = g v.2 ∧ v.1 ≠ v.2} :=
    ⟨hx, hy, hxy, hne⟩
  rw [facts.fva] at hrel
  obtain ⟨⟨a, b⟩, ⟨hab, dN4⟩, eDQ⟩ := hrel
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eDQ
  obtain ⟨C⟩ := hold a (facts.bur a.property) b
    (facts.bur b.property) dN4 hab
  obtain ⟨C', _⟩ := H.rcr facts hf hg ae4 hunique
    a b hab dN4 C univ isOpen_univ (mem_univ _)
  exact ⟨C'⟩
end PoincareMT.aY.dO.aef
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
theorem anM.mZD
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
    (old : anM e f R) (hf : e5 e f D2)
    {A B : Set V2} {T : Set X} (hA : Qf A) (hB : Qf B)
    (hAG : A ⊆ aac f D2) (hBG : B ⊆ aac f D2)
    (hAB : Disjoint A B) (hiA : InjOn f A) (hiB : InjOn f B)
    (kL : ∀ x ∈ D2, f x ∈ T ↔ x ∈ A ∪ B) :
    ∃ (P Q : SimplicialComplex ℝ V2) (U V : Set D2) (O : Set X),
      P.faces.Finite ∧ Q.faces.Finite ∧ P.space ⊆ D2 ∧ Q.space ⊆ D2 ∧
      Disjoint P.space Q.space ∧ IsOpen U ∧ IsOpen V ∧
      (Subtype.val : D2 → V2) ⁻¹' A ⊆ U ∧
      (Subtype.val : D2 → V2) ⁻¹' B ⊆ V ∧
      Subtype.val '' U ⊆ P.space ∧ Subtype.val '' V ⊆ Q.space ∧
      IsEmbedding (fun x : P.space ↦ f x) ∧ IsEmbedding (fun x : Q.space ↦ f x) ∧
      e5 e f P.space ∧ e5 e f Q.space ∧
      IsOpen O ∧ T ⊆ O ∧ ∀ x ∈ D2, f x ∈ O → x ∈ P.space ∪ Q.space := by
  obtain ⟨W, Z, hWo, hZo, hAW, hBZ, hWZ⟩ :=
    normal_separation hA.isClosed hB.isClosed hAB
  obtain ⟨P, U, hP, hPW, hUo, hAU, hUP, hPi, bpB⟩ :=
    old.iVK hf hA hAG hiA
      (hWo.preimage continuous_subtype_val) hAW
  obtain ⟨Q, V, hQ, hQZ, hVo, hBV, hVQ, hQi, akn⟩ :=
    old.iVK hf hB hBG hiB
      (hZo.preimage continuous_subtype_val) hBZ
  have hfc : Qh (fun x : D2 ↦ f x) :=
    hf.continuousOn.comp_continuous continuous_subtype_val (fun x ↦ x.property)
  let O : Set X := ((fun x : D2 ↦ f x) '' (U ∪ V)ᶜ)ᶜ
  have hOo : IsOpen O := (((hUo.union hVo).isClosed_compl.isCompact).image hfc).isClosed.isOpen_compl
  have hTO : T ⊆ O := by
    intro y hy
    rintro ⟨x, hx, hxy⟩
    have hxT : f x ∈ T := by
      rw [show f x = y from hxy]
      exact hy
    rcases (kL x x.property).mp hxT with ha | hb
    · exact hx (Or.inl (hAU ha))
    · exact hx (Or.inr (hBV hb))
  refine ⟨P, Q, U, V, O, hP, hQ, fun _ hx ↦ (hPW hx).1,
    fun _ hx ↦ (hQZ hx).1, hWZ.mono (fun _ hx ↦ (hPW hx).2)
      (fun _ hx ↦ (hQZ hx).2), hUo, hVo, hAU, hBV, hUP, hVQ,
    hPi, hQi, bpB, akn, hOo, hTO, ?_⟩
  intro x hx hfx
  have hUV : (⟨x, hx⟩ : D2) ∈ U ∪ V := by
    by_contra hn
    exact hfx ⟨⟨x, hx⟩, hn, rfl⟩
  exact hUV.elim (fun h ↦ Or.inl (hUP ⟨⟨x, hx⟩, h, rfl⟩))
    (fun h ↦ Or.inr (hVQ ⟨⟨x, hx⟩, h, rfl⟩))
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
variable {M ι : Type*} [Qb M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
set_option maxHeartbeats 800000 in
theorem Step.aa1U
    {s t : Stage e S f r C} (step : Step s t) {R wS : Set M}
    (he : PoincareMT.aY.j3 e R) (hF : wS ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' wS))
    {base : wS} {aEH : Subgroup (Qi wS base)}
    (old : aSq t R wS base aEH)
    (a b : D) (hab : a ≠ b) (bG7 : (a : V2) ∈ Rim)
    (hpair : step.projection (step.inclusion (old.map a)) =
      step.projection (step.inclusion (old.map b)))
    {U : Set s.Carrier} (hU : IsOpen U)
    (haU : step.projection (step.inclusion (old.map a)) ∈ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (w : a3z (step.projection ∘ step.inclusion))
      (c : V3 ≃L[ℝ] C3) (Q : Qa s.Carrier V3)
      (J B₀ P C₀ K₀ K₁ B K : SimplicialComplex ℝ V3)
      (q : V3 → V2) (ρ : ℝ) (H : aCl J.space C₀.space ε)
      (G : I → t.Carrier ≃ₜ t.Carrier) (new : aSq t R wS base aEH)
      (eta : old.rim.Homotopy new.rim),
      old.map a ∈ w.left.source ∧ old.map b ∈ w.right.source ∧
      step.projection (step.inclusion (old.map a)) ∈ Q.source ∧
      Q (step.projection (step.inclusion (old.map a))) = 0 ∧
      Q.source ⊆ U ∩ w.target ∧
      (∀ k, (s.charts k).symm.trans Q ∈ jz V3) ∧
      (∀ k, (t.charts k).symm.trans (w.left.trans Q) ∈ jz V3 ∧
        (t.charts k).symm.trans (w.right.trans Q) ∈ jz V3) ∧
      (∀ y ∈ Q.source, y ∈ s.projection ⁻¹' R ↔ 0 ≤ (c (Q y)).1.1) ∧
      (∀ y ∈ Q.source, y ∈ frontier (s.projection ⁻¹' R) ↔ (c (Q y)).1.1 = 0) ∧
      J.faces.Finite ∧ J.space ⊆ Q.target ∧ (0 : V3) ∈ interior J.space ∧
      0 < ρ ∧ ball (0 : V3) ρ ⊆ interior J.space ∧
      P.space = (w.right.trans Q) '' (old.map '' Rim ∩ (w.right.trans Q).source) ∩
        J.space ∧ P.space = B₀.space ∩ {z | (c z).1.1 = 0} ∧
      C₀.space = B₀.space \ ball (0 : V3) ρ ∧ K₀.space = P.space ∧
      K₁.space = P.space ∩ (C₀.space ∪ frontier J.space) ∧
      K.faces = (fun face => face.image (H.map 1)) '' K₀.faces ∧
      K.vertices = H.map 1 '' K₀.vertices ∧
      (∀ v ∈ K₀.vertices,
        (c (H.map 1 v)).2 = 0 ↔ v ∈ K₁.vertices ∧ (c v).2 = 0) ∧
      (step.projection ∘ step.inclusion) ⁻¹' (Q.symm '' J.space) =
        (w.left.trans Q).symm '' J.space ∪ (w.right.trans Q).symm '' J.space ∧
      Qh (fun z : I × t.Carrier => G z.1 z.2) ∧
      Qh (fun z : I × t.Carrier => (G z.1).symm z.2) ∧
      (∀ x, G 0 x = x) ∧
      (∀ u, EqOn (G u)
        ((w.right.trans Q).symm ∘ H.map u ∘ (w.right.trans Q))
          (w.right.trans Q).source) ∧
      (∀ u, EqOn (G u) id ((w.right.trans Q).symm '' J.space)ᶜ) ∧
      (∀ u, EqOn (G u) id ((w.right.trans Q).symm '' C₀.space)) ∧
      (∀ u, EqOn (G u) id w.left.source) ∧
      (∀ u, (G u) ⁻¹' (t.projection ⁻¹' R) = t.projection ⁻¹' R ∧
        (G u) ⁻¹' frontier (t.projection ⁻¹' R) = frontier (t.projection ⁻¹' R) ∧
        (G u) ⁻¹' (t.projection ⁻¹' wS) = t.projection ⁻¹' wS) ∧
      (∀ u k l, (t.charts k).symm.trans
        ((G u).toOpenPartialHomeomorph.trans (t.charts l)) ∈ jz V3) ∧
      (∀ x, new.map x = G 1 (old.map x)) ∧
      new.aFh = old.aFh.trans (eta.evalAt ajf) ∧
      (∀ y ∈ Q.source,
        y ∈ (step.projection ∘ step.inclusion) '' (old.map '' D ∩ w.left.source) ↔
          0 ≤ (c (Q y)).1.1 ∧ (c (Q y)).2 = 0) ∧
      (∀ y ∈ Q.source,
        y ∈ (step.projection ∘ step.inclusion) '' (new.map '' D ∩ w.left.source) ↔
          0 ≤ (c (Q y)).1.1 ∧ (c (Q y)).2 = 0) ∧
      B.faces.Finite ∧ K.faces.Finite ∧ K ≤ B ∧
      B.space = (w.right.trans Q) '' (new.map '' D ∩ (w.right.trans Q).source) ∩
        J.space ∧
      K.space = (w.right.trans Q) '' (new.map '' Rim ∩ (w.right.trans Q).source) ∩
        J.space ∧
      K.space = B.space ∩ {z | (c z).1.1 = 0} ∧
      B.n9 q ∧ InjOn q B.space ∧ MapsTo q B.space D ∧
      (∀ z ∈ B.space, z ∈ K.space ↔ q z ∈ Rim) ∧
      (∀ edge ∈ K.faces, edge.card = 2 → ∀ z,
        z ∈ intrinsicInterior ℝ (convexHull ℝ (edge : Set V3)) →
        z ∈ interior J.space →
        ∃ face ∈ B.faces, edge ⊆ face ∧ face.card = 3 ∧
          (∀ other ∈ B.faces, edge ⊆ other → other ⊆ face) ∧
          ∀ O : Set V3, IsOpen O → z ∈ O →
            ∃ V : Set V3, IsOpen V ∧ z ∈ V ∧ V ⊆ O ∩ interior J.space ∧
              ∀ x ∈ V, x ∈ B.space ↔ x ∈ convexHull ℝ (face : Set V3)) ∧
      Nonempty (gTE old.map (w.right.trans Q) c J C₀ B q ε H) ∧
      ∃ (Z : SimplicialComplex ℝ (V2 × V2)) (E : SimplicialComplex ℝ V2)
        (first : Z.space ≃ₜ E.space),
        Z.faces.Finite ∧ E.faces.Finite ∧
        Z.space = {z | z.1 ∈ D ∧ z.2 ∈ D ∧
          step.projection (step.inclusion (new.map z.1)) =
            step.projection (step.inclusion (new.map z.2)) ∧ z.1 ≠ z.2} ∧
        E.space = {x | x ∈ D ∧ ∃ y ∈ D, x ≠ y ∧
          step.projection (step.inclusion (new.map x)) =
            step.projection (step.inclusion (new.map y))} ∧
        first.f8 ∧ first.symm.f8 ∧
        ∀ z : Z.space, (first z : V2) = z.val.1 := by
  classical
  obtain ⟨w, c, Q, J, B₀, P, C₀, R₀, B₁, K₀, K₁, L, q₀, ρ, δ,
    ha, hb, haQ, hQzero, hQU, akn, bfn, wD, cW, aer,
    hJ, _hcv, hJQ, _hzeroJ, _hρ, _hball, hclosed, _hB₀, _hP, _hC₀, dTf, hPs,
    _hPr, _hC₀s, _hq₀, _hq₀i, kht, hright, hleft, lW,
    _hR₀, _hR₀J, _hB₁R₀, _hB₁s, _hqB₁, _hK₀B₁, _hK₀s, _hK₁K₀,
    _hK₁s, _hfull, _hL, _hLs, oL, _hδ, _hmargin, cpz⟩ :=
    step.aa1V
      he hF hopen old a b hab bG7 hpair hU haU
  obtain ⟨H, _hH, ju, _hsigns, _hzero, _hfaces, _hbranchfaces, _hposition,
    B, K, hB, hK, hKB, _hprotected, _hBfaces, dWP, mPE, hBs, hKs, hqB, hqi,
    G, new, eta, hG, apS, aoQ, _hformula, anQ, _hGprotected, bU0,
    bEa, anu, b3n, abf, himage, eCM,
    Z, E, first, hZ, hE, hZs, hEs, fO, eCN, dt2⟩ := cpz ε hε
  let T := w.right.trans Q
  let q := q₀ ∘ (H.map 1).symm
  have cMi : InjOn q B.space := hqi
  have cRT : B.n9 q := hqB
  have hinv (z : V3) (hz : z ∈ B.space) : (H.map 1).symm z ∈ B₀.space := by
    obtain ⟨x, hx, rfl⟩ := hBs.subset hz
    simpa only [(H.map 1).symm_apply_apply] using hx
  have hqD : MapsTo q B.space D := fun _ hz => kht (hinv _ hz)
  have bg8 : q '' B.space = q₀ '' B₀.space := by
    rw [hBs, image_image]
    congr 1
    funext x
    exact congrArg q₀ ((H.map 1).symm_apply_apply x)
  have a0F : K.space = B.space ∩ {z | (c z).1.1 = 0} := by
    rw [hKs, hPs, hBs]
    ext z
    constructor
    · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
      exact ⟨mem_image_of_mem (H.map 1) hx, (ju 1 x).trans hx0⟩
    · rintro ⟨⟨x, hx, rfl⟩, hz⟩
      exact ⟨x, ⟨hx, (ju 1 x).symm.trans hz⟩, rfl⟩
  have cMh (z : V3) (hz : z ∈ B.space) : z ∈ K.space ↔ q z ∈ Rim := by
    have hmem : z ∈ K.space ↔ (H.map 1).symm z ∈ P.space := by
      rw [hKs]
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa only [(H.map 1).symm_apply_apply] using hx
      · intro h
        exact ⟨(H.map 1).symm z, h, (H.map 1).apply_symm_apply z⟩
    exact hmem.trans (lW _ (hinv z hz))
  have f8q : new.map '' D ∩ w.left.source = old.map '' D ∩ w.left.source := by
    ext x
    constructor
    · rintro ⟨⟨y, hy, hyx⟩, hx⟩
      have he : G 1 (old.map y) = x := (b3n y).symm.trans hyx
      have hold : old.map y = x := (G 1).injective (he.trans (bU0 1 hx).symm)
      exact ⟨⟨y, hy, hold⟩, hx⟩
    · rintro ⟨⟨y, hy, rfl⟩, hx⟩
      exact ⟨⟨y, hy, (b3n y).trans (bU0 1 hx)⟩, hx⟩
  have k9 (edge : Finset V3) (u6 : edge ∈ K.faces) (he2 : edge.card = 2)
      (z : V3) (hze : z ∈ intrinsicInterior ℝ (convexHull ℝ (edge : Set V3)))
      (hzJ : z ∈ interior J.space) :
      ∃ face ∈ B.faces, edge ⊆ face ∧ face.card = 3 ∧
        (∀ other ∈ B.faces, edge ⊆ other → other ⊆ face) ∧
        ∀ O : Set V3, IsOpen O → z ∈ O →
          ∃ V : Set V3, IsOpen V ∧ z ∈ V ∧ V ⊆ O ∩ interior J.space ∧
            ∀ x ∈ V, x ∈ B.space ↔ x ∈ convexHull ℝ (face : Set V3) := by
    have heB := hKB u6
    have hzK := K.convexHull_subset_space u6 (intrinsicInterior_subset hze)
    have hzB := SimplicialComplex.zV hKB hzK
    have mPF : q z ∈ Rim := (cMh z hzB).mp hzK
    have mPG : (H.map 1).symm z ∈ interior J.space := by
      have hi := ((H.map 1).image_interior J.space).trans (congrArg interior (H.carrier 1))
      obtain ⟨x, hx, rfl⟩ := hi.symm.subset hzJ
      simpa only [(H.map 1).symm_apply_apply] using hx
    have u7 := hright _ (hinv z hzB)
    let N := cRT.afc cMi
    have hN : N.faces.Finite := cRT.apx cMi hB
    have hNs : N.space = q₀ '' B₀.space :=
      (cRT.akX cMi).trans bg8
    have hND : N.space ⊆ D := by
      rw [cRT.akX cMi]
      rintro _ ⟨x, hx, rfl⟩
      exact hqD hx
    have hqz : q z ∈ closure (interior N.space) := by
      let V := T.source ∩ T ⁻¹' interior J.space
      have hV : IsOpen V := T.isOpen_inter_preimage isOpen_interior
      have hpre : IsOpen ((fun x : D => old.map x) ⁻¹' V) :=
        hV.preimage old.embedding.continuous
      obtain ⟨O, hO, ehj⟩ := isOpen_induced_iff.mp hpre
      have hpoint : q z ∈ O := by
        have hxV : (⟨q z, hqD hzB⟩ : D) ∈ (fun x : D => old.map x) ⁻¹' V := by
          change old.map (q z) ∈ V
          refine ⟨u7.1, ?_⟩
          change T (old.map (q₀ ((H.map 1).symm z))) ∈ interior J.space
          rw [u7.2]
          exact mPG
        exact ehj.symm.subset hxV
      have hcover : D ∩ O ⊆ N.space := by
        intro x hx
        have hxV : old.map x ∈ V :=
          ehj.subset (show (⟨x, hx.1⟩ : D) ∈ Subtype.val ⁻¹' O from hx.2)
        have jU : T (old.map x) ∈ B₀.space := dTf.symm.subset
          ⟨⟨old.map x, ⟨mem_image_of_mem old.map hx.1, hxV.1⟩, rfl⟩,
            interior_subset hxV.2⟩
        rw [hNs]
        exact ⟨T (old.map x), jU, hleft x hx.1 hxV.1 (interior_subset hxV.2)⟩
      have hlocal : interior D ∩ O ⊆ interior N.space :=
        interior_maximal (fun x hx => hcover ⟨interior_subset hx.1, hx.2⟩)
          (isOpen_interior.inter hO)
      apply closure_mono hlocal
      apply hO.closure_inter
      refine ⟨?_, hpoint⟩
      rw [interior_closedBall _ one_ne_zero, closure_ball _ one_ne_zero]
      exact hqD hzB
    have n8 (u : Finset V3) (hu : u ∈ B.faces) : u.image q ∈ N.faces :=
      (cRT.aNm cMi (B.subset_space hu)).mpr hu
    have hcard (u : Finset V3) (hu : u ∈ B.faces) : (u.image q).card = u.card :=
      Finset.card_image_iff.mpr (cMi.mono (B.subset_space hu))
    have bH1 : q z ∈ intrinsicInterior ℝ (convexHull ℝ (edge.image q : Set V2)) := by
      obtain ⟨a, ha⟩ := cRT edge heB
      have hai : InjOn a (convexHull ℝ (edge : Set V3)) := by
        intro x hx y hy hxy
        exact cMi (B.convexHull_subset_space heB hx) (B.convexHull_subset_space heB hy)
          ((ha hx).trans (hxy.trans (ha hy).symm))
      have hspan := a.toAffineMap.bYI
        (convex_convexHull ℝ (edge : Set V3)) ⟨z, intrinsicInterior_subset hze⟩ hai
      rw [Finset.coe_image, ← cRT.image_convexHull heB, ha.image_eq,
        ha (intrinsicInterior_subset hze), ← intrinsicClosure_sdiff_intrinsicFrontier]
      refine ⟨subset_intrinsicClosure (mem_image_of_mem a (intrinsicInterior_subset hze)), ?_⟩
      intro afW
      have mPH := a.toAffineMap.dtp
        (convexHull ℝ (edge : Set V3)) hspan
      obtain ⟨y, hy, hyz⟩ := mPH.subset afW
      have iNN : y ∈ affineSpan ℝ (convexHull ℝ (edge : Set V3)) :=
        intrinsicClosure_subset_affineSpan (by
          rw [← intrinsicClosure_sdiff_intrinsicInterior] at hy
          exact hy.1)
      have heq : y = z := hspan iNN
        (subset_affineSpan ℝ _ (intrinsicInterior_subset hze)) hyz
      rw [heq, ← intrinsicClosure_sdiff_intrinsicInterior] at hy
      exact hy.2 hze
    obtain ⟨mPI, cEy, fuS, iQ4⟩ :=
      N.ftb hN hqz
    change mPI ∈ (cRT.afc cMi).faces at cEy
    rw [cRT.aq0 cMi] at cEy
    obtain ⟨face, cpB, rfl⟩ := cEy
    have dgV : face.card = 3 := by
      rw [hcard face cpB] at fuS
      simpa using fuS
    have e1O : z ∈ convexHull ℝ (face : Set V3) := by
      rw [Finset.coe_image, ← cRT.image_convexHull cpB] at iQ4
      obtain ⟨y, hy, hyz⟩ := iQ4
      exact cMi (B.convexHull_subset_space cpB hy) hzB hyz ▸ hy
    have hef : edge ⊆ face := B.aIr heB cpB hze e1O
    have hunique (other : Finset V3) (abZ : other ∈ B.faces)
        (heo : edge ⊆ other) (ho3 : other.card = 3) : other = face := by
      by_contra hne
      have mPJ : other.image q ≠ face.image q := by
        intro heq
        apply hne
        apply Finset.coe_injective
        apply (cMi.image_eq_image_iff (B.subset_space abZ) (B.subset_space cpB)).mp
        exact (Finset.coe_image.symm.trans
          (congrArg (fun a : Finset V2 => (a : Set V2)) heq)).trans Finset.coe_image
      have hinterior := N.fte
        (by rw [hcard edge heB, he2]; simp)
        (n8 other abZ) (n8 face cpB)
        (by rw [hcard other abZ, ho3]; simp)
        (by rw [hcard face cpB, dgV]; simp)
        (Finset.image_subset_image heo) (Finset.image_subset_image hef) mPJ bH1
      have mPK : q z ∈ frontier D := by
        rw [frontier_closedBall _ one_ne_zero]
        exact mPF
      exact mPK.2 (interior_mono hND hinterior)
    have aJ2 (other : Finset V3) (abZ : other ∈ B.faces)
        (heo : edge ⊆ other) : other ⊆ face := by
      have j4 : other.card ≤ 3 := by
        simpa using cRT.cwR cMi abZ
      have jG := Finset.card_le_card heo
      by_cases htwo : other.card = 2
      · have heq : edge = other := Finset.eq_of_subset_of_card_le heo (by omega)
        exact heq ▸ hef
      · have aGy : other.card = 3 := by omega
        rw [hunique other abZ heo aGy]
    refine ⟨face, cpB, hef, dgV, aJ2, ?_⟩
    intro O hO hzO
    obtain ⟨V, hV, hzV, o7⟩ := B.dXP
      hB heB cpB cpB (fun u hu heu => Or.inl (aJ2 u hu heu)) hze
    refine ⟨V ∩ (O ∩ interior J.space), hV.inter (hO.inter isOpen_interior),
      ⟨hzV, hzO, hzJ⟩, inter_subset_right, ?_⟩
    intro x hx
    simpa only [union_self] using o7 x hx.1
  refine ⟨w, c, Q, J, B₀, P, C₀, K₀, K₁, B, K, q, ρ, H, G, new, eta,
    ha, hb, haQ, hQzero, hQU, akn, bfn, wD, cW,
    hJ, hJQ, _hzeroJ, _hρ, _hball, _hPr, hPs, _hC₀s, _hK₀s, _hK₁s,
    dWP, mPE, _hzero, oL, hG, apS, aoQ, _hformula,
    anQ, _hGprotected, bU0, bEa, anu, b3n, abf, aer, ?_, hB, hK, hKB,
    hBs.trans himage.symm, hKs.trans eCM.symm, a0F, cRT, cMi, hqD,
    cMh, k9, ?_, Z, E, first, hZ, hE, hZs, hEs, fO, eCN, dt2⟩
  · intro y hy
    rw [f8q]
    exact aer y hy
  · refine ⟨{
      ambient := R₀
      sheet := B₁
      parameter := q₀
      radius := ρ
      radius_pos := _hρ
      mPh := hclosed
      ci5 := by rw [_hB₁s]; exact _hC₀s
      ci7 := _hR₀
      q0I := _hR₀J
      eCK := _hB₁R₀
      fuM := _hB₁s.trans dTf
      bYV := _hqB₁
      c49 := _hq₀i.mono _hB₁s.subset
      f8i := kht.mono _hB₁s.subset Subset.rfl
      fuN := fun z hz => hright z (_hB₁s.subset hz)
      f8j := hleft
      fuO := ?_
      fuP := _hH
      khk := ju
      mPi := _hsigns
      ehi := _hbranchfaces
      f8k := _hBfaces
      mPj := rfl }⟩
    intro z hz
    have q0X := _hB₁s.subset hz
    rw [← lW z q0X, hPs]
    exact ⟨fun h => ⟨q0X, h⟩, fun h => h.2⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
theorem q02
    (J K B : SimplicialComplex ℝ V3) (hK : K.faces.Finite)
    (q : V3 → V2) (hq : K.n9 q) (hi : InjOn q K.space)
    (ell region : V3 →L[ℝ] ℝ)
    (hint : ∀ x ∈ K.space, x ∈ interior J.space → 0 < region x →
      q x ∈ interior (q '' K.space))
    {P₀ : Set V3} {ε : ℝ} (H : aCl J.space P₀ ε)
    (hH : K.n9 (H.map 1))
    (wD : ∀ x, region (H.map 1 x) = region x)
    (hzero : ∀ face ∈ K.faces, (∀ v ∈ face, ell (H.map 1 v) = 0) →
      ∀ v ∈ face, ell v = 0)
    (q7 : B.faces = (fun face ↦ face.image (H.map 1)) '' K.faces)
    (bt7 : ∀ x ∈ K.space, x ∈ interior J.space → 0 < region x → ell x = 0 →
      x ∈ closure (K.space ∩ {y | 0 < ell y})) :
    ∀ p ∈ B.space, p ∈ interior J.space → 0 < region p → ell p = 0 →
      (∃ v ∈ K.vertices, ell v = 0 ∧ H.map 1 v = p) ∨
      (∃ edge ∈ K.faces, edge.card = 2 ∧ (∀ v ∈ edge, ell v = 0) ∧
        (∀ v ∈ edge, ell (H.map 1 v) = 0) ∧
        p ∈ H.map 1 '' intrinsicInterior ℝ (convexHull ℝ (edge : Set V3))) ∨
      ∀ O : Set V3, IsOpen O → p ∈ O →
        ∃ T : Qa V3 C3,
          p ∈ T.source ∧ T.source ⊆ O ∧ T p = 0 ∧
          k7 T T.source ∧
          k7 T.symm T.target ∧
          (∀ x ∈ T.source, x ∈ B.space ↔ (T x).1.1 = 0) ∧
          ∀ x ∈ T.source, ell x = (T x).2 := by
  classical
  let c := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  have hcq : K.n9 (c ∘ q) :=
    hq.postcomp c.toContinuousLinearMap.toContinuousAffineMap
  have q1e : InjOn (c ∘ q) K.space := c.injective.comp_injOn hi
  have ey5 (x : V3) (hx : x ∈ K.space) (hxJ : x ∈ interior J.space)
      (hxR : 0 < region x) : (c ∘ q) x ∈ interior ((c ∘ q) '' K.space) := by
    have h := c.toHomeomorph.image_interior (q '' K.space)
    change c '' interior (q '' K.space) = interior (c '' (q '' K.space)) at h
    have hm := mem_image_of_mem c (hint x hx hxJ hxR)
    rw [h] at hm
    simpa only [image_image, Function.comp_def] using hm
  have hHi : InjOn (H.map 1) K.space := (H.map 1).injective.injOn
  let A := hH.afc hHi
  have hBA : B = A := by
    apply SimplicialComplex.ext
    exact q7.trans (hH.aq0 hHi).symm
  have hB : B.faces.Finite := hBA ▸ hH.apx hHi hK
  have hBs : B.space = H.map 1 '' K.space :=
    (congrArg SimplicialComplex.space hBA).trans (hH.akX hHi)
  have hleft : LeftInvOn (H.map 1).symm (H.map 1) K.space :=
    fun x _ ↦ (H.map 1).symm_apply_apply x
  have u7 : B.n9 ((c ∘ q) ∘ (H.map 1).symm) := by
    rw [hBA]
    exact hH.fuV hcq hHi hleft
  have dYK : InjOn ((c ∘ q) ∘ (H.map 1).symm) B.space := by
    rw [hBA]
    exact hH.gTO hHi q1e hleft
  have mP8 : ((c ∘ q) ∘ (H.map 1).symm) '' B.space = (c ∘ q) '' K.space := by
    rw [hBs, image_image]
    congr 1
    funext x
    exact congrArg (c ∘ q) ((H.map 1).symm_apply_apply x)
  intro p hp hpJ hpR hpzero
  let x := (H.map 1).symm p
  have hxK : x ∈ K.space := by
    obtain ⟨y, hy, rfl⟩ := hBs.subset hp
    simpa only [x, (H.map 1).symm_apply_apply] using hy
  have hxp : H.map 1 x = p := (H.map 1).apply_symm_apply p
  have hxJ : x ∈ interior J.space := by
    have hinterior : H.map 1 '' interior J.space = interior J.space :=
      ((H.map 1).image_interior J.space).trans (congrArg interior (H.carrier 1))
    obtain ⟨y, hy, hyp⟩ := hinterior.symm.subset hpJ
    exact ((H.map 1).injective (hxp.trans hyp.symm)).symm ▸ hy
  have hxR : 0 < region x := by rw [← wD x, hxp]; exact hpR
  obtain ⟨face, hf, hxf⟩ := K.aYl hK hxK
  by_cases hz : ∀ v ∈ face, ell (H.map 1 v) = 0
  · have hfzero := hzero face hf hz
    have amE : ell x = 0 := convexHull_min hfzero
      ((convex_singleton (0 : ℝ)).linear_preimage ell.toLinearMap) (intrinsicInterior_subset hxf)
    have hcard := q1f K hK hcq q1e ell hf hfzero hxf
      (bt7 x hxK hxJ hxR amE)
    have hpos := Finset.card_pos.mpr (K.nonempty_of_mem_faces hf)
    by_cases hone : face.card = 1
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hone
      have hxv : x = v := by
        simpa only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] using
          intrinsicInterior_subset hxf
      exact Or.inl ⟨v, K.ala hf (Finset.mem_singleton_self v),
        hfzero v (Finset.mem_singleton_self v), hxv ▸ hxp⟩
    · exact Or.inr (Or.inl ⟨face, hf, by omega, hfzero, hz, x, hxf, hxp⟩)
  · right; right
    intro O hO hpO
    have hfree (s : Finset V3) (hs : s ∈ B.faces)
        (hps : p ∈ convexHull ℝ (s : Set V3)) : ∃ v ∈ s, ell v ≠ 0 := by
      rw [q7] at hs
      obtain ⟨t, ht, rfl⟩ := hs
      rw [Finset.coe_image, ← hH.image_convexHull ht] at hps
      obtain ⟨y, hyt, hyp⟩ := hps
      have hxy : x = y := (H.map 1).injective (hxp.trans hyp.symm)
      have hft := K.aIr hf ht hxf (hxy.symm ▸ hyt)
      push Not at hz
      obtain ⟨v, hv, aom⟩ := hz
      exact ⟨H.map 1 v, Finset.mem_image.mpr ⟨v, hft hv, rfl⟩, aom⟩
    have mP9 : ((c ∘ q) ∘ (H.map 1).symm) p ∈
        interior (((c ∘ q) ∘ (H.map 1).symm) '' B.space) := by
      rw [mP8]
      exact ey5 x hxK hxJ hxR
    exact q1g B hB u7 dYK ell hp hpzero
      mP9 hfree hO hpO
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
theorem aa1b
    {X Y ι : Type*} [Qb X] [Qb Y]
    (charts : ι → Qa Y V3) (p : X → Y) (w : a3z p)
    (A : Set X) (Q : Qa Y V3) (c : V3 ≃L[ℝ] C3)
    (J K : Set V3) (region W : Set Y)
    (iOY : Q.source ⊆ region) (hQw : Q.source ⊆ w.target)
    (akn : ∀ k, (charts k).symm.trans Q ∈ jz V3)
    (hJ : J ⊆ Q.target)
    (hleft : ∀ y ∈ Q.source, y ∈ p '' (A ∩ w.left.source) ↔ (c (Q y)).2 = 0)
    (hK : (w.right.trans Q) '' (A ∩ (w.right.trans Q).source) ∩ J = K)
    {z : V3} (hzJ : z ∈ interior J)
    (T : Qa V3 C3) (hzT : z ∈ T.source) (hTz : T z = 0)
    (hTs : T.source ⊆ interior J ∩ (Q.target ∩ Q.symm ⁻¹' W))
    (aw1 : k7 T T.source)
    (hTK : ∀ x ∈ T.source, x ∈ K ↔ (T x).1.1 = 0)
    (ju : ∀ x ∈ T.source, (c x).2 = (T x).2) :
    ∃ B : Qa Y V3,
      Q.symm z ∈ B.source ∧ B (Q.symm z) = 0 ∧
      B.source ⊆ W ∩ (Q.source ∩ region) ∧
      (∀ k, (charts k).symm.trans B ∈ jz V3) ∧
      p ⁻¹' B.source = (w.left.source ∩ p ⁻¹' B.source) ∪
        (w.right.source ∩ p ⁻¹' B.source) ∧
      (∀ y ∈ B.source, y ∈ p '' (A ∩ w.left.source) ↔ (c (B y)).2 = 0) ∧
      ∀ y ∈ B.source, y ∈ p '' (A ∩ w.right.source) ↔ (c (B y)).1.1 = 0 := by
  let B := Q.trans (T.trans c.symm.toHomeomorph.toOpenPartialHomeomorph)
  have hzB : Q.symm z ∈ B.source := by
    refine ⟨Q.map_target (hJ (interior_subset hzJ)), ?_, mem_univ _⟩
    change Q (Q.symm z) ∈ T.source
    rwa [Q.right_inv (hJ (interior_subset hzJ))]
  have hvalue (y : Y) : c (B y) = T (Q y) := c.apply_symm_apply _
  have hsource (y : Y) (hy : y ∈ B.source) : y ∈ W ∩ (Q.source ∩ region) := by
    have hW : Q.symm (Q y) ∈ W := (hTs hy.2.1).2.2
    rw [Q.left_inv hy.1] at hW
    exact ⟨hW, hy.1, iOY hy.1⟩
  refine ⟨B, hzB, ?_, hsource, ?_, ?_, ?_, ?_⟩
  · change c.symm (T (Q (Q.symm z))) = 0
    rw [Q.right_inv (hJ (interior_subset hzJ)), hTz, map_zero]
  · intro k
    apply (amL _).mpr
    have hf := (adV
      c.symm.toContinuousLinearMap.toContinuousAffineMap isOpen_univ).comp aw1
    exact (hf.comp (akn k).1).mono ((charts k).symm.trans B).open_source
      (fun x hx ↦ ⟨⟨hx.1, hx.2.1⟩, hx.2.2.1, mem_univ _⟩)
  · ext x
    constructor
    · intro hx
      rcases w.aS1.subset (hQw (hsource _ hx).2.1) with hl | hr
      · exact Or.inl ⟨hl, hx⟩
      · exact Or.inr ⟨hr, hx⟩
    · exact fun h ↦ h.elim And.right And.right
  · intro y hy
    rw [hleft y hy.1, hvalue, ju (Q y) hy.2.1]
  · intro y hy
    have hyJ : Q y ∈ J := interior_subset (hTs hy.2.1).1
    have hright : y ∈ p '' (A ∩ w.right.source) ↔ Q y ∈ K := by
      rw [← hK]
      constructor
      · rintro ⟨x, ⟨hxA, hxw⟩, hxy⟩
        refine ⟨⟨x, ⟨hxA, hxw, ?_⟩, ?_⟩, hyJ⟩
        · change w.right x ∈ Q.source
          rw [congrFun w.arF x, hxy]
          exact hy.1
        · change Q (w.right x) = Q y
          rw [congrFun w.arF x, hxy]
      · rintro ⟨⟨x, ⟨hxA, hxT⟩, hxy⟩, _⟩
        refine ⟨x, ⟨hxA, hxT.1⟩, ?_⟩
        have hxQ : w.right x ∈ Q.source := hxT.2
        rw [congrFun w.arF x] at hxQ
        apply Q.injOn hxQ hy.1
        change Q (w.right x) = Q y at hxy
        rwa [congrFun w.arF x] at hxy
    rw [hright, hvalue]
    exact hTK (Q y) hy.2.1
theorem mLy
    {Y ι : Type*} [Qb Y]
    (charts : ι → Qa Y V3) (c : V3 ≃L[ℝ] C3)
    (T : Qa Y V3)
    (aw1 : ∀ k, (charts k).symm.trans T ∈ jz V3) :
    ∃ B : Qa Y V3,
      B.source = T.source ∧ (∀ y, T y = 0 → B y = 0) ∧
      (∀ k, (charts k).symm.trans B ∈ jz V3) ∧
      (∀ y, (c (B y)).2 = (c (T y)).1.1) ∧
      ∀ y, (c (B y)).1.1 = (c (T y)).2 := by
  let swap : C3 ≃L[ℝ] C3 :=
    { toFun := fun z ↦ ((z.2, z.1.2), z.1.1)
      invFun := fun z ↦ ((z.2, z.1.2), z.1.1)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let L := (c.trans swap).trans c.symm
  let B := T.trans L.toHomeomorph.toOpenPartialHomeomorph
  have hBs : B.source = T.source := by ext y; simp [B]
  refine ⟨B, hBs, ?_, ?_, ?_, ?_⟩
  · intro y hy
    change L (T y) = 0
    rw [hy, map_zero]
  · intro k
    apply (amL _).mpr
    have hcomp := (adV
      L.toContinuousLinearMap.toContinuousAffineMap isOpen_univ).comp (aw1 k).1
    exact hcomp.mono ((charts k).symm.trans B).open_source
      (fun y hy ↦ ⟨⟨hy.1, hBs.subset hy.2⟩, mem_univ _⟩)
  · intro y
    change (c (c.symm (swap (c (T y))))).2 = _
    rw [c.apply_symm_apply]
    rfl
  · intro y
    change (c (c.symm (swap (c (T y))))).1.1 = _
    rw [c.apply_symm_apply]
    rfl
end PoincareMT.aY.dO
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "E" => (V1 × V2)
local notation "D1" => closedBall (0 : V1) 1
local notation "Q1" => sphere (0 : V1) 1
local notation "Q2" => sphere (0 : V2) 1
variable (L : Submodule ℤ V2) {α : Type*}
  {e : α → Qa (lY (Fin 1) (Fin 2) L) V3}
  (T : dID L e)
local notation "pi" => awr (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
def b6M : Set (lY (Fin 1) (Fin 2) L) :=
  T.surface ∪ aCn (Fin 1) (Fin 2) L (3 / 2)
def cVL : Set E :=
  (D1 ×ˢ closedBall (0 : V2) 2) ∩ pi ⁻¹' b6M L T
def f8a : Set E :=
  (D1 ×ˢ closedBall (0 : V2) 2) ∩ pi ⁻¹' T.surface
theorem aa0C :
    f8a L T ⊆ (D1 ×ˢ closedBall (0 : V2) 2) \
      (D1 ×ˢ closedBall (0 : V2) 1) :=
  fun x hx ↦ ⟨hx.1, fun aj8 ↦ (T.inside hx.2).2 ⟨x, aj8, rfl⟩⟩
theorem fuH :
    b6M L T ⊆ bD1 (Fin 1) (Fin 2) L 2 := by
  intro y hy
  rcases hy with hy | ⟨x, hx, rfl⟩
  · exact (T.inside hy).1
  · exact ⟨x, ⟨sphere_subset_closedBall hx.1,
      closedBall_subset_closedBall (by norm_num : (3 / 2 : ℝ) ≤ 2) hx.2⟩, rfl⟩
theorem mOB :
    b6M L T ∩ frontier R = aCn (Fin 1) (Fin 2) L (3 / 2) := by
  apply Subset.antisymm
  · intro y hy
    rcases hy.1 with hyT | hyA
    · let x := T.parametrization.symm ⟨y, hyT⟩
      have hpx : (T.parametrization x : lY (Fin 1) (Fin 2) L) = y :=
        congrArg Subtype.val (T.parametrization.apply_symm_apply ⟨y, hyT⟩)
      have hxQ : (x : E).1 ∈ Q1 := (T.e16 x).mp (hpx.symm ▸ hy.2)
      have hval : y = pi ((x : E).1, (3 / 2 : ℝ) • (x : E).2) := by
        rw [← hpx, ← T.map_eq x]
        exact T.brW x ⟨hxQ, x.property.2⟩
      refine ⟨((x : E).1, (3 / 2 : ℝ) • (x : E).2), ⟨hxQ, ?_⟩, hval.symm⟩
      rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.mp x.property.2]
      norm_num
    · exact hyA
  · rintro y ⟨x, hx, rfl⟩
    refine ⟨Or.inr ⟨x, hx, rfl⟩, ?_⟩
    rw [p7, frontier_prod_univ_eq, frontier_closedBall _ one_ne_zero]
    exact ⟨hx.1, mem_univ _⟩
variable {h : Qa E V3}
  (retained : aQR (Fin 1) (Fin 2) L e h)
include retained
theorem aa0D :
    f8a L T ⊆ D1 ×ˢ ball (0 : V2) 2 := by
  intro x hx
  obtain ⟨y, hy, heq⟩ := T.iQw hx.2
  exact retained.cEw ⟨hy.1, ball_subset_closedBall hy.2⟩ hx.1 heq ▸ hy
theorem iQA :
    cVL L T ∩ frontier (D1 ×ˢ (univ : Set V2)) =
      Q1 ×ˢ closedBall (0 : V2) (3 / 2) := by
  apply Subset.antisymm
  · intro x hx
    have hpi := (mOC (L := L) x).mpr hx.2
    obtain ⟨y, hy, heq⟩ := (mOB L T).subset ⟨hx.1.2, hpi⟩
    have hy2 : y ∈ D1 ×ˢ closedBall (0 : V2) 2 :=
      ⟨sphere_subset_closedBall hy.1,
        closedBall_subset_closedBall (by norm_num : (3 / 2 : ℝ) ≤ 2) hy.2⟩
    exact retained.cEw hy2 hx.1.1 heq ▸ hy
  · intro x hx
    refine ⟨⟨⟨sphere_subset_closedBall hx.1,
      closedBall_subset_closedBall (by norm_num : (3 / 2 : ℝ) ≤ 2) hx.2⟩,
      Or.inr ⟨x, hx, rfl⟩⟩, ?_⟩
    rw [frontier_prod_univ_eq, frontier_closedBall _ one_ne_zero]
    exact ⟨hx.1, mem_univ _⟩
theorem mOr :
    cVL L T = f8a L T ∪
      (Q1 ×ˢ closedBall (0 : V2) (3 / 2)) := by
  apply Subset.antisymm
  · intro x hx
    rcases hx.2 with hxK | hxA
    · exact Or.inl ⟨hx.1, hxK⟩
    · obtain ⟨y, hy, heq⟩ := hxA
      have hy2 : y ∈ D1 ×ˢ closedBall (0 : V2) 2 :=
        ⟨sphere_subset_closedBall hy.1,
          closedBall_subset_closedBall (by norm_num : (3 / 2 : ℝ) ≤ 2) hy.2⟩
      exact Or.inr (retained.cEw hy2 hx.1 heq ▸ hy)
  · rintro x (hx | hx)
    · exact ⟨hx.1, Or.inl hx.2⟩
    · exact ((iQA L T retained).symm.subset hx).1
theorem aa0E :
    f8a L T ∩ (Q1 ×ˢ (univ : Set V2)) ⊆
      Q1 ×ˢ closedBall (0 : V2) (3 / 2) := by
  intro x hx
  apply (iQA L T retained).subset
  refine ⟨⟨hx.1.1, Or.inl hx.1.2⟩, ?_⟩
  simpa only [frontier_prod_univ_eq, frontier_closedBall _ one_ne_zero] using hx.2
theorem khd : b6M L T ⊆ (e retained.index).source := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := fuH L T hy
  exact retained.contains x hx
theorem mOD
    (hsource : D1 ×ˢ (univ : Set V2) ⊆ h.source) :
    h.symm '' ((e retained.index) '' b6M L T) = cVL L T := by
  apply Subset.antisymm
  · rintro x ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨z, hz, rfl⟩ := fuH L T hy
    rw [retained.formula z hz, h.left_inv (hsource ⟨hz.1, mem_univ _⟩)]
    exact ⟨hz, hy⟩
  · intro x hx
    refine ⟨(e retained.index) (pi x), ⟨pi x, hx.2, rfl⟩, ?_⟩
    rw [retained.formula x hx.1, h.left_inv (hsource ⟨hx.1.1, mem_univ _⟩)]
omit retained in
theorem aa0B [Ql L] :
    Qf (f8a L T) := by
  let : CompactSpace (D1 ×ˢ Q2) := isCompact_iff_compactSpace.mp
    ((isCompact_closedBall (0 : V1) 1).prod (isCompact_sphere (0 : V2) 1))
  let : CompactSpace T.surface := T.parametrization.compactSpace
  have hT : Qf T.surface := isCompact_iff_compactSpace.mpr inferInstance
  exact ((isCompact_closedBall (0 : V1) 1).prod (isCompact_closedBall (0 : V2) 2)).inter_right
    (hT.isClosed.preimage iQB)
omit retained in
theorem aa0A : pi '' f8a L T = T.surface := by
  apply Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    exact hx.2
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := (T.inside hy).1
    exact ⟨x, ⟨hx, hy⟩, rfl⟩
theorem mOq [Ql L]
    (he : j3 e R) (hsource : D1 ×ˢ (univ : Set V2) ⊆ h.source)
    (s : oG e (b6M L T)) :
    ∃ U : Set E, IsOpen U ∧ Bornology.IsBounded U ∧
      frontier U = cVL L T ∧ frontier (closure U) = cVL L T := by
  let a : E ≃L[ℝ] V3 := ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  obtain ⟨b, hb, _⟩ := s.q0l he.compatible retained.index
    (khd L T retained)
  obtain ⟨flat⟩ := q0m b hb
  have htarget : (e retained.index) '' b6M L T ⊆ h.target := by
    rintro y ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := fuH L T hz
    rw [retained.formula x hx]
    exact h.mapsTo (hsource ⟨hx.1, mem_univ _⟩)
  obtain ⟨mOE⟩ := flat.q0n h a htarget
  change bh0
    (a '' (h.symm '' ((e retained.index) '' b6M L T))) at mOE
  rw [mOD L T retained hsource] at mOE
  obtain ⟨U, _, hU, _, _, _, _, _, cW, _, _, _, hcompact, hclosure, _⟩ :=
    mOE.iMT
  have bBP : Qf (closure (a ⁻¹' U)) := by
    change IsCompact (closure (a.toHomeomorph ⁻¹' U))
    rw [← a.toHomeomorph.preimage_closure]
    exact a.toHomeomorph.isCompact_preimage.mpr hcompact
  refine ⟨a ⁻¹' U, hU.preimage a.continuous,
    bBP.isBounded.subset subset_closure, ?_, ?_⟩
  · change frontier (a.toHomeomorph ⁻¹' U) = cVL L T
    rw [← a.toHomeomorph.preimage_frontier, cW]
    exact preimage_image_eq _ a.injective
  · change frontier (closure (a.toHomeomorph ⁻¹' U)) = cVL L T
    rw [← a.toHomeomorph.preimage_closure, ← a.toHomeomorph.preimage_frontier, hclosure]
    exact preimage_image_eq _ a.injective
end PoincareMT.aY.dO.afx
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dO.ehe
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "E" => (V2 × V1)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
variable (L : Submodule ℤ V1) {α : Type*}
  {e : α → Qa (lY (Fin 2) (Fin 1) L) V3}
  (T : dYE L e)
local notation "pi" => awr (Fin 2) (Fin 1) L
local notation "R" => p7 (Fin 2) (Fin 1) L
def b6M : Set (lY (Fin 2) (Fin 1) L) :=
  (⋃ b, T.surface b) ∪ aCn (Fin 2) (Fin 1) L (3 / 2)
def cVL : Set E :=
  (D2 ×ˢ closedBall (0 : V1) 2) ∩ pi ⁻¹' b6M L T
def fuE : Set E :=
  (D2 ×ˢ closedBall (0 : V1) 2) ∩ pi ⁻¹' (⋃ b, T.surface b)
theorem aa0n :
    fuE L T ⊆ (D2 ×ˢ closedBall (0 : V1) 2) \
      (D2 ×ˢ closedBall (0 : V1) 1) := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  obtain ⟨b, hb⟩ := mem_iUnion.mp hx.2
  exact fun aj8 => (T.inside b hb).2 ⟨x, aj8, rfl⟩
theorem fuH : b6M L T ⊆ bD1 (Fin 2) (Fin 1) L 2 := by
  intro y hy
  rcases hy with hy | ⟨x, hx, rfl⟩
  · obtain ⟨b, hb⟩ := mem_iUnion.mp hy
    exact (T.inside b hb).1
  · exact ⟨x, ⟨sphere_subset_closedBall hx.1,
      closedBall_subset_closedBall (by norm_num : (3 / 2 : ℝ) ≤ 2) hx.2⟩, rfl⟩
theorem aa0N :
    b6M L T ⊆ pi '' (D2 ×ˢ ball (0 : V1) 2) := by
  intro y hy
  rcases hy with hy | ⟨x, hx, rfl⟩
  · obtain ⟨b, hb⟩ := mem_iUnion.mp hy
    exact T.iQw b hb
  · exact ⟨x, ⟨sphere_subset_closedBall hx.1,
      closedBall_subset_ball (by norm_num : (3 / 2 : ℝ) < 2) hx.2⟩, rfl⟩
theorem mOB :
    b6M L T ∩ frontier R = aCn (Fin 2) (Fin 1) L (3 / 2) := by
  apply Subset.antisymm
  · intro y hy
    rcases hy.1 with hyT | hyA
    · obtain ⟨b, hb⟩ := mem_iUnion.mp hyT
      let x := (T.parametrization b).symm ⟨y, hb⟩
      have hpx : (T.parametrization b x : lY (Fin 2) (Fin 1) L) = y :=
        congrArg Subtype.val ((T.parametrization b).apply_symm_apply ⟨y, hb⟩)
      have hxQ : (x : V2) ∈ Q2 := (T.e16 b x).mp (hpx.symm ▸ hy.2)
      have bx2 : y = pi ((x : V2), height b) := by
        rw [← hpx, ← T.map_eq b x]
        exact T.brW b x hxQ
      refine ⟨((x : V2), height b), ⟨hxQ, ?_⟩, bx2.symm⟩
      rw [mem_closedBall_zero_iff]
      change ‖(fun _ : Fin 1 => if b then (3 / 2 : ℝ) else -(3 / 2 : ℝ))‖ ≤ (3 / 2 : ℝ)
      rw [pi_norm_const]
      split_ifs <;> norm_num
    · exact hyA
  · intro y hy
    refine ⟨Or.inr hy, ?_⟩
    obtain ⟨x, hx, rfl⟩ := hy
    rw [p7, frontier_prod_univ_eq, frontier_closedBall _ one_ne_zero]
    exact ⟨hx.1, mem_univ _⟩
variable {h : Qa E V3}
  (retained : aQR (Fin 2) (Fin 1) L e h)
include retained
theorem aa0O : cVL L T ⊆ D2 ×ˢ ball (0 : V1) 2 := by
  intro x hx
  obtain ⟨y, hy, heq⟩ := aa0N L T hx.2
  have hy2 : y ∈ D2 ×ˢ closedBall (0 : V1) 2 := ⟨hy.1, ball_subset_closedBall hy.2⟩
  exact retained.cEw hy2 hx.1 heq ▸ hy
theorem iQA :
    cVL L T ∩ frontier (D2 ×ˢ (univ : Set V1)) =
      Q2 ×ˢ closedBall (0 : V1) (3 / 2) := by
  apply Subset.antisymm
  · intro x hx
    have hxQ : x.1 ∈ Q2 := by
      simpa only [frontier_prod_univ_eq, frontier_closedBall _ one_ne_zero,
        mem_prod, mem_univ, and_true] using hx.2
    have hpi : pi x ∈ frontier R := by
      rw [p7, frontier_prod_univ_eq, frontier_closedBall _ one_ne_zero]
      exact ⟨hxQ, mem_univ _⟩
    obtain ⟨y, hy, heq⟩ := (mOB L T).subset ⟨hx.1.2, hpi⟩
    have hy2 : y ∈ D2 ×ˢ closedBall (0 : V1) 2 :=
      ⟨sphere_subset_closedBall hy.1,
        closedBall_subset_closedBall (by norm_num : (3 / 2 : ℝ) ≤ 2) hy.2⟩
    exact retained.cEw hy2 hx.1.1 heq ▸ hy
  · intro x hx
    refine ⟨⟨⟨sphere_subset_closedBall hx.1,
      closedBall_subset_closedBall (by norm_num : (3 / 2 : ℝ) ≤ 2) hx.2⟩,
      Or.inr ⟨x, hx, rfl⟩⟩, ?_⟩
    rw [frontier_prod_univ_eq, frontier_closedBall _ one_ne_zero]
    exact ⟨hx.1, mem_univ _⟩
theorem mOr :
    cVL L T = fuE L T ∪
      (Q2 ×ˢ closedBall (0 : V1) (3 / 2)) := by
  apply Subset.antisymm
  · intro x hx
    rcases hx.2 with hxK | hxA
    · exact Or.inl ⟨hx.1, hxK⟩
    · obtain ⟨y, hy, heq⟩ := hxA
      have hy2 : y ∈ D2 ×ˢ closedBall (0 : V1) 2 :=
        ⟨sphere_subset_closedBall hy.1,
          closedBall_subset_closedBall (by norm_num : (3 / 2 : ℝ) ≤ 2) hy.2⟩
      exact Or.inr (retained.cEw hy2 hx.1 heq ▸ hy)
  · rintro x (hx | hx)
    · exact ⟨hx.1, Or.inl hx.2⟩
    · exact ((iQA L T retained).symm.subset hx).1
theorem aa0o :
    fuE L T ⊆ D2 ×ˢ ball (0 : V1) 2 :=
  fun _ hx => aa0O L T retained ⟨hx.1, Or.inl hx.2⟩
theorem aa0p :
    fuE L T ∩ (Q2 ×ˢ (univ : Set V1)) ⊆
      Q2 ×ˢ closedBall (0 : V1) (3 / 2) := by
  intro x hx
  apply (iQA L T retained).subset
  refine ⟨⟨hx.1.1, Or.inl hx.1.2⟩, ?_⟩
  simpa only [frontier_prod_univ_eq, frontier_closedBall _ one_ne_zero] using hx.2
theorem khd : b6M L T ⊆ (e retained.index).source := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := fuH L T hy
  exact retained.contains x hx
theorem mOD
    (hsource : D2 ×ˢ (univ : Set V1) ⊆ h.source) :
    h.symm '' ((e retained.index) '' b6M L T) = cVL L T := by
  apply Subset.antisymm
  · rintro x ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨z, hz, rfl⟩ := fuH L T hy
    rw [retained.formula z hz, h.left_inv (hsource ⟨hz.1, mem_univ _⟩)]
    exact ⟨hz, hy⟩
  · intro x hx
    refine ⟨(e retained.index) (pi x), ⟨pi x, hx.2, rfl⟩, ?_⟩
    rw [retained.formula x hx.1, h.left_inv (hsource ⟨hx.1.1, mem_univ _⟩)]
theorem aa0P
    (hsource : D2 ×ˢ (univ : Set V1) ⊆ h.source) :
    h.symm '' ((e retained.index) '' (⋃ b, T.surface b)) = fuE L T := by
  apply Subset.antisymm
  · rintro x ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨b, hb⟩ := mem_iUnion.mp hy
    obtain ⟨z, hz, rfl⟩ := (T.inside b hb).1
    rw [retained.formula z hz, h.left_inv (hsource ⟨hz.1, mem_univ _⟩)]
    exact ⟨hz, mem_iUnion.mpr ⟨b, hb⟩⟩
  · intro x hx
    refine ⟨(e retained.index) (pi x), ⟨pi x, hx.2, rfl⟩, ?_⟩
    rw [retained.formula x hx.1, h.left_inv (hsource ⟨hx.1.1, mem_univ _⟩)]
theorem aa0m
    (hsource : D2 ×ˢ (univ : Set V1) ⊆ h.source) :
    Qf (fuE L T) := by
  have hT : Qf (⋃ b, T.surface b) := isCompact_iUnion fun b => by
    let : CompactSpace D2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : V2) 1)
    let : CompactSpace (T.surface b) := (T.parametrization b).compactSpace
    exact isCompact_iff_compactSpace.mpr inferInstance
  have hs : (⋃ b, T.surface b) ⊆ (e retained.index).source :=
    fun _ hy => khd L T retained (Or.inl hy)
  have ht : (e retained.index) '' (⋃ b, T.surface b) ⊆ h.target := by
    rintro y ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := fuH L T (Or.inl hz)
    rw [retained.formula x hx]
    exact h.mapsTo (hsource ⟨hx.1, mem_univ _⟩)
  rw [← aa0P L T retained hsource]
  exact (hT.image_of_continuousOn ((e retained.index).continuousOn.mono hs)).image_of_continuousOn
    (h.symm.continuousOn.mono ht)
theorem aa0Q [Ql L]
    (he : j3 e R)
    (hsource : D2 ×ˢ (univ : Set V1) ⊆ h.source)
    (N : Set E) (fq : frontier (D2 ×ˢ (univ : Set V1)) ⊆ N)
    (hPL : k7 h (h.source ∩ N)) (a : E ≃L[ℝ] V3) :
    Nonempty (bh0 (a '' cVL L T)) := by
  obtain ⟨s⟩ := T.kg5 he h hsource N fq hPL retained
  obtain ⟨b, hb, _⟩ := s.q0l he.compatible retained.index
    (khd L T retained)
  obtain ⟨flat⟩ := q0m b hb
  have htarget : (e retained.index) '' b6M L T ⊆ h.target := by
    rintro y ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := fuH L T hz
    rw [retained.formula x hx]
    exact h.mapsTo (hsource ⟨hx.1, mem_univ _⟩)
  have hflat := flat.q0n h a htarget
  change Nonempty (bh0
    (a '' (h.symm '' ((e retained.index) '' b6M L T)))) at hflat
  rwa [mOD L T retained hsource] at hflat
theorem mOq [Ql L]
    (he : j3 e R)
    (hsource : D2 ×ˢ (univ : Set V1) ⊆ h.source)
    (N : Set E) (fq : frontier (D2 ×ˢ (univ : Set V1)) ⊆ N)
    (hPL : k7 h (h.source ∩ N)) :
    ∃ U : Set E, IsOpen U ∧ Bornology.IsBounded U ∧
      frontier U = cVL L T ∧ frontier (closure U) = cVL L T := by
  let a : E ≃L[ℝ] V3 := ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  obtain ⟨flat⟩ := aa0Q L T retained he hsource N fq hPL a
  obtain ⟨U, V, hU, hV, hUc, hVc, hdis, hunion, cW, a80,
    hbounded, aFo, hcompact, hclosure, alR⟩ := flat.iMT
  have bBP : Qf (closure (a ⁻¹' U)) := by
    change IsCompact (closure (a.toHomeomorph ⁻¹' U))
    rw [← a.toHomeomorph.preimage_closure]
    exact a.toHomeomorph.isCompact_preimage.mpr hcompact
  refine ⟨a ⁻¹' U, hU.preimage a.continuous,
    bBP.isBounded.subset subset_closure, ?_, ?_⟩
  · change frontier (a.toHomeomorph ⁻¹' U) = cVL L T
    rw [← a.toHomeomorph.preimage_frontier, cW]
    exact preimage_image_eq _ a.injective
  · change frontier (closure (a.toHomeomorph ⁻¹' U)) = cVL L T
    rw [← a.toHomeomorph.preimage_closure, ← a.toHomeomorph.preimage_frontier, hclosure]
    exact preimage_image_eq _ a.injective
end PoincareMT.aY.dO.ehe
end
section
open Set Geometry
namespace bjR
theorem acNP :
    letI : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
    let Q := AddCircle.bBB (4 * (16 : ℝ))
    let A := aAJ (aAJ Q Q) Q
    let B := aAJ (aAJ (aNo ℝ) Q) Q
    ∃ g : (Circle × Circle) × Circle → (ℝ × Circle) × Circle,
      IsLocalHomeomorphOn g (d0Y (1 / 16)) ∧
      aCq A B g (d0Y (1 / 16)) ∧
      (∀ z ∈ d0Y (1 / 16), |(g z).1.1| ≤ 9) ∧
      ∀ r s t : ℝ, |r| ≤ 1 / 32 →
        g (((r : Circle), (s : Circle)), (t : Circle)) = ((r, (s : Circle)), (t : Circle)) := by
  let : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
  let Q := AddCircle.bBB (4 * (16 : ℝ))
  let A := aAJ Q Q
  let B := aAJ (aNo ℝ) Q
  obtain ⟨f, g, hf, aNM, asx, hg, abw, hprod, aDS, _, h1S⟩ :=
    acNQ
  have g0g := AddCircle.gfk (4 * (16 : ℝ))
  have nj8 : aCq A A id univ :=
    (g0g.prodMap g0g).mono isOpen_univ (fun _ _ => ⟨mem_univ _, mem_univ _⟩)
  have hreal := i4h (ContinuousAffineMap.id ℝ ℝ) isOpen_univ
  have kuF : aCq B B id univ :=
    (hreal.prodMap g0g).mono isOpen_univ (fun _ _ => ⟨mem_univ _, mem_univ _⟩)
  have hAc := cjE Q Q (AddCircle.fzd _)
    (AddCircle.fzd _)
  have hBc := cjE (aNo ℝ) Q (dKz ℝ)
    (AddCircle.fzd _)
  obtain ⟨w, hwc, hw, hwo, nj9, blT⟩ :=
    acNa (r := (1 / 16 : ℝ)) (R := (1 / 8 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
  let W := (cFq (1 / 4) ×ˢ (univ : Set Circle)) ∪ (univ ×ˢ arc (1 / 8))
  have acNR : d0Y (1 / 8) ⊆ W := by
    intro z hz
    rcases hz with hx | hy
    · exact Or.inl ⟨njR (by norm_num : (1 / 8 : ℝ) ≤ 1 / 4) hx.1, mem_univ _⟩
    · exact Or.inr hy
  have e5Q : d0Y (1 / 16) ⊆ W := by
    intro z hz
    rcases hz with hx | hy
    · exact Or.inl ⟨njR (by norm_num : (1 / 16 : ℝ) ≤ 1 / 4) hx.1, mem_univ _⟩
    · exact Or.inr ⟨mem_univ _, kuz (by norm_num : (1 / 16 : ℝ) ≤ 1 / 8) hy.2⟩
  obtain ⟨_, G, _, _, _, hG, anu, _, hGo, _, _, kuG⟩ :=
    dKA.rIa nj8 kuF hAc hBc
      (4 * (16 : ℝ)) (by norm_num) (delta := (1 / 8 : ℝ)) (by norm_num) (by norm_num)
      f g (cFq (1 / 4)) (njQ (by norm_num)) hf aNM hg hprod asx abw
      (d0Y (1 / 16)) w hwc hw (fun z hz => hwo z (fun h => hz (acNR h))) nj9 blT
  refine ⟨G, hG.mono e5Q, anu.mono (acM8 (by norm_num)) e5Q, ?_, ?_⟩
  · intro z hz
    obtain ⟨s, hs, he⟩ := kuG z (e5Q hz)
    rw [congrArg Prod.fst he]
    exact aDS (z.1, s) ⟨mem_univ _, hs⟩
  · intro r s t hr
    have hr4 : r ∈ Ioo (-(1 / 4)) (1 / 4) := by
      constructor <;> linarith [(abs_le.mp hr).1, (abs_le.mp hr).2]
    have hmem : (((r : Circle), (s : Circle)), (t : Circle)) ∈ cFq (1 / 4) ×ˢ univ :=
      ⟨Or.inl ⟨⟨r, hr4, rfl⟩, mem_univ _⟩, mem_univ _⟩
    rw [hGo hmem]
    change (g ((r : Circle), (s : Circle)), (t : Circle)) =
      ((r, (s : Circle)), (t : Circle))
    rw [h1S r s (by linarith)]
end bjR
end
section
set_option maxHeartbeats 1000000
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
private theorem qUM
    {E : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {T W C A : Set E} (q : Qa T V3)
    (hTW : T ⊆ W) (hcover : W ⊆ T ∪ C) (hC : IsClosed C)
    (p : T) (hp : p ∈ q.source) (hpC : (p : E) ∉ C)
    {a : E → V3} {b : V3 → E}
    (ha : fF a A)
    (hb : fF b (closedBall (0 : V3) 1))
    (hqs : ∀ x ∈ q.source, (x : E) ∈ A)
    (hqt : q.target ⊆ interior (closedBall (0 : V3) 1))
    (hqa : ∀ x ∈ q.source, q x = a x)
    (hqb : ∀ y ∈ q.target, (q.symm y : E) = b y) :
    ∃ Q : Qa W V3,
      (⟨p, hTW p.property⟩ : W) ∈ Q.source ∧
      (∀ x ∈ Q.source, (x : E) ∈ A) ∧
      Q.target ⊆ interior (closedBall (0 : V3) 1) ∧
      fF a A ∧
      fF b (closedBall (0 : V3) 1) ∧
      (∀ x ∈ Q.source, Q x = a x) ∧
      ∀ y ∈ Q.target, (Q.symm y : E) = b y := by
  obtain ⟨Q, hQs, hQt, hpQ, hQq, bs3⟩ :=
    q.aaLP hTW hcover hC p hp hpC
  refine ⟨Q, hpQ, ?_, ?_, ha, hb, ?_, ?_⟩
  · intro x hx
    rw [hQs] at hx
    obtain ⟨z, hz, hzx⟩ := hx.1
    exact hzx ▸ hqs z hz
  · rw [hQt]
    exact fun _ hy => hqt hy.1
  · intro x hx
    rw [hQs] at hx
    obtain ⟨z, hz, hzx⟩ := hx.1
    calc
      Q x = Q ⟨z, hTW z.property⟩ := congrArg Q (Subtype.ext hzx.symm)
      _ = q z := hQq z
      _ = a z := hqa z hz
      _ = a x := congrArg a hzx
  · intro y hy
    rw [bs3]
    exact hqb y ((hQt ▸ hy).1)
theorem aaLl
    {X E ι κ : Type*} [Qb X]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E] [Finite κ]
    {e : ι → Qa X V3} {R : Set X} {P Z : Set E}
    (he : j3 e R) (f : X → E)
    (hf : ∀ j, k7 (f ∘ (e j).symm) (e j).target)
    (hfi : InjOn f R) (H : R ≃ₜ P) (hH : ∀ x : R, (H x : E) = f x)
    (hP : IsClosed P) (D B : κ → Set E)
    (hclosed : ∀ i, IsClosed (D i))
    (hdis : Pairwise fun i j => Disjoint (D i) (D j))
    (hball : ∀ i, c8 V3 (D i) (B i))
    (aph : ∀ i, P ∩ D i = B i)
    (fq : f '' frontier R ⊆ Z ∪ ⋃ i, B i)
    (ad6 : ∀ i, ∃ (c : E × ℝ → E)
      (C : (B i ×ˢ I : Set (E × ℝ)) ≃ₜ c '' (B i ×ˢ I)),
      C.f8 ∧ (∀ z, (C z : E) = c z) ∧ MapsTo c (B i ×ˢ I) P ∧
      (∀ x ∈ B i, c (x, 0) = x) ∧
      (∀ z ∈ B i ×ˢ I, c z ∈ B i ↔ z.2 = 0) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        IsOpen ((Subtype.val : P → E) ⁻¹' (c '' (B i ×ˢ Ico 0 ε))))
    (p : (P ∪ ⋃ i, D i : Set E)) (hpZ : (p : E) ∉ Z) :
    ∃ (A : Set E) (Q : Qa (P ∪ ⋃ i, D i : Set E) V3)
      (a : E → V3) (b : V3 → E),
      A ⊆ P ∪ ⋃ i, D i ∧ p ∈ Q.source ∧
      (∀ x ∈ Q.source, (x : E) ∈ A) ∧
      Q.target ⊆ interior (closedBall (0 : V3) 1) ∧
      fF a A ∧
      fF b (closedBall (0 : V3) 1) ∧
      (∀ x ∈ Q.source, Q x = a x) ∧
      ∀ y ∈ Q.target, (Q.symm y : E) = b y := by
  classical
  by_cases kfj : (p : E) ∈ ⋃ i, D i
  · obtain ⟨i, hpi⟩ := mem_iUnion.mp kfj
    by_cases hpB : (p : E) ∈ B i
    · obtain ⟨c, C, hC, aMK, hcP, hc0, hcB, hopen⟩ := ad6 i
      obtain ⟨A, rim, hAT, q, a, b, _, hpA, hqs, hqt, ha, hb, hqa, hqb, _⟩ :=
        (hball i).aaLQ hP (aph i) c C hC aMK
          hcP hc0 hcB (by norm_num : (0 : ℝ) < 1 / 2) le_rfl hopen hpB
      let others := ⋃ j : {j // j ≠ i}, D j
      have cUt : IsClosed others := isClosed_iUnion_of_finite (fun j => hclosed j)
      have fLz : (p : E) ∉ others := by
        intro hpO
        obtain ⟨j, hj⟩ := mem_iUnion.mp hpO
        exact disjoint_left.mp (hdis j.property.symm) hpi hj
      have hTW : P ∪ D i ⊆ P ∪ ⋃ j, D j := by
        intro x hx
        exact hx.elim Or.inl (fun hi => Or.inr (mem_iUnion.mpr ⟨i, hi⟩))
      have hcover : (P ∪ ⋃ j, D j) ⊆ (P ∪ D i) ∪ others := by
        intro x hx
        rcases hx with hx | hx
        · exact Or.inl (Or.inl hx)
        · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
          by_cases hji : j = i
          · exact Or.inl (Or.inr (hji ▸ hj))
          · exact Or.inr (mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩)
      let pT : (P ∪ D i : Set E) := ⟨p, Or.inr hpi⟩
      have hpq : pT ∈ q.source := hqs.symm ▸ hpA
      obtain ⟨Q, hpQ, hsA, ht, ha, hb, hQa, hQb⟩ :=
        qUM q hTW hcover cUt pT hpq fLz ha hb
          (fun x hx => (hqs ▸ hx).1) (hqt ▸ subset_rfl)
          (fun x _ => hqa x) (fun y hy => hqb y (interior_subset (hqt ▸ hy)))
      exact ⟨A, Q, a, b, hAT.trans hTW, hpQ, hsA, ht, ha, hb, hQa, hQb⟩
    · have hDiP : D i ∩ P = B i := (inter_comm _ _).trans (aph i)
      obtain ⟨Q, a, b, hQs, hQt, hpQ, ha, hb, hQa, hQb, _⟩ :=
        (hball i).aaLS P D hP hclosed hdis i hDiP
          (ContinuousLinearEquiv.refl ℝ V3) ⟨hpi, hpB⟩
      refine ⟨D i, Q, a, b, fun _ hx => Or.inr (mem_iUnion.mpr ⟨i, hx⟩),
        hpQ, (fun x hx => (hQs ▸ hx).1), hQt ▸ subset_rfl, ha, hb,
        (fun x _ => hQa x), fun y hy => hQb y (interior_subset (hQt ▸ hy))⟩
  · have hpP : (p : E) ∈ P := p.property.resolve_right kfj
    let pP : P := ⟨p, hpP⟩
    let x : R := H.symm pP
    have hfx : f x = (p : E) :=
      (hH x).symm.trans (congrArg Subtype.val (H.apply_symm_apply pP))
    have aaLT : (x : X) ∈ interior R := by
      apply (mem_interior_iff_notMem_frontier x.property).mpr
      intro hxFr
      rcases fq ⟨x, hxFr, hfx⟩ with hz | hb
      · exact hpZ hz
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hb
        exact kfj (mem_iUnion.mpr ⟨i, (hball i).1 hi⟩)
    obtain ⟨A, rim, q, a, b, _, _, hAP, hpq, hqs, hqt, ha, hb, hqa, hqb, _⟩ :=
      aaLO he f hf hfi H hH isOpen_univ
        (show (x : X) ∈ univ ∩ interior R from ⟨mem_univ _, aaLT⟩)
    have hpq' : pP ∈ q.source := by
      simpa only [x, H.apply_symm_apply] using hpq
    have hPW : P ⊆ P ∪ ⋃ i, D i := subset_union_left
    obtain ⟨Q, hpQ, hsA, ht, ha, hb, hQa, hQb⟩ :=
      qUM q hPW subset_rfl
        (isClosed_iUnion_of_finite hclosed) pP hpq' kfj ha hb
        (fun y hy => (hqs ▸ hy).1) (hqt ▸ subset_rfl)
        (fun y _ => hqa y) (fun y hy => hqb y (interior_subset (hqt ▸ hy)))
    exact ⟨A, Q, a, b, hAP.trans hPW, hpQ, hsA, ht, ha, hb, hQa, hQb⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem j3.aaK5
    {X E ι α : Type*} [Qb X] [T2Space X]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {R P O : Set X} {K C Z : Set E}
    (he : j3 e R) (hR : Qf R) (hP : Qf P)
    (hRP : R ⊆ interior P) (hO : IsOpen O) (hOR : closure O ⊆ interior R)
    (hQ : j3 e (P \ O))
    (H : (P \ O : Set X) ≃ₜ K) (f : X → E)
    (hH : ∀ x : (P \ O : Set X), (H x : E) = f x)
    (hf : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (hK : IsClosed K) (hC : Qf C)
    (aph : C ∩ K ⊆ f '' (closure O \ O))
    (hZ : IsClosed Z) (hDZ : Disjoint (f '' (R \ O) ∪ C) Z)
    (atlas : α → Qa ((K ∪ C) \ Z : Set E) V3)
    (ha : j3 atlas Set.univ)
    (hrep : ∀ i, ∃ (A : Set E) (g : E → V3),
      fF g A ∧
      ∀ x ∈ (atlas i).source, (x : E) ∈ A ∧ atlas i x = g x) :
    j3 atlas ((Subtype.val : ((K ∪ C) \ Z : Set E) → E) ⁻¹'
      (f '' (R \ O) ∪ C)) ∧
    Qf ((Subtype.val : ((K ∪ C) \ Z : Set E) → E) ⁻¹'
      (f '' (R \ O) ∪ C)) ∧
    frontier ((Subtype.val : ((K ∪ C) \ Z : Set E) → E) ⁻¹'
      (f '' (R \ O) ∪ C)) =
      (Subtype.val : ((K ∪ C) \ Z : Set E) → E) ⁻¹' (f '' frontier R) := by
  let U := interior P \ closure O
  let W := (K ∪ C) \ Z
  have hU : IsOpen U := isOpen_interior.sdiff isClosed_closure
  have hUQ : U ⊆ P \ O :=
    fun _ hx => ⟨interior_subset hx.1, fun hn => hx.2 (subset_closure hn)⟩
  have hRU : frontier R ⊆ U := by
    intro x hx
    exact ⟨hRP (he.closed.frontier_subset hx), fun hn => hx.2 (hOR hn)⟩
  have hRQ : R \ O ⊆ P \ O := fun _ hx => ⟨interior_subset (hRP hx.1), hx.2⟩
  have hFi : InjOn f (P \ O) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (H.injective (Subtype.ext
      ((hH ⟨x, hx⟩).trans (hxy.trans (hH ⟨y, hy⟩).symm))))
  have hdis : Disjoint (f '' U) C := by
    apply disjoint_left.mpr
    rintro y ⟨x, hx, rfl⟩ hyC
    have hyK : f x ∈ K := hH ⟨x, hUQ hx⟩ ▸ (H ⟨x, hUQ hx⟩).property
    obtain ⟨z, hz, hzx⟩ := aph ⟨hyC, hyK⟩
    have hzQ : z ∈ P \ O := ⟨interior_subset (hRP (interior_subset (hOR hz.1))), hz.2⟩
    exact hx.2 ((hFi hzQ (hUQ hx) hzx) ▸ hz.1)
  have ft6 : C ∩ K ⊆ f '' (interior R \ O) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := aph hy
    exact ⟨x, ⟨hOR hx.1, hx.2⟩, rfl⟩
  obtain ⟨cW, hcompact⟩ := aaKX
    hR hRP hO hOR H f hH hK hC.isClosed ft6 hZ hDZ
  have bBP := hcompact hC
  obtain ⟨cQ, _, _, aaK6, _, _, _, _, _⟩ :=
    he.qLY hR hP hRP hO hOR hQ
  have hW : IsOpen ((Subtype.val : (K ∪ C : Set E) → E) ⁻¹' W) := by
    convert hZ.isOpen_compl.preimage
      (continuous_subtype_val : Continuous (Subtype.val : (K ∪ C : Set E) → E)) using 1
    ext x
    exact and_iff_right x.property
  refine ⟨⟨ha.cover, ha.compatible, bBP.isClosed, ?_⟩, bBP, cW⟩
  intro p hp
  rw [cW] at hp
  obtain ⟨x, hx, hxp⟩ := hp
  let xU : U := ⟨x, hRU hx⟩
  have fG1 : x ∈ frontier (R \ O) := aaK6.symm ▸ Or.inl hx
  obtain ⟨hxT, q, ell, v, hell, hxq, hzero, wD, hlocal, _⟩ :=
    aaK7 hQ cQ hRQ H f hH hf
      hUQ hU hK hC.isClosed hdis xU fG1
  have aaK8 : (⟨f xU, hxT⟩ : (K ∪ C : Set E)) = ⟨p, p.property.1⟩ :=
    Subtype.ext hxp
  rw [aaK8] at hxq hzero
  obtain ⟨B, hpB, aQp, h9u, bfK⟩ :=
    aaK9 sdiff_subset hW q ell p hxq hzero wD hlocal
  refine ⟨ell, v, B, hell, hpB, aQp, ?_, h9u⟩
  intro i
  obtain ⟨A, g, hg, hgf⟩ := hrep i
  have ht := B.qRq
    (atlas i) bfK hg (fun z hz => (hgf z hz).1) (fun z hz => (hgf z hz).2)
  simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.symm_symm] using (jz V3).symm ht
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem oG.aaqJ
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    (L : Submodule ℤ (κ → ℝ)) [Ql L]
    {e : α → Qa (lY ι κ L) V3}
    {S : Set (lY ι κ L)}
    (s : oG e S)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3)
    (hindex : Fintype.card ι ≤ 2) :
    ¬ S ⊆ frontier (p7 ι κ L) := by
  intro hS
  let : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  let V := (ι → ℝ) × (κ → ℝ)
  let a : V ≃L[ℝ] V3 := ContinuousLinearEquiv.ofFinrankEq (by
    simpa only [V, Module.finrank_prod, Module.finrank_pi, Module.finrank_self,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      Fintype.card_fin] using hdim)
  let p : V → lY ι κ L :=
    fun z => (z.1, QuotientAddGroup.mk z.2)
  have hp : IsLocalHomeomorph p :=
    (L.toAddSubgroup.isAddQuotientCoveringMap_of_comm
      DiscreteTopology.isDiscrete).isCoveringMap.id_prod.isLocalHomeomorph
  obtain ⟨l, hli, hl⟩ := s.iMS ι κ L
  let l' : C(sphere (0 : V3) 1, V3) := ⟨fun x => a (l x), a.continuous.comp l.continuous⟩
  have hl' (x : sphere (0 : V3) 1) :
      (p ∘ a.symm) (l' x) = (s.parametrization x : lY ι κ L) := by
    simpa only [Function.comp_apply, l', ContinuousMap.coe_mk, a.symm_apply_apply] using hl x
  obtain ⟨hflat⟩ := s.mEr he.compatible (fun x _ => he.cover x)
    (hp.comp a.symm.toHomeomorph.isLocalHomeomorph) l' (a.injective.comp hli) hl'
  obtain ⟨U, _, hU, _, hUc, _, _, _, cW, _, _, _, hcompact, _⟩ :=
    hflat.iMT
  have hbound : Bornology.IsBounded (a.symm '' U) :=
    (hcompact.image a.symm.continuous).isBounded.subset (image_mono subset_closure)
  have arA : frontier (a.symm '' U) ⊆
      sphere (0 : ι → ℝ) 1 ×ˢ (univ : Set (κ → ℝ)) := by
    change frontier (a.symm.toHomeomorph '' U) ⊆ _
    rw [← a.symm.toHomeomorph.image_frontier, cW]
    rintro y ⟨z, ⟨x, rfl⟩, rfl⟩
    have hx := hS (s.parametrization x).property
    rw [p7, frontier_prod_univ_eq, frontier_closedBall _ one_ne_zero] at hx
    have hfst := congrArg Prod.fst (hl x)
    change (a.symm (a (l x))).1 ∈ sphere (0 : ι → ℝ) 1 ∧ _
    rw [a.symm_apply_apply, hfst]
    exact ⟨hx.1, mem_univ _⟩
  have hempty := (a.symm.toHomeomorph.isOpenMap _ hU).aaqP
    (interior_sphere _ one_ne_zero) hbound arA
  exact (hUc.nonempty.image a.symm).ne_empty hempty
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem apP.mCL
    {E X ι : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qj E] [Qb X]
    {e : ι → Qa X V3} {S : Set X}
    {K : SimplicialComplex ℝ E} {g : E → X} {p q w : E}
    (h : apP e S K g {p, q})
    (hgi : InjOn g K.space) (hSV : Disjoint S (g '' K.vertices))
    (hpq : p ≠ q) (hwp : w ≠ p) (hwq : w ≠ q)
    (ht : ({w, p, q} : Finset E) ∈ K.faces)
    {y : X} (hy : y ∈ S ∩ (g '' segment ℝ p q)) :
    ∃ (B : Qa X V3) (z : V3) (r : ℝ),
      (∀ i, (e i).symm.trans B ∈ jz V3) ∧
      y ∈ B.source ∧ z ≠ B y ∧ 0 < r ∧ r < dist (B y) z ∧
      Metric.ball (B y) r ⊆ B.target ∧
      (B '' (S ∩ (g '' convexHull ℝ ({w, p, q} : Set E)) ∩ B.source)) ∩
          Metric.ball (B y) r =
        AffineMap.lineMap (B y) z '' Ico (0 : ℝ) (r / dist (B y) z) ∧
      Topology.IsEmbedding (AffineMap.lineMap (B y) z : ℝ → V3) ∧
      ∀ t ∈ Ico (0 : ℝ) (r / dist (B y) z),
        B.symm (AffineMap.lineMap (B y) z t) ∈ g '' segment ℝ p q ↔ t = 0 := by
  classical
  have hat : ({p, q} : Finset E) ⊆ {w, p, q} := by simp
  have ha : ({p, q} : Finset E) ∈ K.faces :=
    K.down_closed ht hat (Finset.insert_nonempty _ _)
  have mCM : y ∈ S ∩ (g '' convexHull ℝ (({p, q} : Finset E) : Set E)) := by
    simpa only [Finset.coe_pair, convexHull_pair] using hy
  obtain ⟨B, V, F, hB, hyB, hV, hyV, hVB, hF, hFS, hFL, hco⟩ := h y mCM
  obtain ⟨hmap, A, hA⟩ := hco {w, p, q} ht hat
  have hA' : EqOn (B ∘ g) A (convexHull ℝ ({w, p, q} : Set E)) := by
    simpa only [Finset.coe_insert, Finset.coe_singleton] using hA
  have hmap' : MapsTo g (convexHull ℝ ({w, p, q} : Set E)) B.source := by
    simpa only [Finset.coe_insert, Finset.coe_singleton] using hmap
  have b0B : convexHull ℝ ({w, p, q} : Set E) ⊆ K.space := by
    simpa only [Finset.coe_insert, Finset.coe_singleton] using K.convexHull_subset_space ht
  have coK : segment ℝ p q ⊆ convexHull ℝ ({w, p, q} : Set E) := by
    rw [← convexHull_pair]
    exact convexHull_mono (by intro x hx; exact Or.inr hx)
  have dXl : InjOn A.toAffineMap (convexHull ℝ ({w, p, q} : Set E)) := by
    intro x hx x' hx' heq
    apply hgi (b0B hx) (b0B hx')
    apply B.injOn (hmap' hx) (hmap' hx')
    exact (hA' hx).trans (heq.trans (hA' hx').symm)
  have am4 (x : E) (hx : x ∈ ({w, p, q} : Set E)) : B (g x) = A x :=
    hA' (subset_convexHull ℝ _ hx)
  have hpA := am4 p (by simp)
  have hqA := am4 q (by simp)
  have hwA := am4 w (by simp)
  have gQz : MapsTo g (segment ℝ p q) B.source := hmap'.mono_left coK
  have u6 : (B ∘ g) '' segment ℝ p q = segment ℝ (A p) (A q) := by
    calc
      _ = A.toAffineMap '' segment ℝ p q := image_congr (fun x hx => hA' (coK hx))
      _ = _ := image_segment ℝ A.toAffineMap p q
  have aar (x : V3) (hx : x ∈ B.target) :
      B.symm x ∈ g '' segment ℝ p q ↔ x ∈ segment ℝ (A p) (A q) := by
    constructor
    · rintro ⟨u, hu, heq⟩
      rw [← u6]
      exact ⟨u, hu, by change B (g u) = x; rw [heq, B.right_inv hx]⟩
    · intro hxe
      rw [← u6] at hxe
      obtain ⟨u, hu, heq⟩ := hxe
      refine ⟨u, hu, ?_⟩
      rw [← heq]
      exact (B.left_inv (gQz hu)).symm
  have cUZ : B y ∈ segment ℝ (A p) (A q) :=
    (aar (B y) (B.map_source hyB)).mp (by simpa only [B.left_inv hyB] using hy.2)
  have hpy : A p ≠ B y := by
    intro heq
    have hyp : g p = y := B.injOn (gQz (left_mem_segment ℝ p q)) hyB
      (hpA.trans heq)
    exact disjoint_left.mp hSV hy.1 ⟨p, K.ala ha (by simp), hyp⟩
  have hqy : A q ≠ B y := by
    intro heq
    have hyq : g q = y := B.injOn (gQz (right_mem_segment ℝ p q)) hyB
      (hqA.trans heq)
    exact disjoint_left.mp hSV hy.1 ⟨q, K.ala ha (by simp), hyq⟩
  have eAy : B y ∈ openSegment ℝ (A p) (A q) :=
    mem_openSegment_of_ne_left_right hpy hqy cUZ
  have iLW : A p ≠ A q := fun heq => hpq (dXl
    (coK (left_mem_segment ℝ p q)) (coK (right_mem_segment ℝ p q)) heq)
  have hrange : range ((↑) : ({w, p, q} : Finset E) → E) = ({w, p, q} : Set E) := by
    rw [Subtype.range_coe]
    simp only [Finset.coe_insert, Finset.coe_singleton]
  have hind := A.toAffineMap.c4o
    (p := ((↑) : ({w, p, q} : Finset E) → E)) (K.indep ht)
    (by rw [hrange]; exact dXl)
  let ip : ({w, p, q} : Finset E) := ⟨p, by simp⟩
  let iq : ({w, p, q} : Finset E) := ⟨q, by simp⟩
  let iw : ({w, p, q} : Finset E) := ⟨w, by simp⟩
  have hnot := hind.notMem_affineSpan_sdiff iw {ip, iq}
  have hset : ({ip, iq} : Set ({w, p, q} : Finset E)) \ {iw} = {ip, iq} := by
    apply sdiff_eq_left.mpr
    apply disjoint_singleton_right.mpr
    simp [ip, iq, iw, Subtype.ext_iff, hwp, hwq]
  rw [hset, image_pair] at hnot
  change A w ∉ affineSpan ℝ ({A p, A q} : Set V3) at hnot
  have mJ (x : V3) (hx : x ∈ V) (hxe : x ∈ segment ℝ (A p) (A q)) :
      (F.symm x).1 = 0 := by
    have hh := hFL (F.symm x) (by simpa only [F.apply_symm_apply] using hx)
    apply hh.mp
    simpa only [F.apply_symm_apply, Finset.coe_pair, convexHull_pair] using
      (aar x (hVB hx)).mpr hxe
  obtain ⟨z, r, hzy, hr, kbG, bXd, adi, hemb, ao4⟩ :=
    aakH F hF hV hyV eAy iLW mJ hnot
  have adp : (B ∘ g) '' convexHull ℝ ({w, p, q} : Set E) =
      convexHull ℝ ({A w, A p, A q} : Set V3) := by
    calc
      _ = A.toAffineMap '' convexHull ℝ ({w, p, q} : Set E) := image_congr hA'
      _ = _ := by
        rw [A.toAffineMap.image_convexHull, image_insert_eq, image_pair]
        rfl
  have hlocal : (B '' (S ∩ (g '' convexHull ℝ ({w, p, q} : Set E)) ∩ B.source)) ∩
        Metric.ball (B y) r =
      (convexHull ℝ ({A w, A p, A q} : Set V3) ∩ {x | (F.symm x).2 = 0}) ∩
        Metric.ball (B y) r := by
    ext x
    constructor
    · rintro ⟨⟨v, ⟨⟨hvS, u, hu, huv⟩, hvB⟩, hvx⟩, apn⟩
      have hxV := bXd apn
      refine ⟨⟨?_, ?_⟩, apn⟩
      · rw [← adp]
        exact ⟨u, hu, by change B (g u) = x; rw [huv, hvx]⟩
      · have hh := hFS (F.symm x) (by simpa only [F.apply_symm_apply] using hxV)
        apply hh.mp
        simpa only [F.apply_symm_apply, ← hvx, B.left_inv hvB] using hvS
    · rintro ⟨⟨hxt, amE⟩, apn⟩
      have hxV := bXd apn
      have hxB := hVB hxV
      rw [← adp] at hxt
      obtain ⟨u, hu, hux⟩ := hxt
      refine ⟨⟨B.symm x, ⟨⟨?_, ?_⟩, B.map_target hxB⟩, B.right_inv hxB⟩, apn⟩
      · have hh := hFS (F.symm x) (by simpa only [F.apply_symm_apply] using hxV)
        simpa only [F.apply_symm_apply] using hh.mpr amE
      · exact ⟨u, hu, by rw [← hux]; exact (B.left_inv (hmap' hu)).symm⟩
  refine ⟨B, z, r, hB, hyB, hzy, hr, kbG, bXd.trans hVB,
    hlocal.trans adi, hemb, ?_⟩
  intro t fsw
  have apn : AffineMap.lineMap (B y) z t ∈ Metric.ball (B y) r := by
    have hh := adi.symm.subset (mem_image_of_mem _ fsw)
    exact hh.2
  exact (aar _ (hVB (bXd apn))).trans (ao4 t fsw)
end PoincareMT.aY
end
section
open Set Geometry Topology
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
private theorem aaEn
    {E : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {A C U W V z : Set E}
    (hA : c8 P2 A (U ∪ W))
    (hC : c8 P2 C (U ∪ V))
    (hU : c8 ℝ U z) (hUW : U ∩ W = z) (hUV : U ∩ V = z)
    (r : W ≃ₜ V) (hr : r.f8)
    (hfix : ∀ x : W,(x : E) ∈ z → (r x : E) = x) :
    ∃ H : A ≃ₜ C,H.f8 ∧
      (∀ x : U,(H ⟨x,hA.1 (Or.inl x.property)⟩ : E) = x) ∧
      ∀ x : W,(H ⟨x,hA.1 (Or.inr x.property)⟩ : E) = r x := by
  obtain ⟨K,_,hK,hKU,_,_⟩ := hU.aN8
  have hid : (Homeomorph.refl U).f8 :=
    ⟨id,⟨K,hK,hKU,K.wY (ContinuousAffineMap.id ℝ E)⟩,fun _ => rfl⟩
  obtain ⟨b,hb,hbU,hbW⟩ := Homeomorph.a8h (Homeomorph.refl U) r hid hr
    (fun x => by
      change (x : E) ∈ W ↔ (x : E) ∈ V
      have h₁ : (x : E) ∈ W ↔ (x : E) ∈ z := by
        rw [←hUW]; exact (and_iff_right x.property).symm
      have h₂ : (x : E) ∈ V ↔ (x : E) ∈ z := by
        rw [←hUV]; exact (and_iff_right x.property).symm
      exact h₁.trans h₂.symm)
    (fun x hxU hxW => (hfix ⟨x,hxW⟩ (hUW.subset ⟨hxU,hxW⟩)).symm)
  obtain ⟨H,hH,hHb,_⟩ := hA.exists_extension hC b hb
  refine ⟨H,hH,?_,?_⟩
  · intro x
    exact (congrArg Subtype.val (hHb ⟨x,Or.inl x.property⟩)).trans (hbU x)
  · intro x
    exact (congrArg Subtype.val (hHb ⟨x,Or.inr x.property⟩)).trans (hbW x)
private theorem aaEo
    {X ι E F : Type*} [Qb X] [T2Space X]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    [Qc F] [Qd ℝ F] [FiniteDimensional ℝ F]
    {e : ι → Qa X V3} {R : Set X}
    (he : ∀ i j,(e i).symm.trans (e j) ∈ jz V3)
    {C q W : Set E} {V : Set F} {a b : E} {c d : F}
    (hC : c8 P2 C q) (hW : c8 ℝ W {a,b})
    (hV : c8 ℝ V {c,d}) (hab : a ≠ b) (hcd : c ≠ d)
    (A U : Bool → Set E)
    (hA : ∀ i,c8 P2 (A i) (U i ∪ W))
    (hU : ∀ i,c8 ℝ (U i) {a,b})
    (hcover : A false ∪ A true = C) (hinter : A false ∩ A true = W)
    (hUq : ∀ i,U i ∪ U (!i) = q)
    (hUW : ∀ i,U i ∩ W = {a,b}) (hUV : ∀ i,U i ∩ U (!i) = {a,b})
    {f : E → X} {g : F → X}
    (hg : e5 e g V) (hgi : InjOn g V)
    (ha : f a = g c) (hb : f b = g d)
    (k : Bool → E → X) (hk : ∀ i,e5 e (k i) C)
    (hki : ∀ i,InjOn (k i) C) (aas : ∀ i,EqOn (k i) f (A i))
    (himage : ∀ i,k i '' U (!i) = g '' V)
    (hne : ¬ ∃ H : C(C,frontier R),∀ x : q,(H ⟨x,hC.1 x.property⟩ : X) = f x) :
    ∃ i : Bool,¬ ∃ H : C(C,frontier R),
      ∀ x : q,(H ⟨x,hC.1 x.property⟩ : X) = k i x := by
  classical
  obtain ⟨w,hw,hwa,hwb⟩ := hW.aDH hab
  obtain ⟨v,hv,hvc,hvd⟩ := hV.aDH hcd
  let r := w.symm.trans v
  have hr : r.f8 := hw.symm.trans hv
  obtain ⟨u,hu,aw6⟩ := hr
  have azI : MapsTo u W V := by
    intro x hx
    rw [←aw6 ⟨x,hx⟩]
    exact (r ⟨x,hx⟩).property
  have hui : InjOn u W := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (r.injective (Subtype.ext
      ((aw6 ⟨x,hx⟩).trans (hxy.trans (aw6 ⟨y,hy⟩).symm))))
  have dgx : u '' W = V := by
    apply Subset.antisymm azI.image_subset
    intro y hy
    obtain ⟨x,hx⟩ := r.surjective ⟨y,hy⟩
    exact ⟨x,x.property,(aw6 x).symm.trans (congrArg Subtype.val hx)⟩
  have hga : (g ∘ u) a = f a := by
    have hwa' : (⟨a,hW.1 (by simp)⟩ : W) = w 0 := Subtype.ext hwa.symm
    rw [Function.comp_apply,←aw6 ⟨a,hW.1 (by simp)⟩,hwa']
    change g (v (w.symm (w 0))) = f a
    rw [w.symm_apply_apply]
    exact (congrArg g hvc).trans ha.symm
  have hgb : (g ∘ u) b = f b := by
    have hwb' : (⟨b,hW.1 (by simp)⟩ : W) = w 1 := Subtype.ext hwb.symm
    rw [Function.comp_apply,←aw6 ⟨b,hW.1 (by simp)⟩,hwb']
    change g (v (w.symm (w 1))) = f b
    rw [w.symm_apply_apply]
    exact (congrArg g hvd).trans hb.symm
  obtain ⟨J,hJ,hJs,hJu⟩ := hu
  have hgu : e5 e (g ∘ u) W := by
    rw [←hJs]
    exact hg.afH J hJ ⟨J,hJ,rfl,hJu⟩
      (fun x hx => azI (hJs.subset hx))
  have hgui : InjOn (g ∘ u) W := fun x hx y hy hxy =>
    hui hx hy (hgi (azI hx) (azI hy) hxy)
  have hAC (i : Bool) : A i ⊆ C := by
    cases i
    · exact subset_union_left.trans hcover.subset
    · exact subset_union_right.trans hcover.subset
  have hUC (i : Bool) : U i ⊆ C := fun x hx => hAC i ((hA i).1 (Or.inl hx))
  have jw (i : Bool) : ∃ phi : W ≃ₜ U (!i),phi.f8 ∧
      (∀ x : W,(g ∘ u) x = k i (phi x)) ∧
      ∀ x : W,(x : E) ∈ ({a,b} : Set E) → (phi x : E) = x := by
    obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKs,_⟩,_⟩,_⟩ := hU (!i)
    have hkU : e5 e (k i) (U (!i)) :=
      hKs ▸ (hk i).restrict_finite K hK (hKs.subset.trans (hUC (!i)))
    obtain ⟨phi,jw,hval⟩ := dO.Annuli.keo he
      hW (hU (!i)) hgu hkU hgui ((hki i).mono (hUC (!i))) (by
        rw [image_comp,dgx,himage i])
    refine ⟨phi,jw,hval,?_⟩
    intro x hx
    have hxA : (x : E) ∈ A i := (hA i).1 (Or.inl ((hU i).1 hx))
    apply hki i (hUC (!i) (phi x).property) (hAC i hxA)
    rw [←hval x,aas i hxA]
    rcases hx with hx | hx
    · simpa only [mem_singleton_iff.mp hx] using hga
    · simpa only [mem_singleton_iff.mp hx] using hgb
  choose phi jw hval hfix using jw
  have hnew (i : Bool) : c8 P2 C (U i ∪ U (!i)) := (hUq i).symm ▸ hC
  choose H hH hHU hHW using fun i =>
    aaEn (hA i) (hnew i) (hU i)
      (hUW i) (hUV i) (phi i) (jw i) (hfix i)
  by_contra hn
  push Not at hn
  choose F hF using hn
  let G : C → frontier R := fun x => if hx : (x : E) ∈ A false then
    F false (H false ⟨x,hx⟩) else
    F true (H true ⟨x,(hcover.symm.subset x.property).resolve_left hx⟩)
  have hFW (i : Bool) (x : W) :
      (F i (H i ⟨x,(hA i).1 (Or.inr x.property)⟩) : X) = (g ∘ u) x := by
    have hh := hHW i x
    have hxq : (H i ⟨x,(hA i).1 (Or.inr x.property)⟩ : E) ∈ q := by
      rw [hh,←hUq i]
      exact Or.inr (phi i x).property
    exact (hF i ⟨_,hxq⟩).trans ((congrArg (k i) hh).trans (hval i x).symm)
  have hagree (x : E) (hx₀ : x ∈ A false) (hx₁ : x ∈ A true) :
      F false (H false ⟨x,hx₀⟩) = F true (H true ⟨x,hx₁⟩) := by
    have hxW := hinter.subset ⟨hx₀,hx₁⟩
    exact Subtype.ext ((hFW false ⟨x,hxW⟩).trans (hFW true ⟨x,hxW⟩).symm)
  have hG (i : Bool) (x : C) (hx : (x : E) ∈ A i) : G x = F i (H i ⟨x,hx⟩) := by
    cases i
    · simp only [G,dif_pos hx]
    · dsimp only [G]; split_ifs with hh
      · exact hagree x hh hx
      · rfl
  have hGc (i : Bool) : Qe G ((Subtype.val : C → E) ⁻¹' A i) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let p : ((Subtype.val : C → E) ⁻¹' A i) → A i := fun x => ⟨x.val.val,x.property⟩
    have hp : Continuous p := by fun_prop
    exact ((F i).continuous.comp ((H i).continuous.comp hp)).congr (fun x => (hG i x.val x.property).symm)
  have bZ8 : Qh G := by
    have hh := (hGc false).union_of_isClosed (hGc true)
      ((hA false).isCompact.isClosed.preimage continuous_subtype_val)
      ((hA true).isCompact.isClosed.preimage continuous_subtype_val)
    have oL : ((Subtype.val : C → E) ⁻¹' A false) ∪
        ((Subtype.val : C → E) ⁻¹' A true) = univ := by
      rw [←preimage_union,hcover]
      ext x
      simp only [mem_preimage,x.property,mem_univ]
    rw [oL] at hh
    exact continuousOn_univ.mp hh
  apply hne
  refine ⟨⟨G,bZ8⟩,?_⟩
  intro x
  have hxq := (hUq false).symm.subset x.property
  obtain ⟨i,hxi⟩ : ∃ i : Bool,(x : E) ∈ U i := by
    rcases hxq with hx | hx
    · exact ⟨false,hx⟩
    · exact ⟨true,hx⟩
  have hxA := (hA i).1 (Or.inl hxi)
  change (G ⟨x,hC.1 x.property⟩ : X) = f x
  rw [hG i _ hxA]
  have hh := hHU i ⟨x,hxi⟩
  have hxq' : (H i ⟨x,hxA⟩ : E) ∈ q := hh.symm ▸ x.property
  exact (hF i ⟨_,hxq'⟩).trans ((congrArg (k i) hh).trans (aas i hxA))
theorem aaEr
    {X ι E F : Type*} [Qb X] [T2Space X]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    [Qc F] [Qd ℝ F] [FiniteDimensional ℝ F]
    {e : ι → Qa X V3} {R : Set X}
    (he : ∀ i j,(e i).symm.trans (e j) ∈ jz V3)
    {C q W : Set E} {D V Z : Set F} {a b : E} {c d : F}
    (hC : c8 P2 C q)
    (hW : c8 ℝ W {a,b}) (haq : a ∈ q) (hbq : b ∈ q) (hab : a ≠ b)
    (bNl : W \ {a,b} ⊆ C \ q)
    (hD : c8 P2 D (V ∪ Z))
    (hV : c8 ℝ V {c,d}) (hZ : c8 ℝ Z {c,d})
    (hVZ : V ∩ Z = {c,d}) (hcd : c ≠ d)
    {f : E → X} {g : F → X}
    (hf : e5 e f C) (hg : e5 e g D)
    (hfi : InjOn f C) (hgi : InjOn g D)
    (hfR : MapsTo f C R) (hgR : MapsTo g D R)
    (aBq : ∀ x ∈ C,f x ∈ frontier R ↔ x ∈ q)
    (aQQ : ∀ x ∈ D,g x ∈ frontier R ↔ x ∈ V)
    (himage : f '' W = g '' Z) (ha : f a = g c) (hb : f b = g d)
    (htrace : D ∩ g ⁻¹' (f '' C) = Z)
    (hne : ¬ ∃ H : C(C,frontier R),∀ x : q,(H ⟨x,hC.1 x.property⟩ : X) = f x) :
    ∃ (A B U T : Set E) (k : E → X),
      c8 P2 A (U ∪ W) ∧ c8 P2 B (T ∪ W) ∧
      c8 ℝ U {a,b} ∧ c8 ℝ T {a,b} ∧
      A ∪ B = C ∧ A ∩ B = W ∧ U ∪ T = q ∧ U ∩ T = {a,b} ∧
      A ∩ q = U ∧ B ∩ q = T ∧
      e5 e k C ∧ InjOn k C ∧ IsEmbedding (fun x : C => k x) ∧
      MapsTo k C R ∧ EqOn k f A ∧ k '' B = g '' D ∧ k '' T = g '' V ∧
      k '' C = (f '' A) ∪ (g '' D) ∧
      (∀ x ∈ C,k x ∈ frontier R ↔ x ∈ q) ∧
      ¬ ∃ H : C(C,frontier R),∀ x : q,(H ⟨x,hC.1 x.property⟩ : X) = k x := by
  classical
  obtain ⟨U₀,U₁,hU₀,hU₁,mI2,mI3⟩ := hC.b3g haq hbq hab
  obtain ⟨A₀,A₁,hA₀,hA₁,cSv,hAi₀,qSi,qSj⟩ :=
    hC.ciP hU₀ hU₁ hW hab mI3.subset mI2 bNl
  let A : Bool → Set E := fun i => if i then A₁ else A₀
  let U : Bool → Set E := fun i => if i then U₁ else U₀
  have hA (i : Bool) : c8 P2 (A i) (U i ∪ W) := by
    cases i
    · exact hA₀
    · simpa only [A,U,if_true,union_comm] using hA₁
  have hU (i : Bool) : c8 ℝ (U i) {a,b} := by cases i <;> assumption
  have hAC : A false ∪ A true = C := cSv
  have hAi : A false ∩ A true = W := hAi₀
  have mI4 (i : Bool) : A i ∪ A (!i) = C := by
    cases i
    · exact hAC
    · exact (union_comm _ _).trans hAC
  have jLb (i : Bool) : A i ∩ A (!i) = W := by
    cases i
    · exact hAi
    · exact (inter_comm _ _).trans hAi
  have hUq (i : Bool) : U i ∪ U (!i) = q := by
    cases i
    · exact mI2
    · exact (union_comm _ _).trans mI2
  have hUV (i : Bool) : U i ∩ U (!i) = {a,b} := by
    cases i
    · exact mI3
    · exact (inter_comm _ _).trans mI3
  have hAq (i : Bool) : A i ∩ q = U i := by cases i <;> assumption
  have bj6 (i : Bool) : A i ⊆ C := subset_union_left.trans (mI4 i).subset
  have hUsub (i : Bool) : U i ⊆ A i := fun _ hx => (hA i).1 (Or.inl hx)
  have hUW (i : Bool) : U i ∩ W = {a,b} := by
    apply Subset.antisymm
    · intro x hx
      by_contra hn
      exact (bNl ⟨hx.2,hn⟩).2 ((hAq i).symm.subset hx.1).2
    · exact fun x hx => ⟨(hU i).1 hx,hW.1 hx⟩
  have cVf := hC
  obtain ⟨_,_,_,_,_,_,⟨_,⟨J,hJ,hJs,_⟩,_⟩,_⟩ := cVf
  have hsource (i : Bool) : ∃ O : SimplicialComplex ℝ E,O.faces.Finite ∧ O.space = A i := by
    obtain ⟨_,_,_,_,_,_,⟨_,⟨O,hO,hOs,_⟩,_⟩,_⟩ := hA i
    exact ⟨O,hO,hOs⟩
  choose O hO hOs using hsource
  have hmaps (i : Bool) : ∃ k : E → X,e5 e k C ∧ InjOn k C ∧
      IsEmbedding (fun x : C => k x) ∧ EqOn k f (A i) ∧
      k '' A (!i) = g '' D ∧ k '' U (!i) = g '' V ∧ k '' C = f '' A i ∪ g '' D := by
    have hc : A (!i) ∪ (O i).space = J.space := by
      rw [hOs,hJs,union_comm,mI4 i]
    have hi : A (!i) ∩ (O i).space = W := by
      rw [hOs,inter_comm,jLb i]
    obtain ⟨k,hk,hki,hke,aas,hkD,hkU,aMM⟩ :=
      dO.Annuli.aaEt he J (O i) hJ (hO i)
        (hA (!i)) hD (hU (!i)) hW hV hZ (hUW (!i)) hVZ hab hcd hc hi
        (hJs.symm ▸ hf) hg (hJs.symm ▸ hfi) hgi himage ha hb (by simpa only [hJs] using htrace)
    exact ⟨k,hJs ▸ hk,hJs ▸ hki,hJs ▸ hke,hOs i ▸ aas,hkD,hkU,
      by simpa only [hJs,hOs] using aMM⟩
  choose k hk hki hke aas hkD hkU aMM using hmaps
  have hgV : e5 e g V := by
    obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKs,_⟩,_⟩,_⟩ := hV
    exact hKs ▸ hg.restrict_finite K hK (fun x hx => hD.1 (Or.inl (hKs.subset hx)))
  obtain ⟨i,hine⟩ := aaEo he hC hW hV hab hcd
    A U hA hU hAC hAi hUq hUW hUV hgV (hgi.mono (fun _ hx => hD.1 (Or.inl hx)))
      ha hb k hk hki aas hkU hne
  have eCa : (k i '' C) ∩ frontier R = k i '' q := by
    have aaEu : (f '' A i) ∩ frontier R = f '' U i := by
      ext y
      constructor
      · rintro ⟨⟨x,hx,rfl⟩,hy⟩
        exact ⟨x,(hAq i).subset ⟨hx,(aBq x (bj6 i hx)).mp hy⟩,rfl⟩
      · rintro ⟨x,hx,rfl⟩
        have hh := (hAq i).symm.subset hx
        exact ⟨⟨x,hh.1,rfl⟩,(aBq x (bj6 i hh.1)).mpr hh.2⟩
    have aaEv : (g '' D) ∩ frontier R = g '' V := by
      ext y
      constructor
      · rintro ⟨⟨x,hx,rfl⟩,hy⟩
        exact ⟨x,(aQQ x hx).mp hy,rfl⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨⟨x,hD.1 (Or.inl hx),rfl⟩,(aQQ x (hD.1 (Or.inl hx))).mpr hx⟩
    rw [aMM,union_inter_distrib_right,aaEu,aaEv,←hUq i,image_union,
      image_congr ((aas i).mono (hUsub i)),hkU]
  have aRx (x : E) (hx : x ∈ C) : k i x ∈ frontier R ↔ x ∈ q := by
    constructor
    · intro cW
      obtain ⟨y,hy,hyx⟩ := eCa.subset ⟨⟨x,hx,rfl⟩,cW⟩
      exact hki i (hC.1 hy) hx hyx ▸ hy
    · intro hxq
      exact (eCa.symm.subset ⟨x,hxq,rfl⟩).2
  refine ⟨A i,A (!i),U i,U (!i),k i,hA i,hA (!i),hU i,hU (!i),mI4 i,jLb i,
    hUq i,hUV i,hAq i,hAq (!i),hk i,hki i,hke i,?_,aas i,hkD i,hkU i,aMM i,
    aRx,hine⟩
  intro x hx
  rcases (aMM i).subset ⟨x,hx,rfl⟩ with ⟨y,hy,hyx⟩ | ⟨y,hy,hyx⟩
  · exact hyx ▸ hfR (bj6 i hy)
  · exact hyx ▸ hgR hy
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => Metric.closedBall (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Icc (0 : ℝ) 1
namespace c4N
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {D W O K : Set X}
  {j : V2 → X} {s : Finset (D ∪ K : Set X)}
  (P : c4N e D W O j K s)
include P
theorem aaG6 (z : V2) (hz : z ∈ Disk) : j z ∈ frontier D ∩ W := by
  have hzero : (z,(0 : ℝ)) ∈ Disk ×ˢ J := ⟨hz,by norm_num⟩
  have cW := (P.keK (z,0) hzero).mpr rfl
  have lU := (P.gSj hzero).1.1.2
  rw [P.f7c z hz] at cW lU
  exact ⟨cW,lU⟩
theorem gSq {x : X} (hx : x ∈ frontier D ∩ W) : x ∈ P.carrier :=
  interior_subset (P.iOV (P.qS6 hx)).1
theorem qS7 {z : (s → ℝ × V3) × ℝ}
    (hz : z ∈ (P.stars.marked 2).space ×ˢ I) : P.product z ∈ P.stars.ambient.space := by
  obtain ⟨p,hp⟩ := mem_iUnion.mp (P.qS8.subset ⟨z,hz,rfl⟩)
  exact P.stars.mJH p
    (P.stars.cEk p (Finset.mem_singleton_self _) hp)
theorem mJI {x : X} (hx : x ∈ frontier D ∩ W)
    {t : ℝ} (ht : t ∈ I) :
    P.dtF (P.graph (P.inverse (P.product (P.graph x,t)))) = (P.graph x,t) := by
  have hz : (P.graph x,t) ∈ (P.stars.marked 2).space ×ˢ I :=
    ⟨P.mJJ.symm.subset ⟨x,hx,rfl⟩,ht⟩
  rw [P.aTX _ (P.qS7 hz)]
  exact P.qS9 _ hz
theorem aaG7 {x : X} (hx : x ∈ frontier D ∩ W)
    {t : ℝ} (ht : t ∈ I) :
    (P.inverse (P.product (P.graph x,t)) : X) ∈ P.map '' (Disk ×ˢ J) ↔
      x ∈ j '' Disk ∧ t ∈ Icc 0 P.delta := by
  constructor
  · rintro ⟨z,hz,heq⟩
    have hc := congrArg (fun y : X => P.dtF (P.graph y)) heq
    rw [P.mJK z hz,P.mJI hx ht] at hc
    have hxj : j z.1 = x := by
      have r7 := congrArg Prod.fst hc
      have hinv := congrArg (fun a => (P.inverse a : X)) r7
      rw [P.inverse_graph _ (P.gSq (P.aaG6 z.1 hz.1)),
        P.inverse_graph _ (P.gSq hx)] at hinv
      exact hinv
    have htime := congrArg Prod.snd hc
    exact ⟨⟨z.1,hz.1,hxj⟩,by
      change 0 ≤ t ∧ t ≤ P.delta
      constructor <;> nlinarith [P.avI,hz.2.1,hz.2.2]⟩
  · rintro ⟨⟨z,hz,rfl⟩,htd⟩
    have eAK : t / P.delta ∈ J :=
      ⟨div_nonneg htd.1 P.avI.le,(div_le_one P.avI).mpr htd.2⟩
    refine ⟨(z,t/P.delta),⟨hz,eAK⟩,?_⟩
    rw [P.map_eq]
    simp only [mul_div_cancel₀ t P.avI.ne']
end c4N
end PoincareMT.aY
end
section
set_option maxHeartbeats 1800000
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
theorem oG.aaqg
    {X ι : Type*} [MetricSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R S : Set X}
    (s : oG e S) (hR : IsCompact R) (he : j3 e R)
    (hSR : S ⊆ interior R) :
    ∃ (t : Finset R) (F : X → (t → ℝ × V3))
      (K L N T P M : SimplicialComplex ℝ (t → ℝ × V3))
      (H : R ≃ₜ K.space) (g : (t → ℝ × V3) → R)
      (W Rpos aZd : Set X)
      (B : N.vertices → OpenPartialHomeomorph X V3)
      (hK : K.faces.Finite) (_hT : T.faces.Finite)
      (hP : P.faces.Finite) (hM : M.faces.Finite) (hN : N.faces.Finite),
      let : Fintype K.faces := hK.fintype
      let : Fintype P.faces := hP.fintype
      let : Fintype M.faces := hM.fintype
      let : Fintype N.faces := hN.fintype
      ∃ (FP : SimplicialComplex.cwo P N)
        (FM : SimplicialComplex.cwo M N)
        (EP : SimplicialComplex.cLH FP)
        (EM : SimplicialComplex.cLH FM)
        (VP : SimplicialComplex.ege EP)
        (VM : SimplicialComplex.ege EM)
        (CP : (N.space ×ˢ I : Set ((t → ℝ × V3) × ℝ)) ≃ₜ
          (P.ai9 N).space)
        (CM : (N.space ×ˢ I : Set ((t → ℝ × V3) × ℝ)) ≃ₜ
          (M.ai9 N).space)
        (C : (N.space ×ˢ Icc (-1 : ℝ) 1 : Set ((t → ℝ × V3) × ℝ)) ≃ₜ
          (K.ai9 N).space),
      C.f8 ∧
      ((K.ai9 N).space =
        (P.ai9 N).space ∪ (M.ai9 N).space) ∧
      ((P.ai9 N).space ∩ (M.ai9 N).space =
        N.space) ∧
      (∀ z : (N.space ×ˢ I : Set ((t → ℝ × V3) × ℝ)),
        (C ⟨z, ⟨z.property.1, by linarith [z.property.2.1], z.property.2.2⟩⟩ :
          t → ℝ × V3) = CP z) ∧
      (∀ z : (N.space ×ˢ Icc (-1 : ℝ) 0 : Set ((t → ℝ × V3) × ℝ)),
        (C ⟨z, ⟨z.property.1, z.property.2.1, by linarith [z.property.2.2]⟩⟩ :
          t → ℝ × V3) =
          CM ⟨((z : (t → ℝ × V3) × ℝ).1, -(z : (t → ℝ × V3) × ℝ).2),
            ⟨z.property.1, by constructor <;> linarith [z.property.2.1, z.property.2.2]⟩⟩) ∧
      (∀ (x : t → ℝ × V3) (hx : x ∈ N.space),
        (C ⟨(x, 0), ⟨hx, by norm_num, zero_le_one⟩⟩ : t → ℝ × V3) = x) ∧
      (∀ z, (C z : t → ℝ × V3) ∈ N.space ↔ (z : (t → ℝ × V3) × ℝ).2 = 0) ∧
      CP.f8 ∧ CM.f8 ∧
      (∀ (x : t → ℝ × V3) (hx : x ∈ N.space),
        (CP ⟨(x, 0), ⟨hx, le_rfl, zero_le_one⟩⟩ : t → ℝ × V3) = x ∧
        (CM ⟨(x, 0), ⟨hx, le_rfl, zero_le_one⟩⟩ : t → ℝ × V3) = x) ∧
      (∀ x : (N.space ×ˢ I : Set ((t → ℝ × V3) × ℝ)),
        ((CP x : t → ℝ × V3) ∈ N.space ↔ (x : (t → ℝ × V3) × ℝ).2 = 0) ∧
        ((CM x : t → ℝ × V3) ∈ N.space ↔ (x : (t → ℝ × V3) × ℝ).2 = 0)) ∧
      (∀ (p : N.vertices)
        (x : ((N.m6 {(p : t → ℝ × V3)}).space ×ˢ I :
          Set ((t → ℝ × V3) × ℝ))),
        (CP ⟨x, ⟨N.azA.aaN.subset
          (SimplicialComplex.zV
            (N.bbp {(p : t → ℝ × V3)}) x.property.1),
          x.property.2⟩⟩ : t → ℝ × V3) = VP.chart p x ∧
        (CM ⟨x, ⟨N.azA.aaN.subset
          (SimplicialComplex.zV
            (N.bbp {(p : t → ℝ × V3)}) x.property.1),
          x.property.2⟩⟩ : t → ℝ × V3) = VM.chart p x) ∧
      Continuous F ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      L ≤ K ∧ T ≤ K ∧ N ≤ T ∧ P ≤ T ∧ M ≤ T ∧ N ≤ P ∧ N ≤ M ∧
      (∀ a ∈ K.faces, (∀ v ∈ a, v ∈ L.vertices) → a ∈ L.faces) ∧
      (∀ a ∈ K.faces, (∀ v ∈ a, v ∈ N.vertices) → a ∈ N.faces) ∧
      (∀ a ∈ T.faces, (∀ v ∈ a, v ∈ P.vertices) → a ∈ P.faces) ∧
      (∀ a ∈ T.faces, (∀ v ∈ a, v ∈ M.vertices) → a ∈ M.faces) ∧
      (∀ Q ∈ ({T, P, M} : Set (SimplicialComplex ℝ (t → ℝ × V3))),
        ∀ a ∈ Q.faces, (∀ v ∈ a, v ∈ N.vertices) → a ∈ N.faces) ∧
      K.space = F '' R ∧ L.space = F '' frontier R ∧ N.space = F '' S ∧
      (∀ x : R, (H x : t → ℝ × V3) = F x) ∧
      ContinuousOn g K.space ∧
      (∀ z : K.space, (g z : X) = (H.symm z : X)) ∧
      e5 e (fun z => (g z : X)) K.space ∧
      IsOpen W ∧ S ⊆ W ∧ Rpos ∪ aZd = W ∧ Rpos ∩ aZd = S ∧
      T.faces = ⋃ p : N.vertices, (K.jZ p).faces ∧
      T.space = ⋃ p : N.vertices, (K.jZ p).space ∧
      MapsTo (fun z => (g z : X)) T.space W ∧
      P.space = T.space ∩ (fun z => (g z : X)) ⁻¹' Rpos ∧
      M.space = T.space ∩ (fun z => (g z : X)) ⁻¹' aZd ∧
      P.space ∪ M.space = T.space ∧ P.space ∩ M.space = N.space ∧
      (∀ a ∈ T.faces, a ∈ P.faces ∨ a ∈ M.faces) ∧
      P.faces ∩ M.faces = N.faces ∧
      (∀ a ∈ N.faces, ∃ b ∈ N.faces, a ⊆ b ∧ b.card = 3) ∧
      (∀ a ∈ N.faces, a.card = 2 → (N.aaQ a).vertices.ncard = 2) ∧
      (∀ a ∈ P.faces, ∃ b ∈ P.faces, a ⊆ b ∧ b.card = 4) ∧
      (∀ a ∈ M.faces, ∃ b ∈ M.faces, a ⊆ b ∧ b.card = 4) ∧
      (∀ a ∈ N.faces, a.card = 3 →
        {b : Finset (t → ℝ × V3) | b ∈ P.faces ∧ b.card = 4 ∧ a ⊆ b}.ncard = 1 ∧
        {b : Finset (t → ℝ × V3) | b ∈ M.faces ∧ b.card = 4 ∧ a ⊆ b}.ncard = 1) ∧
      ∀ p : N.vertices,
        MapsTo (fun z => (g z : X)) (K.jZ p).space (B p).source ∧
        (B p).source ⊆ W ∧
        (∀ i, (e i).symm.trans (B p) ∈ jz V3) ∧
        (K.jZ p).n9 (fun z => B p (g z)) ∧
        InjOn (fun z => B p (g z)) (K.jZ p).space ∧
        (∃ O : Set X, IsOpen O ∧ (g p : X) ∈ O ∧ O ⊆ (B p).source ∧
          O ⊆ (fun z => (g z : X)) '' (K.jZ p).space) ∧
        B p (g p) ∈ interior ((fun z => B p (g z)) '' (K.jZ p).space) ∧
        (∀ z ∈ (K.jZ p).space,
          (z ∈ N.space ↔ (B p (g z)) 0 = 0) ∧
          ((g z : X) ∈ Rpos ↔ 0 ≤ (B p (g z)) 0) ∧
          ((g z : X) ∈ aZd ↔ (B p (g z)) 0 ≤ 0)) ∧
        T.jZ p = K.jZ p ∧ T.link p = K.link p ∧
        (P.jZ p).space = (K.jZ p).space ∩ {z | 0 ≤ (B p (g z)) 0} ∧
        (M.jZ p).space = (K.jZ p).space ∩ {z | (B p (g z)) 0 ≤ 0} ∧
        (N.jZ p).space = (K.jZ p).space ∩ {z | (B p (g z)) 0 = 0} ∧
        (P.link p).space = (K.link p).space ∩ {z | 0 ≤ (B p (g z)) 0} ∧
        (M.link p).space = (K.link p).space ∩ {z | (B p (g z)) 0 ≤ 0} ∧
        (N.link p).space = (K.link p).space ∩ {z | (B p (g z)) 0 = 0} ∧
        c8 V3 (P.jZ p).space
          ((P.link p).space ∪ (N.jZ p).space) ∧
        c8 V3 (M.jZ p).space
          ((M.link p).space ∪ (N.jZ p).space) ∧
        c8 (ℝ × ℝ) (N.jZ p).space (N.link p).space ∧
        Nonempty (SimplicialComplex.cD2 P N p) ∧
        Nonempty (SimplicialComplex.cD2 M N p) := by
  classical
  obtain ⟨t, F, K, L, N, T, P, M, H, g, W, Rp, Rn, B, hK, hT, hP, hM, hN,
    FP, FM, EP, EM, VP, VM, CP, CM, hCP, hCM, hbase, hzero, hlocal, z4⟩ :=
    s.aarC hR he hSR
  let : Fintype K.faces := hK.fintype
  let : Fintype P.faces := hP.fintype
  let : Fintype M.faces := hM.fintype
  let : Fintype N.faces := hN.fintype
  have ana := z4
  obtain ⟨_, _, _, hTK, _, hPT, hMT, hNP, hNM,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hTf, hTs,
    _, _, _, egf, egg, _⟩ := z4
  have hPK : P ≤ K := fun _ ha => hTK (hPT ha)
  have hMK : M ≤ K := fun _ ha => hTK (hMT ha)
  have hcover : ∀ p ∈ N.vertices, (K.jZ p).space ⊆ P.space ∪ M.space := by
    intro p hp x hx
    exact egf.symm.subset (hTs.symm.subset (mem_iUnion.mpr ⟨⟨p, hp⟩, hx⟩))
  obtain ⟨hunion, hinter⟩ :=
    K.aarL N P M hPK hMK hNP hNM hcover egg
  let U : Bool → Set (t → ℝ × V3) := fun b =>
    if b then (P.ai9 N).space else (M.ai9 N).space
  let D : ∀ b, (N.space ×ˢ I : Set ((t → ℝ × V3) × ℝ)) ≃ₜ U b :=
    fun b => Bool.rec CM CP b
  have hD : ∀ b, (D b).f8 := by
    intro b
    cases b
    · exact hCM
    · exact hCP
  have b7F : ∀ b (x : t → ℝ × V3) (hx : x ∈ N.space),
      (D b ⟨(x, 0), ⟨hx, le_rfl, zero_le_one⟩⟩ : t → ℝ × V3) = x := by
    intro b x hx
    cases b
    · exact (hbase x hx).2
    · exact (hbase x hx).1
  have asP : ∀ b z, (D b z : t → ℝ × V3) ∈ N.space ↔
      (z : (t → ℝ × V3) × ℝ).2 = 0 := by
    intro b z
    cases b
    · exact (hzero z).2
    · exact (hzero z).1
  obtain ⟨C0, hC0, hpos, hneg, d5R, bWl⟩ :=
    Homeomorph.qOa N.space U D hD b7F asP hinter
  let C := C0.trans (Homeomorph.setCongr hunion.symm)
  have hC : C.f8 := hC0.setCongr rfl hunion.symm
  exact ⟨t, F, K, L, N, T, P, M, H, g, W, Rp, Rn, B, hK, hT, hP, hM, hN,
    FP, FM, EP, EM, VP, VM, CP, CM, C, hC, hunion, hinter,
    hpos, hneg, d5R, bWl, hCP, hCM, hbase, hzero, hlocal, ana⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
theorem mEX
    {X : Type*} [Qb X]
    (Q : Qa X V3) {S S' C : Set X} {T : Set V3}
    (hC : IsClosed C) (abY : S' \ C = S \ C)
    {w : V3} (hwQ : w ∈ Q.target) (hwC : Q.symm w ∉ C)
    (f6m : ∀ O : Set V3, IsOpen O → w ∈ O →
      ∃ B : Qa V3 P3,
        w ∈ B.source ∧ B.source ⊆ O ∧ B w = 0 ∧
        k7 B B.source ∧
        k7 B.symm B.target ∧
        (∀ x ∈ B.source, Q.symm x ∈ S ↔ (B x).2 = 0) ∧
        ∀ x ∈ B.source, x ∈ T ↔ (B x).1.1 = 0) :
    ∀ O : Set V3, IsOpen O → w ∈ O →
      ∃ B : Qa V3 P3,
        w ∈ B.source ∧ B.source ⊆ O ∧ B w = 0 ∧
        k7 B B.source ∧
        k7 B.symm B.target ∧
        (∀ x ∈ B.source, Q.symm x ∈ S' ↔ (B x).2 = 0) ∧
        ∀ x ∈ B.source, x ∈ T ↔ (B x).1.1 = 0 := by
  intro O hO hwO
  let V := O ∩ (Q.target ∩ Q.symm ⁻¹' Cᶜ)
  have hV : IsOpen V := hO.inter (Q.isOpen_inter_preimage_symm hC.isOpen_compl)
  obtain ⟨B, hwB, hBV, hzero, hB, hBi, hS, hT⟩ :=
    f6m V hV ⟨hwO, hwQ, hwC⟩
  refine ⟨B, hwB, hBV.trans inter_subset_left, hzero, hB, hBi, ?_, hT⟩
  intro x hx
  have hxC : Q.symm x ∉ C := (hBV hx).2.2
  have hmem : Q.symm x ∈ S' ↔ Q.symm x ∈ S := by
    simpa only [mem_sdiff, hxC, not_false_eq_true, and_true] using
      (Set.ext_iff.mp abY (Q.symm x))
  exact hmem.trans (hS x hx)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
def fs0
    {E X ι κ : Type*} [Qc E] [Qd ℝ E]
    [Qj E] [Qb X]
    (e : ι → Qa X V3) (S : κ → Set X)
    (K : SimplicialComplex ℝ E) (g : E → X) (Z : Set X) : Prop :=
  ∀ (F : X ≃ₜ X) (W : Set X),
    IsOpen W → Z ∪ g '' K.vertices ⊆ W → EqOn F id W →
    (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
      jz V3) →
    (∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
      jz V3) →
    (∀ a ∈ K.faces, a.card = 2 →
      ((F '' (⋃ i, S i)) ∩ (g '' convexHull ℝ (a : Set E))).Finite) →
    (∀ i, ∀ a ∈ K.faces, a.card = 2 →
      apP e (F '' S i) K g a) →
    ((⋃ a : K.acf 2, g '' convexHull ℝ (a.1 : Set E)) ∩ (⋃ i, S i)).ncard ≤
      ((⋃ a : K.acf 2, g '' convexHull ℝ (a.1 : Set E)) ∩
        (F '' (⋃ i, S i))).ncard
theorem qPb
    {E X ι κ : Type*} [Qc E] [Qd ℝ E]
    [Qj E] [Qb X]
    {e : ι → Qa X V3} (S : κ → Set X)
    (K : SimplicialComplex ℝ E) (g : E → X) (Z : Set X)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (F : X ≃ₜ X) {W : Set X} (hW : IsOpen W)
    (hmarks : Z ∪ g '' K.vertices ⊆ W) (hfix : EqOn F id W)
    (akw : ∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
      jz V3)
    (auc : ∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
      jz V3)
    (hmin : ∀ (G : X ≃ₜ X) (V : Set X),
      IsOpen V → Z ∪ g '' K.vertices ⊆ V → EqOn G id V →
      (∀ i j, (e i).symm.trans (G.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) →
      (∀ i j, (e i).symm.trans (G.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) →
      (∀ a ∈ K.faces, a.card = 2 →
        ((G '' (⋃ i, S i)) ∩ (g '' convexHull ℝ (a : Set E))).Finite) →
      (∀ i, ∀ a ∈ K.faces, a.card = 2 →
        apP e (G '' S i) K g a) →
      ((⋃ a : K.acf 2, g '' convexHull ℝ (a.1 : Set E)) ∩
        (F '' (⋃ i, S i))).ncard ≤
      ((⋃ a : K.acf 2, g '' convexHull ℝ (a.1 : Set E)) ∩
        (G '' (⋃ i, S i))).ncard) :
    fs0 e (fun i => F '' S i) K g Z := by
  intro G V hV iNx c3T anu apS iNy iNz
  have himage (B : Set X) : (F.trans G) '' B = G '' (F '' B) := by
    rw [image_image]
    rfl
  obtain ⟨hPL, hinv⟩ := iNA e hcover F G akw auc anu apS
  obtain ⟨hWV, mFY, mFZ, _⟩ := mF0
    F G hW hV hmarks iNx hfix c3T
  have h := hmin (F.trans G) (W ∩ V) hWV mFY mFZ hPL hinv
    (by simpa only [himage, image_iUnion] using iNy)
    (by simpa only [himage] using iNz)
  simpa only [himage, image_iUnion] using h
theorem fs0.aaur
    {E X ι κ : Type*} [Qc E] [Qd ℝ E]
    [Qj E] [Qb X]
    {e : ι → Qa X V3} {S : κ → Set X}
    {K : SimplicialComplex ℝ E} {g : E → X} {Z : Set X}
    (hmin : fs0 e S K g Z)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (F : X ≃ₜ X) {W : Set X} (hW : IsOpen W)
    (hmarks : Z ∪ g '' K.vertices ⊆ W) (hfix : EqOn F id W)
    (akw : ∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
      jz V3)
    (auc : ∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
      jz V3)
    (hcount : ((⋃ a : K.acf 2, g '' convexHull ℝ (a.1 : Set E)) ∩
      (F '' (⋃ i, S i))).ncard =
      ((⋃ a : K.acf 2, g '' convexHull ℝ (a.1 : Set E)) ∩ (⋃ i, S i)).ncard) :
    fs0 e (fun i => F '' S i) K g Z := by
  apply qPb S K g Z hcover F
    hW hmarks hfix akw auc
  intro G V hV iNx c3T anu apS iNy iNz
  rw [hcount]
  exact hmin G V hV iNx c3T anu apS iNy iNz
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aatl
    {E X ι κ : Type*} [Qc E] [Qd ℝ E] [Qj E]
    [Qb X] [T2Space X] [Finite κ]
    {e : ι → Qa X V3} {Z : Set X}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (hcover : ∀ y, ∃ i, y ∈ (e i).source)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K M : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hMK : M ≤ K)
    (g : E → X) (hgc : Qe g K.space) (hgi : InjOn g K.space)
    (ac6 : ∀ p ∈ K.vertices, ∃ B : Qa X V3,
      MapsTo g (K.jZ p).space B.source ∧
      (∀ i, (e i).symm.trans B ∈ jz V3) ∧
      (K.jZ p).n9 (B ∘ g))
    (hZ : IsClosed Z) (hmark : ∀ x ∈ K.space, g x ∈ Z ↔ x ∈ M.space)
    (hSZ : Disjoint (⋃ i, S i) Z) :
    ∃ (F : X ≃ₜ X) (C : Set X),
      Qf C ∧ Disjoint C Z ∧ EqOn F id Cᶜ ∧
      (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      Nonempty (∀ i, oG e (F '' S i)) ∧
      Disjoint (F '' (⋃ i, S i)) (g '' K.vertices) ∧
      ∀ a ∈ K.faces, a.card = 2 →
        ((F '' (⋃ i, S i)) ∩ (g '' convexHull ℝ (a : Set E))).Finite ∧
        apP e (F '' (⋃ i, S i)) K g a := by
  classical
  have hV : (g '' K.vertices).Finite := by
    apply Set.Finite.image
    rw [K.vertices_eq]
    exact hK.biUnion (fun a _ => a.finite_toSet)
  obtain ⟨F₀, C₀, hC₀, mFn, mFo, gRi, gRj, hS₀, hV₀⟩ :=
    aatm S sS hdis hcover he hZ hSZ hV.toFinset
  have mFp : Disjoint (F₀ '' (⋃ i, S i)) (g '' K.vertices) := by simpa using hV₀
  let P (T : Finset (Finset E)) : Prop :=
    ∃ (F : X ≃ₜ X) (C : Set X),
      Qf C ∧ Disjoint C Z ∧ EqOn F id Cᶜ ∧
      (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      Nonempty (∀ i, oG e (F '' S i)) ∧
      Disjoint (F '' (⋃ i, S i)) (g '' K.vertices) ∧
      ∀ a ∈ T, ((F '' (⋃ i, S i)) ∩ (g '' convexHull ℝ (a : Set E))).Finite ∧
        apP e (F '' (⋃ i, S i)) K g a
  have arx (T : Finset (Finset E)) :
      (∀ a ∈ T, a ∈ K.faces ∧ a.card = 2) → P T := by
    induction T using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨F₀, C₀, hC₀, mFn, mFo, gRi, gRj, hS₀, mFp, by simp⟩
    | @insert a T haT ih =>
      intro hT
      have haK := (hT a (Finset.mem_insert_self _ _)).1
      have hac := (hT a (Finset.mem_insert_self _ _)).2
      have hT' (b : Finset E) (hb : b ∈ T) : b ∈ K.faces ∧ b.card = 2 :=
        hT b (Finset.mem_insert_of_mem hb)
      obtain ⟨F, C, hC, hCZ, ayo, akw, auc, ⟨sF⟩, hFV, alO⟩ := ih hT'
      have hFZ : Disjoint (F '' (⋃ i, S i)) Z := by
        apply disjoint_left.mpr
        rintro x ⟨y, hy, hxy⟩ hxZ
        have hfix : F x = x := ayo (fun hc => disjoint_left.mp hCZ hc hxZ)
        have hyx : y = x := F.injective (hxy.trans hfix.symm)
        exact disjoint_left.mp hSZ (hyx ▸ hy) hxZ
      by_cases haM : a ∈ M.faces
      · have haZ : g '' convexHull ℝ (a : Set E) ⊆ Z := by
          rintro _ ⟨x, hx, rfl⟩
          exact (hmark x (K.convexHull_subset_space haK hx)).mpr
            (M.convexHull_subset_space haM hx)
        have hempty : (F '' (⋃ i, S i)) ∩ (g '' convexHull ℝ (a : Set E)) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          exact fun x hx => disjoint_left.mp hFZ hx.1 (haZ hx.2)
        refine ⟨F, C, hC, hCZ, ayo, akw, auc, ⟨sF⟩, hFV, ?_⟩
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        · refine ⟨hempty.symm ▸ finite_empty, ?_⟩
          intro y hy
          exact (disjoint_left.mp hFZ hy.1 (haZ hy.2)).elim
        · exact alO b hb
      · obtain ⟨p, q, hpq, bgS⟩ := Finset.card_eq_two.mp hac
        subst a
        obtain ⟨G, D, hD, hDZ, hDV, hDE, anQ, anu, apS, hSG, hfinite,
            abp⟩ :=
          aatn (fun i => F '' S i) sF
            (by
              intro i j hij
              apply disjoint_left.mpr
              rintro x ⟨a, ha, hax⟩ ⟨b, hb, hbx⟩
              exact disjoint_left.mp (hdis hij) ha (F.injective (hbx.trans hax.symm) ▸ hb))
            hcover he K M hK hMK g hgc hgi ac6 hZ hmark
            (by simpa only [← image_iUnion] using hFV) p q hpq haK haM
        rw [← image_iUnion] at hfinite abp
        have himage : (F.trans G) '' (⋃ i, S i) = G '' (F '' (⋃ i, S i)) := by
          rw [image_image]
          rfl
        have hPL := b3b e hcover F G akw anu
        have hinv := b3b e hcover G.symm F.symm apS auc
        refine ⟨F.trans G, C ∪ D, hC.union hD,
          disjoint_union_left.mpr ⟨hCZ, hDZ⟩, ?_, hPL, hinv,
          ⟨fun i => Classical.choice ((sS i).cDU (F.trans G) hcover hPL)⟩, ?_, ?_⟩
        · intro x hx
          change G (F x) = x
          rw [ayo (fun hc => hx (Or.inl hc))]
          exact anQ (fun hd => hx (Or.inr hd))
        · apply disjoint_left.mpr
          rintro x hx hxV
          obtain ⟨y, hy, hxy⟩ := himage.subset hx
          have hfix : G x = x := anQ (fun hd => disjoint_left.mp hDV hd hxV)
          have hyx : y = x := G.injective (hxy.trans hfix.symm)
          exact disjoint_left.mp hFV (hyx ▸ hy) hxV
        · intro b hb
          rw [himage]
          rcases Finset.mem_insert.mp hb with rfl | hb
          · simpa only [Finset.coe_pair, convexHull_pair] using And.intro hfinite abp
          · have hbne : b ≠ {p, q} := by
              intro h
              exact haT (h ▸ hb)
            have hDb := hDE b (hT' b hb).1 (hT' b hb).2 hbne
            have hfix (x : X) (hx : x ∈ g '' convexHull ℝ (b : Set E)) : G x = x :=
              anQ (fun hd => disjoint_left.mp hDb hd hx)
            have aap : (G '' (F '' (⋃ i, S i))) ∩ (g '' convexHull ℝ (b : Set E)) =
                (F '' (⋃ i, S i)) ∩ (g '' convexHull ℝ (b : Set E)) := by
              ext x
              constructor
              · rintro ⟨⟨y, hy, hxy⟩, hxb⟩
                have hyx : y = x := G.injective (hxy.trans (hfix x hxb).symm)
                exact ⟨hyx ▸ hy, hxb⟩
              · rintro ⟨hx, hxb⟩
                exact ⟨⟨x, hx, hfix x hxb⟩, hxb⟩
            refine ⟨aap.symm ▸ (alO b hb).1, ?_⟩
            exact (alO b hb).2.eBn G hD.isClosed hDb anQ
  let T := hK.toFinset.filter (fun a => a.card = 2)
  have hT (a : Finset E) (ha : a ∈ T) : a ∈ K.faces ∧ a.card = 2 := by
    simpa only [T, Finset.mem_filter, Set.Finite.mem_toFinset] using ha
  obtain ⟨F, C, hC, hCZ, ayo, akw, auc, hsF, hFV, alO⟩ := arx T hT
  refine ⟨F, C, hC, hCZ, ayo, akw, auc, hsF, hFV, ?_⟩
  intro a ha hac
  exact alO a (by simp only [T, Finset.mem_filter, Set.Finite.mem_toFinset, ha, hac,
    and_self])
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Sphere" => sphere (0 : V3) 1
theorem oG.aaSE
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {S R U : Set X}
    (s : oG e S) (d : Fin 2 → Set V3) {r : Set V3}
    (hd : ∀ i, c8 P2 (d i) r)
    (oL : d 0 ∪ d 1 = Sphere) (hinter : d 0 ∩ d 1 = r)
    (i j : Fin 2) (hU : IsOpen U) (hrU : s.map '' r ⊆ U)
    (hi : (S ∩ R) ∩ U ⊆ s.map '' d i)
    {k b : Set V3} (hkc : IsClosed (s.map '' k))
    (hkr : Disjoint (s.map '' k) (s.map '' r)) (hkb : k ∪ b = d j)
    (hbR : s.map '' b ⊆ R) (hrne : (s.map '' r).Nonempty) : j = i := by
  have hdS (l : Fin 2) : d l ⊆ Sphere := by
    fin_cases l
    · exact subset_union_left.trans oL.subset
    · exact subset_union_right.trans oL.subset
  have hsi : InjOn s.map Sphere := by
    intro x hx y hy hxy
    rw [s.map_eq ⟨x,hx⟩,s.map_eq ⟨y,hy⟩] at hxy
    exact congrArg Subtype.val (s.parametrization.injective (Subtype.ext hxy))
  have cLN (x : V3) (hx : x ∈ Sphere) : s.map x ∈ S := by
    rw [s.map_eq ⟨x,hx⟩]
    exact (s.parametrization ⟨x,hx⟩).property
  obtain ⟨x,hxr⟩ := hrne
  have cEr : x ∈ closure (s.map '' (d j \ r)) := by
    have hc : Qe s.map (closure (d j \ r)) := by
      rw [(hd j).closure_sdiff]
      exact s.afd.continuousOn.mono (hdS j)
    apply hc.image_closure
    rw [(hd j).closure_sdiff]
    exact image_mono (hd j).1 hxr
  obtain ⟨y,hyU,hy⟩ := mem_closure_iff.mp cEr (U ∩ (s.map '' k)ᶜ)
    (hU.inter hkc.isOpen_compl)
    ⟨hrU hxr,fun h => disjoint_left.mp hkr h hxr⟩
  obtain ⟨z,hz,hzy⟩ := hy
  have hyb : y ∈ s.map '' b := by
    rcases hkb.symm.subset hz.1 with hk | hb
    · exact (hyU.2 ⟨z,hk,hzy⟩).elim
    · exact ⟨z,hb,hzy⟩
  have hyS : y ∈ S := hzy ▸ cLN z (hdS j hz.1)
  have hyi : y ∈ s.map '' d i := hi ⟨⟨hyS,hbR hyb⟩,hyU.1⟩
  by_contra hji
  have hji' : j = i.rev := by fin_cases i <;> fin_cases j <;> simp_all
  have hdd : d j ∩ d i = r := by
    rw [hji']
    fin_cases i
    · exact (inter_comm _ _).trans hinter
    · exact hinter
  have hyr : y ∈ s.map '' r := by
    rw [←hdd,hsi.image_inter (hdS j) (hdS i)]
    exact ⟨⟨z,hz.1,hzy⟩,hyi⟩
  obtain ⟨w,hw,hwy⟩ := hyr
  exact hz.2 ((hsi ((hd 0).1.trans (hdS 0) hw) (hdS j hz.1)
    (hwy.trans hzy.symm)) ▸ hw)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "W3" => ((ℝ × ℝ) × ℝ)
theorem apP.aaTd
    {E X ι : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qj E] [Qb X]
    {e : ι → Qa X V3} {S : Set X}
    {K : SimplicialComplex ℝ E} {g : E → X} {p q : E}
    (h : apP e S K g {p,q})
    (hgi : InjOn g K.space) (hSV : Disjoint S (g '' K.vertices))
    (hpq : p ≠ q) {t : Finset E} (ht : t ∈ K.faces) (ht4 : t.card = 4)
    (hat : ({p,q} : Finset E) ⊆ t) {y : X}
    (hy : y ∈ S ∩ (g '' segment ℝ p q)) :
    ∃ (B : Qa X V3) (V : Set V3)
      (F : W3 ≃ᴬ[ℝ] V3) (A : E →ᴬ[ℝ] V3) (w : V3),
      (∀ i, (e i).symm.trans B ∈ jz V3) ∧
      y ∈ B.source ∧ IsOpen V ∧ B y ∈ V ∧ V ⊆ B.target ∧ F 0 = B y ∧
      (∀ z, F z ∈ V → (B.symm (F z) ∈ S ↔ z.2 = 0)) ∧
      MapsTo g (convexHull ℝ (t : Set E)) B.source ∧
      EqOn (B ∘ g) A (convexHull ℝ (t : Set E)) ∧
      InjOn A (convexHull ℝ (t : Set E)) ∧
      w ∈ interior (A '' convexHull ℝ (t : Set E)) ∧ (F.symm w).2 = 0 := by
  classical
  have ha : ({p,q} : Finset E) ∈ K.faces :=
    K.down_closed ht hat (Finset.insert_nonempty _ _)
  have hy' : y ∈ S ∩ (g '' convexHull ℝ (({p,q} : Finset E) : Set E)) := by
    simpa only [Finset.coe_pair,convexHull_pair] using hy
  obtain ⟨B,V,F,hB,hyB,hV,hyV,hVB,hF,hFS,hFL,hco⟩ := h y hy'
  obtain ⟨hmap,A,hA⟩ := hco t ht hat
  have hTK := K.convexHull_subset_space ht
  have acW : segment ℝ p q ⊆ convexHull ℝ (t : Set E) := by
    rw [← convexHull_pair]
    exact convexHull_mono (by simpa only [Finset.coe_pair] using Finset.coe_subset.mpr hat)
  have hAi : InjOn A (convexHull ℝ (t : Set E)) := by
    intro x hx z hz hxz
    exact hgi (hTK hx) (hTK hz)
      (B.injOn (hmap hx) (hmap hz) ((hA hx).trans (hxz.trans (hA hz).symm)))
  have iLW : A p ≠ A q := fun heq => hpq (hAi
    (acW (left_mem_segment ℝ p q)) (acW (right_mem_segment ℝ p q)) heq)
  have u6 : A '' segment ℝ p q = segment ℝ (A p) (A q) := image_segment ℝ A.toAffineMap p q
  have cUZ : B y ∈ segment ℝ (A p) (A q) := by
    obtain ⟨x,hx,hxy⟩ := hy.2
    rw [← u6]
    exact ⟨x,hx,(hA (acW hx)).symm.trans (congrArg B hxy)⟩
  have hnot (v : E) (hv : v ∈ ({p,q} : Finset E)) : B y ≠ A v := by
    intro heq
    have hvT : v ∈ convexHull ℝ (t : Set E) := subset_convexHull ℝ _ (hat hv)
    have iNw : y = g v := B.injOn hyB (hmap hvT) (heq.trans (hA hvT).symm)
    exact disjoint_left.mp hSV hy.1 ⟨v,K.ala ha hv,iNw.symm⟩
  have eAy : B y ∈ openSegment ℝ (A p) (A q) :=
    mem_openSegment_of_ne_left_right (hnot p (by simp)).symm (hnot q (by simp)).symm cUZ
  have mJ (x : V3) (hx : x ∈ V) (hxs : x ∈ segment ℝ (A p) (A q)) :
      (F.symm x).1 = 0 := by
    have a5u : B.symm x ∈ g '' convexHull ℝ (({p,q} : Finset E) : Set E) := by
      obtain ⟨z,hz,hzx⟩ := u6.symm.subset hxs
      refine ⟨z,by simpa only [Finset.coe_pair,convexHull_pair] using hz,?_⟩
      rw [← hzx,← hA (acW hz),Function.comp_apply,B.left_inv (hmap (acW hz))]
    exact (hFL (F.symm x) (by simpa using hx)).mp (by simpa using a5u)
  have rP := iLU F hF hV hyV eAy iLW mJ
  let L : V3 →ᵃ[ℝ] ℝ :=
    (LinearMap.snd ℝ (ℝ × ℝ) ℝ).toAffineMap.comp F.symm.toAffineEquiv.toAffineMap
  have hy0 : L (B y) = 0 := by
    change (F.symm (B y)).2 = 0
    rw [← hF,F.symm_apply_apply]
    rfl
  obtain ⟨u,hu,huy⟩ := (openSegment_eq_image_lineMap ℝ (A p) (A q)).symm ▸ eAy
  have hsum : (1-u)*L (A p) + u*L (A q) = 0 := by
    rw [← huy,AffineMap.apply_lineMap,AffineMap.lineMap_apply_ring] at hy0
    exact hy0
  have hop : (L (A p) < 0 ∧ 0 < L (A q)) ∨ (L (A q) < 0 ∧ 0 < L (A p)) := by
    change L (A p) ≠ 0 ∧ L (A q) ≠ 0 at rP
    rcases lt_or_gt_of_ne rP.1 with hp | hp
    · left
      refine ⟨hp,?_⟩
      by_contra! hq
      have hn := mul_neg_of_pos_of_neg (sub_pos.mpr hu.2) hp
      have hn' := mul_nonpos_of_nonneg_of_nonpos hu.1.le hq
      linarith
    · right
      refine ⟨?_,hp⟩
      by_contra! hq
      have hn := mul_pos (sub_pos.mpr hu.2) hp
      have hn' := mul_nonneg hu.1.le hq
      linarith
  have hball := dgI t (K.indep ht) ht4
  obtain ⟨J,_,hJ,hJs,_,_⟩ := hball.aN8
  have b23 : fF A (convexHull ℝ (t : Set E)) :=
    ⟨J,hJ,hJs,J.wY A⟩
  have aaTi := hball.image b23 hAi
  have hne := (aaTi.dIt rfl).nonempty
  have hconv : Convex ℝ (A '' convexHull ℝ (t : Set E)) :=
    (convex_convexHull ℝ _).affine_image A.toAffineMap
  have hpC : A p ∈ A '' convexHull ℝ (t : Set E) :=
    mem_image_of_mem _ (acW (left_mem_segment ℝ p q))
  have hqC : A q ∈ A '' convexHull ℝ (t : Set E) :=
    mem_image_of_mem _ (acW (right_mem_segment ℝ p q))
  have hex : ∃ w ∈ interior (A '' convexHull ℝ (t : Set E)), L w = 0 := by
    rcases hop with ⟨hp,hq⟩ | ⟨hq,hp⟩
    · exact qXz hconv hne L hpC hqC hp hq
    · exact qXz hconv hne L hqC hpC hq hp
  obtain ⟨w,hw,hwL⟩ := hex
  exact ⟨B,V,F,A,w,hB,hyB,hV,hyV,hVB,hF,hFS,hmap,hA,hAi,hw,hwL⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
theorem qXp
    {E : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {D q : Set E} (hD : c8 (ℝ × ℝ) D q)
    {a b : ℝ} (hab : a < b) (side : Bool) :
    c8 (ℝ × ℝ)
      ((D ×ˢ {if side then a else b}) ∪ (q ×ˢ Icc a b))
      (q ×ˢ {if side then b else a}) := by
  let s : Set (E × ℝ) := (q ×ˢ Icc a b) ∪ (D ×ˢ ({a,b} : Set ℝ))
  let t := if side then b else a
  let u := if side then a else b
  have htu : t ≠ u := by
    cases side
    · exact hab.ne
    · exact hab.ne'
  have htop : D ×ˢ {t} ⊆ s := by
    rintro z ⟨hz,ht⟩
    refine Or.inr ⟨hz,?_⟩
    rw [show z.2 = t from ht]
    cases side <;> simp [t]
  obtain ⟨x,hx,_⟩ := hD.sdiff_nonempty
  have hout : (s \ (D ×ˢ {t})).Nonempty := by
    refine ⟨(x,u),Or.inr ⟨hx,?_⟩,?_⟩
    · cases side <;> simp [u]
    · exact fun h => htu h.2.symm
  have hprod : c8 ((ℝ × ℝ) × ℝ) (D ×ˢ Icc a b) s :=
    hD.prod (aa2 hab)
  have mMv := hprod.cc1 (by simp [Module.finrank_prod])
    (hD.prod_singleton t) htop hout
  have heq : s \ ((D ×ˢ {t}) \ (q ×ˢ {t})) = (D ×ˢ {u}) ∪ (q ×ˢ Icc a b) := by
    ext ⟨x,z⟩
    have hq := @hD.1 x
    cases side <;> simp only [s,t,u,Bool.false_eq_true,if_false,if_true,
      mem_sdiff,mem_union,mem_prod,mem_Icc,mem_insert_iff,mem_singleton_iff] <;>
      constructor
    · rintro ⟨h,hn⟩
      rcases h with h | ⟨hx,hz | hz⟩
      · exact Or.inr h
      · subst z
        have hxq : x ∈ q := by tauto
        exact Or.inr ⟨hxq,le_rfl,hab.le⟩
      · exact Or.inl ⟨hx,hz⟩
    · rintro (⟨hx,hz⟩ | ⟨hx,haz,hzb⟩)
      · subst z
        exact ⟨Or.inr ⟨hx,Or.inr rfl⟩,by tauto⟩
      · exact ⟨Or.inl ⟨hx,haz,hzb⟩,by tauto⟩
    · rintro ⟨h,hn⟩
      rcases h with h | ⟨hx,hz | hz⟩
      · exact Or.inr h
      · exact Or.inl ⟨hx,hz⟩
      · subst z
        have hxq : x ∈ q := by tauto
        exact Or.inr ⟨hxq,hab.le,le_rfl⟩
    · rintro (⟨hx,hz⟩ | ⟨hx,haz,hzb⟩)
      · subst z
        exact ⟨Or.inr ⟨hx,Or.inl rfl⟩,by tauto⟩
      · exact ⟨Or.inl ⟨hx,haz,hzb⟩,by tauto⟩
  exact heq ▸ mMv
namespace uY
theorem qXa
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
    (P : uY e R j) (b : Bool) :
    let I := if b then Icc (0 : ℝ) (1/2) else Icc (-(1/2 : ℝ)) 0
    let t := if b then (1/2 : ℝ) else -(1/2)
    let C := (Disk ×ˢ {(0 : ℝ)}) ∪ (Rim ×ˢ I)
    c8 V2 C (Rim ×ˢ {t}) ∧
      e5 e P.map C ∧ InjOn P.map C ∧
      P.map '' C = (j '' Disk) ∪ (P.map '' (Rim ×ˢ I)) ∧
      ∃ H : C ≃ₜ (Disk ×ˢ {t} : Set (V2 × ℝ)), H.f8 ∧
        (∀ x : C, (x : V2 × ℝ) ∈ Rim ×ˢ {t} → (H x : V2 × ℝ) = x) ∧
        ∀ x : C, (H x : V2 × ℝ) ∈ Rim ×ˢ {t} ↔ (x : V2 × ℝ) ∈ Rim ×ˢ {t} := by
  classical
  dsimp only
  let I := if b then Icc (0 : ℝ) (1/2) else Icc (-(1/2 : ℝ)) 0
  let t := if b then (1/2 : ℝ) else -(1/2)
  let C := (Disk ×ˢ {(0 : ℝ)}) ∪ (Rim ×ˢ I)
  have hD2 : c8 (ℝ × ℝ) Disk Rim := by
    exact arl.blH (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  have hC2 : c8 (ℝ × ℝ) C (Rim ×ˢ {t}) := by
    cases b
    · exact qXp hD2 (by norm_num : -(1/2 : ℝ) < 0) false
    · exact qXp hD2 (by norm_num : (0 : ℝ) < 1/2) true
  have hC : c8 V2 C (Rim ×ˢ {t}) :=
    hC2.blH (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  have hsub : C ⊆ Disk ×ˢ Icc (-1 : ℝ) 1 := by
    rintro ⟨x,u⟩ (⟨hx,hu⟩ | ⟨hx,hu⟩)
    · exact ⟨hx,by rw [show u = 0 from hu]; norm_num⟩
    · refine ⟨sphere_subset_closedBall hx,?_⟩
      cases b <;> dsimp [I] at hu <;> constructor <;> linarith [hu.1,hu.2]
  have hPL : e5 e P.map C := by
    obtain ⟨K,_,hK,hKs,_,_⟩ := hC.aN8
    rw [←hKs]
    exact P.polyhedral.restrict_finite K hK (hKs.subset.trans hsub)
  have him : P.map '' C = (j '' Disk) ∪ (P.map '' (Rim ×ˢ I)) := by
    rw [image_union]
    congr 1
    ext y
    constructor
    · rintro ⟨⟨x,u⟩,⟨hx,hu⟩,rfl⟩
      have hu0 : u = 0 := hu
      subst u
      rw [P.central x hx]
      exact mem_image_of_mem j hx
    · rintro ⟨x,hx,rfl⟩
      exact ⟨(x,0),⟨hx,rfl⟩,P.central x hx⟩
  have j6 : c8 V2 (Disk ×ˢ {t}) (Rim ×ˢ {t}) :=
    arl.prod_singleton t
  have hrefl : (Homeomorph.refl (Rim ×ˢ {t} : Set (V2 × ℝ))).f8 := by
    obtain ⟨_,K,_,_,hK,hKs⟩ := hC.aN8
    exact ⟨id,⟨K,hK,hKs,K.wY (ContinuousAffineMap.id ℝ (V2 × ℝ))⟩,
      fun _ => rfl⟩
  obtain ⟨H,hH,hHr,bfl⟩ := hC.exists_extension j6 (Homeomorph.refl _) hrefl
  refine ⟨hC,hPL,P.injective.mono hsub,him,H,hH,?_,fun x => (bfl x).symm⟩
  intro x hx
  exact congrArg Subtype.val (hHr ⟨x,hx⟩)
end uY
end PoincareMT.aY
end
section
open Set Metric Geometry Filter
open scoped Topology
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
theorem uY.rwn (P : uY e R j)
    {δ : ℝ} (hδ : δ ≤ 1) :
    P.map '' (ball (0 : V2) 1 ×ˢ Ioo (-δ) δ) =
      (P.map '' (D ×ˢ Ioo (-δ) δ)) ∩ interior R := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hzD : z.1 ∈ D \ Q := by
      simpa only [closedBall_sdiff_sphere] using hz.1
    have ht : z.2 ∈ I := ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
    refine ⟨⟨z, ⟨hzD.1, hz.2⟩, rfl⟩,
      (mem_interior_iff_notMem_frontier (P.inside ⟨hzD.1, ht⟩)).mpr ?_⟩
    exact fun h => hzD.2 ((P.proper z ⟨hzD.1, ht⟩).mp h)
  · rintro ⟨⟨z, hz, rfl⟩, hy⟩
    have ht : z.2 ∈ I := ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
    refine ⟨z, ⟨?_, hz.2⟩, rfl⟩
    rw [← closedBall_sdiff_sphere]
    refine ⟨hz.1, ?_⟩
    intro hq
    exact ((P.proper z ⟨hz.1, ht⟩).mpr hq).2 hy
theorem uY.acg5 (P : uY e R j)
    {δ : ℝ} (hδ : δ ≤ 1)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹'
      (P.map '' (D ×ˢ Ioo (-δ) δ)))) :
    IsOpen (P.map '' (ball (0 : V2) 1 ×ˢ Ioo (-δ) δ)) := by
  obtain ⟨O, hO, hval⟩ := hopen.image_val
  have aa9 : P.map '' (D ×ˢ Ioo (-δ) δ) = O ∩ R := by
    rw [← hval]
    ext y
    constructor
    · intro hy
      obtain ⟨z, hz, rfl⟩ := hy
      have ht : z.2 ∈ I := ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
      exact ⟨⟨P.map z, P.inside ⟨hz.1, ht⟩⟩, ⟨z, hz, rfl⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact hz
  rw [P.rwn hδ, aa9, inter_assoc,
    inter_eq_self_of_subset_right interior_subset]
  exact hO.inter isOpen_interior
theorem uY.nc8 (P : uY e R j)
    {δ : ℝ} (hδ : δ < 1)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹'
      (P.map '' (D ×ˢ Ioo (-δ) δ)))) :
    interior (P.map '' (D ×ˢ Icc (-δ) δ)) =
      P.map '' (ball (0 : V2) 1 ×ˢ Ioo (-δ) δ) := by
  let C := P.map '' (D ×ˢ Icc (-δ) δ)
  have kL : D ×ˢ Icc (-δ) δ ⊆ D ×ˢ I := by
    intro z hz
    exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hCR : C ⊆ R := by
    rintro _ ⟨z, hz, rfl⟩
    exact P.inside (kL hz)
  apply Subset.antisymm
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := interior_subset hx
    have htI : I ∈ 𝓝 z.2 := Icc_mem_nhds
      (by linarith [hz.2.1]) (by linarith [hz.2.2])
    have hc : Qe (fun t : ℝ => P.map (z.1, t)) I :=
      P.polyhedral.continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨hz.1, ht⟩)
    have bsL : ContinuousAt (fun t : ℝ => P.map (z.1, t)) z.2 :=
      (hc z.2 (kL hz).2).continuousAt htI
    have hn : (fun t : ℝ => P.map (z.1, t)) ⁻¹' interior C ∈ 𝓝 z.2 :=
      bsL.preimage_mem_nhds (isOpen_interior.mem_nhds hx)
    have cQ : Icc (-δ) δ ∈ 𝓝 z.2 := by
      apply Filter.mem_of_superset (inter_mem hn htI)
      intro t ht
      obtain ⟨w, hw, hwz⟩ := interior_subset ht.1
      have heq : w = (z.1, t) := P.injective (kL hw)
        (show (z.1, t) ∈ D ×ˢ I from ⟨hz.1, ht.2⟩) hwz
      have chQ : w.2 = t := congrArg Prod.snd heq
      rw [← chQ]
      exact hw.2
    have ht : z.2 ∈ Ioo (-δ) δ := by
      have h := mem_interior_iff_mem_nhds.mpr cQ
      simpa only [interior_Icc] using h
    rw [P.rwn hδ.le]
    exact ⟨⟨z, ⟨hz.1, ht⟩, rfl⟩, interior_mono hCR hx⟩
  · apply (P.acg5 hδ.le hopen).subset_interior_iff.mpr
    exact image_mono (prod_mono ball_subset_closedBall Ioo_subset_Icc_self)
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
theorem uY.knU
    (P : uY e R j) (he : j3 e R)
    (F : E → X) (hF : e5 e F (Q ×ˢ I))
    (hFi : InjOn F (Q ×ˢ I)) (cW : MapsTo F (Q ×ˢ I) (frontier R))
    (hcenter : ∀ z ∈ Q, F (z, 0) = j z)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (sW : MapsTo F (Q ×ˢ Icc (-a) a)
      (P.map '' (D ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)))) :
    ∃ k : X → E, Qe k (P.map '' (D ×ˢ I)) ∧
      (∀ z ∈ D ×ˢ I, k (P.map z) = z) ∧
      (∀ y ∈ P.map '' (D ×ˢ I), P.map (k y) = y) ∧
      MapsTo k (P.map '' (D ×ˢ I)) (D ×ˢ I) ∧
      fF (k ∘ F) (Q ×ˢ Icc (-a) a) ∧
      InjOn (k ∘ F) (Q ×ˢ Icc (-a) a) ∧
      MapsTo (k ∘ F) (Q ×ˢ Icc (-a) a) (Q ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)) ∧
      (∀ z ∈ Q, k (F (z, 0)) = (z, 0)) ∧
      ∀ z ∈ Q ×ˢ Icc (-a) a, (k (F z)).2 = 0 ↔ z.2 = 0 := by
  obtain ⟨k, hkc, hleft, wL, a29⟩ := P.embedding.isEmbedding.dth
  have kL : Q ×ˢ Icc (-a) a ⊆ Q ×ˢ I := by
    intro z hz
    exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have kF : D ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2) ⊆ D ×ˢ I := by
    intro z hz
    exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hFP : MapsTo F (Q ×ˢ Icc (-a) a) (P.map '' (D ×ˢ I)) :=
    fun _ hz => image_mono kF (sW hz)
  have hq : Qe (k ∘ F) (Q ×ˢ Icc (-a) a) :=
    hkc.comp (hF.continuousOn.mono kL) hFP
  obtain ⟨K, hK, hKS⟩ := dvh (by linarith : -a < a)
  have hqK : Qe (k ∘ F) K.space := hKS.symm ▸ hq
  have hqS : MapsTo (k ∘ F) K.space (D ×ˢ I) :=
    fun _ hz => a29 (hFP (hKS.subset hz))
  have fhE := hF.restrict_finite K hK (hKS.subset.trans kL)
  have hPq : e5 e (P.map ∘ (k ∘ F)) K.space :=
    fhE.congr (fun z hz => (wL (F z) (hFP (hKS.subset hz))).symm)
  have akv := P.polyhedral.a4T he.compatible P.injective
    K hK hqK hqS hPq
  rw [hKS] at akv
  have jU : MapsTo (k ∘ F) (Q ×ˢ Icc (-a) a)
      (Q ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)) := by
    intro z hz
    obtain ⟨w, hw, hwF⟩ := sW hz
    change k (F z) ∈ _
    rw [← hwF, hleft w (kF hw)]
    exact ⟨(P.proper w (kF hw)).mp (hwF.symm ▸ cW (kL hz)), hw.2⟩
  have hzero (z : V2) (hz : z ∈ Q) : k (F (z, 0)) = (z, 0) := by
    rw [hcenter z hz, ← P.central z (sphere_subset_closedBall hz)]
    exact hleft (z, 0) ⟨sphere_subset_closedBall hz, by norm_num⟩
  refine ⟨k, hkc, hleft, wL, a29, akv, ?_, jU, hzero, ?_⟩
  · intro z hz w hw heq
    apply hFi (kL hz) (kL hw)
    exact (wL (F z) (hFP hz)).symm.trans
      ((congrArg P.map heq).trans (wL (F w) (hFP hw)))
  · intro z hz
    constructor
    · intro ht
      have hc := jU hz
      change k (F z) ∈ Q ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2) at hc
      have hFc : F ((k (F z)).1, 0) = F z := by
        rw [hcenter _ hc.1, ← P.central _ (sphere_subset_closedBall hc.1)]
        have hp : ((k (F z)).1, (0 : ℝ)) = k (F z) := Prod.ext rfl ht.symm
        rw [hp]
        exact wL (F z) (hFP hz)
      have heq := hFi
        (show ((k (F z)).1, (0 : ℝ)) ∈ Q ×ˢ I from ⟨hc.1, by norm_num⟩)
        (kL hz) hFc
      exact (congrArg Prod.snd heq).symm
    · intro ht
      have hz0 : z = (z.1, (0 : ℝ)) := Prod.ext rfl ht
      rw [hz0, hzero z.1 hz.1]
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.buA
local notation "V3" => (Fin 3 → ℝ)
local notation "V0" => ((Fin 0 ⊕ Fin 3) → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
local notation "Q0" => afz.trans ahg
local notation "pi" => aU8 (Fin 0) (Fin 3) L0
noncomputable def geT (A : Matrix (Fin 2) (Fin 2) ℤ)
    (c : C0 × C0) : C(X0, X0) :=
  ⟨fun y => (Q0).symm (cFm (4 * (16 : ℝ)) A c (Q0 y).1, (Q0 y).2),
    (Q0).symm.continuous.comp
      (((cFm (4 * (16 : ℝ)) A c).continuous.comp
        (Q0).continuous.fst).prodMk (Q0).continuous.snd)⟩
@[simp] theorem acHh (A : Matrix (Fin 2) (Fin 2) ℤ)
    (c : C0 × C0) (y : X0) :
    geT A c y =
      (Q0).symm (cFm (4 * (16 : ℝ)) A c (Q0 y).1, (Q0 y).2) := rfl
theorem rE4 (A : Matrix (Fin 2) (Fin 2) ℤ)
    (c : C0 × C0) (y : X0) :
    Q0 (geT A c y) =
      (cFm (4 * (16 : ℝ)) A c (Q0 y).1, (Q0 y).2) :=
  (Q0).apply_symm_apply _
@[simp] theorem afBM (A : Matrix (Fin 2) (Fin 2) ℤ)
    (c z : C0 × C0) (theta : C0) :
    geT A c ((Q0).symm (z, theta)) =
      (Q0).symm (cFm (4 * (16 : ℝ)) A c z, theta) := by
  simp only [acHh, Homeomorph.apply_symm_apply]
theorem acHi (A : Matrix (Fin 2) (Fin 2) ℤ)
    (s t : ℝ) (x : Fin 0 → ℝ) (v : V3) :
    geT A ((s : C0), (t : C0)) (x, QuotientAddGroup.mk v) =
      (x, QuotientAddGroup.mk
        ![s + (A 0 0 : ℝ) * v 0 + (A 0 1 : ℝ) * v 1,
          t + (A 1 0 : ℝ) * v 0 + (A 1 1 : ℝ) * v 1, v 2]) := by
  apply (Q0).injective
  rw [rE4]
  change (cFm (4 * (16 : ℝ)) A ((s : C0), (t : C0))
    ((v 0 : C0), (v 1 : C0)), (v 2 : C0)) =
      (((((s + (A 0 0 : ℝ) * v 0 + (A 0 1 : ℝ) * v 1) : ℝ) : C0),
        ((((t + (A 1 0 : ℝ) * v 0 + (A 1 1 : ℝ) * v 1) : ℝ) : C0))), (v 2 : C0))
  simp [acHj, rE8, ← zsmul_eq_mul, add_assoc]
private def nip (A : Matrix (Fin 2) (Fin 2) ℤ) (s t : ℝ) : V0 →ᴬ[ℝ] V0 :=
  let P (i : Fin 3) : V0 →L[ℝ] ℝ := ContinuousLinearMap.proj (Sum.inr i)
  let B : V0 →L[ℝ] V0 := ContinuousLinearMap.pi fun j =>
    match j with
    | Sum.inl i => Fin.elim0 i
    | Sum.inr i => ![(A 0 0 : ℝ) • P 0 + (A 0 1 : ℝ) • P 1,
        (A 1 0 : ℝ) • P 0 + (A 1 1 : ℝ) • P 1, P 2] i
  let c : V0 := fun j => match j with
    | Sum.inl i => Fin.elim0 i
    | Sum.inr i => ![s, t, 0] i
  ContinuousAffineMap.const ℝ V0 c + B.toContinuousAffineMap
private theorem acHk (A : Matrix (Fin 2) (Fin 2) ℤ)
    (s t : ℝ) (v : V0) :
    geT A ((s : C0), (t : C0)) (pi v) =
      pi (nip A s t v) := by
  change geT A ((s : C0), (t : C0))
    ((fun i => v (Sum.inl i)), QuotientAddGroup.mk (fun j => v (Sum.inr j))) = _
  rw [acHi]
  apply Prod.ext
  · exact Subsingleton.elim _ _
  · apply congrArg QuotientAddGroup.mk
    funext j
    fin_cases j <;> simp [nip, add_assoc]
end PoincareMT.aY.buA
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
theorem aex.acG2
    {E κ : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {d : κ → Qa X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (A : Matrix (Fin 2) (Fin 2) ℤ) (c : C0 × C0)
    {Y : E → X0} {S : Set E} (hY : e5 d Y S) :
    e5 d (buA.geT A c ∘ Y) S := by
  obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective c.1
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective c.2
  have hc : c = ((s : C0), (t : C0)) := Prod.ext hs.symm ht.symm
  rw [hc]
  exact hd.naH _ (buA.nip A s t)
    (buA.acHk A s t) hY
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V0" => (Fin 0 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "R0" => p7 (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
theorem rwz {ι κ : Type*}
    (e : ι → Qa X0 V3)
    (d : κ → Qa X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (x : X0) :
    ∃ (i : ι) (K : SimplicialComplex ℝ V3) (w : V3 → ℝ),
      K.faces.Finite ∧ x ∈ (e i).source ∧
      e i x ∈ interior K.space ∧ K.space ⊆ (e i).target ∧
      K.n9 w ∧
      ∀ z ∈ K.space,
        rG phi ((e i).symm z) = (w z : C0) := by
  let xR : R0 := ⟨x, by rw [br7]; trivial⟩
  obtain ⟨i, j, K, V, F, _, hV, hxV, _, hVi, hVK, hKt, _, hF, oA⟩ :=
    jw.coordinates xR (mem_univ xR)
  have czw : IsOpen R0 := by rw [br7]; exact isOpen_univ
  let U : Set X0 := (Subtype.val : R0 → X0) '' V
  have hU : IsOpen U := czw.isOpenMap_subtype_val V hV
  have ebW : U ⊆ (e i).source := by
    rintro y ⟨z, hz, rfl⟩
    exact hVi hz
  have hUK : (e i) '' U ⊆ K.space := by
    rintro z ⟨y, ⟨yR, hyR, rfl⟩, rfl⟩
    exact hVK ⟨yR, hyR, rfl⟩
  have aIa : e i x ∈ (e i) '' U := ⟨x, ⟨xR, hxV, rfl⟩, rfl⟩
  have hxK : e i x ∈ interior K.space :=
    mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset
        (((e i).isOpen_image_of_subset_source hU ebW).mem_nhds aIa) hUK)
  obtain ⟨a, ha⟩ := hd.cMT j
  let lam : V3 →ᴬ[ℝ] ℝ :=
    ((ContinuousLinearMap.proj (2 : Fin 3) : V3 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ V0 V3)).toContinuousAffineMap.comp
        a.toContinuousAffineMap
  obtain ⟨J, hJ, hJK, hw⟩ := hF.postcomp lam
  refine ⟨i, J, lam ∘ F, hJ, hVi hxV, ?_, ?_, hw, ?_⟩
  · simpa only [hJK] using hxK
  · exact hJK.subset.trans hKt
  · intro z hz
    have hzK : z ∈ K.space := hJK.subset hz
    let y : R0 := ⟨(e i).symm z, by rw [br7]; trivial⟩
    have hyi : (y : X0) ∈ (e i).source := (e i).map_target (hKt hzK)
    have hiy : e i (y : X0) = z := (e i).right_inv (hKt hzK)
    obtain ⟨hys, heq⟩ := oA y hyi (by simpa only [hiy] using hzK)
    rw [hiy] at heq
    have hFt : F z ∈ (d j).target := heq.symm ▸ (d j).map_source hys
    have adD :
        (acD (Fin 0) (Fin 3) L0 phi y : X0) =
          ((a (F z)).1, QuotientAddGroup.mk (a (F z)).2) := by
      calc
        (acD (Fin 0) (Fin 3) L0 phi y : X0) =
            (d j).symm (d j (acD (Fin 0) (Fin 3) L0 phi y)) :=
          ((d j).left_inv hys).symm
        _ = (d j).symm (F z) := congrArg (d j).symm heq.symm
        _ = ((a (F z)).1, QuotientAddGroup.mk (a (F z)).2) := ha (F z) hFt
    change rG phi (y : X0) = ((lam (F z) : ℝ) : C0)
    rw [acg2, adD, acg3]
    rfl
end PoincareMT.aY
end
section
open Set Geometry wZ Topology
open PoincareMT.aY.dO
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "A2" => m9 8 1
local notation "I" => Icc (0 : ℝ) 1
theorem cc0.mSI
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {R : Set X}
    (M : cc0 e R)
    {B S₀ S₁ Q A₀ A₁ : Set (M.vertices → ℝ × V3)}
    (hB : c8 P2 B S₀) (hBR : B ⊆ M.complex.space)
    (a₀ : A2 ≃ₜ A₀) (a₁ : A2 ≃ₜ A₁)
    (ha₀ : a₀.f8) (ha₁ : a₁.f8)
    (hA₀ : A₀ ⊆ M.boundary.space) (hA₁ : A₁ ⊆ M.boundary.space)
    (ehv : bNA a₀ 1 = S₀)
    (ehw : bNA a₁ 1 = S₁)
    (ehx : bNA a₀ (-1) = Q)
    (ehy : bNA a₁ (-1) = Q) :
    ∃ bpq : Set (M.vertices → ℝ × V3), c8 P2 bpq S₁ ∧
      bpq ⊆ M.complex.space ∧ bpq ∩ M.boundary.space = S₁ := by
  let E := M.eCj → ℝ × V3
  let F := M.vertices → ℝ × V3
  let L := M.aeM
  let HB := M.eCi
  let c := M.collar
  have hHB := M.ab2l
  have hc := M.iOZ
  have hci := M.dck
  have hcR := M.d8f
  have hbase := M.cUP
  have cW := M.ab2m
  obtain ⟨D, H, hH, hDK, hDA, eVv, aSe⟩ := M.ab2n
  obtain ⟨U₀, u₀, hU₀, hu₀, dY0⟩ := rqC HB hHB a₀ ha₀ hA₀
  obtain ⟨U₁, u₁, hU₁, hu₁, ehL⟩ := rqC HB hHB a₁ ha₁ hA₁
  have ehM (p : A2) : (u₀ p : E) ∈ L.space := hU₀ (u₀ p).property
  have ehN (p : A2) : (u₁ p : E) ∈ L.space := hU₁ (u₁ p).property
  obtain ⟨T₀, b₀, hb₀, cMs⟩ := kiG hc hci hU₀ u₀ hu₀ true
  obtain ⟨T₁, b₁, hb₁, dIU⟩ := kiG hc hci hU₁ u₁ hu₁ false
  obtain ⟨f, hf, aeh⟩ := hH
  have hfi : InjOn f M.complex.space := by
    intro x hx y hy hxy
    have hh : H ⟨x, hx⟩ = H ⟨y, hy⟩ := Subtype.ext
      ((aeh ⟨x, hx⟩).trans (hxy.trans (aeh ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (H.injective hh)
  let B₀ := f '' B
  let S' := f '' S₀
  let Q' := bNA b₀ (-1)
  have hB₀ : c8 P2 B₀ S' := hB.aqT hf hBR hfi
  have eC9 : B₀ ⊆ D := by
    rintro z ⟨x, hx, rfl⟩
    rw [← aeh ⟨x, hBR hx⟩]
    exact (H ⟨x, hBR hx⟩).property
  have kF (p : A2) : M.collar ((u₀ p : E), (1 / 2 : ℝ)) = f (a₀ p) := by
    rw [dY0]
    have hh := eVv (HB.symm ⟨a₀ p, hA₀ (a₀ p).property⟩)
    rw [aeh] at hh
    simpa only [HB, Homeomorph.apply_symm_apply] using hh.symm
  have hzero (p : A2) : M.collar ((u₁ p : E), 0) = a₁ p := by
    rw [ehL, hbase]
    exact congrArg Subtype.val (HB.apply_symm_apply _)
  have f85 : bNA b₀ 1 = S' := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      change depth 8 (p : P2) = 1 at hp
      refine ⟨a₀ p, ehv.subset ⟨p, hp, rfl⟩, ?_⟩
      change f (a₀ p) = (b₀ p : F)
      rw [cMs]
      have hh : buu true p = (1 / 2 : ℝ) := by
        simp only [buu, if_true, hp]
        norm_num
      rw [hh, kF]
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨p, hp, hpx⟩ := ehv.symm.subset hx
      change depth 8 (p : P2) = 1 at hp
      refine ⟨p, hp, ?_⟩
      change (b₀ p : F) = f x
      change (a₀ p : F) = x at hpx
      rw [cMs]
      have hh : buu true p = (1 / 2 : ℝ) := by
        simp only [buu, if_true, hp]
        norm_num
      rw [hh, kF, hpx]
  have f86 : bNA b₁ 1 = S₁ := by
    have hv (p : A2) (hp : depth 8 (p : P2) = 1) : (b₁ p : F) = a₁ p := by
      rw [dIU]
      have hh : buu false p = 0 := by
        simp only [buu, Bool.false_eq_true, if_false, hp]
        norm_num
      rw [hh, hzero]
    rw [← ehw]
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, (hv p hp).symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, hv p hp⟩
  have iSg : bNA b₁ (-1) = Q' := by
    have ae5 (p q : A2) (hp : depth 8 (p : P2) = -1)
        (hq : depth 8 (q : P2) = -1) (hpq : (a₀ p : F) = a₁ q) :
        (b₀ p : F) = b₁ q := by
      rw [cMs, dIU]
      apply (kiH hci
        (fun p ↦ (u₀ p : E)) (fun q ↦ (u₁ q : E)) ehM ehN p q).mpr
      refine ⟨?_, hp, hq⟩
      rw [dY0, ehL]
      exact congrArg (fun z : M.boundary.space ↦ (HB.symm z : E)) (Subtype.ext hpq)
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hqQ : (a₁ q : F) ∈ Q := ehy.subset ⟨q, hq, rfl⟩
      obtain ⟨p, hp, hpq⟩ := ehx.symm.subset hqQ
      exact ⟨p, hp, ae5 p q hp hq hpq⟩
    · rintro ⟨p, hp, rfl⟩
      have hpQ : (a₀ p : F) ∈ Q := ehx.subset ⟨p, hp, rfl⟩
      obtain ⟨q, hq, hqp⟩ := ehy.symm.subset hpQ
      exact ⟨q, hq, (ae5 p q hp hq hqp.symm).symm⟩
  have mSL : B₀ ∩ T₀ = S' := by
    apply Subset.antisymm
    · rintro z ⟨hzB, hzT⟩
      obtain ⟨p, hp⟩ := b₀.surjective ⟨z, hzT⟩
      have hv : (b₀ p : F) = z := congrArg Subtype.val hp
      have hzD : (b₀ p : F) ∈ D := hv.symm ▸ eC9 hzB
      rw [cMs] at hzD
      have crD := (kiI aSe
        (fun p ↦ (u₀ p : E)) ehM p).1.mp hzD
      exact f85.subset ⟨p, crD, hv⟩
    · intro z hz
      exact ⟨hB₀.1 hz, dYX b₀ 1 (f85.symm.subset hz)⟩
  have mSM (z : F) (hz : z ∈ T₁) : z ∉ D := by
    obtain ⟨p, hp⟩ := b₁.surjective ⟨z, hz⟩
    have hv : (b₁ p : F) = z := congrArg Subtype.val hp
    rw [← hv, dIU]
    exact (kiI aSe
      (fun p ↦ (u₁ p : E)) ehN p).2
  have iSh : T₀ ∩ T₁ = Q' := by
    apply Subset.antisymm
    · rintro z ⟨hz₀, hz₁⟩
      obtain ⟨p, hp⟩ := b₀.surjective ⟨z, hz₀⟩
      obtain ⟨q, hq⟩ := b₁.surjective ⟨z, hz₁⟩
      have hpz : (b₀ p : F) = z := congrArg Subtype.val hp
      have hqz : (b₁ q : F) = z := congrArg Subtype.val hq
      have hpq := hpz.trans hqz.symm
      rw [cMs, dIU] at hpq
      have rP := (kiH hci
        (fun p ↦ (u₀ p : E)) (fun q ↦ (u₁ q : E)) ehM ehN p q).mp hpq
      exact ⟨p, rP.2.1, hpz⟩
    · intro z hz
      exact ⟨dYX b₀ (-1) hz,
        dYX b₁ (-1) (iSg.symm.subset hz)⟩
  have mSN : c8 P2 (B₀ ∪ T₀) Q' := by
    apply kgd hB₀ mSL
      (by norm_num) (by norm_num) b₀ hb₀ ?_ (dYX b₀ (-1)) ?_
    · intro p
      rw [← f85]
      exact (fvm b₀ 1 p).symm
    · intro p
      exact (fvm b₀ (-1) p).symm
  have mSO : (B₀ ∪ T₀) ∩ T₁ = Q' := by
    apply Subset.antisymm
    · rintro z ⟨hzB | hzT, hz₁⟩
      · exact (mSM z hz₁ (eC9 hzB)).elim
      · exact iSh.subset ⟨hzT, hz₁⟩
    · intro z hz
      have hh := iSh.symm.subset hz
      exact ⟨Or.inr hh.1, hh.2⟩
  have hball : c8 P2 ((B₀ ∪ T₀) ∪ T₁) S₁ := by
    apply q3n mSN mSO
      (by norm_num) (by norm_num) b₁ hb₁ ?_
      (f86 ▸ dYX b₁ 1) ?_
    · intro p
      rw [← iSg]
      exact (fvm b₁ (-1) p).symm
    · intro p
      rw [← f86]
      exact (fvm b₁ 1 p).symm
  have mSP : T₀ ⊆ M.complex.space := by
    intro z hz
    obtain ⟨p, hp⟩ := b₀.surjective ⟨z, hz⟩
    have hv : (b₀ p : F) = z := congrArg Subtype.val hp
    rw [← hv, cMs]
    exact hcR ⟨ehM p, (dIV true p).1⟩
  have mSQ : T₁ ⊆ M.complex.space := by
    intro z hz
    obtain ⟨p, hp⟩ := b₁.surjective ⟨z, hz⟩
    have hv : (b₁ p : F) = z := congrArg Subtype.val hp
    rw [← hv, dIU]
    exact hcR ⟨ehN p, (dIV false p).1⟩
  refine ⟨(B₀ ∪ T₀) ∪ T₁, hball, ?_, ?_⟩
  · exact union_subset (union_subset (eC9.trans hDK) mSP) mSQ
  · apply Subset.antisymm
    · rintro z ⟨(hzB | hz₀) | hz₁, avH⟩
      · exact (Set.disjoint_left.mp hDA (eC9 hzB) avH).elim
      · obtain ⟨p, hp⟩ := b₀.surjective ⟨z, hz₀⟩
        have hv : (b₀ p : F) = z := congrArg Subtype.val hp
        rw [← hv, cMs] at avH
        exact ((rqD cW
          (fun p ↦ (u₀ p : E)) ehM p).1 avH).elim
      · obtain ⟨p, hp⟩ := b₁.surjective ⟨z, hz₁⟩
        have hv : (b₁ p : F) = z := congrArg Subtype.val hp
        rw [← hv, dIU] at avH
        have crD := (rqD cW
          (fun p ↦ (u₁ p : E)) ehN p).2.mp avH
        exact f86.subset ⟨p, crD, hv⟩
    · intro z hz
      refine ⟨hball.1 hz, ?_⟩
      exact hA₁ (dYX a₁ 1 (ehw.symm.subset hz))
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.aoJ
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q" => sphere (0 : V2) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  (T : aoJ e R j)
theorem m9C :
    InjOn T.parameter (T.marked 3).space ∧ T.parameter '' (T.marked 3).space = Q := by
  rw [T.i0n]
  have hu (z : V2) (hz : z ∈ Q) : T.parameter (T.graph (j z)) = z :=
    T.gX6 ⟨z, sphere_subset_closedBall hz⟩
  constructor
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩ h
    have hzv : z = v := (hu z hz).symm.trans (h.trans (hu v hv))
    exact congrArg (fun x => T.graph (j x)) hzv
  · apply Subset.antisymm
    · rintro _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
      rw [hu z hz]
      exact hz
    · intro z hz
      exact ⟨T.graph (j z), ⟨j z, ⟨z, hz, rfl⟩, rfl⟩, hu z hz⟩
theorem i0k {s : Finset (T.index → ℝ × V3)}
    (hs : s ∈ (T.marked 3).faces) : s.card ≤ 2 := by
  have hf : (T.marked 3).n9 T.parameter :=
    fun t ht => T.bYV t (T.arG 3 ht)
  obtain ⟨hi, himage⟩ := T.m9C
  have hint : interior (T.parameter '' (T.marked 3).space) = ∅ := by
    rw [himage, interior_sphere']
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
    hf.mPP hi hint hs
end PoincareMT.aY.aoJ
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
theorem uY.m5a
    (P : uY e R j) (hR : IsClosed R)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹'
      (P.map '' (D ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)))))
    (F : E → X) (hF : Qe F (Q ×ˢ I))
    (cW : MapsTo F (Q ×ˢ I) (frontier R))
    (hcenter : ∀ z ∈ Q, F (z, 0) = j z) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 / 2 ∧
      MapsTo F (Q ×ˢ Icc (-a) a)
        (P.map '' (D ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2))) := by
  let f : Q × I → R := fun z =>
    ⟨F ((z.1 : V2), (z.2 : ℝ)), hR.frontier_subset (cW ⟨z.1.property, z.2.property⟩)⟩
  have hf : Qh f := by
    apply Continuous.subtype_mk
    exact hF.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
      (fun z => ⟨z.1.property, z.2.property⟩)
  have hzero (z : Q) : f (z, ⟨0, by norm_num⟩) ∈
      (Subtype.val : R → X) ⁻¹'
        (P.map '' (D ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2))) := by
    exact ⟨((z : V2), 0), ⟨sphere_subset_closedBall z.property, by norm_num⟩,
      (P.central z (sphere_subset_closedBall z.property)).trans (hcenter z z.property).symm⟩
  let : CompactSpace Q := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : V2) 1)
  obtain ⟨a, ha, a8q, sW⟩ := hf.ciJ hopen hzero
  refine ⟨a, ha, a8q, ?_⟩
  intro z hz
  have ht : z.2 ∈ I := ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
  exact sW ⟨z.1, hz.1⟩ ⟨z.2, ht⟩ (abs_le.mpr hz.2)
end PoincareMT.aY
end
section
namespace PoincareMT.aY
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
noncomputable def q5 (phi : C(H0, H0)) : C(X0, X0) :=
  ⟨fun x => afz.symm (phi (afz x)),
    afz.symm.continuous.comp
      (phi.continuous.comp afz.continuous)⟩
theorem bw3 (phi : C(H0, H0)) (x : X0) :
    ((afz.trans ahg)
      (q5 phi x)).2 = rG phi x := by
  change (ahg (afz
    (afz.symm (phi (afz x))))).2 =
      (ahg (phi (afz x))).2
  rw [afz.apply_symm_apply]
noncomputable def bzv : C(ℝ × X0, X0) :=
  let Q := afz.trans ahg
  ⟨fun z => Q.symm ((Q z.2).1, (Q z.2).2 + (z.1 : C0)),
    Q.symm.continuous.comp
      ((Q.continuous.comp continuous_snd).fst.prodMk
        ((Q.continuous.comp continuous_snd).snd.add
          ((AddCircle.continuous_mk' (4 * (16 : ℝ))).comp continuous_fst)))⟩
theorem fyi (u : ℝ) (y : X0) :
    (afz.trans ahg)
      (bzv (u, y)) =
        (((afz.trans ahg) y).1,
          ((afz.trans ahg) y).2 +
            (u : C0)) :=
  (afz.trans ahg).apply_symm_apply _
theorem gX1 (y : X0) :
    bzv (0, y) = y := by
  apply (afz.trans ahg).injective
  simpa only [AddCircle.coe_zero, add_zero] using
    fyi 0 y
theorem ab0K (u : ℝ) (x : Fin 0 → ℝ)
    (v : Fin 3 → ℝ) :
    bzv (u, (x, QuotientAddGroup.mk v)) =
      (x, QuotientAddGroup.mk ![v 0, v 1, v 2 + u]) := by
  apply (afz.trans ahg).injective
  rw [fyi]
  change (((v 0 : C0), (v 1 : C0)), (v 2 : C0) + (u : C0)) =
    (((v 0 : C0), (v 1 : C0)), ((v 2 + u : ℝ) : C0))
  rw [AddCircle.coe_add]
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.aoJ
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  (T : aoJ e R j)
open Classical in
noncomputable def aiQ (p : (T.marked 2).vertices) :
    SimplicialComplex ℝ (T.index → ℝ × V3) :=
  let : Fintype T.ambient.faces := T.finite.fintype
  T.ambient.m6 {(p : T.index → ℝ × V3)}
open Classical in
theorem dhH (p : (T.marked 2).vertices) :
    (T.aiQ p).faces.Finite ∧
      (p : T.index → ℝ × V3) ∈ (T.aiQ p).vertices ∧
      (T.aiQ p).jZ p = T.aiQ p ∧
      MapsTo (fun x => (T.inverse x : X)) (T.aiQ p).space
        (T.chart (T.aS5 p)).source ∧
      ∃ f : (T.index → ℝ × V3) → C3,
        (T.aiQ p).n9 f ∧
        InjOn f (T.aiQ p).space ∧ f p = 0 ∧
        (0 : C3) ∈ interior (f '' (T.aiQ p).space) ∧
        ∀ x, f x = T.chart (T.aS5 p) (T.inverse x) -
          T.chart (T.aS5 p) (T.inverse p) := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let N := T.aiQ p
  let H := T.chart (T.aS5 p)
  have hpK : (p : T.index → ℝ × V3) ∈ T.ambient.vertices := T.arG 2 p.property
  have dez : N.faces.Finite := T.ambient.cwl {p.val}
  have hpN : (p : T.index → ℝ × V3) ∈ N.vertices := by
    simpa only [N, aiQ, Finset.centroid_singleton, id_eq] using
      T.ambient.blJ hpK
  have bUJ : N.jZ p = N := by
    simpa only [N, aiQ, Finset.centroid_singleton, id_eq] using
      T.ambient.bpt hpK
  have hNS : N.space ⊆ (T.ambient.jZ p).space := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
    obtain ⟨t, ht, hst⟩ :=
      T.ambient.bHa hpK hs
    exact (T.ambient.jZ p).convexHull_subset_space ht (hst hxs)
  have blh : MapsTo (fun x => (T.inverse x : X)) N.space H.source :=
    fun _ hx => T.bKr p (hNS hx)
  have iX9 : N.n9 (fun x => H (T.inverse x)) := by
    intro s hs
    obtain ⟨t, ht, hst⟩ :=
      T.ambient.bHa hpK hs
    obtain ⟨a, ha⟩ := T.bBx p t ht
    exact ⟨a, fun _ hx => ha (hst hx)⟩
  let K' := T.ambient.aaB
  have hKs : K'.space = T.ambient.space :=
    T.ambient.azA.aaN
  let H' : T.neighborhood ≃ₜ K'.space :=
    T.model.trans (Homeomorph.setCongr hKs.symm)
  have hg' (z : K'.space) : (T.inverse z : X) = (H'.symm z : X) :=
    T.inverse_eq ⟨z, hKs.subset z.property⟩
  have hpK' : (p : T.index → ℝ × V3) ∈ K'.vertices :=
    (T.ambient.bbp {p.val}) hpN
  have hpD : (T.inverse p : X) ∈ j '' closedBall (0 : V2) 1 :=
    (T.gX5 (T.ambient.vertices_subset_space hpK)).mpr
      ((T.marked 2).vertices_subset_space p.property)
  have hpR : (T.inverse p : X) ∈ R := by
    obtain ⟨z, hz, hzp⟩ := hpD
    exact hzp ▸ T.dKe hz
  have hNs : N = K'.jZ p :=
    T.ambient.bNp hpK
  have aUu : MapsTo (fun x => (T.inverse x : X)) (K'.jZ p).space
      H.source := by
    rw [← hNs]
    exact blh
  obtain ⟨c98, _, knt⟩ := K'.dgd
    T.ambient.buk H' T.inverse hg' hpK'
    (T.cWG hpR) H aUu
  rw [← hNs] at c98 knt
  let a : C3 →ᴬ[ℝ] C3 := ContinuousAffineMap.id ℝ C3 -
    ContinuousAffineMap.const ℝ C3 (H (T.inverse p))
  let f : (T.index → ℝ × V3) → C3 :=
    fun x => H (T.inverse x) - H (T.inverse p)
  have hf : N.n9 f := iX9.postcomp a
  have hfi : InjOn f N.space := by
    intro x hx y hy hxy
    exact c98 hx hy (sub_left_inj.mp hxy)
  have hfp : f p = 0 := sub_self _
  let aH := (ContinuousAffineEquiv.constVAdd ℝ C3 (-(H (T.inverse p)))).toHomeomorph
  have hopen : IsOpen (aH '' interior ((fun x => H (T.inverse x)) '' N.space)) :=
    aH.isOpenMap _ isOpen_interior
  have hsub : aH '' interior ((fun x => H (T.inverse x)) '' N.space) ⊆
      f '' N.space := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := interior_subset hy
    refine ⟨x, hx, ?_⟩
    change H (T.inverse x) - H (T.inverse p) = -H (T.inverse p) + H (T.inverse x)
    rw [sub_eq_add_neg, add_comm]
  have hz : (0 : C3) ∈ aH '' interior ((fun x => H (T.inverse x)) '' N.space) := by
    refine ⟨H (T.inverse p), knt, ?_⟩
    change -H (T.inverse p) + H (T.inverse p) = 0
    exact neg_add_cancel _
  exact ⟨dez, hpN, bUJ, blh, f, hf, hfi, hfp,
    interior_maximal hsub hopen hz, fun _ => rfl⟩
end PoincareMT.aY.aoJ
end
section
open Set Metric
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "L" => afI (Fin 1)
local notation "H" => abh (Fin 2) (Fin 1) L
local notation "B" => agD (Fin 2) (Fin 1) L
local notation "p" => (4 * (128 : ℝ))
theorem ab0C
    (r : C(cp5, H)) (hr : Function.Surjective r)
    (abD : ∀ a b : cp5,
      r a = r b ↔ a.1 = b.1 ∧ ((a.2 : ℝ) = b.2 ∨
        ((a.2 : ℝ) = 0 ∧ (b.2 : ℝ) = p) ∨
        ((a.2 : ℝ) = p ∧ (b.2 : ℝ) = 0)))
    (fq : ∀ a : cp5, ‖(a.1 : V2)‖ = 1 →
      r a = dKd a) :
    ∃ g : H ≃ₜ H,
      (∀ a : cp5, g (dKd a) = r a) ∧
      ∀ x ∈ B, g x = x := by
  let : T2Space H := ((Homeomorph.refl (closedBall (0 : V2) 1)).prodCongr
    a4X).isEmbedding.t2Space
  have hqr : Topology.IsQuotientMap r :=
    r.continuous.isClosedMap.isQuotientMap r.continuous hr
  obtain ⟨g, hg⟩ := ab0V.m0y
    hqr (fun a b => (ab0W a b).trans (abD a b).symm)
  refine ⟨g, hg, ?_⟩
  intro x hx
  obtain ⟨a, rfl⟩ := rp9 x
  exact (hg a).trans (fq a ((ab0X a).mp hx))
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "L" => afI (Fin 1)
local notation "X" => lY (Fin 2) (Fin 1) L
local notation "H" => abh (Fin 2) (Fin 1) L
local notation "B" => agD (Fin 2) (Fin 1) L
local notation "I" => Icc (-1 : ℝ) 1
theorem rpW
    {α β : Type*} {e : α → Qa X V3}
    {d : β → Qa X V3}
    (hd : aex (Fin 2) (Fin 1) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 2) (Fin 1) L phi))
    (F : (ContinuousMap.id H).HomotopyRel phi B) :
    e5 e aFE (Q ×ˢ I) := by
  classical
  let R := p7 (Fin 2) (Fin 1) L
  let f := acD (Fin 2) (Fin 1) L phi
  let F' := iZA (Fin 2) (Fin 1) L phi F
  let q : (V2 × ℝ) → R := fun z => if hz : z.1 ∈ D then
    ⟨aFE z, hz, mem_univ _⟩ else
      ⟨(0, 0), mem_closedBall_self zero_le_one, mem_univ _⟩
  have abR (z : V2 × ℝ) (hz : z ∈ Q ×ˢ I) :
      (q z : X) = aFE z := by
    simp only [q, dif_pos (sphere_subset_closedBall hz.1)]
  have hq : Qe q (Q ×ˢ I) :=
    Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
      (rpX.continuousOn.congr abR)
  have hqB : MapsTo q (Q ×ˢ I) ((Subtype.val : R → X) ⁻¹' frontier R) := by
    intro z hz
    change (q z : X) ∈ frontier R
    rw [abR z hz]
    exact i0g hz
  have hfix (x : R) (hx : (x : X) ∈ frontier R) : f x = x :=
    (F'.fst_eq_snd hx).symm
  have akv : e5 d (fun z => (q z : X)) (Q ×ˢ I) :=
    hd.ab0n.congr (fun z hz => (abR z hz).symm)
  obtain ⟨K, hK, hKA⟩ := dvh
    (a := (-1 : ℝ)) (b := 1) (by norm_num)
  have hqK : Qe q K.space := hKA.symm ▸ hq
  have m9k : MapsTo q K.space ((Subtype.val : R → X) ⁻¹' frontier R) :=
    hKA.symm ▸ hqB
  have m9l : e5 d (fun z => (q z : X)) K.space :=
    hKA.symm ▸ akv
  have hsource := jw.iZB hfix K hK q hqK m9k m9l
  rw [hKA] at hsource
  exact hsource.congr abR
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "C" => AddCircle (4 * (128 : ℝ))
theorem abUy
    {α β : Type*} (e : α → Qa X V3)
    (d : β → Qa X V3)
    (hd : aex (Fin 1) (Fin 2) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi)) :
    ∃ (s : Finset (frontier R)) (G : s → Qa X V3)
      (psi : s → V3 →ᴬ[ℝ] ℝ) (u : s → V3)
      (K : s → SimplicialComplex ℝ V3) (w : s → V3 → ℝ),
      (∀ i, (psi i).contLinear (u i) = 1) ∧
      (∀ i, (K i).faces.Finite) ∧
      (∀ i, (K i).space ⊆ (G i).target) ∧
      (∀ i, (K i).n9 (w i)) ∧
      (∀ i, (K i).aTV (psi i).toAffineMap) ∧
      (∀ i j, (e j).symm.trans (G i) ∈ jz V3) ∧
      (∀ i y, y ∈ (G i).source → (y ∈ R ↔ 0 ≤ psi i (G i y))) ∧
      (∀ i (y : R), (y : X) ∈ (G i).source → G i y ∈ (K i).space →
        aZi phi (aoO (Fin 1) (Fin 2) L y) =
          (w i (G i y) : C)) ∧
      ∀ x ∈ frontier R, ∃ i, x ∈ (G i).source ∧ G i x ∈ interior (K i).space := by
  classical
  have hlocal (x : frontier R) :
      ∃ (G : Qa X V3) (psi : V3 →ᴬ[ℝ] ℝ) (u : V3)
        (K : SimplicialComplex ℝ V3) (w : V3 → ℝ),
        psi.contLinear u = 1 ∧ (x : X) ∈ G.source ∧ G x ∈ interior K.space ∧
        K.faces.Finite ∧ K.space ⊆ G.target ∧ K.n9 w ∧
        K.aTV psi.toAffineMap ∧
        (∀ i, (e i).symm.trans G ∈ jz V3) ∧
        (∀ y ∈ G.source, y ∈ R ↔ 0 ≤ psi (G y)) ∧
        ∀ (y : R), (y : X) ∈ G.source → G y ∈ K.space →
          aZi phi (aoO (Fin 1) (Fin 2) L y) =
            (w (G y) : C) := by
    obtain ⟨psi, u, G, hu, hxG, _, hG, hGR⟩ :=
      jw.bh2.halfspace x x.property
    let xR : R := ⟨x, jw.bh2.closed.frontier_subset x.property⟩
    obtain ⟨K, w, hK, hxK, hKt, hw, hlift⟩ :=
      koV e d hd phi jw xR G hG hxG
    let N := hK.toFinset.sup Finset.card
    have hN (s : Finset V3) (hs : s ∈ K.faces) : s.card ≤ N + 1 :=
      (Finset.le_sup (hK.mem_toFinset.mpr hs)).trans (Nat.le_succ N)
    obtain ⟨J, hJ, hJK, _, iZv⟩ :=
      K.bNi hK hN {psi.toAffineMap}
    refine ⟨G, psi, u, J, w, hu, hxG, ?_, hJ, ?_, hJK.a50 hw,
      iZv psi.toAffineMap (Finset.mem_singleton_self _), hG, hGR, ?_⟩
    · simpa only [hJK.aaN] using hxK
    · rw [hJK.aaN]; exact hKt
    · intro y hyG hyJ
      exact hlift y hyG (hJK.aaN.subset hyJ)
  choose G psi u K w hu hxG hxK hK hKt hw m7O hG hGR hlift using hlocal
  let U : frontier R → Set X := fun x => (G x).source ∩ G x ⁻¹' interior (K x).space
  have hU (x : frontier R) : IsOpen (U x) :=
    (G x).continuousOn.isOpen_inter_preimage (G x).open_source isOpen_interior
  have cW : Qf (frontier R) :=
    (bDR (Fin 1) (Fin 2) L).of_isClosed_subset
      isClosed_frontier jw.bh2.closed.frontier_subset
  obtain ⟨s, hs⟩ := cW.elim_finite_subcover U hU
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxG ⟨x, hx⟩, hxK ⟨x, hx⟩⟩)
  refine ⟨s, (fun i => G i.val), (fun i => psi i.val), (fun i => u i.val),
    (fun i => K i.val), (fun i => w i.val), (fun i => hu i.val),
    (fun i => hK i.val), (fun i => hKt i.val), (fun i => hw i.val),
    (fun i => m7O i.val), (fun i => hG i.val), (fun i => hGR i.val),
    (fun i => hlift i.val), ?_⟩
  intro x hx
  obtain ⟨y, hys, hy⟩ := mem_iUnion₂.mp (hs hx)
  exact ⟨⟨y, hys⟩, hy⟩
end PoincareMT.aY.acr
end
section
open Set Geometry
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
open Classical in
noncomputable def aT3 (phi : C(H, H)) (x : X) : C :=
  if hx : x ∈ R then
    aZi phi (aoO (Fin 1) (Fin 2) L ⟨x, hx⟩) else 0
theorem dhQ (phi : C(H, H)) (x : R) :
    aT3 phi x =
      aZi phi (aoO (Fin 1) (Fin 2) L x) := by
  simp only [aT3, dif_pos x.property]
theorem gcL (phi : C(H, H)) :
    Qe (aT3 phi) R := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (fun x : R => aT3 phi x) =
      fun x : R => aZi phi (aoO (Fin 1) (Fin 2) L x) :=
    funext (dhQ phi)
  change Continuous (fun x : R => aT3 phi x)
  rw [heq]
  exact (aZi phi).continuous.comp (aoO (Fin 1) (Fin 2) L).continuous
private instance : Fact (0 < p) := ⟨by norm_num⟩
theorem rnw
    {α β : Type*} (e : α → OpenPartialHomeomorph X V3)
    (d : β → OpenPartialHomeomorph X V3)
    (hd : aex (Fin 1) (Fin 2) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (c : ℝ) (i : α) :
    let A := AddCircle.openPartialHomeomorphCoe p c
    let q := aT3 phi
    k7 ((A.symm ∘ q) ∘ (e i).symm)
      ((e i).target ∩ (e i).symm ⁻¹' (interior R ∩ q ⁻¹' A.target)) := by
  intro A q
  have hW : IsOpen (interior R ∩ q ⁻¹' A.target) :=
    ((gcL phi).mono interior_subset).isOpen_inter_preimage
      isOpen_interior A.open_target
  let U := (e i).target ∩ (e i).symm ⁻¹' (interior R ∩ q ⁻¹' A.target)
  have hU : IsOpen U := (e i).symm.continuousOn.isOpen_inter_preimage (e i).open_target hW
  let B : Set ℝ := ((↑) : ℝ → C) ⁻¹' {(c : C)}ᶜ
  have hB : IsOpen B := isClosed_singleton.isOpen_compl.preimage (AddCircle.continuous_mk' _)
  have hmod : k7 (toIcoMod (by norm_num : 0 < p) c) B :=
    gcM                         _ c hB (fun _ h => h)
  apply k7.locality
  intro z hz
  let x : R := ⟨(e i).symm z, interior_subset hz.2.1⟩
  obtain ⟨K, w, hK, hxK, _, hw, hlift⟩ :=
    koV e d hd phi jw x (e i)
      (fun j => jw.bh2.compatible j i) ((e i).map_target hz.1)
  have hzK : z ∈ interior K.space := by
    change e i ((e i).symm z) ∈ interior K.space at hxK
    rwa [(e i).right_inv hz.1] at hxK
  let V := interior K.space ∩ U
  have hV : IsOpen V := isOpen_interior.inter hU
  have hwV : k7 w V :=
    (hw.afb hK).c4Q hV inter_subset_left
  have ejg (y : V3) (hy : y ∈ V) : q ((e i).symm y) = (w y : C) := by
    let yR : R := ⟨(e i).symm y, interior_subset hy.2.2.1⟩
    have hyi : e i yR = y := (e i).right_inv hy.2.1
    have h := hlift yR ((e i).map_target hy.2.1)
      (hyi.symm ▸ interior_subset hy.1)
    rw [hyi] at h
    exact (dhQ phi yR).trans h
  have hwB : MapsTo w V B := by
    intro y hy
    change (w y : C) ≠ (c : C)
    rw [← ejg y hy]
    exact hy.2.2.2
  have hlocal : k7 ((A.symm ∘ q) ∘ (e i).symm) V := by
    apply ((hmod.comp hwV).mono hV (fun y hy => ⟨hy, hwB hy⟩)).congr
    intro y hy
    change toIcoMod (by norm_num : 0 < p) c (w y) = A.symm (q ((e i).symm y))
    rw [ejg y hy]
    rfl
  exact ⟨V, ⟨hzK, hz⟩, hlocal.mono (hU.inter hV) inter_subset_right⟩
end PoincareMT.aY.acr
end
section
open Set Geometry
open scoped Topology
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
noncomputable def c5U (phi : C(H, H)) (w : C(X, ℝ)) : C(H, H) where
  toFun x := dvb
    (w ((aoO (Fin 1) (Fin 2) L).symm x : X), phi x)
  continuous_toFun := by fun_prop
theorem abUO (phi : C(H, H)) (w : C(X, ℝ)) (x : R) :
    (acD (Fin 1) (Fin 2) L (c5U phi w) x : X) =
      dvc (w x, (acD (Fin 1) (Fin 2) L phi x : X)) := by
  change ((aoO (Fin 1) (Fin 2) L).symm
    (dvb
      (w ((aoO (Fin 1) (Fin 2) L).symm
        (aoO (Fin 1) (Fin 2) L x) : X),
       phi (aoO (Fin 1) (Fin 2) L x))) : X) = _
  rw [Homeomorph.symm_apply_apply, rnt]
  rfl
theorem m7R
    {α β : Type*} (e : α → Qa X V3)
    (d : β → Qa X V3) (f : C(R, R))
    (hf : aa8 e d f) (x : R) :
    ∃ (K : SimplicialComplex ℝ V3) (q : V3 → R) (z : K.space),
      K.faces.Finite ∧ Qe q K.space ∧
      Topology.IsEmbedding (fun u : K.space => q u) ∧ q z = x ∧
      range (fun u : K.space => q u) ∈ 𝓝 x ∧
      e5 e (fun u => (q u : X)) K.space := by
  classical
  obtain ⟨i, _, K, V, _, hK, hV, hxV, _, hVi, hVK, hKt, hKR, _, _⟩ :=
    hf.coordinates x (mem_univ x)
  have iZw (u : V3) (hu : u ∈ K.space) : (e i).symm u ∈ R := by
    obtain ⟨y, _, hy⟩ := hKR hu
    exact hy ▸ y.property
  let q : V3 → R := fun u => if hu : u ∈ K.space then ⟨(e i).symm u, iZw u hu⟩ else x
  have abR (u : V3) (hu : u ∈ K.space) : (q u : X) = (e i).symm u := by simp [q, hu]
  have hq : Qe q K.space :=
    Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
      (((e i).symm.continuousOn.mono hKt).congr abR)
  have hi : Topology.IsEmbedding (fun u : K.space => (q u : X)) := by
    have heq : (fun u : K.space => (q u : X)) = fun u : K.space => (e i).symm u :=
      funext (fun u => abR u u.property)
    rw [heq]
    exact (e i).symm.isEmbedding_restrict.comp (Topology.IsEmbedding.inclusion hKt)
  have hiq : Topology.IsEmbedding (fun u : K.space => q u) :=
    Topology.IsEmbedding.subtypeVal.of_comp_iff.mp hi
  have hxK : e i x ∈ K.space := hVK ⟨x, hxV, rfl⟩
  let z : K.space := ⟨e i x, hxK⟩
  have hqz : q z = x := Subtype.ext ((abR _ hxK).trans ((e i).left_inv (hVi hxV)))
  have cpi : V ⊆ range (fun u : K.space => q u) := by
    intro y hy
    have hyK := hVK ⟨y, hy, rfl⟩
    exact ⟨⟨e i y, hyK⟩, Subtype.ext ((abR _ hyK).trans ((e i).left_inv (hVi hy)))⟩
  have akv : e5 e (fun u => (q u : X)) K.space := by
    apply (cwN K hK
      ((K.wY (ContinuousAffineMap.id ℝ V3)).afb hK)
      i hKt).congr
    intro u hu
    exact (abR u hu).symm
  exact ⟨K, q, z, hK, hq, hiq, hqz, Filter.mem_of_superset (hV.mem_nhds hxV) cpi, akv⟩
theorem abUI
    {α β : Type*} {e : α → Qa X V3}
    {d : β → Qa X V3}
    (hd : aex (Fin 1) (Fin 2) L d)
    {phi : C(H, H)}
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (w : C(X, ℝ))
    (hw : ∀ i, k7 (w ∘ (e i).symm) (e i).target) :
    aa8 e d (acD (Fin 1) (Fin 2) L (c5U phi w)) := by
  have hempty : aIT e d
      (acD (Fin 1) (Fin 2) L (c5U phi w)) ∅ :=
    jw.congr_mono isOpen_empty (empty_subset _) (fun _ hx => hx.elim)
  apply ejj (E := V3) e d _ hempty
  intro x _
  obtain ⟨K, q, z, hK, hq, hiq, hqz, hrange, akv⟩ :=
    m7R e d _ jw x
  have hY := jw.duM K hK q hq akv (fun _ _ => mem_univ _)
  have hwq := akv.aQN K hK hw
  have hg := rnu hd hY hwq
  refine ⟨K, q, z, hK, hq, hiq, hqz, hrange, akv, hg.congr ?_⟩
  intro u _
  exact (abUO phi w (q u)).symm
end PoincareMT.aY.acr
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "S" => sphere (0 : V2) 1
local notation "L" => afI (Fin 1)
local notation "X" => lY (Fin 2) (Fin 1) L
local notation "R" => p7 (Fin 2) (Fin 1) L
local notation "H" => abh (Fin 2) (Fin 1) L
local notation "p" => (4 * (128 : ℝ))
theorem ab0P (v : E → X)
    (hv : Qe v (D ×ˢ Icc 0 p))
    (himage : v '' (D ×ˢ Icc 0 p) = R)
    (abD : ∀ z ∈ D ×ˢ Icc 0 p, ∀ w ∈ D ×ˢ Icc 0 p,
      v z = v w ↔ z.1 = w.1 ∧
        (z.2 = w.2 ∨ (z.2 = 0 ∧ w.2 = p) ∨ (z.2 = p ∧ w.2 = 0)))
    (ahi : EqOn v aFE (S ×ˢ Icc 0 p)) :
    ∃ r : C(cp5, H), Function.Surjective r ∧
      (∀ a b : cp5,
        r a = r b ↔ a.1 = b.1 ∧ ((a.2 : ℝ) = b.2 ∨
          ((a.2 : ℝ) = 0 ∧ (b.2 : ℝ) = p) ∨
          ((a.2 : ℝ) = p ∧ (b.2 : ℝ) = 0))) ∧
      (∀ a : cp5, ‖(a.1 : V2)‖ = 1 →
        r a = dKd a) ∧
      ∀ a : cp5,
        v ((a.1 : V2), (a.2 : ℝ)) =
          ((aoO (Fin 2) (Fin 1) L).symm (r a) : X) := by
  let i : cp5 → E := fun a => ((a.1 : V2), (a.2 : ℝ))
  have hi (a : cp5) : i a ∈ D ×ˢ Icc 0 p :=
    ⟨a.1.property, a.2.property⟩
  have hic : Qh i :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  let vR : cp5 → R := fun a =>
    ⟨v (i a), himage.subset ⟨i a, hi a, rfl⟩⟩
  have hvR : Qh vR := (hv.comp_continuous hic hi).subtype_mk _
  let Q := aoO (Fin 2) (Fin 1) L
  let r : C(cp5, H) := ⟨Q ∘ vR, Q.continuous.comp hvR⟩
  refine ⟨r, ?_, ?_, ?_, ?_⟩
  · intro x
    have hx : (Q.symm x : X) ∈ v '' (D ×ˢ Icc 0 p) :=
      himage.symm.subset (Q.symm x).property
    obtain ⟨z, hz, hzx⟩ := hx
    let a : cp5 := (⟨z.1, hz.1⟩, ⟨z.2, hz.2⟩)
    refine ⟨a, ?_⟩
    change Q (vR a) = x
    have hval : vR a = Q.symm x := Subtype.ext hzx
    rw [hval, Q.apply_symm_apply]
  · intro a b
    have heq : r a = r b ↔ v (i a) = v (i b) := by
      constructor
      · intro h
        change Q (vR a) = Q (vR b) at h
        exact congrArg Subtype.val (Q.injective h)
      · intro h
        change Q (vR a) = Q (vR b)
        exact congrArg Q (show vR a = vR b from Subtype.ext h)
    rw [heq, abD (i a) (hi a) (i b) (hi b)]
    constructor
    · rintro ⟨fO, htime⟩
      exact ⟨Subtype.ext fO, htime⟩
    · rintro ⟨fO, htime⟩
      exact ⟨congrArg Subtype.val fO, htime⟩
  · intro a ha
    have u7 : vR a = bHj (i a) := by
      apply Subtype.ext
      change v (i a) = (bHj (i a) : X)
      rw [i0i _ a.1.property]
      exact ahi ⟨mem_sphere_zero_iff_norm.mpr ha, a.2.property⟩
    change Q (vR a) = dKd a
    rw [u7]
    exact gda a.1 a.2
  · intro a
    change v (i a) = (Q.symm (Q (vR a)) : X)
    rw [Q.symm_apply_apply]
end PoincareMT.aY
end
section
open Set Metric Geometry
open scoped Topology
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "L" => afI (Fin 1)
local notation "R" => p7 (Fin 2) (Fin 1) L
local notation "H" => abh (Fin 2) (Fin 1) L
local notation "p" => (4 * (128 : ℝ))
private instance : Fact (0 < p) := ⟨by norm_num⟩
theorem rtu
    {a b : ℝ} (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (bRk : K.space = D ×ˢ Icc a b)
    (c : Qa (D × ℝ) H)
    (hcs : univ ×ˢ Icc a b ⊆ c.source)
    (hc : ∀ w : D × ℝ, c w = ejH w) :
    Topology.IsEmbedding (fun z : K.space => bHj z) := by
  let Q := aoO (Fin 2) (Fin 1) L
  let : T2Space R := (Q.trans ((Homeomorph.refl D).prodCongr
    a4X)).isEmbedding.t2Space
  let : CompactSpace K.space :=
    isCompact_iff_compactSpace.mp (K.adC hK)
  have hcont : Qh (fun z : K.space => bHj z) :=
    (m9n.mono
      (fun z hz => ⟨(bRk.subset hz).1, mem_univ _⟩)).domRestrict
  apply (hcont.isClosedEmbedding ?_).isEmbedding
  intro z w heq
  let z' : D × ℝ := (⟨z.1.1, (bRk.subset z.property).1⟩, z.1.2)
  let w' : D × ℝ := (⟨w.1.1, (bRk.subset w.property).1⟩, w.1.2)
  have hz' : z' ∈ c.source := hcs ⟨mem_univ _, (bRk.subset z.property).2⟩
  have hw' : w' ∈ c.source := hcs ⟨mem_univ _, (bRk.subset w.property).2⟩
  have hcw : c z' = c w' := by
    rw [hc, hc]
    exact (gda z'.1 z'.2).symm.trans
      ((congrArg Q heq).trans (gda w'.1 w'.2))
  have hzw := c.injOn hz' hw' hcw
  exact Subtype.ext (congrArg (fun v : D × ℝ => ((v.1 : V2), v.2)) hzw)
theorem rtv
    {a b : ℝ} (K : SimplicialComplex ℝ E)
    (bRk : K.space = D ×ˢ Icc a b)
    (c : Qa (D × ℝ) H)
    (hcs : univ ×ˢ Icc a b ⊆ c.source)
    (hc : ∀ w : D × ℝ, c w = ejH w)
    (x : D) {t : ℝ} (ht : t ∈ Ioo a b) :
    range (fun z : K.space => bHj z) ∈
      𝓝 (bHj (x, t)) := by
  let Q := aoO (Fin 2) (Fin 1) L
  let U : Set R := Q ⁻¹' (c '' (univ ×ˢ Ioo a b))
  have hU : IsOpen U :=
    (c.isOpen_image_of_subset_source (isOpen_univ.prod isOpen_Ioo)
      ((prod_mono subset_rfl Ioo_subset_Icc_self).trans hcs)).preimage Q.continuous
  have hxU : bHj (x, t) ∈ U := by
    refine ⟨(x, t), ⟨mem_univ _, ht⟩, ?_⟩
    exact (hc (x, t)).trans (gda x t).symm
  apply Filter.mem_of_superset (hU.mem_nhds hxU)
  intro y hy
  obtain ⟨w, hw, heq⟩ := hy
  have hwK : ((w.1 : V2), w.2) ∈ K.space :=
    bRk.symm.subset ⟨w.1.property, hw.2.1.le, hw.2.2.le⟩
  refine ⟨⟨((w.1 : V2), w.2), hwK⟩, ?_⟩
  apply Q.injective
  exact (gda w.1 w.2).trans ((hc w).symm.trans heq)
noncomputable def i1m : Qa (D × ℝ) H :=
  (OpenPartialHomeomorph.refl D).prod
    ((AddCircle.br6 p 2).trans
      a4X.symm.toOpenPartialHomeomorph)
theorem ab9s :
    i1m.source = univ ×ˢ Ioo (-2 : ℝ) 2 := by
  change univ ×ˢ ((AddCircle.br6 p 2).trans
    a4X.symm.toOpenPartialHomeomorph).source = _
  rw [OpenPartialHomeomorph.trans_source]
  change univ ×ˢ ((AddCircle.br6 p 2).source ∩
    (AddCircle.br6 p 2) ⁻¹' univ) = _
  rw [preimage_univ, inter_univ, AddCircle.d0n p (by norm_num)]
theorem rtw (w : D × ℝ) :
    i1m w = ejH w := rfl
theorem ab0v (x : R) :
    ∃ (a b : ℝ) (K : SimplicialComplex ℝ E) (z : K.space),
      a < b ∧ K.faces.Finite ∧ K.space = D ×ˢ Icc a b ∧
      bHj z = x ∧
      Topology.IsEmbedding (fun u : K.space => bHj u) ∧
      range (fun u : K.space => bHj u) ∈ 𝓝 x ∧
      ((a = -1 ∧ b = 1) ∨ (0 < a ∧ b < p)) := by
  let Q := aoO (Fin 2) (Fin 1) L
  let y : H := Q x
  obtain ⟨t, ht, he⟩ := AddCircle.eq_coe_Ico (a4X y.2)
  have hqt : bHj ((y.1 : V2), t) = x := by
    apply Q.injective
    rw [gda]
    change (y.1, a4X.symm (t : AddCircle p)) = y
    rw [he, a4X.symm_apply_apply]
  by_cases ht0 : t = 0
  · subst t
    obtain ⟨K, hK, bRk⟩ := dhU
      (show (-1 : ℝ) < 1 by norm_num)
    have hzK : ((y.1 : V2), (0 : ℝ)) ∈ K.space :=
      bRk.symm.subset ⟨y.1.property, by norm_num⟩
    have hcs : univ ×ˢ Icc (-1 : ℝ) 1 ⊆ i1m.source := by
      rw [ab9s]
      intro w hw
      exact ⟨mem_univ _, by linarith [hw.2.1], by linarith [hw.2.2]⟩
    have biR := rtv K bRk
      i1m hcs rtw y.1
      (show (0 : ℝ) ∈ Ioo (-1) 1 by norm_num)
    rw [hqt] at biR
    exact ⟨-1, 1, K, ⟨_, hzK⟩, by norm_num, hK, bRk, hqt,
      rtu K hK bRk
        i1m hcs rtw,
      biR, Or.inl ⟨rfl, rfl⟩⟩
  · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    let a := t / 2
    let b := (t + p) / 2
    have hat : a < t := by dsimp [a]; linarith
    have htb : t < b := by dsimp [b]; linarith [ht.2]
    have ha : 0 < a := by dsimp [a]; linarith
    have hb : b < p := by dsimp [b]; linarith [ht.2]
    obtain ⟨K, hK, bRk⟩ := dhU (hat.trans htb)
    have hzK : ((y.1 : V2), t) ∈ K.space :=
      bRk.symm.subset ⟨y.1.property, hat.le, htb.le⟩
    have hcs : univ ×ˢ Icc a b ⊆ i1l.source := by
      rw [ab9j]
      intro w hw
      exact ⟨mem_univ _, ha.trans_le hw.2.1, hw.2.2.trans_lt hb⟩
    have biR := rtv K bRk
      i1l hcs rtq y.1 ⟨hat, htb⟩
    rw [hqt] at biR
    exact ⟨a, b, K, ⟨_, hzK⟩, hat.trans htb, hK, bRk, hqt,
      rtu K hK bRk
        i1l hcs rtq,
      biR, Or.inr ⟨ha, hb⟩⟩
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
noncomputable def i0a (phi : C(H0, H0)) (theta : C0) :
    C((rG phi ⁻¹' {theta} : Set X0), C0 × C0) :=
  ⟨fun x => (ahg (phi (afz x))).1,
    continuous_fst.comp (ahg.continuous.comp
      (phi.continuous.comp (afz.continuous.comp continuous_subtype_val)))⟩
theorem m9g (phi : C(H0, H0))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0) (theta : C0)
    (x : rG phi ⁻¹' {theta})
    (hinj : Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C((rG phi ⁻¹' {theta} : Set X0), X0)) x)) :
    Function.Injective (FundamentalGroup.map (i0a phi theta) x) := by
  let M := rG phi ⁻¹' {theta}
  let inc : C(M, X0) := ⟨Subtype.val, continuous_subtype_val⟩
  let ambient : C(X0, H0) := afz
  let coords : C(H0, (C0 × C0) × C0) := ahg
  let bwC : C(C0 × C0, (C0 × C0) × C0) :=
    ⟨fun y => (y, theta), continuous_id.prodMk continuous_const⟩
  have xg : bwC.comp (i0a phi theta) =
      coords.comp (phi.comp (ambient.comp inc)) := by
    apply ContinuousMap.ext
    intro y
    apply Prod.ext
    · rfl
    · exact y.property.symm
  have hi : Function.Injective
      (FundamentalGroup.map (coords.comp (phi.comp (ambient.comp inc))) x) := by
    rw [FundamentalGroup.map_comp, FundamentalGroup.map_comp, FundamentalGroup.map_comp]
    exact (ahg.bjn
      (phi (ambient (inc x)))).injective.comp
      ((F.eji (ambient (inc x))).1.comp
        ((afz.bjn (inc x)).injective.comp hinj))
  rw [← xg, FundamentalGroup.map_comp] at hi
  exact Function.Injective.of_comp hi
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
namespace PoincareMT.aY.dO.bRr
open aef bVn Annuli
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
local notation "Rim" => Set.ofPred (fun x : P2 => depth 8 x = -1 ∨ depth 8 x = 1)
theorem acz2
    {X ι : Type*} [Qb X] {e : ι → Qa X V3}
    {c : Bool → P2 → P2} {D T : Set P2} (E : bRr c D T)
    (N : cqc E.hole)
    (hD : c8 P2 D (frontier D))
    {f g : P2 → X} {τ : C3 → X} {Q : Set P2} {R : Set X}
    (K : aH5 e f (T \ interior D) Q R)
    (aBq : ∀ x ∈ T \ interior D, f x ∈ frontier R ↔ x ∈ Q)
    (hci : ∀ j, InjOn (c j) source)
    (hcS : ∀ j, MapsTo (c j) source (T \ interior D))
    (hdis : Disjoint (c false '' source) (c true '' source)) (hτ : InjOn τ iG)
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    (kL : (T \ interior D) ∩ f ⁻¹' (τ '' iG) = c false '' source ∪ c true '' source)
    (selected : Bool → K.Index) (hcenter : ∀ j, c j '' arm 0 = K.pieces (selected j))
    (nZ : (K.pieces (selected false) ∩ Q).Nonempty)
    (kZ : ∀ x ∈ Ann, g x ∈ frontier R ↔ x ∈ Rim)
    (aas : ∀ i (x : E.hole.aqs i), g (N.copy i x) =
      bgv f (τ ∘ aBL E.s0 E.s1) i x) :
    aQS g Ann Rim < aQS f (T \ interior D) Q ∧
      aTY g Ann Rim ≤ aTY f (T \ interior D) Q := by
  let j := N.bRs E.cW8 E.cW9 E.cXa
  have hji : Function.Injective j :=
    N.i2Q E.cW8 E.cW9 E.cXa
  obtain ⟨j', hj', i2P⟩ := N.ngk E.cW8 E.cW9
    E.cXa E.i2N hD
  have hj : Qh j := hj'.continuousOn.domRestrict.congr i2P
  have hτ' : InjOn (τ ∘ aBL E.s0 E.s1) iG := by
    intro x hx y hy heq
    exact iRG E.s0 E.s1
      (hτ ((brR E.s0 E.s1 x).mpr hx)
        ((brR E.s0 E.s1 y).mpr hy) heq)
  obtain ⟨cwX, c5n, cMp⟩ := E.ngl kL
  have aCa := E.ksR h0 h1
  obtain ⟨_, eU1⟩ := N.ngm E.cW8 E.cW9
    E.cXa aas hτ' cwX c5n cMp (fun t ↦ (aCa t).1)
      (fun t ↦ (aCa t).2.1) (fun t ↦ (aCa t).2.2.1)
      (fun t ↦ (aCa t).2.2.2)
  obtain ⟨oL, a3i, _⟩ := E.acz3 K hci hcS hdis hτ h0 h1
    kL selected hcenter
  have hmark (x : N.aUK) : j x ∈ Rim ↔ (x : P2) ∈ Q := by
    have acAD : j x ∈ Ann := (N.ksT E.cW8
      E.cW9 E.cXa).subset (Or.inl ⟨x, rfl⟩)
    rw [← kZ _ acAD,
      N.ksS E.cW8 E.cW9 E.cXa aas]
    exact aBq x (E.gez x.property)
  exact mRu K.pieces K.mate K.ekb rfl
    (K.cover.symm.trans K.space) K.compact K.connected K.disjoint K.ksJ
    K.ksK K.geu K.rBP E.gez
    oL j hji hj eU1 hmark (selected false) nZ (a3i false).2
end PoincareMT.aY.dO.bRr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
variable {U V M ι : Type*}
  [Qc U] [Qd ℝ U]
  [Qc V] [Qd ℝ V] [FiniteDimensional ℝ V]
  [Qb M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
theorem Step.q76
    {s t : Stage e S f r C} (step : Step s t) {R wS : Set M}
    (K₀ A₀ : SimplicialComplex ℝ V) (hK₀ : K₀.faces.Finite) (hA₀ : A₀.faces.Finite)
    (e3m : A₀.space ⊆ K₀.space)
    (he : PoincareMT.aY.j3 e R)
    (hF : wS ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' wS))
    {j : V → t.Carrier} (hj : e5 t.charts j K₀.space)
    (hji : IsEmbedding (fun x : K₀.space => j x))
    (hjR : MapsTo j K₀.space (t.projection ⁻¹' R))
    (kZ : ∀ x : K₀.space, j x ∈ frontier (t.projection ⁻¹' R) ↔ (x : V) ∈ A₀.space)
    (hjF : ∀ x : A₀.space, t.projection (j x) ∈ wS) :
    ∃ (W : Set M) (K A : SimplicialComplex ℝ V),
      IsOpen W ∧ wS = frontier R ∩ W ∧
      K.faces.Finite ∧ K.space = K₀.space ∧ A.faces.Finite ∧ A ≤ K ∧ A.space = A₀.space ∧
      (∀ a ∈ K.faces, (∀ v ∈ a, v ∈ A.vertices) → a ∈ A.faces) ∧
      ∃ (n : ℕ) (order : Fin n → K.faces),
        Function.Bijective order ∧
        (∀ i k, (order k).val ⊂ (order i).val → k < i) ∧
        (∀ i k, k < i → (order i).val ∈ A.faces → (order k).val ∈ A.faces) ∧
        ∃ P : ℕ → SimplicialComplex ℝ V,
          (∀ k, (P k).faces.Finite ∧ P k ≤ K ∧
            (P k).faces = {a | ∃ i : Fin n, i.val < k ∧ (order i).val = a}) ∧
          (P 0).space = ∅ ∧ (P n).space = K.space ∧ Monotone P ∧
          ∃ (boundary : Fin n → Bool)
            (Q : Fin n → Qa t.Carrier V3)
            (B : Fin n → Qa s.Carrier V3)
            (J : Fin n → SimplicialComplex ℝ V3) (U : K.faces → Set t.Carrier),
            (∀ i, boundary i = true ↔ (order i).val ∈ A.faces) ∧
            (∀ i : Fin n,
              (P (i.val + 1)).space = (P i.val).space ∪
                convexHull ℝ ((order i).val : Set V)) ∧
            (∀ i : Fin n,
              (boundary i = true → (P (i.val + 1)).space ⊆ A₀.space) ∧
              (boundary i = false → A₀.space ⊆ (P i.val).space)) ∧
            (∀ i, InjOn (step.projection ∘ step.inclusion) (Q i).source ∧
              (∀ k, (t.charts k).symm.trans (Q i) ∈ jz V3) ∧
              (∀ k, (s.charts k).symm.trans (B i) ∈ jz V3) ∧
              (Q i).target = (B i).target ∧
              (∀ y, Q i y = B i (step.projection (step.inclusion y))) ∧
              MapsTo (step.projection ∘ step.inclusion) (Q i).source (B i).source ∧
              EqOn ((step.projection ∘ step.inclusion) ∘ (Q i).symm)
                (B i).symm (B i).target ∧
              (J i).faces.Finite ∧ Convex ℝ (J i).space ∧ (J i).space ⊆ (Q i).target ∧
              (boundary i = true → (Q i).source ⊆ t.projection ⁻¹' W) ∧
              ((B i).source ⊆ interior (s.projection ⁻¹' R) ∨
                ∃ ell : V3 →ᴬ[ℝ] ℝ, ell.toAffineMap.linear ≠ 0 ∧
                  (∀ y ∈ (B i).source,
                    y ∈ s.projection ⁻¹' R ↔ 0 ≤ ell (B i y)) ∧
                  ∀ y ∈ (B i).source,
                    y ∈ frontier (s.projection ⁻¹' R) ↔ ell (B i y) = 0)) ∧
            (∀ a, IsOpen (U a)) ∧
            (∀ i, U (order i) ⊆ (Q i).source ∩ (Q i) ⁻¹' interior (J i).space) ∧
            ∃ states : ℕ → c5B t K U R wS A₀.space,
              (states 0).map = j ∧
              (∀ i (hi : i < n),
                ∃ motion : bjO step K (P i) (P (i + 1)) (states i).map
                  (Q ⟨i, hi⟩) (B ⟨i, hi⟩) (J ⟨i, hi⟩) U R wS (boundary ⟨i, hi⟩),
                  (states (i + 1)).map = motion.ambient 1 ∘ (states i).map) ∧
              (∀ i k, i ≤ k → k ≤ n →
                EqOn (states k).map (states i).map (P i).space) ∧
              ∀ a : K.faces, InjOn ((step.projection ∘ step.inclusion) ∘ (states n).map)
                (convexHull ℝ (a.val : Set V)) := by
  classical
  obtain ⟨W, K, A, hW, hFW, hK, hKs, hA, hAK, hAs, kL, abp⟩ :=
    step.acw2 K₀ A₀ hK₀ hA₀ e3m he hF hopen hj hji hjR kZ hjF
  choose center Q B radius J hxQ hinj hQ hB htarget hval hmaps hinv ha hJ hJs hJQ
    cQ abo hmark oq n8 _ using fun a : K.faces => abp a a.property
  let U (a : K.faces) : Set t.Carrier :=
    (Q a).source ∩ (Q a) ⁻¹' ball (Q a (j (center a))) (2 * radius a)
  have hU (a : K.faces) : IsOpen (U a) := (Q a).isOpen_inter_preimage isOpen_ball
  have eDA (a : K.faces) : U a ⊆ (Q a).source ∩ (Q a) ⁻¹' interior (J a).space :=
    fun _ hx => ⟨hx.1, abo a (subset_closure hx.2)⟩
  have alI (a : K.faces) : MapsTo j (convexHull ℝ (a.val : Set V)) (U a) :=
    fun x hx => ⟨(n8 a x hx).1, cQ a (subset_closure (n8 a x hx).2)⟩
  have hcv (a : K.faces) : Convex ℝ (J a).space := by
    rw [hJs a]
    exact convex_closedBall _ _
  have gCQ (a : K.faces) : (B a).source ⊆ interior (s.projection ⁻¹' R) ∨
      ∃ ell : V3 →ᴬ[ℝ] ℝ, ell.toAffineMap.linear ≠ 0 ∧
        (∀ y ∈ (B a).source, y ∈ s.projection ⁻¹' R ↔ 0 ≤ ell (B a y)) ∧
        ∀ y ∈ (B a).source, y ∈ frontier (s.projection ⁻¹' R) ↔ ell (B a y) = 0 := by
    rcases oq a with lU | ⟨ell, v, hv, _, kF, cW⟩
    · exact Or.inl lU
    · refine Or.inr ⟨ell, ?_, kF, cW⟩
      intro hell
      have hz : ell.contLinear v = 0 := by
        change ell.toAffineMap.linear v = 0
        rw [hell]
        rfl
      exact zero_ne_one (hz.symm.trans hv)
  obtain ⟨n, faces, eMr, hrange, aeP, zW, _, _⟩ :=
    K.abhi A hK hAK
  have q7 (i : Fin n) : faces i ∈ K.faces := hrange.subset ⟨i, rfl⟩
  let order (i : Fin n) : K.faces := ⟨faces i, q7 i⟩
  have horder : Function.Bijective order := by
    constructor
    · intro i k hik
      exact eMr (congrArg Subtype.val hik)
    · intro a
      obtain ⟨i, hi⟩ := hrange.symm.subset a.property
      exact ⟨i, Subtype.ext hi⟩
  obtain ⟨P, hP, a35, hPn, dZi⟩ :=
    K.abgU A hK hAK faces hrange aeP zW
  have hmon : Monotone P := by
    intro k l hkl a haP
    obtain ⟨i, hi, rfl⟩ := (hP k).2.2.1.subset haP
    exact (hP l).2.2.1.symm.subset ⟨i, hi.trans_le hkl, rfl⟩
  let boundary (i : Fin n) : Bool := decide (faces i ∈ A.faces)
  have fq (i : Fin n) : boundary i = true ↔ faces i ∈ A.faces := decide_eq_true_iff
  have iJk (i : Fin n) :
      (boundary i = true → (P (i.val + 1)).space ⊆ A₀.space) ∧
      (boundary i = false → A₀.space ⊆ (P i.val).space) := by
    constructor
    · intro hi
      have hiA := (fq i).mp hi
      rw [(dZi i).1]
      exact union_subset
        ((SimplicialComplex.zV ((dZi i).2.1 hiA)).trans hAs.subset)
        ((A.convexHull_subset_space hiA).trans hAs.subset)
    · intro hi
      have hiA : faces i ∉ A.faces := of_decide_eq_false hi
      exact hAs.symm.subset.trans (SimplicialComplex.zV ((dZi i).2.2 hiA))
  let initial : c5B t K U R wS A₀.space :=
    { map := j
      bnz := by rw [hKs]; exact hj
      embedding := hji.comp (IsEmbedding.inclusion hKs.subset)
      region := fun _ hx => hjR (hKs.subset hx)
      proper := fun x hx => kZ ⟨x, hKs.subset hx⟩
      mark := fun x hx => hjF ⟨x, hx⟩
      retained := alI }
  obtain ⟨states, fv6, bPs, aBd⟩ :=
    step.acw0 K hK faces q7 P hmon (fun k _ => (hP k).2.1)
      (fun i => (dZi i).1) boundary A₀.space iJk hFW
      (fun i => Q (order i)) (fun i => B (order i)) (fun i => J (order i))
      (fun i => hQ (order i)) (fun i => hB (order i)) (fun i => htarget (order i))
      (fun i => hval (order i)) (fun i => hmaps (order i))
      (fun i hi => hmark (order i) ((fq i).mp hi))
      (fun i => hJ (order i)) (fun i => hcv (order i)) (fun i => hJQ (order i))
      (fun i => gCQ (order i)) U hU (fun i => eDA (order i)) initial
  refine ⟨W, K, A, hW, hFW, hK, hKs, hA, hAK, hAs, kL,
    n, order, horder, aeP, zW, P,
    fun k => ⟨(hP k).1, (hP k).2.1, (hP k).2.2.1⟩,
    a35, hPn, hmon, boundary,
    (fun i => Q (order i)), (fun i => B (order i)), (fun i => J (order i)), U,
    fq, (fun i => (dZi i).1), iJk, ?_, hU,
    (fun i => eDA (order i)), states, ?_, bPs, aBd, ?_⟩
  · intro i
    exact ⟨hinj (order i), hQ (order i), hB (order i), htarget (order i), hval (order i),
      hmaps (order i), hinv (order i), hJ (order i), hcv (order i), hJQ (order i),
      (fun hi => hmark (order i) ((fq i).mp hi)), gCQ (order i)⟩
  · rw [fv6]
  · intro a x hx y hy hxy
    have hxQ := ((states n).retained a hx).1
    have hyQ := ((states n).retained a hy).1
    have hmap : (states n).map x = (states n).map y := hinj a hxQ hyQ hxy
    have hsub : (⟨x, K.convexHull_subset_space a.property hx⟩ : K.space) =
        ⟨y, K.convexHull_subset_space a.property hy⟩ := (states n).embedding.injective hmap
    exact congrArg Subtype.val hsub
end Geometry.aaU
end
section
open Set Metric
namespace PoincareMT.aY
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Icc (0 : ℝ) 1
theorem rzI
    {X A B : Type*} [Qb X] [T2Space X]
    [Qb A] [CompactSpace A]
    [Qb B] [CompactSpace B] [PreconnectedSpace B]
    {K S O : Set X} (C : (A × I) ≃ₜ K)
    (hO : IsOpen O) (hOK : O ⊆ K)
    (hzero : ∀ z, (C z : X) ∈ S ↔ (z.2 : ℝ) = 0)
    (p : B × J → X) (hp : Qh p)
    (hpO : ∀ b, p (b,⟨0,by norm_num⟩) ∈ O)
    (kZ : ∀ z, p z ∈ S ↔ (z.2 : ℝ) = 0)
    {Q : Set A} (hQ : Qf Q) {Z D : Set X} (hZ : IsClosed Z)
    (hQZ : ∀ q ∈ Q, (C (q,⟨0,by norm_num⟩) : X) ∉ Z)
    (hD : D ⊆ S ∪ range p ∪ Z) :
    ∃ (ε : ℝ) (positive : Bool), 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∀ (q : A) (_hq : q ∈ Q) (t : I),
        (if positive then (t : ℝ) ∈ Ico (-ε) 0 else (t : ℝ) ∈ Ioc 0 ε) →
        (C (q,t) : X) ∉ D := by
  obtain ⟨a,δ,positive,_,_,hδ,aqE,_,_,kO⟩ :=
    acpQ C hO hOK hzero p hp hpO kZ
  let : CompactSpace Q := isCompact_iff_compactSpace.mp hQ
  let f : Q × I → X := fun z => C (z.1,z.2)
  have hf : Qh f := continuous_subtype_val.comp (C.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  obtain ⟨r,hr,_,aG1⟩ := hf.ciJ hZ.isOpen_compl
    (fun q => hQZ q q.property)
  let ε := min δ r
  have hε : 0 < ε := lt_min hδ hr
  have hεδ : ε ≤ δ := min_le_left _ _
  have hεr : ε ≤ r := min_le_right _ _
  refine ⟨ε,positive,hε,hεδ.trans aqE,?_⟩
  intro q hq t ht hmem
  have htime : |(t : ℝ)| ≤ ε := by
    cases positive <;> simp only [Bool.false_eq_true,reduceIte] at ht ⊢ <;>
      exact abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have ht0 : (t : ℝ) ≠ 0 := by
    cases positive <;> simp only [Bool.false_eq_true,reduceIte] at ht ⊢ <;>
      linarith [ht.1,ht.2]
  rcases hD hmem with (hS | hp') | hZ'
  · exact ht0 ((hzero (q,t)).mp hS)
  · apply kO (q,t) _ hp'
    cases positive <;> simp only [Bool.false_eq_true,reduceIte] at ht ⊢
    · exact ⟨ht.1,ht.2.trans hεδ⟩
    · exact ⟨(neg_le_neg hεδ).trans ht.1,ht.2⟩
  · exact aG1 ⟨q,hq⟩ t (htime.trans hεr) hZ'
end PoincareMT.aY
end
section
open Set Geometry Topology Metric
namespace PoincareMT.aY
open dO dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q" => sphere (0 : V2) 1
private theorem nfB (v : V1) :
    v ∈ closedBall (0 : V1) 1 ↔ -1 ≤ v 0 ∧ v 0 ≤ 1 := by
  have hv : v = fun _ => v 0 := funext (fun i => congrArg v (Subsingleton.elim i 0))
  rw [hv, mem_closedBall_zero_iff, pi_norm_const, Real.norm_eq_abs, abs_le]
private theorem acuT (v : V1) :
    v ∈ sphere (0 : V1) 1 ↔ v 0 = -1 ∨ v 0 = 1 := by
  have hv : v = fun _ => v 0 := funext (fun i => congrArg v (Subsingleton.elim i 0))
  rw [hv, mem_sphere_zero_iff_norm, pi_norm_const, Real.norm_eq_abs]
  exact (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).trans or_comm
theorem j3.acuS
    {X ι T : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R : Set X}
    (he : j3 e R) (hR : Qf R) (hconn : IsConnected R)
    (f : T → V1 × V2 → X)
    (hf : ∀ i, e5 e (f i) source)
    (hfi : ∀ i, InjOn (f i) source)
    (hfR : ∀ i, MapsTo (f i) source R)
    (hfB : ∀ i (b : Bool) z, z ∈ Q → f i (endpoint b, z) ∈ frontier R) :
    ∃ (s : Finset R) (K : SimplicialComplex ℝ (s → ℝ × V3))
      (HB : K.space ≃ₜ frontier R) (c : (s → ℝ × V3) × ℝ → X)
      (a : ℝ) (rim : T → Bool → V2 → (s → ℝ × V3)) (g : T → V1 × V2 → X),
      K.faces.Finite ∧ 0 < a ∧ a < 1 ∧
      e5 e c (K.space ×ˢ Icc (0 : ℝ) 1) ∧
      IsEmbedding (fun z : (K.space ×ˢ Icc (0 : ℝ) 1) => c z) ∧
      MapsTo c (K.space ×ˢ Icc (0 : ℝ) 1) R ∧
      (∀ z : K.space, c (z, 0) = HB z) ∧
      (∀ z ∈ K.space ×ˢ Icc (0 : ℝ) 1, c z ∈ frontier R ↔ z.2 = 0) ∧
      IsOpen ((Subtype.val : R → X) ⁻¹' (c '' (K.space ×ˢ Ico (0 : ℝ) a))) ∧
      ∀ i,
        (∀ b, fF (rim i b) Q) ∧
        (∀ b, MapsTo (rim i b) Q K.space) ∧
        (∀ b z, z ∈ Q → c (rim i b z, 0) = f i (endpoint b, z)) ∧
        e5 e (g i) source ∧ InjOn (g i) source ∧ MapsTo (g i) source R ∧
        (∀ z ∈ source, g i z ∈ frontier R ↔ z.1 ∈ sphere (0 : V1) 1) ∧
        (∀ b z, z ∈ Q → g i (endpoint b, z) = f i (endpoint b, z)) ∧
        (g i '' source) ∩ (c '' (K.space ×ˢ Ico (0 : ℝ) a)) =
          c '' (((rim i false '' Q) ∪ (rim i true '' Q)) ×ˢ Ico (0 : ℝ) a) := by
  let A := aK2.aSn a7i
  have hA : A.faces.Finite :=
    aK2.bew a7i
  have hAs : A.space = Q :=
    (aK2.a69 a7i).trans
      bD9
  let p : (ℝ × V2) →L[ℝ] (V1 × V2) :=
    (ContinuousLinearMap.pi (fun _ : Fin 1 => ContinuousLinearMap.fst ℝ ℝ V2)).prod
      (ContinuousLinearMap.snd ℝ ℝ V2)
  have anH (z : ℝ × V2) : p z = ((fun _ => z.1), z.2) := rfl
  have fJu : MapsTo p (Icc (-1 : ℝ) 1 ×ˢ A.space) source := by
    intro z hz
    exact ⟨(nfB _).mpr hz.1, hAs.subset hz.2⟩
  have hpi : Function.Injective p := by
    intro x y h
    exact Prod.ext (congrArg (fun z : V1 × V2 => z.1 0) h)
      (congrArg (fun z : V1 × V2 => z.2) h)
  obtain ⟨M, hM, hMs⟩ := gel A hA (show (-1 : ℝ) < 1 by norm_num)
  have hfp : ∀ i, e5 e (f i ∘ p) (Icc (-1 : ℝ) 1 ×ˢ A.space) := by
    intro i
    rw [← hMs]
    exact (hf i).afH M hM
      ((M.wY p.toContinuousAffineMap).afb hM)
      (fun _ hz => fJu (hMs.subset hz))
  have dDT (b : Bool) (z : V2) : p (if b then 1 else -1, z) = (endpoint b, z) := by
    cases b <;> rfl
  obtain ⟨s, K, HB, c, a, rim, g, hK, ha, ha1, hc, hci, hcm, hcb, hcp, hco, hg⟩ :=
    he.acuM hR hconn A hA (fun i => f i ∘ p)
      hfp (fun i => (hfi i).comp hpi.injOn fJu)
      (fun i => (hfR i).comp fJu) (fun i b z hz => by
        change f i (p _) ∈ frontier R
        rw [dDT]
        exact hfB i b z (hAs.subset hz))
  let ev : V1 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let q : (V1 × V2) →L[ℝ] (ℝ × V2) :=
    ((2 : ℝ) • (ev.comp (ContinuousLinearMap.fst ℝ V1 V2))).prod
      (ContinuousLinearMap.snd ℝ V1 V2)
  have abR (z : V1 × V2) : q z = (2 * z.1 0, z.2) := rfl
  have aMB : MapsTo q source (Icc (-2 : ℝ) 2 ×ˢ A.space) := by
    intro z hz
    have ht := (nfB _).mp hz.1
    exact ⟨⟨by change -2 ≤ 2 * z.1 0; linarith [ht.1],
      by change 2 * z.1 0 ≤ 2; linarith [ht.2]⟩, hAs.symm.subset hz.2⟩
  have hqi : Function.Injective q := by
    intro x y h
    have ht := congrArg Prod.fst h
    refine Prod.ext ?_ (congrArg (fun z : ℝ × V2 => z.2) h)
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    change 2 * x.1 0 = 2 * y.1 0 at ht
    linarith
  have bTD : q '' source = Icc (-2 : ℝ) 2 ×ˢ A.space := by
    apply Subset.antisymm (image_subset_iff.mpr aMB)
    intro z hz
    refine ⟨((fun _ : Fin 1 => z.1 / 2), z.2), ?_, ?_⟩
    · exact ⟨(nfB _).mpr ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
        hAs.subset hz.2⟩
    · change (2 * (z.1 / 2), z.2) = z
      exact Prod.ext (by ring) rfl
  obtain ⟨D, hD, hDs⟩ := dIE
  refine ⟨s, K, HB, c, a, rim, fun i => g i ∘ q, hK, ha, ha1, hc, hci, hcm, hcb, hcp, hco, ?_⟩
  intro i
  obtain ⟨lW, bw5, gZj, abw, hgi, hgR, hgp, hge, hgt⟩ := hg i
  refine ⟨fun b => hAs ▸ lW b, fun b => hAs ▸ bw5 b, ?_, ?_,
    hgi.comp hqi.injOn aMB, hgR.comp aMB, ?_, ?_, ?_⟩
  · intro b z hz
    simpa only [Function.comp_apply, dDT] using gZj b z (hAs.symm.subset hz)
  · rw [← hDs]
    exact abw.afH D hD
      ((D.wY q.toContinuousAffineMap).afb hD)
      (fun _ hz => aMB (hDs.subset hz))
  · intro z hz
    change g i (q z) ∈ frontier R ↔ z.1 ∈ sphere (0 : V1) 1
    rw [hgp _ (aMB hz), acuT]
    change (2 * z.1 0 = -2 ∨ 2 * z.1 0 = 2) ↔ z.1 0 = -1 ∨ z.1 0 = 1
    constructor <;> rintro (h | h)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · intro b z hz
    have hqe : q (endpoint b, z) = (if b then 2 else -2, z) := by
      cases b <;> ext <;> norm_num [q, ev, endpoint]
    simpa only [Function.comp_apply, hqe, dDT] using hge b z (hAs.symm.subset hz)
  · rw [image_comp, bTD]
    simpa only [hAs] using hgt
end PoincareMT.aY
end
section
namespace PoincareMT.aY
theorem acut
    {p : ℝ} (hp : 0 < p) (x : Qg p × Qg p) :
    Nontrivial (Qi (Qg p × Qg p) x) := by
  let : Nontrivial (Qi (Qg p) x.1) :=
    (acr.gcR p hp x.1).symm.injective.nontrivial
  exact (FundamentalGroup.rnS x.2 x.1).nontrivial
theorem acuu
    {p : ℝ} (hp : 0 < p) (x : Qg p × Qg p) :
    ∃ f : Qi (Qg p × Qg p) x →* Multiplicative (Fin 3 → ℤ),
      Function.Injective f := by
  let c := AddCircle.homeomorphAddCircle p (4 * (16 : ℝ)) (ne_of_gt hp) (by norm_num)
  let h := c.prodCongr c
  let T := m9v
  let f := (nfy (T (h x))).comp
    ((FundamentalGroup.map T (h x)).comp (h.bjn x).toMonoidHom)
  exact ⟨f, (rAG _).comp
    ((ab07 _).comp (h.bjn x).injective)⟩
theorem acnt
    {Y : Type*} [Qb Y] {p : ℝ} (hp : 0 < p)
    (H : Y ≃ₜ (Qg p × Qg p)) (x : Y) :
    Nontrivial (Qi Y x) ∧
      ∃ f : Qi Y x →* Multiplicative (Fin 3 → ℤ), Function.Injective f := by
  let : Nontrivial (Qi (Qg p × Qg p) (H x)) :=
    acut hp (H x)
  obtain ⟨f, hf⟩ := acuu hp (H x)
  exact ⟨(H.bjn x).symm.injective.nontrivial,
    f.comp (H.bjn x).toMonoidHom,
    hf.comp (H.bjn x).injective⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Metric
namespace PoincareMT.aY.aqa
open dO dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Q" => sphere (0 : V2) 1
theorem aGT.aciZ
    {E V X ι : Type*}
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    [Qc V] [Qd ℝ V] [FiniteDimensional ℝ V]
    [Qb X] {e : ι → Qa X V}
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V)
    {p : ℝ} [Fact (0 < p)] {K : SimplicialComplex ℝ E} {S : Set X}
    (M : aGT p K) (H : K.space ≃ₜ S)
    (F : E → X) (hF : e5 e F K.space)
    (aos : ∀ x : K.space, F x = (H x : X))
    (h : (Qg p × Qg p) ≃ₜ S)
    (hvalue : ∀ z : Square p, h (projection p z) = H (M.map z))
    (f : V1 × V2 → X) (hf : e5 e f source) (hfi : InjOn f source)
    (b : Bool) (hmark : ∀ u : Q, f (endpoint b, u) ∈ S) :
    ∃ r : ℝ → P2, fF r (Icc (0 : ℝ) 1) ∧
      (∀ t : unitInterval, (h (((r t).1 : Qg p), ((r t).2 : Qg p)) : X) =
        f (endpoint b, acZ t)) ∧
      (∀ s t : unitInterval,
        (((r s).1 : Qg p), ((r s).2 : Qg p)) =
          (((r t).1 : Qg p), ((r t).2 : Qg p)) ↔
        s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) ∧
      (fun t => (h (((r t).1 : Qg p), ((r t).2 : Qg p)) : X)) '' Icc (0 : ℝ) 1 =
        (fun u => f (endpoint b, u)) '' Q := by
  let A := aK2.aSn a7i
  have hA : A.faces.Finite :=
    aK2.bew a7i
  have hAs : A.space = Q :=
    (aK2.a69 a7i).trans
      bD9
  let l : V2 →ᴬ[ℝ] V1 × V2 :=
    (ContinuousAffineMap.const ℝ V2 (endpoint b)).prod (ContinuousAffineMap.id ℝ V2)
  have hl : MapsTo l Q source :=
    fun u hu => ⟨sphere_subset_closedBall (aOb b), hu⟩
  have lW : e5 e (fun u => f (endpoint b, u)) Q := by
    rw [← hAs]
    exact hf.afH A hA
      ((A.wY l).afb hA)
      (fun u hu => hl (hAs.subset hu))
  have eEA : InjOn (fun u => f (endpoint b, u)) Q := by
    intro u hu v hv heq
    exact congrArg Prod.snd (hfi (hl hu) (hl hv) heq)
  exact M.acty lV H F hF aos h hvalue
    (fun u => f (endpoint b, u)) lW (fun u hu => hmark ⟨u, hu⟩) eEA
end PoincareMT.aY.aqa
end
section
open Set Geometry Topology
namespace PoincareMT.aY.aqa
local notation "P2" => (ℝ × ℝ)
local notation "I" => unitInterval
theorem aGT.actK
    {E V X ι : Type*}
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    [Qc V] [Qd ℝ V] [FiniteDimensional ℝ V]
    [Qb X] {e : ι → Qa X V}
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V)
    {p : ℝ} [Fact (0 < p)] {K : SimplicialComplex ℝ E} {S : Set X}
    (M : aGT p K) (hK : K.faces.Finite) (H : K.space ≃ₜ S)
    (F : E → X) (hF : e5 e F K.space)
    (aos : ∀ x : K.space, F x = (H x : X))
    (h : (Qg p × Qg p) ≃ₜ S)
    (hvalue : ∀ z : Square p, h (projection p z) = H (M.map z)) (v : P2) :
    ∃ (G : I → K.space ≃ₜ K.space) (track : ℝ × E → E),
      Qh (fun z : I × K.space => G z.1 z.2) ∧
      Qh (fun z : I × K.space => (G z.1).symm z.2) ∧
      G 0 = Homeomorph.refl K.space ∧
      fF track (Icc (0 : ℝ) 1 ×ˢ K.space) ∧
      (∀ t : I, ∀ x : K.space, track ((t : ℝ), x) = (G t x : E)) ∧
      ∀ t : I, ∀ x : K.space,
        H (G t x) = h (h.symm (H x) + (((t : ℝ) * v.1 : Qg p),
          ((t : ℝ) * v.2 : Qg p))) := by
  classical
  let k₀ := H.trans h.symm
  let G (t : I) : K.space ≃ₜ K.space :=
    (k₀.trans (Homeomorph.addRight
      ((((t : ℝ) * v.1 : ℝ) : Qg p), (((t : ℝ) * v.2 : ℝ) : Qg p)))).trans k₀.symm
  have hGc : Qh (fun z : I × K.space => G z.1 z.2) := by
    change Continuous (fun z : I × K.space => k₀.symm (k₀ z.2 +
      ((((z.1 : ℝ) * v.1 : ℝ) : Qg p), (((z.1 : ℝ) * v.2 : ℝ) : Qg p))))
    fun_prop
  have ejS : Qh (fun z : I × K.space => (G z.1).symm z.2) := by
    change Continuous (fun z : I × K.space => k₀.symm (k₀ z.2 -
      ((((z.1 : ℝ) * v.1 : ℝ) : Qg p), (((z.1 : ℝ) * v.2 : ℝ) : Qg p))))
    fun_prop
  have hG0 : G 0 = Homeomorph.refl K.space := by
    apply Homeomorph.ext
    intro x
    change k₀.symm (k₀ x + (((0 * v.1 : ℝ) : AddCircle p), ((0 * v.2 : ℝ) : AddCircle p))) = x
    simp only [zero_mul, AddCircle.coe_zero]
    change k₀.symm (k₀ x + 0) = x
    simp
  let k (x : E) := if hx : x ∈ K.space then k₀ ⟨x, hx⟩ else 0
  have aCY (x : K.space) : k x = k₀ x := by simp only [k, dif_pos x.property]
  have hk : Qe k K.space := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact k₀.continuous.congr (fun x => (aCY x).symm)
  let delta : (ℝ × E) →L[ℝ] P2 :=
    (ContinuousLinearMap.fst ℝ ℝ E).smulRight v
  let track (z : ℝ × E) : E := k₀.symm
    (k z.2 + (((delta z).1 : AddCircle p), ((delta z).2 : AddCircle p)))
  obtain ⟨J, hJ, hJs⟩ := gel K hK (show (0 : ℝ) < 1 by norm_num)
  have hkJ : Qe (fun z : ℝ × E => k z.2) J.space :=
    hk.comp continuous_snd.continuousOn (fun _ hz => (hJs.subset hz).2)
  have e2E : e5 e (fun z : ℝ × E => (h (k z.2) : X)) J.space := by
    have hcomp := hF.afH J hJ
      ((J.wY (ContinuousLinearMap.snd ℝ ℝ E).toContinuousAffineMap).afb hJ)
      (fun _ hz => (hJs.subset hz).2)
    apply hcomp.congr
    intro z hz
    change F z.2 = (h (k z.2) : X)
    rw [aCY ⟨z.2, (hJs.subset hz).2⟩]
    exact (aos ⟨z.2, (hJs.subset hz).2⟩).trans
      (congrArg Subtype.val (h.apply_symm_apply _)).symm
  have actL := M.actx lV H F hF aos h hvalue J hJ
    (fun z : ℝ × E => k z.2) hkJ e2E delta
    ((J.wY delta.toContinuousAffineMap).afb hJ)
  have actM : Qe track J.space :=
    continuous_subtype_val.comp_continuousOn (k₀.symm.continuous.comp_continuousOn
      (hkJ.add (((AddCircle.continuous_mk' p).comp delta.continuous.fst).continuousOn.prodMk
        ((AddCircle.continuous_mk' p).comp delta.continuous.snd).continuousOn)))
  have actN : fF track J.space := by
    have hFi : InjOn F K.space := by
      intro x hx y hy heq
      have hxy : H ⟨x, hx⟩ = H ⟨y, hy⟩ := Subtype.ext
        ((aos ⟨x, hx⟩).symm.trans (heq.trans (aos ⟨y, hy⟩)))
      exact congrArg Subtype.val (H.injective hxy)
    apply hF.a4T lV hFi J hJ actM
      (fun z _ => (k₀.symm _).property)
    apply actL.congr
    intro z _
    change (h _ : X) = F (k₀.symm _)
    rw [aos]
    exact (congrArg Subtype.val (H.apply_symm_apply _)).symm
  refine ⟨G, track, hGc, ejS, hG0, hJs ▸ actN, ?_, ?_⟩
  · intro t x
    change (k₀.symm (k x + _ ) : E) = _
    rw [aCY]
    rfl
  · intro t x
    exact H.apply_symm_apply _
end PoincareMT.aY.aqa
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "E" => ((ℝ × ℝ) × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem acs8
    {D X ι : Type*} [Qc D] [Qd ℝ D] [Qj D]
    [Qb X] {e : ι → Qa X V3} {S : Set X}
    (K : SimplicialComplex ℝ D) {g : D → X} {p q : D}
    (hpq : ({p, q} : Finset D) ∈ K.faces)
    (Q : Qa X E)
    (hQ : ∀ i, k7 ((e i).symm.trans Q) ((e i).symm.trans Q).source)
    (hS : ∀ y ∈ Q.source, y ∈ S ↔ (Q y).2 = 0)
    (hp : g p ∉ S) (hq : g q ∉ S)
    (k9 : ∀ t ∈ K.faces, ({p, q} : Finset D) ⊆ t →
      MapsTo g (convexHull ℝ (t : Set D)) Q.source ∧
      ∃ A : D →ᴬ[ℝ] E, EqOn (Q ∘ g) A (convexHull ℝ (t : Set D))) :
    (S ∩ (g '' convexHull ℝ ({p, q} : Set D))).Finite ∧
      apP e S K g {p, q} := by
  let L : E ≃L[ℝ] V3 := ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  let B := Q.transHomeomorph L.toHomeomorph
  let A : V3 →ᴬ[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).toContinuousAffineMap.comp
      L.symm.toContinuousAffineEquiv.toContinuousAffineMap
  have hB (i : ι) : (e i).symm.trans B ∈ jz V3 := by
    apply (amL _).mpr
    have h := (adV
      L.toContinuousAffineEquiv.toContinuousAffineMap isOpen_univ).comp (hQ i)
    simp only [OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.trans_source,
      preimage_univ, inter_univ] at h
    simp only [B,
      OpenPartialHomeomorph.transHomeomorph_eq_trans, OpenPartialHomeomorph.coe_trans,
      OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      preimage_univ, inter_univ, Function.comp_assoc]
    exact h.congr (fun _ _ => rfl)
  have ju (y : X) : A (B y) = (Q y).2 := by
    change (L.symm (L (Q y))).2 = (Q y).2
    rw [L.symm_apply_apply]
  have hSB (z : V3) (hz : z ∈ B.target) : B.symm z ∈ S ↔ A z = 0 := by
    have hh := hS (B.symm z) (B.map_target hz)
    rwa [← ju, B.right_inv hz] at hh
  have nfn : ∀ t ∈ K.faces, ({p, q} : Finset D) ⊆ t →
      MapsTo g (convexHull ℝ (t : Set D)) B.source ∧
      ∃ M : D →ᴬ[ℝ] V3, EqOn (B ∘ g) M (convexHull ℝ (t : Set D)) := by
    intro t ht hpt
    obtain ⟨hmap, D, hD⟩ := k9 t ht hpt
    refine ⟨hmap, L.toContinuousAffineEquiv.toContinuousAffineMap.comp D, ?_⟩
    intro x hx
    exact congrArg L (hD hx)
  let C := S ∩ (g '' convexHull ℝ ({p, q} : Set D))
  by_cases hC : C.Nonempty
  swap
  · have hempty : C = ∅ := Set.not_nonempty_iff_eq_empty.mp hC
    refine ⟨by change C.Finite; rw [hempty]; exact finite_empty, ?_⟩
    intro y hy
    have : y ∈ C := by simpa only [Finset.coe_pair] using hy
    simp only [hempty, mem_empty_iff_false] at this
  obtain ⟨y, hyS, x, hx, hxy⟩ := hC
  obtain ⟨hmap, M, hM⟩ := nfn {p, q} hpq (Subset.refl _)
  have hpH : p ∈ convexHull ℝ (({p, q} : Finset D) : Set D) := subset_convexHull ℝ _ (by simp)
  have hqH : q ∈ convexHull ℝ (({p, q} : Finset D) : Set D) := subset_convexHull ℝ _ (by simp)
  have hxH : x ∈ convexHull ℝ (({p, q} : Finset D) : Set D) := by simpa only [Finset.coe_pair] using hx
  have hpA : A (B (g p)) ≠ 0 := by
    rw [ju]
    exact fun hh => hp ((hS _ (hmap hpH)).mpr hh)
  have hqA : A (B (g q)) ≠ 0 := by
    rw [ju]
    exact fun hh => hq ((hS _ (hmap hqH)).mpr hh)
  have hxA : A (B (g x)) = 0 := by
    rw [ju]
    exact (hS _ (hmap hxH)).mp (hxy.symm ▸ hyS)
  have hzero : (0 : ℝ) ∈ segment ℝ (A (B (g p))) (A (B (g q))) := by
    have aPP : x ∈ segment ℝ p q := by simpa only [convexHull_pair] using hx
    have hm := mem_image_of_mem (A.toAffineMap.comp M.toAffineMap) aPP
    rw [image_segment] at hm
    change A (M x) ∈ segment ℝ (A (M p)) (A (M q)) at hm
    rw [← hM hxH, ← hM hpH, ← hM hqH] at hm
    exact hxA ▸ hm
  rw [segment_eq_uIcc, mem_uIcc] at hzero
  rcases hzero with h | h
  · exact rAj K hpq B hB A hSB
      (lt_of_le_of_ne h.1 hpA) (lt_of_le_of_ne h.2 hqA.symm) nfn
  · apply rAj K hpq B hB (-A)
      (fun z hz => (hSB z hz).trans (by simp)) ?_ ?_ nfn
    · change -A (B (g p)) < 0
      exact neg_neg_of_pos (lt_of_le_of_ne h.2 hpA.symm)
    · change 0 < -A (B (g q))
      exact neg_pos.mpr (lt_of_le_of_ne h.1 hqA)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aes.acs4
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {S T R : Set X} {y : X} {b : Bool}
    (C : aes e S T y b)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (F : X ≃ₜ X)
    (auc : ∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
      jz V3)
    (hT : F ⁻¹' T = T) (hR : F ⁻¹' R = R)
    (A : Set (ℝ × ℝ))
    (hC : ∀ z ∈ C.coordinates.source, C.chart.symm z ∈ R ↔ (C.coordinates z).1 ∈ A) :
    let D := C.nfj hcover F auc hT
    ∀ z ∈ D.coordinates.source, D.chart.symm z ∈ R ↔ (D.coordinates z).1 ∈ A := by
  intro D z hz
  change F (C.chart.symm z) ∈ R ↔ (C.coordinates z).1 ∈ A
  have hmem : F (C.chart.symm z) ∈ R ↔ C.chart.symm z ∈ R := by
    change C.chart.symm z ∈ F ⁻¹' R ↔ _
    rw [hR]
  exact hmem.trans (hC z hz)
theorem rAi
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {S T R : Set X}
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (F : X ≃ₜ X)
    (auc : ∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
      jz V3)
    (hT : F ⁻¹' T = T) (hR : F ⁻¹' R = R)
    {y : X}
    (lC :
      (y ∈ interior R ∧ Nonempty (aes e S T y false)) ∨
      ∃ C : aes e S T y true,
        ∀ z ∈ C.coordinates.source, C.chart.symm z ∈ R ↔ 0 ≤ (C.coordinates z).1.2) :
    (F y ∈ interior R ∧ Nonempty (aes e (F '' S) T (F y) false)) ∨
      ∃ C : aes e (F '' S) T (F y) true,
        ∀ z ∈ C.coordinates.source, C.chart.symm z ∈ R ↔ 0 ≤ (C.coordinates z).1.2 := by
  rcases lC with ⟨hyR, ⟨C⟩⟩ | ⟨C, hC⟩
  · refine Or.inl ⟨?_, ⟨C.nfj hcover F auc hT⟩⟩
    change y ∈ F ⁻¹' interior R
    rwa [F.preimage_interior, hR]
  · exact Or.inr ⟨C.nfj hcover F auc hT,
      C.acs4 hcover F auc hT hR {v | 0 ≤ v.2} hC⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem acr3
    {E X ι : Type*} [Qc E] [Qd ℝ E] [Qj E]
    [Qb X] [T2Space X]
    {e : ι → Qa X V3} {Z : Set X}
    (Source : SimplicialComplex ℝ (ℝ × ℝ)) (axH : Source.faces.Finite)
    {f : (ℝ × ℝ) → X} (hf : e5 e f Source.space)
    (hcover : ∀ y, ∃ i, y ∈ (e i).source)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K M : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hMK : M ≤ K)
    (g : E → X) (hgc : Qe g K.space) (hgi : InjOn g K.space)
    (ac6 : ∀ p ∈ K.vertices, ∃ B : Qa X V3,
      MapsTo g (K.jZ p).space B.source ∧
      (∀ i, (e i).symm.trans B ∈ jz V3) ∧
      (K.jZ p).n9 (B ∘ g))
    (hZ : IsClosed Z) (hmark : ∀ x ∈ K.space, g x ∈ Z ↔ x ∈ M.space)
    (geh : Disjoint (f '' Source.space ∩ Z) (g '' K.vertices))
    (eligible : Finset E → Prop)
    (fyJ : ∀ a ∈ M.faces, a.card = 2 → eligible a →
      (f '' Source.space ∩ (g '' convexHull ℝ (a : Set E))).Finite ∧
        apP e (f '' Source.space) K g a) :
    ∃ (F : X ≃ₜ X) (C : Set X),
      Qf C ∧ Disjoint C Z ∧ EqOn F id Cᶜ ∧
      (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      e5 e (F ∘ f) Source.space ∧
      Disjoint (F '' (f '' Source.space)) (g '' K.vertices) ∧
      ∀ a ∈ K.faces, a.card = 2 → eligible a →
        ((F '' (f '' Source.space)) ∩ (g '' convexHull ℝ (a : Set E))).Finite ∧
        apP e (F '' (f '' Source.space)) K g a := by
  classical
  have hV : (g '' K.vertices).Finite := by
    apply Set.Finite.image
    rw [K.vertices_eq]
    exact hK.biUnion (fun a _ => a.finite_toSet)
  obtain ⟨F₀, C₀, hC₀, mFn, mFo, gRi, gRj, hS₀, hV₀⟩ :=
    acr4 Source axH hf hcover he hZ hV.toFinset
      (by simpa using geh)
  have mFp : Disjoint (F₀ '' (f '' Source.space)) (g '' K.vertices) := by simpa using hV₀
  let P (T : Finset (Finset E)) : Prop :=
    ∃ (F : X ≃ₜ X) (C : Set X),
      Qf C ∧ Disjoint C Z ∧ EqOn F id Cᶜ ∧
      (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      e5 e (F ∘ f) Source.space ∧
      Disjoint (F '' (f '' Source.space)) (g '' K.vertices) ∧
      ∀ a ∈ T, ((F '' (f '' Source.space)) ∩ (g '' convexHull ℝ (a : Set E))).Finite ∧
        apP e (F '' (f '' Source.space)) K g a
  have arx (T : Finset (Finset E)) :
      (∀ a ∈ T, a ∈ K.faces ∧ a.card = 2 ∧ eligible a) → P T := by
    induction T using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨F₀, C₀, hC₀, mFn, mFo, gRi, gRj, hS₀, mFp, by simp⟩
    | @insert a T haT ih =>
      intro hT
      have haK := (hT a (Finset.mem_insert_self _ _)).1
      have hac := (hT a (Finset.mem_insert_self _ _)).2.1
      have hae := (hT a (Finset.mem_insert_self _ _)).2.2
      have hT' (b : Finset E) (hb : b ∈ T) : b ∈ K.faces ∧ b.card = 2 ∧ eligible b :=
        hT b (Finset.mem_insert_of_mem hb)
      obtain ⟨F, C, hC, hCZ, ayo, akw, auc, hfF, hFV, alO⟩ := ih hT'
      by_cases haM : a ∈ M.faces
      · have haZ : g '' convexHull ℝ (a : Set E) ⊆ Z := by
          rintro _ ⟨x, hx, rfl⟩
          exact (hmark x (K.convexHull_subset_space haK hx)).mpr
            (M.convexHull_subset_space haM hx)
        have fs4 : Disjoint C (g '' convexHull ℝ (a : Set E)) :=
          hCZ.mono_right haZ
        have hfix (x : X) (hx : x ∈ g '' convexHull ℝ (a : Set E)) : F x = x :=
          ayo (fun hc => disjoint_left.mp fs4 hc hx)
        have aap : F '' (f '' Source.space) ∩ g '' convexHull ℝ (a : Set E) =
            f '' Source.space ∩ g '' convexHull ℝ (a : Set E) := by
          ext x
          constructor
          · rintro ⟨⟨y, hy, hyx⟩, hxe⟩
            exact ⟨F.injective (hyx.trans (hfix x hxe).symm) ▸ hy, hxe⟩
          · rintro ⟨hx, hxe⟩
            exact ⟨⟨x, hx, hfix x hxe⟩, hxe⟩
        refine ⟨F, C, hC, hCZ, ayo, akw, auc, hfF, hFV, ?_⟩
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact ⟨aap.symm ▸ (fyJ b haM hac hae).1,
            (fyJ b haM hac hae).2.eBn F hC.isClosed fs4 ayo⟩
        · exact alO b hb
      · obtain ⟨p, q, hpq, bgS⟩ := Finset.card_eq_two.mp hac
        subst a
        have bhU : (F ∘ f) '' Source.space = F '' (f '' Source.space) :=
          (image_image F f Source.space).symm
        obtain ⟨G, D, hD, hDZ, hDV, hDE, anQ, anu, apS, hSG, hfinite,
            abp⟩ :=
          acr1 Source axH hfF
            hcover he K M hK hMK g hgc hgi ac6 hZ hmark
            (by rw [bhU]; exact hFV) p q hpq haK haM
        rw [bhU] at hfinite abp
        have himage : (F.trans G) '' (f '' Source.space) = G '' (F '' (f '' Source.space)) := by
          rw [image_image G F]
          rfl
        have hPL := b3b e hcover F G akw anu
        have hinv := b3b e hcover G.symm F.symm apS auc
        refine ⟨F.trans G, C ∪ D, hC.union hD,
          disjoint_union_left.mpr ⟨hCZ, hDZ⟩, ?_, hPL, hinv,
          hf.cwp Source axH (F.trans G) hcover hPL, ?_, ?_⟩
        · intro x hx
          change G (F x) = x
          rw [ayo (fun hc => hx (Or.inl hc))]
          exact anQ (fun hd => hx (Or.inr hd))
        · apply disjoint_left.mpr
          rintro x hx hxV
          obtain ⟨y, hy, hxy⟩ := himage.subset hx
          have hfix : G x = x := anQ (fun hd => disjoint_left.mp hDV hd hxV)
          have hyx : y = x := G.injective (hxy.trans hfix.symm)
          exact disjoint_left.mp hFV (hyx ▸ hy) hxV
        · intro b hb
          rw [himage]
          rcases Finset.mem_insert.mp hb with rfl | hb
          · simpa only [Finset.coe_pair, convexHull_pair] using And.intro hfinite abp
          · have hbne : b ≠ {p, q} := by
              intro h
              exact haT (h ▸ hb)
            have hDb := hDE b (hT' b hb).1 (hT' b hb).2.1 hbne
            have hfix (x : X) (hx : x ∈ g '' convexHull ℝ (b : Set E)) : G x = x :=
              anQ (fun hd => disjoint_left.mp hDb hd hx)
            have aap : (G '' (F '' (f '' Source.space))) ∩ (g '' convexHull ℝ (b : Set E)) =
                (F '' (f '' Source.space)) ∩ (g '' convexHull ℝ (b : Set E)) := by
              ext x
              constructor
              · rintro ⟨⟨y, hy, hxy⟩, hxb⟩
                have hyx : y = x := G.injective (hxy.trans (hfix x hxb).symm)
                exact ⟨hyx ▸ hy, hxb⟩
              · rintro ⟨hx, hxb⟩
                exact ⟨⟨x, hx, hfix x hxb⟩, hxb⟩
            refine ⟨aap.symm ▸ (alO b hb).1, ?_⟩
            exact (alO b hb).2.eBn G hD.isClosed hDb anQ
  let T := hK.toFinset.filter (fun a => a.card = 2 ∧ eligible a)
  have hT (a : Finset E) (ha : a ∈ T) : a ∈ K.faces ∧ a.card = 2 ∧ eligible a := by
    simpa only [T, Finset.mem_filter, Set.Finite.mem_toFinset] using ha
  obtain ⟨F, C, hC, hCZ, ayo, akw, auc, hsF, hFV, alO⟩ := arx T hT
  refine ⟨F, C, hC, hCZ, ayo, akw, auc, hsF, hFV, ?_⟩
  intro a ha hac hae
  exact alO a (by simp only [T, Finset.mem_filter, Set.Finite.mem_toFinset, ha, hac, hae,
    and_self])
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
theorem apP.acrr
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {S : Set X}
    (K : SimplicialComplex ℝ V2) (hK : K.faces.Finite)
    {g : V2 → X} (hgc : Qe g K.space) (hgi : InjOn g K.space)
    (hSV : Disjoint S (g '' K.vertices))
    {p q x : V2} (hpq : p ≠ q) (hs : ({p, q} : Finset V2) ∈ K.faces)
    (h : apP e S K g {p, q})
    (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ ({p, q} : Set V2)))
    (hxK : x ∈ interior K.space) (hgx : g x ∈ S)
    {N : Set X} (hN : IsOpen N) (hgxN : g x ∈ N) :
    ∃ (B : Qa X V3) (H : Qa V3 C3),
      (∀ i, (e i).symm.trans B ∈ jz V3) ∧
      g x ∈ B.source ∧ B (g x) ∈ H.source ∧
      H.source ⊆ B.target ∩ B.symm ⁻¹' N ∧ H (B (g x)) = 0 ∧
      k7 H H.source ∧
      k7 H.symm H.target ∧
      (∀ z ∈ H.source, B.symm z ∈ S ↔ (H z).2 = 0) ∧
      ∀ z ∈ H.source, B.symm z ∈ g '' K.space ↔ (H z).1.1 = 0 := by
  classical
  have hx' : x ∈ intrinsicInterior ℝ (convexHull ℝ (({p, q} : Finset V2) : Set V2)) := by
    simpa only [Finset.coe_pair] using hx
  obtain ⟨B, V, F, hB, hxB, hV, hxV, hVB, hF, hFS, hFL, hco⟩ :=
    h (g x) ⟨hgx, x, intrinsicInterior_subset hx', rfl⟩
  obtain ⟨hT, hTK, hxT, acrJ, q7, jU, W, hW, hxW, oL⟩ :=
    K.acrm hK hgc hgi hs hx' hxK B hco
  have hsp : p ∈ K.space := K.subset_space hs (by simp)
  have hsq : q ∈ K.space := K.subset_space hs (by simp)
  obtain ⟨hmap, D, hD⟩ := hco {p, q} hs (Finset.Subset.refl _)
  have cc5 : p ∈ convexHull ℝ (({p, q} : Finset V2) : Set V2) :=
    subset_convexHull ℝ _ (by simp)
  have nfd : q ∈ convexHull ℝ (({p, q} : Finset V2) : Set V2) :=
    subset_convexHull ℝ _ (by simp)
  have hDp : B (g p) = D p := hD cc5
  have hDq : B (g q) = D q := hD nfd
  have u6 : (B ∘ g) '' segment ℝ p q = segment ℝ (D p) (D q) := by
    calc
      _ = D.toAffineMap '' segment ℝ p q := image_congr (fun u hu => hD
        (by simpa only [Finset.coe_pair, convexHull_pair] using hu))
      _ = _ := image_segment ℝ D.toAffineMap p q
  have aar (z : V3) (hz : z ∈ B.target) :
      B.symm z ∈ g '' segment ℝ p q ↔ z ∈ segment ℝ (D p) (D q) := by
    rw [← u6]
    constructor
    · rintro ⟨u, hu, heq⟩
      exact ⟨u, hu, (congrArg B heq).trans (B.right_inv hz)⟩
    · rintro ⟨u, hu, heq⟩
      have huB : g u ∈ B.source := hmap (by
        simpa only [Finset.coe_pair, convexHull_pair] using hu)
      exact ⟨u, hu, (B.left_inv huB).symm.trans (congrArg B.symm heq)⟩
  have aPP : B (g x) ∈ segment ℝ (D p) (D q) :=
    (aar _ (B.map_source hxB)).mp (by
      rw [B.left_inv hxB]
      exact ⟨x, by simpa only [convexHull_pair] using intrinsicInterior_subset hx, rfl⟩)
  have hpne : D p ≠ B (g x) := by
    intro heq
    have hh : g p = g x := B.injOn (hmap cc5) hxB (hDp.trans heq)
    exact disjoint_left.mp hSV hgx ⟨p, K.ala hs (by simp), hh⟩
  have a7I : D q ≠ B (g x) := by
    intro heq
    have hh : g q = g x := B.injOn (hmap nfd) hxB (hDq.trans heq)
    exact disjoint_left.mp hSV hgx ⟨q, K.ala hs (by simp), hh⟩
  have gqc : D p ≠ D q := by
    intro heq
    exact hpq (hgi hsp hsq (B.injOn (hmap cc5) (hmap nfd)
      (hDp.trans (heq.trans hDq.symm))))
  have mJ (z : V3) (hz : z ∈ V) (hze : z ∈ segment ℝ (D p) (D q)) :
      (F.symm z).1 = 0 := by
    have hh := hFL (F.symm z) (by simpa only [F.apply_symm_apply] using hz)
    apply hh.mp
    simpa only [F.apply_symm_apply, Finset.coe_pair, convexHull_pair] using
      (aar z (hVB hz)).mpr hze
  have rP := iLU F hF hV hxV
    (mem_openSegment_of_ne_left_right hpne a7I aPP) gqc mJ
  let height : V3 →ᵃ[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ V2 ℝ).toContinuousAffineMap.toAffineMap.comp
      F.symm.toAffineEquiv.toAffineMap
  have hzero : height (B (g x)) = 0 := by
    change (F.symm (B (g x))).2 = 0
    rw [← hF, F.symm_apply_apply]
    rfl
  let O := V ∩ (B.target ∩ B.symm ⁻¹' (W ∩ N))
  have hO : IsOpen O := hV.inter (B.symm.isOpen_inter_preimage (hW.inter hN))
  have xQ : B (g x) ∈ O := by
    refine ⟨hxV, B.map_source hxB, ?_⟩
    change B.symm (B (g x)) ∈ W ∩ N
    rw [B.left_inv hxB]
    exact ⟨hxW, hgxN⟩
  have hsT : ({p, q} : Finset V2) ∈ (K.ags {p, q}).faces :=
    ⟨hs, by simpa using hs⟩
  obtain ⟨H, hxH, hHO, a92, apQ, aNc, awY, ju⟩ :=
    q7.acrt (K.ags {p, q}) hT jU hsT
      (by simp [hpq]) hx' hxT height hzero (by
        refine ⟨p, by simp, ?_⟩
        change (F.symm (B (g p))).2 ≠ 0
        rw [hDp]
        exact rP.1) hO xQ
  refine ⟨B, H, hB, hxB, hxH, fun z hz => ⟨(hHO hz).2.1, (hHO hz).2.2.2⟩,
    a92, apQ, aNc, ?_, ?_⟩
  · intro z hz
    have hh := hFS (F.symm z) (by simpa only [F.apply_symm_apply] using (hHO hz).1)
    have hh' : B.symm z ∈ S ↔ height z = 0 := by
      change B.symm z ∈ S ↔ (F.symm z).2 = 0
      simpa only [F.apply_symm_apply] using hh
    exact hh'.trans (by rw [ju z hz])
  · intro z hz
    rw [oL _ (hHO hz).2.2.1]
    have heq : B.symm z ∈ g '' (K.ags {p, q}).space ↔
        z ∈ (B ∘ g) '' (K.ags {p, q}).space := by
      constructor
      · rintro ⟨u, hu, heq⟩
        exact ⟨u, hu, (congrArg B heq).trans (B.right_inv (hHO hz).2.1)⟩
      · rintro ⟨u, hu, heq⟩
        exact ⟨u, hu, (B.left_inv (acrJ hu)).symm.trans (congrArg B.symm heq)⟩
    exact heq.trans (awY z hz)
end PoincareMT.aY
end
section
open Set Geometry wZ
namespace PoincareMT.aY.dO.Annuli.cFi
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Rect" => (I ×ˢ I : Set P2)
theorem aco8
    {X ι F₀ F₁ : Type*} [Qb X] [T2Space X]
    [Qc F₀] [Qd ℝ F₀] [FiniteDimensional ℝ F₀]
    [Qc F₁] [Qd ℝ F₁] [FiniteDimensional ℝ F₁]
    {e : ι → Qa X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {L d : ℝ} (hd : 0 < d) (oT : 4 * d < L)
    {g : P2 → X} {f₀ : F₀ → X} {f₁ : F₁ → X}
    {c₀ q₀ : Set F₀} {c₁ q₁ : Set F₁}
    (hg : e5 e g (m9 L d))
    (hgi : InjOn g (m9 L d))
    (hc₀ : c8 P2 c₀ q₀) (hc₁ : c8 P2 c₁ q₁)
    (hf₀ : e5 e f₀ c₀) (hf₁ : e5 e f₁ c₁)
    (hi₀ : InjOn f₀ c₀) (hi₁ : InjOn f₁ c₁)
    (cL5 : g '' frontier (_root_.dO.aeD L (-d)) = f₀ '' q₀)
    (c59 : g '' frontier (_root_.dO.aeD L d) = f₁ '' q₁)
    (aWG : (g '' m9 L d) ∩ (f₀ '' c₀) = f₀ '' q₀)
    (a4L : (g '' m9 L d) ∩ (f₁ '' c₁) = f₁ '' q₁)
    (hdis : Disjoint (f₀ '' c₀) (f₁ '' c₁)) :
    Nonempty (oG e
      ((g '' m9 L d) ∪ ((f₀ '' c₀) ∪ (f₁ '' c₁)))) := by
  obtain ⟨k,hk,hki,_,aMM,brK⟩ := aco9 he hd oT
    hg hgi hc₁ hf₁ hi₁ c59 (a4L.trans c59.symm)
  have o9 := _root_.dO.brN
    (show 2 * (-d) < L by linarith)
  have kS : (k '' _root_.dO.aeD L (-d)) ∩ (f₀ '' c₀) =
      k '' frontier (_root_.dO.aeD L (-d)) := by
    rw [aMM,union_inter_distrib_right,hdis.symm.inter_eq,empty_union,aWG,brK,cL5]
  have h := mKE he o9 hc₀ hk hf₀ hki hi₀
    (brK.trans cL5) kS
  rw [aMM] at h
  have aKF : ((f₁ '' c₁) ∪ (g '' m9 L d)) ∪ (f₀ '' c₀) =
      (g '' m9 L d) ∪ ((f₀ '' c₀) ∪ (f₁ '' c₁)) := by
    ext x
    simp only [mem_union]
    tauto
  exact aKF ▸ h
theorem acoI
    {X ι F₀ F₁ : Type*} [Qb X] [T2Space X]
    [Qc F₀] [Qd ℝ F₀] [FiniteDimensional ℝ F₀]
    [Qc F₁] [Qd ℝ F₁] [FiniteDimensional ℝ F₁]
    {e : ι → Qa X V3}
    (hcover : ∀ x : X, ∃ i, x ∈ (e i).source)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (f : Fin 8 → P2 → X) (hf : ∀ i, e5 e (f i) Rect)
    (hfi : ∀ i, InjOn (f i) Rect)
    (ajN : ∀ i j : Fin 8, i.val + 1 = j.val → ∀ t ∈ I, f i (1,t) = f j (0,t))
    (lZ : ∀ t ∈ I, f 7 (1,t) = f 0 (0,t))
    (kS : ∀ i j : Fin 8, i.val + 1 = j.val →
      (f i '' Rect) ∩ (f j '' Rect) = f i '' ({1} ×ˢ I))
    (j6 : (f 0 '' Rect) ∩ (f 7 '' Rect) = f 0 '' ({0} ×ˢ I))
    (acH : ∀ i j : Fin 8, i.val + 1 < j.val →
      ¬ (i = 0 ∧ j = 7) → Disjoint (f i '' Rect) (f j '' Rect))
    {f₀ : F₀ → X} {f₁ : F₁ → X} {c₀ q₀ : Set F₀} {c₁ q₁ : Set F₁}
    (hc₀ : c8 P2 c₀ q₀) (hc₁ : c8 P2 c₁ q₁)
    (hf₀ : e5 e f₀ c₀) (hf₁ : e5 e f₁ c₁)
    (hi₀ : InjOn f₀ c₀) (hi₁ : InjOn f₁ c₁)
    (cL5 : (⋃ i, f i '' (I ×ˢ {0})) = f₀ '' q₀)
    (c59 : (⋃ i, f i '' (I ×ˢ {1})) = f₁ '' q₁)
    (aWG : (⋃ i, f i '' Rect) ∩ (f₀ '' c₀) = f₀ '' q₀)
    (a4L : (⋃ i, f i '' Rect) ∩ (f₁ '' c₁) = f₁ '' q₁)
    (hdis : Disjoint (f₀ '' c₀) (f₁ '' c₁)) :
    Nonempty (oG e ((⋃ i, f i '' Rect) ∪ ((f₀ '' c₀) ∪ (f₁ '' c₁)))) := by
  obtain ⟨g,hg,hgi,ax9,_,hgr₀,hgr₁⟩ := ryy
    hcover lV f hf hfi ajN lZ kS j6 acH
  have hginj : InjOn g (m9 (2 : ℝ) (1 / 8)) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (hgi.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) hxy)
  have h := aco8 lV
    (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : 4 * (1 / 8 : ℝ) < 2)
    hg hginj hc₀ hc₁ hf₀ hf₁ hi₀ hi₁ (hgr₀.trans cL5) (hgr₁.trans c59)
    (by rw [ax9]; exact aWG) (by rw [ax9]; exact a4L) hdis
  simpa only [ax9] using h
end PoincareMT.aY.dO.Annuli.cFi
end
section
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aqN
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "Disk" => closedBall (0 : V2) 1
theorem ackR {B : Set V2}
    (hB : ball (0 : V2) 1 ⊆ B) (hBD : B ⊆ Disk) : IsPreconnected B := by
  apply (convex_ball (0 : V2) 1).isPreconnected.subset_closure hB
  simpa only [closure_ball (0 : V2) (by norm_num : (1 : ℝ) ≠ 0)] using hBD
theorem ackS
    {X ι κ : Type*} [Qb X]
    {e : ι → Qa X V3} {Q S : Set X} {j : V2 → X}
    (P : uY e Q j) {B : Set V2}
    (hB : ball (0 : V2) 1 ⊆ B) (hBD : B ⊆ Disk)
    (hbase : MapsTo j B S) (hSQ : S ∩ Q ⊆ j '' Disk)
    (E : κ → Qa X C3)
    (hcover : ∀ x ∈ S, ∃ i, x ∈ (E i).source)
    (hpair : ∀ i y, y ∈ (E i).source → (y ∈ S ↔ (E i y).2 = 0))
    (lV : ∀ i k (x : S), (x : X) ∈ (E i).source ∩ (E k).source →
      ∃ V : Set X, IsOpen V ∧ (x : X) ∈ V ∧
        EqOn (fun y => SignType.sign (E i y).2) (fun y => SignType.sign (E k y).2) V) :
    ∃ s : SignType, s ≠ 0 ∧ ∀ z : B,
      dib E (fun w : B × ℝ => P.map (w.1, w.2)) z s := by
  let F := fun w : B × ℝ => P.map (w.1, w.2)
  let U : Set (B × ℝ) := univ ×ˢ Ioo (-1 : ℝ) 1
  have hU : IsOpen U := isOpen_univ.prod isOpen_Ioo
  have hF : Qe F U := P.polyhedral.continuousOn.comp
    (continuous_subtype_val.comp continuous_fst |>.prodMk continuous_snd).continuousOn
    (fun z hz => ⟨hBD z.1.property, hz.2.1.le, hz.2.2.le⟩)
  have hzU (z : B) : (z, (0 : ℝ)) ∈ U := ⟨mem_univ _, by norm_num⟩
  have hzero : ∀ z ∈ U, F z ∈ S ↔ z.2 = 0 := by
    intro z hz
    have hzP : ((z.1 : V2), z.2) ∈ Disk ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨hBD z.1.property, hz.2.1.le, hz.2.2.le⟩
    constructor
    · intro hS
      obtain ⟨w, hw, hwz⟩ := hSQ ⟨hS, P.inside hzP⟩
      have heq : (w, (0 : ℝ)) = ((z.1 : V2), z.2) :=
        P.injective ⟨hw, by norm_num⟩ hzP ((P.central w hw).trans hwz)
      exact (congrArg Prod.snd heq).symm
    · intro hz0
      change P.map (z.1, z.2) ∈ S
      rw [hz0, P.central z.1 (hBD z.1.property)]
      exact hbase z.1.property
  obtain ⟨ν, hν, hn, acP⟩ :=
    rxx hU F hF hzU hzero E hcover hpair lV
  let : PreconnectedSpace B := isPreconnected_iff_preconnectedSpace.mp
    (ackR hB hBD)
  let z₀ : B := ⟨0, hB (by simp)⟩
  exact ⟨ν z₀, hn z₀, fun z => (hν.apply_eq_of_preconnectedSpace z z₀) ▸ acP z⟩
theorem ackT
    {X ι κ : Type*} [Qb X]
    {e : ι → Qa X V3} {Q R S : Set X} {j : V2 → X}
    (P : uY e Q j) (hQ : IsClosed Q) (hQR : Q ⊆ R)
    (himage : j '' Disk = S ∩ Q)
    (E : κ → Qa X C3)
    (hcover : ∀ x ∈ S \ frontier R, ∃ i, x ∈ (E i).source)
    (hpair : ∀ i y, y ∈ (E i).source → (y ∈ S \ frontier R ↔ (E i y).2 = 0))
    (lV : ∀ i k (x : (S \ frontier R : Set X)), (x : X) ∈ (E i).source ∩ (E k).source →
      ∃ V : Set X, IsOpen V ∧ (x : X) ∈ V ∧
        EqOn (fun y => SignType.sign (E i y).2) (fun y => SignType.sign (E k y).2) V) :
    ∃ s : SignType, s ≠ 0 ∧
      ∀ z : (Disk ∩ j ⁻¹' (frontier R)ᶜ : Set V2),
        dib E
          (fun w : (Disk ∩ j ⁻¹' (frontier R)ᶜ : Set V2) × ℝ => P.map (w.1, w.2)) z s := by
  let B := Disk ∩ j ⁻¹' (frontier R)ᶜ
  have hB : ball (0 : V2) 1 ⊆ B := by
    intro z hz
    have hzD : z ∈ Disk := ball_subset_closedBall hz
    have agO := P.central z hzD
    have hzQ : j z ∈ Q := agO ▸ P.inside ⟨hzD, by norm_num⟩
    have hzint : j z ∈ interior Q := by
      by_contra hn
      have cW : j z ∈ frontier Q := ⟨hQ.closure_eq.symm ▸ hzQ, hn⟩
      have bgg := (P.proper (z, 0) ⟨hzD, by norm_num⟩).mp (agO.symm ▸ cW)
      exact (ne_of_lt (mem_ball.mp hz)) (mem_sphere.mp bgg)
    exact ⟨hzD, fun cW => cW.2 (interior_mono hQR hzint)⟩
  apply ackS (S := S \ frontier R) (B := B)
    P hB inter_subset_left (E := E)
  · intro z hz
    exact ⟨(himage.subset (mem_image_of_mem j hz.1)).1, hz.2⟩
  · intro x hx
    exact himage.symm.subset ⟨hx.1.1, hx.2⟩
  · exact hcover
  · exact hpair
  · exact lV
end PoincareMT.aY.dO.Annuli.aqN
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
open Classical in
theorem j3.rwf
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R U : Set X}
    (he : j3 e R) (hR : Qf R) (aec : Qf (interior R)ᶜ)
    (hne : (interior R).Nonempty) (bzw : (interior (interior R)ᶜ).Nonempty)
    (hU : IsOpen U) (hBU : frontier R ⊆ U) :
    ∃ (s : Finset R) (L : SimplicialComplex ℝ (s → ℝ × V3))
      (HB : L.space ≃ₜ frontier R) (C : (s → ℝ × V3) × ℝ → X),
      L.faces.Finite ∧ e5 e C (L.space ×ˢ Icc (-1 : ℝ) 1) ∧
      Topology.IsEmbedding
        (fun z : (L.space ×ˢ Icc (-1 : ℝ) 1 : Set ((s → ℝ × V3) × ℝ)) => C z) ∧
      (∀ x : L.space, C ((x : s → ℝ × V3), 0) = HB x) ∧
      (∀ z : (L.space ×ˢ Icc (-1 : ℝ) 1 : Set ((s → ℝ × V3) × ℝ)),
        (C z ∈ frontier R ↔ (z : (s → ℝ × V3) × ℝ).2 = 0) ∧
        (C z ∈ R ↔ 0 ≤ (z : (s → ℝ × V3) × ℝ).2) ∧
        (C z ∈ (interior R)ᶜ ↔ (z : (s → ℝ × V3) × ℝ).2 ≤ 0)) ∧
      ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 / 2 ∧
        MapsTo C (L.space ×ˢ Icc (-delta) delta) U ∧
        ∀ eps : ℝ, 0 < eps → eps ≤ delta →
          IsOpen (C '' (L.space ×ˢ Ioo (-eps) eps)) := by
  have hboth := he.ab9I hR aec hne bzw hU hBU
  obtain ⟨s, L, HB, c, hL, hc, hci, hcR, hc0, hcf,
    aeY, aPB, ndo, hcU, hco⟩ := hboth R (Or.inl rfl)
  obtain ⟨t, K, HC, d, hK, hd, hdi, hdT, hd0, hdf,
    awi, bov, ndp, hdU, hdo⟩ := hboth (interior R)ᶜ (Or.inr rfl)
  obtain ⟨C, hC⟩ := acib he.cover he.compatible he.closed
    L hL K hK HB HC c d hc hd hci hdi hcR hdT hc0 hd0 hcf hdf
    aeY awi aPB bov ndo ndp hcU hdU hco hdo
  exact ⟨s, L, HB, C, hL, hC⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
theorem uY.f5G (P : uY e R j)
    (hR : IsClosed R) {ε : ℝ} (hε : ε ≤ 1)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹' (P.map '' (D ×ˢ Ioo (-ε) ε)))) :
    IsOpen ((Subtype.val : frontier R → X) ⁻¹' (P.map '' (Q ×ˢ Ioo (-ε) ε))) := by
  let v : frontier R → R := Set.inclusion hR.frontier_subset
  have hv : Qh v := continuous_subtype_val.subtype_mk _
  have heq : v ⁻¹' ((Subtype.val : R → X) ⁻¹' (P.map '' (D ×ˢ Ioo (-ε) ε))) =
      (Subtype.val : frontier R → X) ⁻¹' (P.map '' (Q ×ˢ Ioo (-ε) ε)) := by
    ext y
    constructor
    · rintro ⟨z, hz, hzy⟩
      have hzI : z.2 ∈ Icc (-1 : ℝ) 1 :=
        ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
      have hzQ : z.1 ∈ Q := (P.proper z ⟨hz.1, hzI⟩).mp (hzy.symm ▸ y.property)
      exact ⟨z, ⟨hzQ, hz.2⟩, hzy⟩
    · rintro ⟨z, hz, hzy⟩
      exact ⟨z, ⟨sphere_subset_closedBall hz.1, hz.2⟩, hzy⟩
  exact heq ▸ hopen.preimage hv
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
theorem uY.qLS (P : uY e R j)
    (fwO : IsOpen ((Subtype.val : R → X) ⁻¹'
      (P.map '' (D ×ˢ Ioo (-1 : ℝ) 1)))) {A : Set E}
    (hA : A ⊆ D ×ˢ Ioo (-1 : ℝ) 1)
    (mK0 : IsOpen ((Subtype.val : (D ×ˢ I : Set E) → E) ⁻¹' A)) :
    IsOpen ((Subtype.val : R → X) ⁻¹' (P.map '' A)) := by
  let f : (D ×ˢ I : Set E) → R := fun z => ⟨P.map z, P.inside z.property⟩
  have hf : Topology.IsEmbedding f :=
    P.embedding.isEmbedding.codRestrict R (fun z => P.inside z.property)
  let W := (Subtype.val : R → X) ⁻¹' (P.map '' (D ×ˢ Ioo (-1 : ℝ) 1))
  let V := (Subtype.val : (D ×ˢ I : Set E) → E) ⁻¹' A
  have hVW : f '' V ⊆ W := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨(z : E), hA hz, rfl⟩
  have b7D : W ⊆ range f := by
    rintro y ⟨z, hz, hzy⟩
    exact ⟨⟨z, hz.1, Ioo_subset_Icc_self hz.2⟩, Subtype.ext hzy⟩
  have hopen := hf.isInducing.df1 mK0 fwO hVW b7D
  have heq : f '' V = (Subtype.val : R → X) ⁻¹' (P.map '' A) := by
    ext y
    constructor
    · rintro ⟨z, hz, hzy⟩
      exact ⟨(z : E), hz, congrArg (Subtype.val : R → X) hzy⟩
    · rintro ⟨z, hz, hzy⟩
      have cd4 := hA hz
      exact ⟨⟨z, cd4.1, Ioo_subset_Icc_self cd4.2⟩, hz, Subtype.ext hzy⟩
  exact heq ▸ hopen
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
theorem uY.mKK (P : uY e R j)
    {δ : ℝ} (hδ : 0 < δ) (aqC : δ ≤ 1) :
    ∃ Q : uY e R j, ∀ x : V2 × ℝ, Q.map x = P.map (x.1, δ * x.2) := by
  let r : (V2 × ℝ) →ᴬ[ℝ] (V2 × ℝ) :=
    (ContinuousLinearMap.fst ℝ V2 ℝ).toContinuousAffineMap.prod
      (δ • (ContinuousLinearMap.snd ℝ V2 ℝ).toContinuousAffineMap)
  have aLk : MapsTo r (D ×ˢ I) (D ×ˢ I) := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    change -1 ≤ δ * x.2 ∧ δ * x.2 ≤ 1
    have hlo := mul_le_mul_of_nonneg_left hx.2.1 hδ.le
    have hhi := mul_le_mul_of_nonneg_left hx.2.2 hδ.le
    constructor <;> nlinarith
  have hri : Function.Injective r := by
    intro x y hxy
    have fO := congrArg (fun z : V2 × ℝ => z.1) hxy
    have kJ := congrArg (fun z : V2 × ℝ => z.2) hxy
    exact Prod.ext fO (mul_left_cancel₀ hδ.ne' kJ)
  have hball := (arl (ι := Fin 2)).prod
    (aa2 (show (-1 : ℝ) < 1 by norm_num))
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hball
  have hr : fF r K.space :=
    ⟨K, hK, rfl, K.wY r⟩
  let f : V2 × ℝ → X := P.map ∘ r
  have hf : e5 e f (D ×ˢ I) := by
    have h := P.polyhedral.afH K hK hr
      (fun x hx => aLk (hKs.subset hx))
    exact hKs ▸ h
  have hfi : InjOn f (D ×ˢ I) := fun x hx y hy hxy =>
    hri (P.injective (aLk hx) (aLk hy) hxy)
  let : CompactSpace (D ×ˢ I : Set (V2 × ℝ)) :=
    isCompact_iff_compactSpace.mp ((isCompact_closedBall (0 : V2) 1).prod isCompact_Icc)
  let Q : uY e R j := {
    map := f
    polyhedral := hf
    injective := hfi
    embedding := hf.continuousOn.domRestrict.isClosedEmbedding
      (fun x y hxy => Subtype.ext (hfi x.property y.property hxy))
    inside := P.inside.comp aLk
    central := by
      intro z hz
      change P.map (z, δ * 0) = j z
      rw [mul_zero]
      exact P.central z hz
    proper := fun x hx => P.proper (r x) (aLk hx) }
  exact ⟨Q, fun _ => rfl⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
namespace uY
def slice (P : uY e R j) (t : ℝ) : V2 → X := fun z => P.map (z, t)
theorem gSy (P : uY e R j) {t : ℝ} (ht : t ∈ I) :
    e5 e (P.slice t) D := by
  let a : V2 →ᴬ[ℝ] E :=
    (ContinuousAffineMap.id ℝ V2).prod (ContinuousAffineMap.const ℝ V2 t)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKD, _⟩, _⟩, _⟩ :=
    arl (ι := Fin 2)
  have ha : fF a K.space :=
    ⟨K, hK, rfl, K.wY a⟩
  have h := P.polyhedral.afH K hK ha
    (fun z hz => show a z ∈ D ×ˢ I from ⟨hKD.subset hz, ht⟩)
  exact hKD ▸ h
theorem ke2 (P : uY e R j) {t : ℝ} (ht : t ∈ I) :
    Topology.IsEmbedding (fun z : D => P.slice t z) := by
  have hinc : Topology.IsEmbedding (fun z : D => ((z : V2), t)) :=
    (isEmbedding_prodMkLeft t).comp Topology.IsEmbedding.subtypeVal
  have hsource := hinc.codRestrict (D ×ˢ I) (fun z => ⟨z.property, ht⟩)
  exact P.embedding.isEmbedding.comp hsource
theorem ke4 (P : uY e R j) {t : ℝ} (ht : t ∈ I) :
    MapsTo (P.slice t) D R := fun _ hz => P.inside ⟨hz, ht⟩
theorem ke3 (P : uY e R j) {t : ℝ} (ht : t ∈ I) (z : D) :
    P.slice t z ∈ frontier R ↔ (z : V2) ∈ Q := P.proper _ ⟨z.property, ht⟩
theorem d6S (P : uY e R j) (t : ℝ) :
    P.slice t '' D = P.map '' (D ×ˢ ({t} : Set ℝ)) := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨(z, t), ⟨hz, rfl⟩, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    have ht : z.2 = t := hz.2
    refine ⟨z.1, hz.1, ?_⟩
    change P.map (z.1, t) = P.map z
    rw [← ht]
theorem achK (P : uY e R j)
    {t u : ℝ} (ht : t ∈ I) (hu : u ∈ I) (htu : t ≠ u) :
    Disjoint (P.slice t '' D) (P.slice u '' D) := by
  apply disjoint_left.mpr
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
  have heq := P.injective (show (w, u) ∈ D ×ˢ I from ⟨hw, hu⟩)
    (show (z, t) ∈ D ×ˢ I from ⟨hz, ht⟩) hwz
  exact htu (congrArg (fun x : E => x.2) heq).symm
end uY
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
theorem uY.ab1C (P : uY e R j)
    {W : Set R} (hW : IsOpen W)
    (hcenter : ∀ z : D,
      (⟨P.map ((z : V2), 0), P.inside ⟨z.property, by norm_num⟩⟩ : R) ∈ W)
    (cCD : (Subtype.val : R → X) '' W ⊆ P.map '' (D ×ˢ I)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      MapsTo P.map (D ×ˢ Icc (-δ) δ) ((Subtype.val : R → X) '' W) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ δ →
        IsOpen ((Subtype.val : R → X) ⁻¹' (P.map '' (D ×ˢ Ioo (-ε) ε))) := by
  let f : D × I → R := fun z =>
    ⟨P.map ((z.1 : V2), (z.2 : ℝ)), P.inside ⟨z.1.property, z.2.property⟩⟩
  have hf : Qh f := by
    apply Continuous.subtype_mk
    exact P.polyhedral.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
      (fun z => ⟨z.1.property, z.2.property⟩)
  have hemb : Topology.IsEmbedding f :=
    (P.embedding.isEmbedding.comp (Homeomorph.Set.prod D I).symm.isEmbedding).codRestrict
      R (fun z => P.inside ⟨z.1.property, z.2.property⟩)
  have b7D : W ⊆ range f := by
    intro y hy
    obtain ⟨z, hz, hzy⟩ := cCD ⟨y, hy, rfl⟩
    exact ⟨(⟨z.1, hz.1⟩, ⟨z.2, hz.2⟩), Subtype.ext hzy⟩
  let : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : V2) 1)
  obtain ⟨δ, hδ, aqC, aa9⟩ := hf.ciJ hW hcenter
  refine ⟨δ, hδ, aqC, ?_, ?_⟩
  · intro z hz
    have htI : z.2 ∈ I := ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
    exact ⟨f (⟨z.1, hz.1⟩, ⟨z.2, htI⟩),
      aa9 ⟨z.1, hz.1⟩ ⟨z.2, htI⟩ (abs_le.mpr hz.2), rfl⟩
  · intro ε hε hεδ
    let S : Set (D × I) := {z | (z.2 : ℝ) ∈ Ioo (-ε) ε}
    have hS : IsOpen S := isOpen_Ioo.preimage
      (continuous_subtype_val.comp continuous_snd)
    have hSW : f '' S ⊆ W := by
      rintro _ ⟨z, hz, rfl⟩
      apply aa9 z.1 z.2
      exact abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hopen := hemb.isInducing.df1 hS hW hSW b7D
    have heq : f '' S = (Subtype.val : R → X) ⁻¹'
        (P.map '' (D ×ˢ Ioo (-ε) ε)) := by
      ext y
      constructor
      · rintro ⟨z, hz, hzy⟩
        exact ⟨((z.1 : V2), (z.2 : ℝ)), ⟨z.1.property, hz⟩,
          congrArg (Subtype.val : R → X) hzy⟩
      · rintro ⟨z, hz, hzy⟩
        have htI : z.2 ∈ I := ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
        exact ⟨(⟨z.1, hz.1⟩, ⟨z.2, htI⟩), hz.2, Subtype.ext hzy⟩
    exact heq ▸ hopen
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
theorem ab2S
    {E : Type*} [Qb E]
    (phi : C(H0, H0)) (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    (K : Bool → Set E) (theta : Bool → C0)
    (H : ∀ side, K side ≃ₜ (rG phi ⁻¹' {theta side} : Set X0))
    (c : Bool → E × ℝ → X0)
    (hzero : ∀ side, ∀ x : K side, c side (x, 0) = H side x)
    {R : Set X0} (cW : frontier R = rG phi ⁻¹' {theta false, theta true}) :
    (∀ side, (K side).Nonempty) ∧
      (∀ side, c side '' (K side ×ˢ ({0} : Set ℝ)) = rG phi ⁻¹' {theta side}) ∧
      (c false '' (K false ×ˢ ({0} : Set ℝ))) ∪
        (c true '' (K true ×ˢ ({0} : Set ℝ))) = frontier R := by
  have hnonempty (side : Bool) : (K side).Nonempty := by
    obtain ⟨x, hx⟩ := d0o phi F (theta side)
    let y := (H side).symm ⟨x, hx⟩
    exact ⟨y, y.property⟩
  have himage (side : Bool) : c side '' (K side ×ˢ ({0} : Set ℝ)) =
      rG phi ⁻¹' {theta side} := by
    ext y
    constructor
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      have ht0 : t = 0 := ht
      rw [ht0, hzero side ⟨x, hx⟩]
      exact (H side ⟨x, hx⟩).property
    · intro hy
      obtain ⟨x, hx⟩ := (H side).surjective ⟨y, hy⟩
      exact ⟨(x, 0), ⟨x.property, rfl⟩,
        (hzero side x).trans (congrArg Subtype.val hx)⟩
  refine ⟨hnonempty, himage, ?_⟩
  rw [himage false, himage true, cW]
  ext x
  simp only [mem_union, mem_preimage, mem_insert_iff, mem_singleton_iff]
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.aoJ
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  (T : aoJ e R j)
theorem rET : frontier R ⊆ T.neighborhood :=
  frontier_subset_closure.trans (closure_minimal
    (T.cWG.trans interior_subset) T.rql.isClosed)
theorem c50 {x : T.index → ℝ × V3}
    (hx : x ∈ T.ambient.space) :
    (T.inverse x : X) ∈ frontier R ↔ x ∈ (T.marked 1).space := by
  rw [T.bh4]
  exact bUK T.model T.graph T.inverse T.dFC T.inverse_eq
    T.rET ⟨x, hx⟩
end PoincareMT.aY.aoJ
end
section
open Set Geometry
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.ash
variable {E : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [Qj E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]
  [Fintype K.aaB.faces]
structure aQc
    (e : Edge K.lJ.toPreAbstractSimplicialComplex) where
  ends : Fin 2 → K.vertices
  dIx : ends 0 ≠ ends 1
  bEn : e.val = {ends 0, ends 1}
  coface : Fin 2 → Triangle K
  e5z : coface 0 ≠ coface 1
  cdA : ∀ i, e.val.map (Function.Embedding.subtype _) ⊆ (coface i).val
  outer : Fin 2 → Set E
  piece : Fin 2 → Set E
  i2e : ∀ i, c8 ℝ (outer i)
    {aK5 K e (ends 0), aK5 K e (ends 1)}
  nh2 : outer 0 ∪ outer 1 = cdD K e
  gUh : outer 0 ∩ outer 1 =
    {aK5 K e (ends 0), aK5 K e (ends 1)}
  disk : ∀ i, c8 (ℝ × ℝ) (piece i)
    (outer i ∪ buD K e (ends 0) (ends 1))
  dQt : piece 0 ∪ piece 1 = cNa K e
  gZI : piece 0 ∩ piece 1 = buD K e (ends 0) (ends 1)
  nh3 : ∀ i, piece i ∩ cdD K e = outer i
  nii : ∀ i, bVo K e (coface i).val ⊆ outer i
theorem acC7
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (abz : ∀ p ∈ K.vertices, IsConnected (K.aaQ {p}).space)
    (e : Edge K.lJ.toPreAbstractSimplicialComplex) :
    Nonempty (aQc K e) := by
  have hbound : ∀ s ∈ K.faces, s.card ≤ 3 := by
    intro s hs
    obtain ⟨t, _, hst, hc⟩ := hpure s hs
    exact (Finset.card_le_card hst).trans_eq hc
  obtain ⟨a, b, t, u, hab, heq, htu, ht, hu, _⟩ :=
    acCt K hbound k9 e
  obtain ⟨U, V, d₀, d₁, hU, hV, hUV, gbo, hd₀, hd₁,
      oL, agh, de6, dsg, hTU, hWV⟩ :=
    acDt K hpure k9 abz e hab heq
      ht.1 hu.1 ht.2.1 hu.2.1 htu ht.2.2 hu.2.2
  refine ⟨{
    ends := ![a, b]
    dIx := hab
    bEn := heq
    coface := ![⟨t, ht.1, ht.2.1⟩, ⟨u, hu.1, hu.2.1⟩]
    e5z := fun h ↦ htu (congrArg Subtype.val h)
    cdA := ?_
    outer := ![U, V]
    piece := ![d₀, d₁]
    i2e := ?_
    nh2 := hUV
    gUh := gbo
    disk := ?_
    dQt := oL
    gZI := agh
    nh3 := ?_
    nii := ?_ }⟩
  · intro i; fin_cases i
    · exact ht.2.2
    · exact hu.2.2
  · intro i; fin_cases i
    · exact hU
    · exact hV
  · intro i; fin_cases i
    · exact hd₀
    · change c8 (ℝ × ℝ) d₁ (V ∪ buD K e a b)
      simpa only [union_comm] using hd₁
  · intro i; fin_cases i
    · exact de6
    · exact dsg
  · intro i; fin_cases i
    · exact hTU
    · exact hWV
variable {K} {e : Edge K.lJ.toPreAbstractSimplicialComplex}
noncomputable def aQc.aJb (B : aQc K e)
    (i : Fin 2) : Set E := bVo K e (B.coface i).val
noncomputable def aQc.rim (B : aQc K e)
    (i : Fin 2) : Set E := B.outer i ∪ buD K e (B.ends 0) (B.ends 1)
noncomputable def aQc.gZK (B : aQc K e)
    (i : Fin 2) : E := dio K e (B.ends 0) (B.coface i).val
noncomputable def aQc.gZL (B : aQc K e)
    (i : Fin 2) : E := dio K e (B.ends 1) (B.coface i).val
theorem aQc.rC2 (B : aQc K e)
    (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (i : Fin 2) : c8 ℝ (B.aJb i) {B.gZK i, B.gZL i} :=
  ngZ K hbound k9 e B.dIx B.bEn
    (B.coface i).property.1 (B.coface i).property.2 (B.cdA i)
theorem aQc.rDq (B : aQc K e)
    (i : Fin 2) : B.aJb i ⊆ B.rim i :=
  (B.nii i).trans subset_union_left
theorem aQc.gZB (B : aQc K e)
    (i : Fin 2) : B.aJb i ⊆ B.piece i :=
  (B.rDq i).trans (B.disk i).1
theorem aQc.d0O (B : aQc K e)
    (i : Fin 2) : B.piece i ⊆ cNa K e := by
  fin_cases i
  · exact subset_union_left.trans B.dQt.subset
  · exact subset_union_right.trans B.dQt.subset
theorem aQc.rEJ (B : aQc K e) :
    Disjoint (B.aJb 0) (B.aJb 1) :=
  acCs K e (B.coface 0).property.1 (B.coface 1).property.1
    (B.coface 0).property.2 (B.coface 1).property.2
    (fun h ↦ B.e5z (Subtype.ext h))
theorem aQc.acC5 (B : aQc K e) :
    Pairwise (fun i j ↦ Disjoint (B.aJb i) (B.aJb j)) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact B.rEJ
  · exact B.rEJ.symm
  · exact (hij rfl).elim
theorem aQc.acC9 (B : aQc K e)
    (hbound : ∀ s ∈ K.faces, s.card ≤ 3) (i : Fin 2) :
    B.gZK i ≠ B.gZL i := by
  have fO := (i3g K hbound e (B.ends 0)
    (by simp [B.bEn]) (B.coface i).property.1 (B.coface i).property.2
    (B.cdA i)).symm.subset (mem_singleton _)
  have kJ := (i3g K hbound e (B.ends 1)
    (by simp [B.bEn]) (B.coface i).property.1 (B.coface i).property.2
    (B.cdA i)).symm.subset (mem_singleton _)
  intro h
  change dio K e (B.ends 0) (B.coface i).val =
    dio K e (B.ends 1) (B.coface i).val at h
  exact Set.disjoint_left.mp (ngW K e e (B.ends 0) (B.ends 1)
    (Or.inr B.dIx)) fO.1 (h.symm ▸ kJ.1)
theorem aQc.rEK (B : aQc K e)
    (hbound : ∀ s ∈ K.faces, s.card ≤ 3) (i : Fin 2) :
    Disjoint (B.aJb i)
      {aK5 K e (B.ends 0), aK5 K e (B.ends 1)} := by
  apply Set.disjoint_left.mpr
  rintro x hx (rfl | hx')
  · exact gZH K hbound e (B.ends 0)
      (by simp [B.bEn]) (B.coface i).property.1 (B.coface i).property.2
      (B.cdA i) hx
  · have hx'' : x = aK5 K e (B.ends 1) := hx'
    rw [hx''] at hx
    exact gZH K hbound e (B.ends 1)
      (by simp [B.bEn]) (B.coface i).property.1 (B.coface i).property.2
      (B.cdA i) hx
theorem aQc.rEL
    (B : aQc K e) (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
    {i j : Fin 2} (hij : i ≠ j) : Disjoint (B.piece i) (B.aJb j) := by
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  have rEM := B.nii j hxj
  have lW : x ∈ cdD K e :=
    ks8 K e (B.coface j).property.1
      (B.coface j).property.2 hxj
  have rEN := (B.nh3 i).subset ⟨hxi, lW⟩
  have hmarks : x ∈ ({aK5 K e (B.ends 0),
      aK5 K e (B.ends 1)} : Set E) := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact B.gUh.subset ⟨rEN, rEM⟩
    · exact B.gUh.subset ⟨rEM, rEN⟩
    · exact (hij rfl).elim
  exact Set.disjoint_left.mp (B.rEK hbound j) hxj hmarks
theorem aQc.acFN
    (B : aQc K e) (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
    (i : Fin 2) : B.piece i ∩ (B.aJb 0 ∪ B.aJb 1) = B.aJb i := by
  apply Subset.antisymm
  · rintro x ⟨hx, hxa | hxb⟩
    · by_cases hi : i = 0
      · simpa only [hi] using hxa
      · exact (Set.disjoint_left.mp (B.rEL hbound hi) hx hxa).elim
    · by_cases hi : i = 1
      · simpa only [hi] using hxb
      · exact (Set.disjoint_left.mp (B.rEL hbound hi) hx hxb).elim
  · intro x hx
    refine ⟨B.gZB i hx, ?_⟩
    fin_cases i
    · exact Or.inl hx
    · exact Or.inr hx
theorem aQc.i3b
    (B : aQc K e) (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
    (i : Fin 2) :
    Disjoint (buD K e (B.ends 0) (B.ends 1)) (B.aJb i) := by
  apply Set.disjoint_left.mpr
  intro x hx ha
  have lW := ks8 K e (B.coface i).property.1
    (B.coface i).property.2 ha
  have hmark := (rD8 K e B.bEn).subset ⟨hx, lW⟩
  exact Set.disjoint_left.mp (B.rEK hbound i) ha hmark
variable (K) [Fintype K.vertices]
theorem aQc.rEf
    (P : SimpleGraph K.vertices)
    (D : SimpleGraph (PreAbstractSimplicialComplex.afK.Triangle
      K.lJ.toPreAbstractSimplicialComplex))
    (hD : D ≤ ayq K.lJ.toPreAbstractSimplicialComplex P)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (s : (ayq K.lJ.toPreAbstractSimplicialComplex P).edgeSet)
    (hs : s.val ∉ D.edgeSet)
    (B : aQc K (aGU K P k9 s)) (i : Fin 2) :
    B.aJb i ⊆
      K.aaB.bez (b3T K P D hD k9) :=
  rDo K P D hD k9 s hs
    (B.coface i) (B.cdA i)
theorem aQc.kta
    (P : SimpleGraph K.vertices)
    (D : SimpleGraph (PreAbstractSimplicialComplex.afK.Triangle
      K.lJ.toPreAbstractSimplicialComplex))
    (hD : D ≤ ayq K.lJ.toPreAbstractSimplicialComplex P)
    (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (s : (ayq K.lJ.toPreAbstractSimplicialComplex P).edgeSet)
    (hs : s.val ∉ D.edgeSet)
    (B : aQc K (aGU K P k9 s)) (i : Fin 2) :
    B.piece i ∩
        K.aaB.aH1 (b3T K P D hD k9) =
      B.aJb i := by
  have sW := rD6 K P D hD k9 s hs
    (B.coface 0) (B.coface 1) B.e5z (B.cdA 0) (B.cdA 1)
  calc
    _ = B.piece i ∩ (cNa K (aGU K P k9 s) ∩
        K.aaB.aH1 (b3T K P D hD k9)) := by
      ext x
      exact ⟨fun hx ↦ ⟨hx.1, B.d0O i hx.1, hx.2⟩,
        fun hx ↦ ⟨hx.1, hx.2.2⟩⟩
    _ = B.aJb i := by
      rw [sW]
      exact B.acFN hbound i
end PoincareMT.aY.ash
end
section
open Set Geometry Classical
namespace PoincareMT.aY.ash
variable {E F : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [Qc F] [Qd ℝ F]
  [FiniteDimensional ℝ F]
  {d q : Set E} {marks : Fin 4 → E}
namespace cjz
variable (C : cjz d q marks)
theorem rDA (i : Fin 4) : C.ab0 i ⊆ d := by
  intro x hx
  apply C.ab0_cover.subset
  fin_cases i
  · exact Or.inl (Or.inl hx)
  · exact Or.inl (Or.inr hx)
  · exact Or.inr (Or.inl hx)
  · exact Or.inr (Or.inr hx)
theorem rDB (i : Fin 4) : C.rim i ⊆ q :=
  (C.ab0_rim i).symm.subset.trans inter_subset_right
theorem nhE (i : Fin 4) : C.center ∈ C.aHE i :=
  (C.geL i).1 (Or.inl rfl)
theorem nhF (i : Fin 4) : C.aHE i ⊆ C.ab0 i :=
  (subset_union_left.trans subset_union_right).trans (C.ab0_ball i).1
theorem nhG (i : Fin 4) : C.center ∈ C.ab0 i :=
  C.nhF i (C.nhE i)
theorem nhH (i : Fin 4) :
    C.aHE i = C.ab0 (i + 3) ∩ C.ab0 i := by
  have hi : i + 3 + 1 = i := by fin_cases i <;> decide
  simpa only [hi] using (C.ab0_inter_next (i + 3)).symm
theorem acDA (i j : Fin 4) {x : E}
    (hx : x ∈ C.aHE i) (hxc : x ≠ C.center) :
    x ∈ C.ab0 j ↔ j = i ∨ j = i + 3 := by
  have hpair := (C.nhH i).subset hx
  constructor
  · intro hxj
    by_contra hne
    have hj : j = i + 1 ∨ j = i + 2 := by
      fin_cases i <;> fin_cases j <;> simp_all
    rcases hj with rfl | rfl
    · have hi : i + 3 + 2 = i + 1 := by fin_cases i <;> decide
      have hc := (C.ab0_inter_opposite (i + 3)).subset ⟨hpair.1, hi.symm ▸ hxj⟩
      exact hxc hc
    · exact hxc ((C.ab0_inter_opposite i).subset ⟨hpair.2, hxj⟩)
  · rintro (rfl | rfl)
    · exact hpair.2
    · exact hpair.1
theorem acDB (i j : Fin 4) (hij : i ≠ j) :
    C.ab0 i ∩ C.ab0 j ⊆ ⋃ k, C.aHE k := by
  rintro x ⟨hxi, hxj⟩
  have hj : j = i + 1 ∨ j = i + 2 ∨ j = i + 3 := by
    fin_cases i <;> fin_cases j <;> simp_all
  rcases hj with rfl | rfl | rfl
  · exact mem_iUnion.mpr ⟨i + 1, (C.ab0_inter_next i).subset ⟨hxi, hxj⟩⟩
  · have hxc : x = C.center := (C.ab0_inter_opposite i).subset ⟨hxi, hxj⟩
    exact mem_iUnion.mpr ⟨0, hxc.symm ▸ C.nhE 0⟩
  · exact mem_iUnion.mpr ⟨i, (C.nhH i).symm.subset ⟨hxj, hxi⟩⟩
theorem acDC {x : E} (hx : x ∈ d)
    (hsp : x ∉ ⋃ k, C.aHE k) : ∃! i, x ∈ C.ab0 i := by
  have hex : ∃ i, x ∈ C.ab0 i := by
    rcases C.ab0_cover.symm.subset hx with (h | h) | (h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hji
  exact hsp (C.acDB j i hji ⟨hj, hi⟩)
section imQ
variable (g : Fin 4 → E → F) (k : Fin 4 → (E × F) → ℝ) (s : Set (E × F))
theorem acDD {x : E} (hx : x ∉ d) :
    cFl g k s C.ab0 ∩
      (fun p : (E × F) × (Fin 4 → ℝ) ↦ p.1.1) ⁻¹' {x} =
      aWP '' (s ∩ Prod.fst ⁻¹' {x}) := by
  rw [rDC]
  have hi : ∀ i, x ∉ C.ab0 i := fun i h ↦ hx (C.rDA i h)
  simp only [if_neg (hi _), iUnion_empty, union_empty]
theorem nhJ
    (hz : ∀ i x, x ∈ C.ab0 i →
      (k i (aBN (g i) x) = 0 ↔ x ∈ C.rim i))
    (hbase : Prod.fst '' s ∩ d ⊆ q)
    (o8 : s ∩ Prod.fst ⁻¹' q = ⋃ i, aBN (g i) '' C.rim i)
    {x : E} (hx : x ∈ d) :
    cFl g k s C.ab0 ∩
      (fun p : (E × F) × (Fin 4 → ℝ) ↦ p.1.1) ⁻¹' {x} =
      ⋃ i, if x ∈ C.ab0 i then {cjA g k i x} else ∅ := by
  rw [rDC]
  apply union_eq_right.mpr
  rintro p ⟨y, ⟨hy, hyx⟩, rfl⟩
  have hyx' : y.1 = x := hyx
  have hxq := hbase ⟨⟨y, hy, hyx'⟩, hx⟩
  have rDD : y ∈ s ∩ Prod.fst ⁻¹' q :=
    ⟨hy, show y.1 ∈ q from hyx'.symm ▸ hxq⟩
  rw [o8] at rDD
  obtain ⟨i, v, hv, hvy⟩ := mem_iUnion.mp rDD
  have hvx : v = x := (congrArg Prod.fst hvy).trans hyx'
  subst v
  have hxi : x ∈ C.ab0 i := (C.ab0_rim i).symm.subset hv |>.1
  have heq : cjA g k i x = aWP y :=
    (dKw k i _ _).mpr ⟨hvy, (hz i x hxi).mpr hv⟩
  exact mem_iUnion.mpr ⟨i, by rw [if_pos hxi]; exact heq.symm⟩
theorem acDE
    (hz : ∀ i x, x ∈ C.ab0 i →
      (k i (aBN (g i) x) = 0 ↔ x ∈ C.rim i))
    (hdis : Pairwise (fun i j ↦ Disjoint (aBN (g i) '' C.rim i)
      (aBN (g j) '' C.rim j)))
    {i j : Fin 4} (hij : i ≠ j) {x : E}
    (hi : x ∈ C.ab0 i) (hj : x ∈ C.ab0 j) :
    cjA g k i x ≠ cjA g k j x := by
  intro heq
  obtain ⟨heq', hi0, hj0⟩ := (nhK k hij _ _).mp heq
  exact Set.disjoint_left.mp (hdis hij)
    (mem_image_of_mem (aBN (g i)) ((hz i x hi).mp hi0))
    (heq'.symm ▸ mem_image_of_mem (aBN (g j)) ((hz j x hj).mp hj0))
theorem acDF
    (hz : ∀ i x, x ∈ C.ab0 i →
      (k i (aBN (g i) x) = 0 ↔ x ∈ C.rim i))
    (hbase : Prod.fst '' s ∩ d ⊆ q)
    (o8 : s ∩ Prod.fst ⁻¹' q = ⋃ i, aBN (g i) '' C.rim i) :
    cFl g k s C.ab0 ∩
      (fun p : (E × F) × (Fin 4 → ℝ) ↦ p.1.1) ⁻¹' {C.center} =
      range (fun i ↦ cjA g k i C.center) := by
  rw [C.nhJ g k s hz hbase o8 C.aCc.1]
  simp only [if_pos (C.nhG _), iUnion_singleton_eq_range]
theorem acDG
    (hz : ∀ i x, x ∈ C.ab0 i →
      (k i (aBN (g i) x) = 0 ↔ x ∈ C.rim i))
    (hbase : Prod.fst '' s ∩ d ⊆ q)
    (o8 : s ∩ Prod.fst ⁻¹' q = ⋃ i, aBN (g i) '' C.rim i)
    (i : Fin 4) {x : E} (hx : x ∈ C.aHE i) (hxc : x ≠ C.center) :
    cFl g k s C.ab0 ∩
      (fun p : (E × F) × (Fin 4 → ℝ) ↦ p.1.1) ⁻¹' {x} =
      {cjA g k i x, cjA g k (i + 3) x} := by
  rw [C.nhJ g k s hz hbase o8 (C.rDE i hx)]
  ext p
  constructor
  · intro hp
    obtain ⟨j, hp⟩ := mem_iUnion.mp hp
    split_ifs at hp with hxj
    · rcases (C.acDA i j hx hxc).mp hxj with rfl | rfl
      · exact Or.inl hp
      · exact Or.inr hp
    · exact hp.elim
  · rintro (hp | hp)
    · exact mem_iUnion.mpr ⟨i, by rw [if_pos (C.nhF i hx)]; exact hp⟩
    · exact mem_iUnion.mpr ⟨i + 3, by
        rw [if_pos ((C.nhH i).subset hx).1]; exact hp⟩
theorem rDF
    (hz : ∀ i x, x ∈ C.ab0 i →
      (k i (aBN (g i) x) = 0 ↔ x ∈ C.rim i))
    (hdis : Pairwise (fun i j ↦ Disjoint (aBN (g i) '' C.rim i)
      (aBN (g j) '' C.rim j))) (b : Set (E × F)) (i : Fin 4) :
    cjA g k i '' (C.aHE i ∪ C.aHE (i + 1)) ⊆
      fyY g k b (fun j ↦ C.rim j ∪ (C.aHE j ∪ C.aHE (j + 1)))
        C.rim (fun j ↦ marks (C.order j)) (fun j ↦ marks (C.order (j + 1))) := by
  rintro p ⟨x, hx, rfl⟩
  apply (acDH g k (fun j ↦ (C.ab0_ball j).1)
    hz hdis i (Or.inr hx)).mpr
  intro hxr
  have hxq := C.rDB i hxr
  rcases hx with hxi | hxi
  · exact Or.inl ((C.ktr i).subset ⟨hxi, hxq⟩)
  · exact Or.inr ((C.ktr (i + 1)).subset ⟨hxi, hxq⟩)
theorem acDI
    (hz : ∀ i x, x ∈ C.ab0 i →
      (k i (aBN (g i) x) = 0 ↔ x ∈ C.rim i))
    (hbase : Prod.fst '' s ∩ d ⊆ q)
    (o8 : s ∩ Prod.fst ⁻¹' q = ⋃ i, aBN (g i) '' C.rim i)
    {x : E} (hx : x ∈ d) (hsp : x ∉ ⋃ i, C.aHE i) :
    ∃ i : Fin 4,
      cFl g k s C.ab0 ∩
        (fun p : (E × F) × (Fin 4 → ℝ) ↦ p.1.1) ⁻¹' {x} =
        {cjA g k i x} := by
  obtain ⟨i, hi, huniq⟩ := C.acDC hx hsp
  refine ⟨i, ?_⟩
  rw [C.nhJ g k s hz hbase o8 hx]
  ext p
  constructor
  · intro hp
    obtain ⟨j, hp⟩ := mem_iUnion.mp hp
    split_ifs at hp with hj
    · simpa only [huniq j hj] using hp
    · exact hp.elim
  · intro hp
    exact mem_iUnion.mpr ⟨i, by rw [if_pos hi]; exact hp⟩
end imQ
end cjz
end PoincareMT.aY.ash
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "Z" => ((Prod.snd : P2 → ℝ) ⁻¹' ({0} : Set ℝ))
theorem rvU
    {q : ℝ → P2} (hi : InjOn q (Icc 0 1))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    {u v : P2} {B C : Set P2}
    (aqI : ({u, v} : Set P2) = {q a, q b})
    (hW : q '' Icc a b ⊆ B) (hup : ∀ x ∈ B, 0 ≤ x.2)
    (cpN : B ∩ Z = segment ℝ u v)
    (hC : q '' Icc (0 : ℝ) 1 ⊆ C) (hbase : C ∩ segment ℝ u v = {u, v}) :
    (q a).2 = 0 ∧ (q b).2 = 0 ∧ ∀ s ∈ Ioo a b, 0 < (q s).2 := by
  have rP (x : P2) (hx : x ∈ ({u, v} : Set P2)) : x.2 = 0 := by
    have aPP : x ∈ segment ℝ u v := by
      rcases hx with rfl | rfl
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _
    exact (cpN.symm.subset aPP).2
  have hqa := rP (q a) (aqI.symm.subset (by simp))
  have hqb := rP (q b) (aqI.symm.subset (by simp))
  refine ⟨hqa, hqb, ?_⟩
  intro s hs
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hs.1.le, hs.2.le.trans hb⟩
  have hsB : q s ∈ B := hW (mem_image_of_mem q (Ioo_subset_Icc_self hs))
  apply lt_of_le_of_ne (hup _ hsB)
  intro he
  have acf4 := cpN.subset ⟨hsB, he.symm⟩
  have iY6 := aqI.subset (hbase.subset ⟨hC (mem_image_of_mem q hsI), acf4⟩)
  rcases iY6 with l1M | hsqb
  · have := hi hsI ⟨ha, hab.le.trans hb⟩ l1M
    linarith [hs.1]
  · have := hi hsI ⟨ha.trans hab.le, hb⟩ hsqb
    linarith [hs.2]
theorem ncY {r : ℝ → P2}
    (hr : fF r (Icc 0 1)) (c : ℝ) :
    fF (aEi r c) (Icc 0 1) :=
  hr.postcomp ((ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap.prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap - ContinuousAffineMap.const ℝ P2 c))
theorem ncX {r : ℝ → P2}
    (hi : InjOn r (Icc 0 1)) (c : ℝ) :
    InjOn (aEi r c) (Icc 0 1) := by
  intro s hs t ht he
  apply hi hs ht
  have hfst := congrArg Prod.fst he
  have hsnd := congrArg Prod.snd he
  apply Prod.ext
  · change (r s).1 - c = (r t).1 - c at hsnd
    linarith
  · exact hfst
end PoincareMT.aY.dO
end
