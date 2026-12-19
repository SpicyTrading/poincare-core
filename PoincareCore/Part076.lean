/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright (c) 2026 The PoincareLib contributors. -/
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Data.Set.Card
import PoincareCore.Part070
import PoincareCore.Part072
import PoincareCore.Part068
local notation:max "Qa" => NormedAddCommGroup
local notation:max "Qb" => EuclideanSpace
local notation:max "Qc" => NormedSpace
local notation:max "Qd" => TopologicalSpace
local notation:max "Qe" => OpenPartialHomeomorph
local notation:max "Qf" => DecidableEq
local notation:max "Qg" => PreAbstractSimplicialComplex
local notation:max "Qh" => ConnectedSpace
local notation:max "Qi" => IsCompact
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.ahp
open Poincare.Topology
private abbrev E2 := Qb Real (Fin 2)
variable {M : Type*} [Qd M]
private theorem qv1 (e : Qe E2 M)
    {r t : Real} (hr : 0 < r) (ht : 0 < t) (htr : t < r ^ 2) (j : Fin 2 × Fin 2) :
    e (bbf r t j) ∈ coq e r t j.2 := by
  rw [j7B hr ht.le]
  exact zLD e hr htr _ _
private theorem qv2 (e : Qe E2 M)
    {r t : Real} (hr : 0 < r) (ht : 0 < t) (htr : t < r ^ 2) (j : Fin 2 × Fin 2) :
    e (bbf r (-t) j) ∈ bM1 e r t j.1 := by
  rw [j7C hr (neg_nonpos.mpr ht.le), neg_neg]
  exact zLE e hr htr _ _
theorem zLW
    (e : Qe E2 M) {h : M → Real} {c r t : Real}
    (hr : 0 < r) (ht : 0 < t) (htr : t < r ^ 2) (hrs : agC r ⊆ e.source)
    (zF : ∀ x ∈ e.source, h (e x) = c - x 0 ^ 2 + x 1 ^ 2)
    (B : Fin 2 → Set M) (hB : ∀ i, IsConnected (B i))
    (hcover : (⋃ i, B i) = (h ⁻¹' {c + t}) \ e '' aiU r)
    (k : Fin 2 × Fin 2 → Fin 2) (hb : ∀ j, e (bbf r t j) ∈ B (k j))
    (hk : ∀ i j, k i = k j ↔ i.1 = j.1) :
    IsConnected (h ⁻¹' {c + t}) := by
  obtain ⟨E, hE⟩ := qv3 k hk
  have oL : h ⁻¹' {c + t} =
      (⋃ i, coq e r t i) ∪ ⋃ i, B (E i) := by
    rw [E.surjective.iUnion_comp, hcover]
    exact qvW e hr ht htr hrs zF
  rw [oL]
  exact qv4 (coq e r t) (fun i => B (E i))
    (fun j => e (bbf r t (j.2, j.1)))
    (fun i => ((qvU e hr ht htr hrs).1 i).2) (fun i => hB (E i))
    (fun j => qv1 e hr ht htr (j.2, j.1))
    (fun j => hE (j.2, j.1) ▸ hb (j.2, j.1))
theorem zLX
    (e : Qe E2 M) {h : M → Real} {c r t : Real}
    (hr : 0 < r) (ht : 0 < t) (htr : t < r ^ 2) (hrs : agC r ⊆ e.source)
    (zF : ∀ x ∈ e.source, h (e x) = c - x 0 ^ 2 + x 1 ^ 2)
    (B : Fin 2 → Set M) (hB : ∀ i, IsConnected (B i))
    (hcover : (⋃ i, B i) = (h ⁻¹' {c - t}) \ e '' aiU r)
    (k : Fin 2 × Fin 2 → Fin 2) (hb : ∀ j, e (bbf r (-t) j) ∈ B (k j))
    (hk : ∀ i j, k i = k j ↔ i.2 = j.2) :
    IsConnected (h ⁻¹' {c - t}) := by
  obtain ⟨E, hE⟩ := qv5 k hk
  have oL : h ⁻¹' {c - t} =
      (⋃ i, bM1 e r t i) ∪ ⋃ i, B (E i) := by
    rw [E.surjective.iUnion_comp, hcover]
    exact qvX e hr ht htr hrs zF
  rw [oL]
  exact qv4 (bM1 e r t) (fun i => B (E i))
    (fun j => e (bbf r (-t) j))
    (fun i => ((qvV e hr ht htr hrs).1 i).2) (fun i => hB (E i))
    (fun j => qv2 e hr ht htr j) (fun j => hE j ▸ hb j)
variable [T2Space M]
theorem zLY
    (e : Qe E2 M) {h : M → Real} {c r t : Real}
    (hr : 0 < r) (ht : 0 < t) (htr : t < r ^ 2) (hrs : agC r ⊆ e.source)
    (zF : ∀ x ∈ e.source, h (e x) = c - x 0 ^ 2 + x 1 ^ 2)
    (B : Fin 2 → Set M) (hBc : ∀ i, IsClosed (B i)) (hB : ∀ i, IsConnected (B i))
    (hBd : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hcover : (⋃ i, B i) = (h ⁻¹' {c + t}) \ e '' aiU r)
    (k : Fin 2 × Fin 2 → Fin 2) (hb : ∀ j, e (bbf r t j) ∈ B (k j))
    (hk : ∀ i j, k i = k j ↔ i.2 = j.2) :
    ∃ E : Fin 2 ≃ Fin 2,
      (∀ i q, q ∈ coq e r t i ∪ B (E i) →
        connectedComponentIn (h ⁻¹' {c + t}) q = coq e r t i ∪ B (E i)) ∧
      Pairwise (fun i j => Disjoint (coq e r t i ∪ B (E i))
        (coq e r t j ∪ B (E j))) ∧
      Nat.card (ConnectedComponents (h ⁻¹' {c + t})) = 2 := by
  obtain ⟨E, hE⟩ := qv5 k hk
  have oL : h ⁻¹' {c + t} =
      (⋃ i, coq e r t i) ∪ ⋃ i, B (E i) := by
    rw [E.surjective.iUnion_comp, hcover]
    exact qvW e hr ht htr hrs zF
  have ad5 := qvU e hr ht htr hrs
  have nZ (i j : Fin 2) : coq e r t i ∩ B (E j) ⊆
      range (fun l : Fin 2 × Fin 2 => e (bbf r t (l.2, l.1))) := by
    intro q hq
    have hext := hcover.subset (mem_iUnion_of_mem (E j) hq.2)
    obtain ⟨l, hl⟩ := zLH e hr ht htr i ⟨hq.1, hext⟩
    refine ⟨(l.1, Fin.rev l.2), ?_⟩
    simpa only [j7B hr ht.le, Fin.rev_rev] using hl
  refine ⟨E, ?_⟩
  rw [oL]
  exact qv6 (coq e r t) (fun i => B (E i))
    (fun j => e (bbf r t (j.2, j.1)))
    (fun i => (ad5.1 i).1.isClosed) (fun i => hBc (E i))
    (fun i => (ad5.1 i).2) (fun i => hB (E i)) ad5.2
    (fun i j hij => hBd (fun he => hij (E.injective he)))
    (fun j => qv1 e hr ht htr (j.2, j.1))
    (fun j => hE (j.2, j.1) ▸ hb (j.2, j.1)) nZ
theorem zLZ
    (e : Qe E2 M) {h : M → Real} {c r t : Real}
    (hr : 0 < r) (ht : 0 < t) (htr : t < r ^ 2) (hrs : agC r ⊆ e.source)
    (zF : ∀ x ∈ e.source, h (e x) = c - x 0 ^ 2 + x 1 ^ 2)
    (B : Fin 2 → Set M) (hBc : ∀ i, IsClosed (B i)) (hB : ∀ i, IsConnected (B i))
    (hBd : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hcover : (⋃ i, B i) = (h ⁻¹' {c - t}) \ e '' aiU r)
    (k : Fin 2 × Fin 2 → Fin 2) (hb : ∀ j, e (bbf r (-t) j) ∈ B (k j))
    (hk : ∀ i j, k i = k j ↔ i.1 = j.1) :
    ∃ E : Fin 2 ≃ Fin 2,
      (∀ i q, q ∈ bM1 e r t i ∪ B (E i) →
        connectedComponentIn (h ⁻¹' {c - t}) q = bM1 e r t i ∪ B (E i)) ∧
      Pairwise (fun i j => Disjoint (bM1 e r t i ∪ B (E i))
        (bM1 e r t j ∪ B (E j))) ∧
      Nat.card (ConnectedComponents (h ⁻¹' {c - t})) = 2 := by
  obtain ⟨E, hE⟩ := qv3 k hk
  have oL : h ⁻¹' {c - t} =
      (⋃ i, bM1 e r t i) ∪ ⋃ i, B (E i) := by
    rw [E.surjective.iUnion_comp, hcover]
    exact qvX e hr ht htr hrs zF
  have ad5 := qvV e hr ht htr hrs
  have nZ (i j : Fin 2) : bM1 e r t i ∩ B (E j) ⊆
      range (fun l : Fin 2 × Fin 2 => e (bbf r (-t) l)) := by
    intro q hq
    have hext := hcover.subset (mem_iUnion_of_mem (E j) hq.2)
    obtain ⟨l, hl⟩ := zLI e hr ht htr i ⟨hq.1, hext⟩
    refine ⟨(l.1, Fin.rev l.2), ?_⟩
    simpa only [j7C hr (neg_nonpos.mpr ht.le), neg_neg, Fin.rev_rev] using hl
  refine ⟨E, ?_⟩
  rw [oL]
  exact qv6 (bM1 e r t) (fun i => B (E i))
    (fun j => e (bbf r (-t) j))
    (fun i => (ad5.1 i).1.isClosed) (fun i => hBc (E i))
    (fun i => (ad5.1 i).2) (fun i => hB (E i)) ad5.2
    (fun i j hij => hBd (fun he => hij (E.injective he)))
    (fun j => qv2 e hr ht htr j) (fun j => hE j ▸ hb j) nZ
end Poincare.Manifold.kG.ahp
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff
namespace Poincare.Manifold.kG.Plane
variable {E : Type*} [Qa E] [Qc ℝ E] {n : ℕ}
omit [Qa E] [Qc ℝ E] in
theorem iGS (p : Polygon E (n + 4)) (i : Fin (n + 3)) :
    cvN p (Fin.last (n + 3)) i = p i.castSucc := by
  change p (aN4 (finRotate (n + 4) (Fin.last (n + 3))) (n + 2) i) = _
  rw [finRotate_last]
  apply congrArg p
  have h := congrFun (finCycle_eq_finRotate_iterate (k := i.castSucc)) (0 : Fin (n + 4))
  simpa only [aN4, finCycle_apply, zero_add, Fin.val_castSucc] using h.symm
theorem qol {N : ℕ} [NeZero N] {j : ℤ}
    (hj : 0 ≤ j) (hjN : j < N) :
    aFV N j = ⟨j.toNat, (Int.toNat_lt hj).mpr hjN⟩ := by
  apply Fin.ext
  simp only [aFV, Int.emod_eq_of_lt hj hjN]
theorem qom {N : ℕ} :
    aFV (N + 1) (-1) = Fin.last N := by
  have h := j5g (n := N + 1) (-1)
  rw [show (-1 : ℤ) + (N + 1 : ℕ) = N by omega] at h
  rw [← h]
  exact cKO (Fin.last N)
@[simp] theorem mpk {N : ℕ} [NeZero N] :
    aFV N 0 = 0 := by
  simpa only [Fin.val_zero, Nat.cast_zero] using cKO (0 : Fin N)
@[simp] theorem zvJ {N : ℕ} [NeZero N] :
    aFV N N = 0 := by
  simpa only [zero_add, mpk] using
    j5g (n := N) 0
theorem qon {N : ℕ} (hN : 1 < N) :
    haveI : NeZero N := ⟨by omega⟩
    aFV N 1 = ⟨1, hN⟩ := by
  let : NeZero N := ⟨by omega⟩
  simpa only [Nat.cast_one] using cKO (⟨1, hN⟩ : Fin N)
omit [Qa E] [Qc ℝ E] in
theorem iGR (p : Polygon E (n + 4)) {j : ℤ}
    (hj : 0 ≤ j) (hjn : j < n + 3) :
    (cvN p (Fin.last (n + 3))) (aFV (n + 3) j) =
      p (aFV (n + 4) j) := by
  rw [iGS, qol hj hjn,
    qol hj (show j < n + 4 by omega)]
  rfl
theorem zvK (p : Polygon E (n + 4))
    {ρ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (aqE : δ < 1 / 2)
    (htail : ∀ s, δ ≤ |s| → ρ s = |s|)
    (hbound : ∀ s, |s| ≤ ρ s ∧ ρ s ≤ |s| + δ)
    {i : ℤ} (hi : 1 ≤ i) (hin : i < n + 2) {t : ℝ}
    (ht : t ∈ Ioo ((i : ℝ) - 1 + δ) ((i : ℝ) + 1 - δ)) :
    aL6 ρ (cvN p (Fin.last (n + 3)))
        (aQK ρ (n + 4) t) = aL6 ρ p t := by
  rw [zvL hδ aqE htail hbound hi (by omega) ht]
  change aFU ρ _ t = aFU ρ _ t
  rw [cKN _ hδ aqE htail hbound i ht,
    cKN _ hδ aqE htail hbound i ht]
  rw [iGR p (by omega) (by omega),
    iGR p (by omega) (by omega),
    iGR p (by omega) (by omega)]
theorem zvM (p : Polygon E (n + 4))
    (hmid : p (Fin.last (n + 3)) =
      midpoint ℝ (p (Fin.last (n + 2)).castSucc) (p 0))
    {ρ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (aqC : δ < 1 / 8)
    (htail : ∀ s, δ ≤ |s| → ρ s = |s|)
    (hbound : ∀ s, |s| ≤ ρ s ∧ ρ s ≤ |s| + δ) {t : ℝ} (ht : |t| < 3 / 4) :
    aL6 ρ (cvN p (Fin.last (n + 3)))
        (aQK ρ (n + 4) t) =
      aIp ρ (p 0) ((2 : ℝ) • (p 0 - p (Fin.last (n + 3))))
        (p ⟨1, by omega⟩ - p 0) (aQK ρ (n + 4) t) := by
  have kF : δ < 1 / 2 := by linarith
  have ht' : t ∈ Ioo (-1 + δ) (1 - δ) := by
    constructor <;> linarith [(abs_lt.mp ht).1, (abs_lt.mp ht).2]
  have hc := zvN (N := n + 4) (by omega) hδ kF htail hbound ht'
  have hct : aQK ρ (n + 4) t ∈ Ioo (-1 + δ) (1 - δ) := by
    rw [hc]
    constructor <;> linarith [(abs_lt.mp ht).1, (abs_lt.mp ht).2, (hbound t).1,
      (hbound t).2, abs_nonneg t]
  have k6a : aQK ρ (n + 4) t ∈ Ioo ((0 : ℤ) - 1 + δ)
      ((0 : ℤ) + 1 - δ) := by simpa using hct
  change aFU ρ _ _ = _
  rw [cKN _ hδ kF htail hbound 0 k6a]
  simp only [zero_sub, zero_add, mpk, qom,
    qon (show 1 < n + 3 by omega), iGS,
    Int.cast_zero, sub_zero]
  have heq : p (0 : Fin (n + 3)).castSucc - p (Fin.last (n + 2)).castSucc =
      (2 : ℝ) • (p 0 - p (Fin.last (n + 3))) := by
    rw [hmid, midpoint_eq_smul_add, invOf_eq_inv]
    change p 0 - p (Fin.last (n + 2)).castSucc = _
    module
  rw [heq]
  rfl
theorem qoo (p : Polygon E (n + 2))
    {ρ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (aqE : δ < 1 / 2)
    (htail : ∀ s, δ ≤ |s| → ρ s = |s|)
    (hbound : ∀ s, |s| ≤ ρ s ∧ ρ s ≤ |s| + δ) {t : ℝ}
    (ht : t ∈ Ioo ((n : ℝ) + δ) ((n : ℝ) + 2 - δ)) :
    aL6 ρ p t = aIp ρ (p (Fin.last (n + 1)))
      (p (Fin.last (n + 1)) - p (Fin.last n).castSucc)
      (p 0 - p (Fin.last (n + 1))) (t - ((n : ℝ) + 1)) := by
  have ht' : t ∈ Ioo (((n + 1 : ℕ) : ℤ) - 1 + δ) (((n + 1 : ℕ) : ℤ) + 1 - δ) := by
    push_cast
    constructor <;> linarith [ht.1, ht.2]
  change aFU ρ _ _ = _
  rw [cKN _ hδ aqE htail hbound (n + 1 : ℕ) ht']
  have hidx : aFV (n + 2) ((n + 1 : ℕ) : ℤ) = Fin.last (n + 1) :=
    cKO (Fin.last (n + 1))
  have qop : aFV (n + 2) (((n + 1 : ℕ) : ℤ) - 1) =
      (Fin.last n).castSucc := by
    rw [show (((n + 1 : ℕ) : ℤ) - 1) = n by omega]
    exact cKO (Fin.last n).castSucc
  have qoq : aFV (n + 2) (((n + 1 : ℕ) : ℤ) + 1) = 0 := by
    rw [show (((n + 1 : ℕ) : ℤ) + 1) = (n + 2 : ℕ) by omega]
    exact zvJ
  simp only [Nat.cast_add, Nat.cast_one] at hidx qop qoq ⊢
  simp only [hidx, qop, qoq, Int.cast_add, Int.cast_natCast, Int.cast_one]
theorem qor (p : Polygon E (n + 4))
    {ρ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (aqE : δ < 1 / 2)
    (htail : ∀ s, δ ≤ |s| → ρ s = |s|)
    (hbound : ∀ s, |s| ≤ ρ s ∧ ρ s ≤ |s| + δ) {t : ℝ}
    (ht : t ∈ Ioo ((n : ℝ) + 1 + δ) ((n : ℝ) + 3 - δ)) :
    aL6 ρ (cvN p (Fin.last (n + 3))) t =
      aIp ρ (p (Fin.last (n + 2)).castSucc)
        (p (Fin.last (n + 2)).castSucc - p (Fin.last (n + 1)).castSucc.castSucc)
        (p 0 - p (Fin.last (n + 2)).castSucc) (t - ((n : ℝ) + 2)) := by
  have ht' : t ∈ Ioo (((n + 1 : ℕ) : ℝ) + δ) (((n + 1 : ℕ) : ℝ) + 2 - δ) := by
    push_cast
    constructor <;> linarith [ht.1, ht.2]
  rw [qoo _ hδ aqE htail hbound ht']
  simp only [iGS, Nat.cast_add, Nat.cast_one, Fin.castSucc_zero]
  congr 2
  ring
theorem zvO (p : Polygon E (n + 4))
    (hmid : p (Fin.last (n + 3)) =
      midpoint ℝ (p (Fin.last (n + 2)).castSucc) (p 0))
    {ρ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (aqC : δ < 1 / 8)
    (htail : ∀ s, δ ≤ |s| → ρ s = |s|)
    (hbound : ∀ s, |s| ≤ ρ s ∧ ρ s ≤ |s| + δ) {t : ℝ}
    (ht : |t - ((n : ℝ) + 3)| < 3 / 4) :
    aL6 ρ (cvN p (Fin.last (n + 3)))
        (aQK ρ (n + 4) t) = aL6 ρ p t := by
  have kF : δ < 1 / 2 := by linarith
  have ht' : t ∈ Ioo (((n + 4 : ℕ) : ℝ) - 2 + δ) (((n + 4 : ℕ) : ℝ) - δ) := by
    push_cast
    constructor <;> linarith [(abs_lt.mp ht).1, (abs_lt.mp ht).2]
  have hc : aQK ρ (n + 4) t = (t + (n : ℝ) + 2) / 2 := by
    rw [zvP (by omega) hδ kF htail hbound ht']
    push_cast
    ring
  have hct : aQK ρ (n + 4) t ∈ Ioo ((n : ℝ) + 1 + δ) ((n : ℝ) + 3 - δ) := by
    rw [hc]
    constructor <;> linarith [(abs_lt.mp ht).1, (abs_lt.mp ht).2]
  have zvQ : δ ≤ aQK ρ (n + 4) t - ((n : ℝ) + 2) := by
    rw [hc]
    linarith [(abs_lt.mp ht).1]
  have zvR : t ∈ Ioo (((n + 2 : ℕ) : ℝ) + δ) (((n + 2 : ℕ) : ℝ) + 2 - δ) := by
    push_cast
    constructor <;> linarith [(abs_lt.mp ht).1, (abs_lt.mp ht).2]
  rw [qor p hδ kF htail hbound hct,
    (gNF _ _ _ hδ htail hbound).2.1 _ zvQ,
    qoo p hδ kF htail hbound zvR,
    hc, hmid, midpoint_eq_smul_add, invOf_eq_inv]
  simp only [aIp, Nat.cast_add, Nat.cast_ofNat]
  module
theorem zvS (p : Polygon E (n + 4))
    (hmid : p (Fin.last (n + 3)) =
      midpoint ℝ (p (Fin.last (n + 2)).castSucc) (p 0))
    {ρ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (aqC : δ < 1 / 8)
    (htail : ∀ s, δ ≤ |s| → ρ s = |s|)
    (hbound : ∀ s, |s| ≤ ρ s ∧ ρ s ≤ |s| + δ) {t : ℝ}
    (ht : |t - ((n : ℝ) + 2)| < 3 / 4) :
    aL6 ρ (cvN p (Fin.last (n + 3)))
        (aQK ρ (n + 4) t) =
      aIp ρ (p (Fin.last (n + 2)).castSucc)
        (p (Fin.last (n + 2)).castSucc - p (Fin.last (n + 1)).castSucc.castSucc)
        ((2 : ℝ) • (p (Fin.last (n + 3)) - p (Fin.last (n + 2)).castSucc))
        (aQK ρ (n + 4) t - ((n : ℝ) + 2)) := by
  have kF : δ < 1 / 2 := by linarith
  have ht' : t ∈ Ioo (((n + 4 : ℕ) : ℝ) - 3 + δ)
      (((n + 4 : ℕ) : ℝ) - 1 - δ) := by
    push_cast
    constructor <;> linarith [(abs_lt.mp ht).1, (abs_lt.mp ht).2]
  have hc : aQK ρ (n + 4) t = (n : ℝ) + 2 +
      (3 * (t - ((n : ℝ) + 2)) - ρ (t - ((n : ℝ) + 2))) / 4 := by
    have heq : ((n + 4 : ℕ) : ℝ) - 2 = (n : ℝ) + 2 := by push_cast; ring
    simpa only [heq] using zvT (N := n + 4) (by omega)
      hδ kF htail hbound ht'
  have hct : aQK ρ (n + 4) t ∈ Ioo ((n : ℝ) + 1 + δ) ((n : ℝ) + 3 - δ) := by
    rw [hc]
    constructor <;> linarith [(abs_lt.mp ht).1, (abs_lt.mp ht).2,
      (hbound (t - ((n : ℝ) + 2))).1, (hbound (t - ((n : ℝ) + 2))).2,
      abs_nonneg (t - ((n : ℝ) + 2))]
  rw [qor p hδ kF htail hbound hct]
  have heq : p 0 - p (Fin.last (n + 2)).castSucc =
      (2 : ℝ) • (p (Fin.last (n + 3)) - p (Fin.last (n + 2)).castSucc) := by
    rw [hmid, midpoint_eq_smul_add, invOf_eq_inv]
    module
  rw [heq]
end Poincare.Manifold.kG.Plane
end
section
open Set
namespace PreAbstractSimplicialComplex.aAa
variable {ι Z : Type*} [Fintype ι] [Qd Z]
  {A : Qg ι}
theorem abaF (c : A.aAa)
    (γ : C(Z, A.asf)) (a : ι → ZMod 2)
    (ha : ∀ z i j, γ z ∈ A.bEf i → γ z ∈ A.bEf j →
      c.value i j = a i + a j) :
    ∃ q : C(Z, c.bundle.TotalSpace), ∀ z, c.bundle.proj (q z) = γ z := by
  let q : Z → c.bundle.TotalSpace := fun z => ⟨γ z, a (c.bundle.indexAt (γ z))⟩
  have hlocal (i : ι) (z : Z) (hz : γ z ∈ A.bEf i) :
      (c.sheet i (a i)) ⟨γ z, hz⟩ = q z := by
    change (⟨γ z, a i + c.value i (c.bundle.indexAt (γ z))⟩ :
      c.bundle.TotalSpace) = ⟨γ z, a (c.bundle.indexAt (γ z))⟩
    rw [ha z i _ hz (c.bundle.mem_baseSet_at (γ z)), ← add_assoc,
      CharTwo.add_self_eq_zero, zero_add]
  have hq : Continuous q := by
    apply continuous_iff_continuousAt.mpr
    intro z
    obtain ⟨i, hi⟩ := A.f9d (γ z)
    have hcont : ContinuousOn q (γ ⁻¹' A.bEf i) := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      let g : C(γ ⁻¹' A.bEf i, A.bEf i) :=
        ⟨fun x => ⟨γ x, x.property⟩,
          (γ.continuous.comp continuous_subtype_val).subtype_mk _⟩
      exact ((c.sheet i (a i)).continuous.comp g.continuous).congr
        (fun x => hlocal i x x.property)
    exact hcont.continuousAt
      (((A.gUD i).preimage γ.continuous).mem_nhds hi)
  exact ⟨⟨q, hq⟩, fun _ => rfl⟩
end PreAbstractSimplicialComplex.aAa
end
section
namespace PreAbstractSimplicialComplex
variable {V : Type*}
def dZj (A : Qg V) : SimpleGraph A.faces where
  Adj s t := s ≠ t ∧ (s.val ⊆ t.val ∨ t.val ⊆ s.val)
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, h.2.elim Or.inr Or.inl⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
end PreAbstractSimplicialComplex
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]
noncomputable def fwo : K.faces ≃ K.aaB.vertices :=
  Equiv.ofBijective
    (fun s => ⟨s.val.centroid ℝ id,
      (K.cEE _).mpr ⟨s.val, s.property, rfl⟩⟩)
    ⟨fun _ _ h => K.aGt (congrArg Subtype.val h), by
      intro p
      obtain ⟨s, hs, hsp⟩ := (K.cEE p.val).mp p.property
      exact ⟨⟨s, hs⟩, Subtype.ext hsp⟩⟩
theorem q92 (s : K.faces) :
    (K.fwo s).val = s.val.centroid ℝ id := rfl
variable [Qf E]
theorem gVC (s t : K.faces) :
    ({s.val.centroid ℝ id, t.val.centroid ℝ id} : Finset E) ∈
        K.aaB.faces ↔ s.val ⊆ t.val ∨ t.val ⊆ s.val := by
  classical
  constructor
  · intro h
    obtain ⟨a, _, hchain, hfa⟩ := (K.dhs _).mp h
    have hs : s ∈ a := by
      obtain ⟨u, hu, hus⟩ := Finset.mem_image.mp
        (hfa ▸ Finset.mem_insert_self (s.val.centroid ℝ id) {t.val.centroid ℝ id})
      have he : u = s := K.aGt hus
      exact he ▸ hu
    have ht : t ∈ a := by
      obtain ⟨u, hu, hut⟩ := Finset.mem_image.mp
        (hfa ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self (t.val.centroid ℝ id)))
      have he : u = t := K.aGt hut
      exact he ▸ hu
    exact hchain s hs t ht
  · intro h
    apply (K.dhs _).mpr
    refine ⟨{s, t}, Finset.insert_nonempty s {t}, ?_, ?_⟩
    · intro u hu v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact Or.inl le_rfl
      · exact h
      · exact h.elim Or.inr Or.inl
      · exact Or.inl le_rfl
    · simp only [Finset.image_insert, Finset.image_singleton]
noncomputable def abgO :
    K.toPreAbstractSimplicialComplex.dZj ≃g
      K.aaB.lJ.pZ where
  toEquiv := K.fwo
  map_rel_iff' := by
    intro s t
    constructor
    · intro h
      refine ⟨fun he => h.1 (congrArg K.fwo he), ?_⟩
      have n8 := h.2
      change ({K.fwo s, K.fwo t} :
        Finset K.aaB.vertices).map (Function.Embedding.subtype _) ∈
          K.aaB.faces at n8
      have hpair : ({s.val.centroid ℝ id, t.val.centroid ℝ id} : Finset E) ∈
          K.aaB.faces := by
        simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype,
          K.q92] using n8
      exact (K.gVC s t).mp hpair
    · intro h
      refine ⟨fun he => h.1 (K.fwo.injective he), ?_⟩
      change ({K.fwo s, K.fwo t} :
        Finset K.aaB.vertices).map (Function.Embedding.subtype _) ∈
          K.aaB.faces
      simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype,
        K.q92] using
        (K.gVC s t).mpr h.2
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E] [Qf E]
  (K : SimplicialComplex ℝ E)
def abX (C : K.lJ.pZ.ConnectedComponent) :
    SimplicialComplex ℝ E := K.ayT (Subtype.val '' C.supp)
theorem aqj (C : K.lJ.pZ.ConnectedComponent) :
    K.abX C ≤ K := K.ciX _
theorem gTQ
    (C : K.lJ.pZ.ConnectedComponent) (p : K.vertices) :
    p.val ∈ (K.abX C).vertices ↔ p ∈ C.supp := by
  rw [abX, K.mK1]
  simp only [mem_inter_iff, p.property, true_and, Subtype.val_injective.mem_set_image]
theorem qUQ
    (C : K.lJ.pZ.ConnectedComponent)
    {t : Finset E} (ht : t ∈ K.faces) {p q : K.vertices}
    (hp : p.val ∈ t) (hq : q.val ∈ t) (hpC : p ∈ C.supp) : q ∈ C.supp := by
  by_cases hpq : p = q
  · exact hpq ▸ hpC
  · apply C.mem_supp_of_adj_mem_supp hpC
    refine ⟨hpq, ?_⟩
    change ({p, q} : Finset K.vertices).map (Function.Embedding.subtype _) ∈ K.faces
    simp only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype]
    apply K.down_closed ht
      (Finset.insert_subset_iff.mpr ⟨hp, Finset.singleton_subset_iff.mpr hq⟩)
    exact Finset.insert_nonempty _ _
theorem cc8
    (C : K.lJ.pZ.ConnectedComponent)
    {s t : Finset E} (hs : s ∈ (K.abX C).faces)
    (ht : t ∈ K.faces) (hst : s ⊆ t) : t ∈ (K.abX C).faces := by
  obtain ⟨p, hps⟩ := K.nonempty_of_mem_faces hs.1
  obtain ⟨p0, hpC, hpp⟩ := hs.2 p hps
  have mQz : p0.val ∈ t := hpp.symm ▸ hst hps
  refine ⟨ht, ?_⟩
  intro q hqt
  have hqK : q ∈ K.vertices := K.down_closed ht
    (Finset.singleton_subset_iff.mpr hqt) (Finset.singleton_nonempty q)
  exact ⟨⟨q, hqK⟩, K.qUQ C ht mQz hqt hpC, rfl⟩
theorem cEA
    (C : K.lJ.pZ.ConnectedComponent)
    {s : Finset E} (hs : s ∈ (K.abX C).faces) (n : ℕ) :
    {t : Finset E | t ∈ (K.abX C).faces ∧ t.card = n ∧ s ⊆ t} =
      {t : Finset E | t ∈ K.faces ∧ t.card = n ∧ s ⊆ t} := by
  ext t
  constructor
  · intro ht
    exact ⟨ht.1.1, ht.2⟩
  · intro ht
    exact ⟨K.cc8 C hs ht.1 ht.2.2, ht.2⟩
theorem ehs
    (C : K.lJ.pZ.ConnectedComponent) {n : ℕ}
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = n) :
    ∀ s ∈ (K.abX C).faces,
      ∃ t ∈ (K.abX C).faces, s ⊆ t ∧ t.card = n := by
  intro s hs
  obtain ⟨t, ht, hst, hcard⟩ := hpure s hs.1
  exact ⟨t, K.cc8 C hs ht hst, hst, hcard⟩
theorem cVQ
    (C : K.lJ.pZ.ConnectedComponent)
    {p : E} (hp : p ∈ (K.abX C).vertices) :
    (K.abX C).aaQ {p} = K.aaQ {p} := by
  apply SimplicialComplex.ext
  ext t
  change (t ∈ (K.abX C).faces ∧ Disjoint {p} t ∧
      {p} ∪ t ∈ (K.abX C).faces) ↔
    (t ∈ K.faces ∧ Disjoint {p} t ∧ {p} ∪ t ∈ K.faces)
  constructor
  · intro ht
    exact ⟨ht.1.1, ht.2.1, ht.2.2.1⟩
  · intro ht
    have aEF : {p} ∪ t ∈ (K.abX C).faces :=
      K.cc8 C hp ht.2.2 Finset.subset_union_left
    have htC : t ∈ (K.abX C).faces :=
      (K.abX C).down_closed aEF Finset.subset_union_right
        (K.nonempty_of_mem_faces ht.1)
    exact ⟨htC, ht.2.1, aEF⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
theorem q07
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (ell : E →ᵃ[ℝ] ℝ) :
    ∃ P Z : SimplicialComplex ℝ E, P.faces.Finite ∧ Z ≤ P ∧
      P.space = K.space ∩ {x | 0 ≤ ell x} ∧
      Z.space = K.space ∩ {x | ell x = 0} := by
  classical
  let cuts : Finset (E →ᵃ[ℝ] ℝ) := {ell, -ell}
  let n := hK.toFinset.sup Finset.card
  have hn (s : Finset E) (hs : s ∈ K.faces) : s.card ≤ n + 1 :=
    (Finset.le_sup (hK.mem_toFinset.mpr hs)).trans (Nat.le_succ n)
  obtain ⟨L, hL, hLK, _, ahw⟩ :=
    K.bNi hK hn cuts
  let P := L.ehr {-ell}
  let Z := L.ehr cuts
  have hZP : Z ≤ P := by
    intro s hs
    refine ⟨hs.1, ?_⟩
    intro v hv a ha
    rcases Finset.mem_singleton.mp ha with rfl
    exact hs.2 v hv (-ell) (by simp [cuts])
  refine ⟨P, Z, L.gTM {-ell} hL, hZP, ?_, ?_⟩
  · rw [L.fuU {-ell} (by
      intro a ha
      rcases Finset.mem_singleton.mp ha with rfl
      exact ahw (-ell) (by simp [cuts])), hLK.aaN]
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, Finset.mem_singleton, forall_eq]
    change (x ∈ K.space ∧ -ell x ≤ 0) ↔ (x ∈ K.space ∧ 0 ≤ ell x)
    rw [neg_nonpos]
  · rw [L.fuU cuts ahw, hLK.aaN]
    ext x
    simp only [cuts, mem_inter_iff, mem_ofPred_eq, Finset.mem_insert,
      Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    change (x ∈ K.space ∧ ell x ≤ 0 ∧ -ell x ≤ 0) ↔
      (x ∈ K.space ∧ ell x = 0)
    rw [neg_nonpos]
    exact and_congr_right fun _ =>
      ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩
end Geometry.SimplicialComplex
end
section
universe u v
open Set
namespace PreAbstractSimplicialComplex.aAa
variable {X : Type u} [Qd X] [T2Space X] [Qh X]
  {ι : Type v} [Fintype ι] {A : Qg ι}
theorem aa2w
    (c : A.aAa) (agu : ∀ i : ι, {i} ∈ A.faces)
    {N D : Set X} (hDN : D ⊆ N)
    {r : C(X, X)} (H : (ContinuousMap.id X).HomotopyRel r D)
    (hr : ∀ x, r x ∈ D)
    {s : C(N, N)}
    (K : (ContinuousMap.id N).HomotopyRel s (Subtype.val ⁻¹' D))
    (hs : ∀ n, (s n : X) ∈ D)
    (B : A.asf ≃ₜ N)
    (yP : ∀ (Y : Type (max u v)) [Qd Y]
      [T2Space Y] [Qh Y] (p : Y → X),
      IsCoveringMap p → (∀ x, (p ⁻¹' {x}).ncard = 2) → False) :
    c.IsCoboundary := by
  classical
  let f : C(X, N) := ⟨fun x => ⟨r x, hDN (hr x)⟩, r.continuous.subtype_mk _⟩
  have bFy : range f = Subtype.val ⁻¹' D := by
    ext n
    constructor
    · rintro ⟨x, rfl⟩
      exact hr x
    · intro hn
      refine ⟨n, Subtype.ext ?_⟩
      change r n = (n : X)
      rw [← H.toHomotopy.apply_one (n : X)]
      exact H.eq_fst 1 hn
  have dfw : range s = Subtype.val ⁻¹' D := by
    ext n
    constructor
    · rintro ⟨x, rfl⟩
      exact hs x
    · intro hn
      refine ⟨n, ?_⟩
      rw [← K.toHomotopy.apply_one n]
      exact K.eq_fst 1 hn
  let : Qh N := K.toHomotopy.iQ8
    ((dfw.trans bFy.symm).symm ▸ isConnected_range f.continuous)
  let : Qh A.asf := B.connectedSpace_iff.mpr inferInstance
  by_contra hc
  let : Qh c.bundle.TotalSpace := c.iQ9 agu hc
  let p : c.bundle.TotalSpace → N := fun q => B (c.bundle.proj q)
  have hp : IsCoveringMap p := c.isCoveringMap.homeomorph_comp B
  have htwo (n : N) : (p ⁻¹' {n}).ncard = 2 := by
    have heq : p ⁻¹' {n} = c.bundle.proj ⁻¹' {B.symm n} := by
      ext q
      change B (c.bundle.proj q) = n ↔ c.bundle.proj q = B.symm n
      exact B.toEquiv.eq_symm_apply.symm
    rw [heq]
    exact c.iRa _
  obtain ⟨hq, hconn, gPb⟩ :=
    hp.mP5 hDN H hr K hs htwo
  let : Qh (cpC.Total p f) := hconn
  exact yP (cpC.Total p f) (cpC.proj p f) hq gPb
end PreAbstractSimplicialComplex.aAa
namespace Geometry.SimplicialComplex
end Geometry.SimplicialComplex
end
section
open Set
open scoped BigOperators
namespace PreAbstractSimplicialComplex.afK
variable {ι : Type*} (A : Qg ι)
abbrev bgo := {s : Finset ι // s ∈ A.faces ∧ s.card = 4}
variable [Fintype ι]
open Classical in
noncomputable def f8E (q : bgo A) : Finset (Triangle A) :=
  Finset.univ.filter (fun t => t.val ⊆ q.val)
open Classical in
noncomputable def iRe (e : Edge A) (q : bgo A) :
    Finset (Triangle A) :=
  Finset.univ.filter (fun t => e.val ⊆ t.val ∧ t.val ⊆ q.val)
noncomputable def cMk :
    (Triangle A → ZMod 2) →ₗ[ZMod 2] (bgo A → ZMod 2) :=
  LinearMap.pi fun q => ∑ t ∈ f8E A q, LinearMap.proj t
theorem mQd (c : Triangle A → ZMod 2) (q : bgo A) :
    cMk A c q = ∑ t ∈ f8E A q, c t := by
  simp [cMk]
open Classical in
theorem aa2S (e : Edge A) (q : bgo A) :
    (iRe A e q).card = if e.val ⊆ q.val then 2 else 0 := by
  classical
  by_cases heq : e.val ⊆ q.val
  · rw [if_pos heq]
    have hdiff : (q.val \ e.val).card = 2 := by
      rw [Finset.card_sdiff_of_subset heq, q.property.2, e.property.2]
    obtain ⟨i, j, hij, hdiff⟩ := Finset.card_eq_two.mp hdiff
    have hi : i ∈ q.val ∧ i ∉ e.val := Finset.mem_sdiff.mp (by rw [hdiff]; simp)
    have hj : j ∈ q.val ∧ j ∉ e.val := Finset.mem_sdiff.mp (by rw [hdiff]; simp)
    have n8 (v : ι) (hvq : v ∈ q.val) (hve : v ∉ e.val) :
        insert v e.val ∈ A.faces ∧ (insert v e.val).card = 3 := by
      refine ⟨(A.isRelLowerSet_faces q.property.1).2
        (Finset.insert_subset_iff.mpr ⟨hvq, heq⟩) (Finset.insert_nonempty v e.val), ?_⟩
      rw [Finset.card_insert_of_notMem hve, e.property.2]
    let ti : Triangle A := ⟨insert i e.val, n8 i hi.1 hi.2⟩
    let tj : Triangle A := ⟨insert j e.val, n8 j hj.1 hj.2⟩
    have htij : ti ≠ tj := by
      intro h
      have hm : i ∈ tj.val := congrArg Subtype.val h ▸ Finset.mem_insert_self i e.val
      exact hij ((Finset.mem_insert.mp hm).resolve_right hi.2)
    have hset : iRe A e q = {ti, tj} := by
      ext t
      simp only [iRe, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨het, htq⟩
        have iIR : (t.val \ e.val).card = 1 := by
          rw [Finset.card_sdiff_of_subset het, t.property.2, e.property.2]
        obtain ⟨v, hv⟩ := Finset.card_eq_one.mp iIR
        have bE0 : v ∈ t.val \ e.val := hv.symm ▸ Finset.mem_singleton_self v
        have hvq : v ∈ q.val \ e.val :=
          Finset.mem_sdiff.mpr ⟨htq (Finset.mem_sdiff.mp bE0).1,
            (Finset.mem_sdiff.mp bE0).2⟩
        have ht : insert v e.val = t.val := by
          rw [← Finset.singleton_union, ← hv, Finset.sdiff_union_of_subset het]
        rw [hdiff] at hvq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvq
        rcases hvq with rfl | rfl
        · exact Or.inl (Subtype.ext ht.symm)
        · exact Or.inr (Subtype.ext ht.symm)
      · rintro (rfl | rfl)
        · exact ⟨Finset.subset_insert i e.val, Finset.insert_subset_iff.mpr ⟨hi.1, heq⟩⟩
        · exact ⟨Finset.subset_insert j e.val, Finset.insert_subset_iff.mpr ⟨hj.1, heq⟩⟩
    rw [hset, Finset.card_pair htij]
  · rw [if_neg heq]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    exact heq ((Finset.mem_filter.mp ht).2.1.trans (Finset.mem_filter.mp ht).2.2)
theorem aa2U (z : Edge A → ZMod 2) :
    cMk A (ak5 A z) = 0 := by
  classical
  funext q
  rw [mQd]
  simp_rw [f8C]
  calc
    (∑ t ∈ f8E A q, ∑ e ∈ dYN A t, z e) =
        ∑ e : Edge A, ∑ t ∈ iRe A e q, z e := by
      simp only [f8E, dYN, iRe,
        Finset.sum_filter, Finset.ite_sum_zero]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro t _
      by_cases het : e.val ⊆ t.val <;> by_cases htq : t.val ⊆ q.val <;> simp [het, htq]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro e _
      rw [Finset.sum_const, aa2S]
      by_cases heq : e.val ⊆ q.val
      · rw [if_pos heq]
        exact CharTwo.two_nsmul (z e)
      · rw [if_neg heq, zero_nsmul]
theorem aa2V
    (z : Module.Dual (ZMod 2) (bgo A → ZMod 2)) :
    (ak5 A).dualMap ((cMk A).dualMap z) = 0 := by
  ext a
  change z (cMk A (ak5 A a)) = 0
  rw [aa2U, map_zero]
end PreAbstractSimplicialComplex.afK
end
section
open Set PreAbstractSimplicialComplex.afK
namespace Geometry.SimplicialComplex
variable {E Y : Type*} [Qa E] [Qc ℝ E]
  [Qf E] (K : SimplicialComplex ℝ E)
theorem mW9
    (a : Triangle K.toPreAbstractSimplicialComplex → Y)
    (hpure : ∀ t ∈ K.faces, ∃ q ∈ K.faces, t ⊆ q ∧ q.card = 3)
    {s : Finset E} (hcard : s.card < 3)
    (hconn : (K.aaQ s).lJ.pZ.Preconnected)
    (hnext : ∀ v : (K.aaQ s).vertices,
      ∀ q r : Triangle K.toPreAbstractSimplicialComplex,
        insert (v : E) s ⊆ q.val → insert (v : E) s ⊆ r.val → a q = a r)
    (q r : Triangle K.toPreAbstractSimplicialComplex)
    (hsq : s ⊆ q.val) (hsr : s ⊆ r.val) : a q = a r := by
  classical
  have aEF (v : (K.aaQ s).vertices) :
      ∃ c : Triangle K.toPreAbstractSimplicialComplex,
        insert (v : E) s ⊆ c.val := by
    have hv : insert (v : E) s ∈ K.faces := by
      simpa only [Finset.union_singleton] using v.property.2.2
    obtain ⟨t, ht, hvt, htc⟩ := hpure _ hv
    exact ⟨⟨t, ht, htc⟩, hvt⟩
  choose c hc using aEF
  have u6 {u v : (K.aaQ s).vertices}
      (huv : (K.aaQ s).lJ.pZ.Adj u v) :
      a (c u) = a (c v) := by
    have f95 : ({(u : E), (v : E)} : Finset E) ∈ (K.aaQ s).faces := by
      have hmap := huv.2
      change ({u, v} : Finset (K.aaQ s).vertices).map
        (Function.Embedding.subtype _) ∈ (K.aaQ s).faces at hmap
      simpa only [Finset.map_insert, Finset.map_singleton,
        Function.Embedding.coe_subtype] using hmap
    obtain ⟨t, ht, hst, htc⟩ := hpure _ f95.2.2
    let d : Triangle K.toPreAbstractSimplicialComplex := ⟨t, ht, htc⟩
    have hu : insert (u : E) s ⊆ d.val := Finset.insert_subset_iff.mpr
      ⟨hst (Finset.mem_union_right _ (Finset.mem_insert_self _ _)),
        (Finset.subset_union_left : s ⊆ s ∪ {(u : E), (v : E)}).trans hst⟩
    have hv : insert (v : E) s ⊆ d.val := Finset.insert_subset_iff.mpr
      ⟨hst (Finset.mem_union_right _ (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _))),
        (Finset.subset_union_left : s ⊆ s ∪ {(u : E), (v : E)}).trans hst⟩
    exact (hnext u (c u) d (hc u) hu).trans (hnext v d (c v) hv (hc v))
  have hconstant (u v : (K.aaQ s).vertices) : a (c u) = a (c v) := by
    obtain ⟨p⟩ := hconn u v
    induction p with
    | nil => rfl
    | cons h _ ih => exact (u6 h).trans ih
  have agu (t : Triangle K.toPreAbstractSimplicialComplex) (hst : s ⊆ t.val) :
      ∃ v : (K.aaQ s).vertices, insert (v : E) s ⊆ t.val := by
    obtain ⟨v, hvt, hvs⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show s.card < t.val.card by rw [t.property.2]; exact hcard)
    have mXa : v ∈ (K.aaQ s).vertices := by
      refine ⟨K.down_closed t.property.1 (Finset.singleton_subset_iff.mpr hvt)
        (Finset.singleton_nonempty v), Finset.disjoint_singleton_right.mpr hvs, ?_⟩
      exact K.down_closed t.property.1
        (Finset.union_subset hst (Finset.singleton_subset_iff.mpr hvt))
        (Finset.union_nonempty.mpr (Or.inr (Finset.singleton_nonempty v)))
    exact ⟨⟨v, mXa⟩, Finset.insert_subset_iff.mpr ⟨hvt, hst⟩⟩
  obtain ⟨u, hu⟩ := agu q hsq
  obtain ⟨v, hv⟩ := agu r hsr
  exact (hnext u q (c u) hu (hc u)).trans
    ((hconstant u v).trans (hnext v (c v) r (hc v) hv))
theorem abgp
    (a : Triangle K.toPreAbstractSimplicialComplex → Y)
    (hpure : ∀ t ∈ K.faces, ∃ q ∈ K.faces, t ⊆ q ∧ q.card = 3)
    (hconn : K.lJ.pZ.Preconnected)
    (abz : ∀ p ∈ K.vertices,
      (K.aaQ {p}).lJ.pZ.Preconnected)
    (u6 : ∀ t ∈ K.faces, t.card = 2 →
      ∀ q r : Triangle K.toPreAbstractSimplicialComplex,
        t ⊆ q.val → t ⊆ r.val → a q = a r)
    (q r : Triangle K.toPreAbstractSimplicialComplex) : a q = a r := by
  classical
  have bHA (v : K.vertices)
      (q r : Triangle K.toPreAbstractSimplicialComplex)
      (hvq : (v : E) ∈ q.val) (hvr : (v : E) ∈ r.val) : a q = a r := by
    apply K.mW9 a hpure
      (s := {(v : E)}) (by simp) (abz _ v.property) _ q r
      (Finset.singleton_subset_iff.mpr hvq) (Finset.singleton_subset_iff.mpr hvr)
    intro w u z hwu hwz
    have cEo : insert (w : E) {(v : E)} ∈ K.faces := by
      simpa only [Finset.union_singleton] using w.property.2.2
    have hwc : (insert (w : E) {(v : E)} : Finset E).card = 2 := by
      rw [Finset.card_insert_of_notMem
        (K.cwm {(v : E)} w.property).2, Finset.card_singleton]
    exact u6 _ cEo hwc u z hwu hwz
  have aEF (v : K.vertices) :
      ∃ c : Triangle K.toPreAbstractSimplicialComplex, (v : E) ∈ c.val := by
    obtain ⟨t, ht, hvt, htc⟩ := hpure _ v.property
    exact ⟨⟨t, ht, htc⟩, hvt (Finset.mem_singleton_self _)⟩
  choose c hc using aEF
  have hadj {u v : K.vertices} (huv : K.lJ.pZ.Adj u v) :
      a (c u) = a (c v) := by
    have f95 : ({(u : E), (v : E)} : Finset E) ∈ K.faces := by
      have hmap := huv.2
      change ({u, v} : Finset K.vertices).map
        (Function.Embedding.subtype _) ∈ K.faces at hmap
      simpa only [Finset.map_insert, Finset.map_singleton,
        Function.Embedding.coe_subtype] using hmap
    obtain ⟨t, ht, hvt, htc⟩ := hpure _ f95
    let d : Triangle K.toPreAbstractSimplicialComplex := ⟨t, ht, htc⟩
    have hu : (u : E) ∈ d.val := hvt (Finset.mem_insert_self _ _)
    have hv : (v : E) ∈ d.val := hvt (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    exact (bHA u (c u) d (hc u) hu).trans
      (bHA v d (c v) hv (hc v))
  have hconstant (u v : K.vertices) : a (c u) = a (c v) := by
    obtain ⟨p⟩ := hconn u v
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hadj h).trans ih
  obtain ⟨u, hu⟩ := K.nonempty_of_mem_faces q.property.1
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces r.property.1
  have huK : u ∈ K.vertices := K.down_closed q.property.1
    (Finset.singleton_subset_iff.mpr hu) (Finset.singleton_nonempty u)
  have hvK : v ∈ K.vertices := K.down_closed r.property.1
    (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  exact (bHA ⟨u, huK⟩ q (c ⟨u, huK⟩) hu (hc _)).trans
    ((hconstant ⟨u, huK⟩ ⟨v, hvK⟩).trans
      (bHA ⟨v, hvK⟩ (c ⟨v, hvK⟩) r (hc _) hv))
end Geometry.SimplicialComplex
end
section
open Set
open PreAbstractSimplicialComplex.afK
namespace AbstractSimplicialComplex
variable {ι : Type*} [Qf ι] (A : AbstractSimplicialComplex ι)
omit [Qf ι] in
theorem abgG (c : ZMod 2) :
    apR A.toPreAbstractSimplicialComplex (fun _ => c) = 0 := by
  classical
  funext e
  rw [e2o]
  obtain ⟨i, j, hij, he⟩ := Finset.card_eq_two.mp e.property.2
  rw [he, Finset.sum_pair hij]
  exact CharTwo.add_self_eq_zero c
theorem abgH (hconn : A.pZ.Preconnected)
    {a : ι → ZMod 2}
    (ha : a ∈ LinearMap.ker (apR A.toPreAbstractSimplicialComplex))
    (u v : ι) : a u = a v := by
  have ha' : apR A.toPreAbstractSimplicialComplex a = 0 := ha
  have u6 {i j : ι} (hij : A.pZ.Adj i j) : a i = a j := by
    let e : Edge A.toPreAbstractSimplicialComplex :=
      ⟨{i, j}, hij.2, Finset.card_pair hij.1⟩
    have hz := congrFun ha' e
    rw [e2o] at hz
    change (∑ v ∈ ({i, j} : Finset ι), a v) = 0 at hz
    rw [Finset.sum_pair hij.1] at hz
    exact CharTwo.add_eq_zero.mp hz
  obtain ⟨p⟩ := hconn u v
  induction p with
  | nil => rfl
  | cons h _ ih => exact (u6 h).trans ih
noncomputable def abgI (hconn : A.pZ.Preconnected) (v0 : ι) :
    LinearMap.ker (apR A.toPreAbstractSimplicialComplex) ≃ₗ[ZMod 2] ZMod 2 where
  toFun a := a.val v0
  invFun c := ⟨fun _ => c, A.abgG c⟩
  left_inv a := by
    apply Subtype.ext
    funext v
    exact A.abgH hconn a.property v0 v
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem f9e (hconn : A.pZ.Connected) :
    Module.finrank (ZMod 2)
      (LinearMap.ker (apR A.toPreAbstractSimplicialComplex)) = 1 := by
  let v0 : ι := Classical.choice hconn.nonempty
  simpa using (A.abgI hconn.preconnected v0).finrank_eq
variable [Fintype ι]
theorem q7U (hconn : A.pZ.Connected)
    (aJE : LinearMap.ker (ak5 A.toPreAbstractSimplicialComplex) =
      LinearMap.range (apR A.toPreAbstractSimplicialComplex)) :
    Module.finrank (ZMod 2)
        (LinearMap.range (ak5 A.toPreAbstractSimplicialComplex)) +
        Nat.card ι = Nat.card (Edge A.toPreAbstractSimplicialComplex) + 1 := by
  classical
  have h0 := (apR A.toPreAbstractSimplicialComplex).finrank_range_add_finrank_ker
  rw [A.f9e hconn, Module.finrank_pi] at h0
  have h1 := (ak5 A.toPreAbstractSimplicialComplex).finrank_range_add_finrank_ker
  rw [aJE, Module.finrank_pi] at h1
  simp only [Nat.card_eq_fintype_card]
  omega
end AbstractSimplicialComplex
end
section
open Set
open scoped BigOperators
namespace PreAbstractSimplicialComplex.afK
variable {ι : Type*} (A : Qg ι)
open Classical in
noncomputable def b3u (z : Edge A → ZMod 2) (i j : ι) : ZMod 2 :=
  if hij : i = j then 0 else
    if n8 : {i, j} ∈ A.faces then z (cEC A i j n8 hij) else 0
theorem iSB (z : Edge A → ZMod 2) (i : ι) : b3u A z i i = 0 := by
  simp [b3u]
open Classical in
theorem fvx (z : Edge A → ZMod 2) (i j : ι)
    (n8 : {i, j} ∈ A.faces) (hne : i ≠ j) :
    b3u A z i j = z (cEC A i j n8 hne) := by
  simp only [b3u, dif_neg hne, dif_pos n8]
theorem abgD (z : Edge A → ZMod 2) (i j : ι) :
    b3u A z i j = b3u A z j i := by
  classical
  by_cases hij : i = j
  · subst j
    rfl
  · by_cases n8 : {i, j} ∈ A.faces
    · have cEy : {j, i} ∈ A.faces := (Finset.pair_comm i j) ▸ n8
      rw [fvx A z i j n8 hij, fvx A z j i cEy (Ne.symm hij)]
      exact congrArg z (Subtype.ext (Finset.pair_comm i j))
    · have cEy : {j, i} ∉ A.faces := (Finset.pair_comm i j) ▸ n8
      simp only [b3u, dif_neg hij, dif_neg (Ne.symm hij), dif_neg n8,
        dif_neg cEy]
variable [Fintype ι]
theorem abgE (z : Edge A → ZMod 2) (hz : ak5 A z = 0)
    {s : Finset ι} (hs : s ∈ A.faces) {i j k : ι}
    (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s) :
    b3u A z i j + b3u A z j k = b3u A z i k := by
  classical
  by_cases hij : i = j
  · subst j
    rw [iSB, zero_add]
  by_cases hjk : j = k
  · subst k
    rw [iSB, add_zero]
  by_cases hik : i = k
  · subst k
    rw [iSB, abgD A z j i, CharTwo.add_self_eq_zero]
  have htri : {i, j, k} ∈ A.faces :=
    (A.isRelLowerSet_faces hs).2 (by
      simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
        And.intro hi (And.intro hj hk)) (Finset.insert_nonempty _ _)
  let t : Triangle A := ⟨{i, j, k}, htri, by simp [hij, hik, hjk]⟩
  have q73 := e2n A hs hi hj
  have q74 := e2n A hs hj hk
  have q75 := e2n A hs hi hk
  let eij := cEC A i j q73 hij
  let ejk := cEC A j k q74 hjk
  let eik := cEC A i k q75 hik
  have hzt : ak5 A z t = 0 := congrFun hz t
  rw [q1j A z t rfl hij hik hjk eij ejk eik rfl rfl rfl] at hzt
  rw [fvx A z i j q73 hij, fvx A z j k q74 hjk,
    fvx A z i k q75 hik]
  simpa only [CharTwo.neg_eq] using (eq_neg_iff_add_eq_zero.mpr hzt)
noncomputable def ci9 (z : Edge A → ZMod 2)
    (hz : ak5 A z = 0) : A.aAa where
  value := b3u A z
  diagonal := iSB A z
  compose := fun _ hs _ hi _ hj _ hk => abgE A z hz hs hi hj hk
theorem f8z (z : Edge A → ZMod 2)
    (hz : ak5 A z = 0) (hc : (ci9 A z hz).IsCoboundary) :
    z ∈ LinearMap.range (apR A) := by
  classical
  obtain ⟨a, ha⟩ := hc
  refine ⟨a, funext fun e => ?_⟩
  obtain ⟨i, j, hij, he⟩ := Finset.card_eq_two.mp e.property.2
  have hi : i ∈ e.val := by rw [he]; simp
  have hj : j ∈ e.val := by rw [he]; simp
  have n8 : {i, j} ∈ A.faces := he ▸ e.property.1
  have hvalue := ha e.val e.property.1 i hi j hj
  change b3u A z i j = a i + a j at hvalue
  rw [fvx A z i j n8 hij] at hvalue
  have heq : e = cEC A i j n8 hij := Subtype.ext he
  rw [heq, gTP]
  exact hvalue.symm
end PreAbstractSimplicialComplex.afK
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem fs5 (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (A : E →ᵃ[ℝ] ℝ) (a b : ℝ) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧
      L.space = K.space ∩ {x | A x ∈ Icc a b} := by
  classical
  let B := AffineMap.const ℝ E a - A
  let C := A - AffineMap.const ℝ E b
  obtain ⟨L, hL, oD⟩ := K.bKa hK {B, C}
  refine ⟨L, hL, oD.trans ?_⟩
  congr 1
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
    forall_eq, mem_ofPred_eq]
  change (a - A x ≤ 0 ∧ A x - b ≤ 0) ↔ A x ∈ Icc a b
  simp only [sub_nonpos, mem_Icc]
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry
variable {E F G : Type*} [Qa E] [Qc ℝ E]
  [Qa F] [Qc ℝ F]
  [Qa G] [Qc ℝ G]
def fF (f : E → F) (s : Set E) : Prop :=
  ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧ K.space = s ∧ K.n9 f
variable {f f' : E → F} {g : F → G} {s : Set E} {t : Set F}
theorem SimplicialComplex.n9.afb
    {K : SimplicialComplex ℝ E} (hf : K.n9 f) (hK : K.faces.Finite) :
    fF f K.space := ⟨K, hK, rfl, hf⟩
theorem fF.congr (hf : fF f s)
    (heq : EqOn f f' s) : fF f' s := by
  obtain ⟨K, hK, rfl, q7⟩ := hf
  exact ⟨K, hK, rfl, q7.congr heq⟩
theorem fF.isCompact (hf : fF f s) :
    Qi s := by
  obtain ⟨K, hK, rfl, _⟩ := hf
  exact K.adC hK
theorem fF.continuousOn (hf : fF f s) :
    ContinuousOn f s := by
  obtain ⟨K, hK, rfl, q7⟩ := hf
  exact q7.continuousOn hK
theorem fF.comp [FiniteDimensional ℝ F]
    (hg : fF g t) (hf : fF f s)
    (hmap : MapsTo f s t) : fF (g ∘ f) s := by
  classical
  obtain ⟨K, hK, rfl, q7⟩ := hf
  obtain ⟨L, hL, rfl, ac2c⟩ := hg
  let N := hK.toFinset.sup Finset.card
  have hN (r : Finset E) (hr : r ∈ K.faces) : r.card ≤ N + 1 :=
    (Finset.le_sup (hK.mem_toFinset.mpr hr)).trans (Nat.le_succ N)
  obtain ⟨R, hR, hRK, _, hcomp⟩ :=
    q7.rMO ac2c hK hL hmap hN
  exact ⟨R, hR, hRK.aaN, hcomp⟩
theorem fF.restrict [FiniteDimensional ℝ E]
    (hf : fF f s) (J : SimplicialComplex ℝ E)
    (hJ : J.faces.Finite) (hJs : J.space ⊆ s) :
    fF f J.space := by
  obtain ⟨K, hK, rfl, q7⟩ := hf
  obtain ⟨R, hR, hRJ, href⟩ :=
    J.iLY K hJ hK hJs
  exact ⟨R, hR, hRJ.aaN, q7.cVI href⟩
theorem fF.inverse [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] (hf : fF f s)
    {g : F → E} (hleft : LeftInvOn g f s) :
    fF g (f '' s) := by
  obtain ⟨K, hK, rfl, q7⟩ := hf
  exact ⟨q7.afc hleft.injOn,
    q7.apx _ hK, q7.akX _,
    q7.iYx hleft.injOn hleft⟩
end Geometry
end
section
open Set Topology
namespace Geometry
variable {E F G : Type*} [Qa E] [Qc ℝ E]
  [Qa F] [Qc ℝ F]
  [Qa G] [Qc ℝ G]
def k7 (f : E → F) (U : Set E) : Prop :=
  ∀ x ∈ U, ∃ K : SimplicialComplex ℝ E,
    K.faces.Finite ∧ x ∈ interior K.space ∧ K.space ⊆ U ∧ K.n9 f
variable {f g : E → F} {U V : Set E}
theorem k7.isOpen (hf : k7 f U) : IsOpen U := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨K, _, hxK, hKU, _⟩ := hf x hx
  exact Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hxK) hKU
theorem k7.continuousOn (hf : k7 f U) :
    ContinuousOn f U := by
  intro x hx
  obtain ⟨K, hK, hxK, _, hfK⟩ := hf x hx
  exact ((hfK.continuousOn hK).continuousAt
    (mem_interior_iff_mem_nhds.mp hxK)).continuousWithinAt
theorem k7.congr (hf : k7 f U)
    (hfg : EqOn f g U) : k7 g U := by
  intro x hx
  obtain ⟨K, hK, hxK, hKU, hfK⟩ := hf x hx
  exact ⟨K, hK, hxK, hKU, hfK.congr (hfg.mono hKU)⟩
theorem k7.locality
    (hf : ∀ x ∈ U, ∃ V : Set E, x ∈ V ∧ k7 f (U ∩ V)) :
    k7 f U := by
  intro x hx
  obtain ⟨V, hxV, hV⟩ := hf x hx
  obtain ⟨K, hK, hxK, hKU, hfK⟩ := hV x ⟨hx, hxV⟩
  exact ⟨K, hK, hxK, fun _ hy => (hKU hy).1, hfK⟩
variable [FiniteDimensional ℝ E]
theorem k7.mono (hf : k7 f U)
    (hV : IsOpen V) (hVU : V ⊆ U) : k7 f V := by
  intro x hx
  obtain ⟨K, hK, hxK, _, hfK⟩ := hf x (hVU hx)
  obtain ⟨R, hR, hxR, hRV, hfR⟩ := hfK.e3k hK
    isCompact_singleton hV (singleton_subset_iff.mpr ⟨hxK, hx⟩)
  exact ⟨R, hR, hxR (mem_singleton x), fun _ hy => (hRV hy).2, hfR⟩
theorem adV (a : E →ᴬ[ℝ] F) (hU : IsOpen U) :
    k7 a U := by
  intro x hx
  obtain ⟨K, hK, hxK, hKU⟩ := SimplicialComplex.a3s
    isCompact_singleton hU (singleton_subset_iff.mpr hx)
  exact ⟨K, hK, hxK (mem_singleton x), hKU, K.wY a⟩
variable [FiniteDimensional ℝ F]
theorem k7.comp {g : F → G} {V : Set F}
    (hg : k7 g V) (hf : k7 f U) :
    k7 (g ∘ f) (U ∩ f ⁻¹' V) := by
  classical
  intro x hx
  obtain ⟨K, hK, hxK, hKU, hfK⟩ := hf x hx.1
  obtain ⟨L, hL, hfxL, hLV, hgL⟩ := hg (f x) hx.2
  have hO : IsOpen (interior K.space ∩ f ⁻¹' interior L.space) :=
    ((hfK.continuousOn hK).mono interior_subset).isOpen_inter_preimage
      isOpen_interior isOpen_interior
  obtain ⟨R, hR, hxR, hRO, hfR⟩ := hfK.e3k hK
    isCompact_singleton hO (singleton_subset_iff.mpr ⟨hxK, hxK, hfxL⟩)
  let N := hR.toFinset.sup Finset.card
  have hN (s : Finset E) (hs : s ∈ R.faces) : s.card ≤ N + 1 :=
    (Finset.le_sup (hR.mem_toFinset.mpr hs)).trans (Nat.le_succ N)
  obtain ⟨T, hT, hTR, _, hcomp⟩ := hfR.rMO hgL hR hL
    (fun _ hy => interior_subset (hRO hy).2.2) hN
  refine ⟨T, hT, ?_, ?_, hcomp⟩
  · rw [hTR.aaN]
    exact hxR (mem_singleton x)
  · intro y hy
    have hyR : y ∈ R.space := hTR.aaN ▸ hy
    exact ⟨hKU (interior_subset (hRO hyR).1),
      hLV (interior_subset (hRO hyR).2.2)⟩
end Geometry
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]
noncomputable def ai9 (L : SimplicialComplex ℝ E) :
    SimplicialComplex ℝ E :=
  K.aaB.ayT
    {x | ∃ s ∈ K.faces, (∃ v ∈ s, v ∈ L.vertices) ∧ s.centroid ℝ id = x}
theorem kiK (L : SimplicialComplex ℝ E) :
    (K.ai9 L).faces.Finite :=
  K.aaB.bUR _ K.buk
theorem bJ4 (L : SimplicialComplex ℝ E) :
    K.ai9 L ≤ K.aaB :=
  K.aaB.ciX _
theorem mVD
    {L : SimplicialComplex ℝ E} [Finite L.faces] (hLK : L ≤ K)
    {t : Finset E} (ht : t ∈ K.aaB.faces)
    (hne : (convexHull ℝ (t : Set E) ∩ L.space).Nonempty) :
    t ∈ (K.ai9 L).faces := by
  classical
  let : Fintype L.faces := Fintype.ofFinite L.faces
  obtain ⟨x, hxt, hxL⟩ := hne
  have hxL' : x ∈ L.aaB.space :=
    L.azA.aaN.symm ▸ hxL
  obtain ⟨u, hu, hxu⟩ := mem_space_iff.mp hxL'
  have hux : x ∈ convexHull ℝ ((t : Set E) ∩ (u : Set E)) :=
    K.aaB.inter_subset_convexHull ht
      (L.c44 hLK hu) ⟨hxt, hxu⟩
  obtain ⟨z, hzt, hzu⟩ := convexHull_nonempty_iff.mp ⟨x, hux⟩
  have hzL : z ∈ L.aaB.vertices :=
    L.aaB.down_closed hu (Finset.singleton_subset_iff.mpr hzu)
      (Finset.singleton_nonempty z)
  obtain ⟨a, ha, q7, hchain, heq⟩ :=
    (K.bD8 t).mp ht
  obtain ⟨tau, kB, dSh⟩ := Finset.mem_image.mp (heq ▸ hzt)
  have nmz : tau ∈ L.faces :=
    (K.kkQ hLK ⟨tau, q7 tau kB⟩).mp
      (dSh.symm ▸ hzL)
  refine ⟨ht, ?_⟩
  intro y hy
  obtain ⟨s, hs, hcs⟩ := Finset.mem_image.mp (heq ▸ hy)
  refine ⟨s, q7 s hs, ?_, hcs⟩
  rcases hchain s hs tau kB with hst | hts
  · obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces (q7 s hs)
    exact ⟨v, hv, L.down_closed nmz (Finset.singleton_subset_iff.mpr (hst hv))
      (Finset.singleton_nonempty v)⟩
  · obtain ⟨v, hv⟩ := L.nonempty_of_mem_faces nmz
    exact ⟨v, hts hv, L.down_closed nmz (Finset.singleton_subset_iff.mpr hv)
      (Finset.singleton_nonempty v)⟩
theorem c4t
    {L : SimplicialComplex ℝ E} [Finite L.faces] (hLK : L ≤ K) :
    L.space ⊆ (K.ai9 L).space := by
  intro x hx
  have hxK : x ∈ K.space := by
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    exact K.convexHull_subset_space (hLK hs) hxs
  have hxK' : x ∈ K.aaB.space :=
    K.azA.aaN.symm ▸ hxK
  obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hxK'
  exact (K.ai9 L).convexHull_subset_space
    (K.mVD hLK ht ⟨x, hxt, hx⟩) hxt
theorem f5U
    {L : SimplicialComplex ℝ E} [Finite L.faces] (hLK : L ≤ K) :
    ∃ U : Set E, IsOpen U ∧ L.space ⊆ U ∧
      U ∩ K.space ⊆ (K.ai9 L).space := by
  classical
  let B : Set (Finset E) :=
    {t | t ∈ K.aaB.faces ∧ t ∉ (K.ai9 L).faces}
  have hB : B.Finite := K.buk.subset (fun _ ht => ht.1)
  let bad : Set E := ⋃ t ∈ B, convexHull ℝ (t : Set E)
  have hbad : IsClosed bad := hB.isClosed_biUnion
    (fun t _ => t.finite_toSet.isClosed_convexHull ℝ)
  refine ⟨badᶜ, hbad.isOpen_compl, ?_, ?_⟩
  · intro x hx hxb
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hxb
    exact ht.2 (K.mVD hLK ht.1 ⟨x, hxt, hx⟩)
  · rintro x ⟨hx, hxK⟩
    have hxK' : x ∈ K.aaB.space :=
      K.azA.aaN.symm ▸ hxK
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hxK'
    have htN : t ∈ (K.ai9 L).faces := by
      by_contra hnot
      exact hx (mem_iUnion₂.mpr ⟨t, ⟨ht, hnot⟩, hxt⟩)
    exact (K.ai9 L).convexHull_subset_space htN hxt
end Geometry.SimplicialComplex
end
section
open Set
open scoped BigOperators
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
theorem ac3p
    (K : SimplicialComplex ℝ E)
    (hK : LocallyFinite (fun s : K.faces => convexHull ℝ (s.val : Set E)))
    {N : ℕ} (hN : ∀ s ∈ K.faces, s.card ≤ N + 1) (A : E →ᵃ[ℝ] ℝ) :
    ∃ D : SimplicialComplex ℝ E,
      LocallyFinite (fun s : D.faces => convexHull ℝ (s.val : Set E)) ∧
      D.aqi K ∧ (∀ s ∈ D.faces, s.card ≤ N + 1) ∧
      D.aTV A := by
  classical
  have akf (s : K.faces) : ∃ c : E,
      (∃ w : E → ℝ, (∀ v ∈ s.val, 0 < w v) ∧
        (∑ v ∈ s.val, w v) = 1 ∧ (∑ v ∈ s.val, w v • v) = c) ∧
      ((∃ z : E, (∃ w : E → ℝ, (∀ v ∈ s.val, 0 < w v) ∧
        (∑ v ∈ s.val, w v) = 1 ∧ (∑ v ∈ s.val, w v • v) = z) ∧ A z = 0) →
        A c = 0) := by
    by_cases hz : ∃ z : E, (∃ w : E → ℝ, (∀ v ∈ s.val, 0 < w v) ∧
      (∑ v ∈ s.val, w v) = 1 ∧ (∑ v ∈ s.val, w v • v) = z) ∧ A z = 0
    · obtain ⟨z, hw, hAz⟩ := hz
      exact ⟨z, hw, fun _ => hAz⟩
    · have hs := K.nonempty_of_mem_faces s.property
      refine ⟨s.val.centroid ℝ id, ⟨s.val.centroidWeights ℝ, ?_,
        s.val.sum_centroidWeights_eq_one_of_nonempty ℝ hs, ?_⟩, fun h => (hz h).elim⟩
      · intro v _
        simp only [Finset.centroidWeights_apply, inv_pos]
        exact_mod_cast hs.card_pos
      · rw [Finset.e33 _ hs]
        simp only [Finset.centroidWeights_apply, Finset.smul_sum, id_eq]
  choose c₀ hc₀ hz₀ using akf
  let c (s : Finset E) : E := if hs : s ∈ K.faces then c₀ ⟨s, hs⟩ else 0
  have hc (s : Finset E) (hs : s ∈ K.faces) :
      ∃ w : E → ℝ, (∀ v ∈ s, 0 < w v) ∧
        (∑ v ∈ s, w v) = 1 ∧ (∑ v ∈ s, w v • v) = c s := by
    simpa only [c, dif_pos hs] using hc₀ ⟨s, hs⟩
  have hz (s : Finset E) (hs : s ∈ K.faces) :
      (∃ z : E, (∃ w : E → ℝ, (∀ v ∈ s, 0 < w v) ∧
        (∑ v ∈ s, w v) = 1 ∧ (∑ v ∈ s, w v • v) = z) ∧ A z = 0) → A (c s) = 0 := by
    simpa only [c, dif_pos hs] using hz₀ ⟨s, hs⟩
  obtain ⟨D, hDK, hD⟩ := K.ac3q c hc
  have aWL (s : Finset E) (hs : s ∈ K.faces) : c s ∈ convexHull ℝ (s : Set E) := by
    obtain ⟨w, hw, hsum, hval⟩ := hc s hs
    exact Finset.mem_convexHull'.mpr ⟨w, fun v hv => (hw v hv).le, hsum, hval⟩
  refine ⟨D, ac3r aWL (fun t ht => (hD t).mp ht) hK,
    hDK, ac3s (fun t ht => (hD t).mp ht) hN, ?_⟩
  intro t ht
  obtain ⟨a, _, q7, hchain, rfl⟩ := (hD t).mp ht
  have hpair (s : Finset E) (hs : s ∈ a) (u : Finset E) (hu : u ∈ a) :
      (A (c s) ≤ 0 ∧ A (c u) ≤ 0) ∨ (0 ≤ A (c s) ∧ 0 ≤ A (c u)) := by
    rcases hchain s hs u hu with h | h
    · exact Finset.kvY h A (hc s (q7 s hs))
        (hc u (q7 u hu)) (hz u (q7 u hu))
    · exact (Finset.kvY h A (hc u (q7 u hu))
        (hc s (q7 s hs)) (hz s (q7 s hs))).imp And.symm And.symm
  by_cases hpos : ∃ s ∈ a, 0 < A (c s)
  · obtain ⟨s, hs, hAs⟩ := hpos
    right
    apply convexHull_min _ ((convex_Ici (0 : ℝ)).affine_preimage A)
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    rcases hpair s hs u hu with h | h
    · exact (not_lt_of_ge h.1 hAs).elim
    · exact h.2
  · left
    apply convexHull_min _ ((convex_Iic (0 : ℝ)).affine_preimage A)
    intro x hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    exact le_of_not_gt (fun h => hpos ⟨s, hs, h⟩)
theorem rmP
    (K : SimplicialComplex ℝ E)
    (hK : LocallyFinite (fun s : K.faces => convexHull ℝ (s.val : Set E)))
    {N : ℕ} (hN : ∀ s ∈ K.faces, s.card ≤ N + 1) (H : Finset (E →ᵃ[ℝ] ℝ)) :
    ∃ D : SimplicialComplex ℝ E,
      LocallyFinite (fun s : D.faces => convexHull ℝ (s.val : Set E)) ∧
      D.aqi K ∧ (∀ s ∈ D.faces, s.card ≤ N + 1) ∧
      ∀ A ∈ H, D.aTV A := by
  classical
  induction H using Finset.induction_on with
  | empty => exact ⟨K, hK, aqi.refl K, hN, by simp⟩
  | @insert A H _ ih =>
    obtain ⟨L, hL, hLK, hLN, hLH⟩ := ih
    obtain ⟨D, hD, hDL, hDN, hDA⟩ :=
      L.ac3p hL hLN A
    refine ⟨D, hD, hDL.trans hLK, hDN, ?_⟩
    intro B hB
    rcases Finset.mem_insert.mp hB with rfl | hB
    · exact hDA
    · exact hDL.eEk (hLH B hB)
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry
variable (E : Type*) [Qa E] [Qc ℝ E]
structure aIv where
  carrier : Set E
  height : E →ᵃ[ℝ] ℝ
  aDx : ℝ → ℕ
  presentation : ∀ c,
    aP9 (carrier ∩ {x | height x = c}) (aDx c)
  finite_support : (Function.support aDx).Finite
variable {E}
namespace aIv
noncomputable def complexity (P : aIv E) : ℕ :=
  ∑ c ∈ P.finite_support.toFinset, P.aDx c
theorem acMM (P : aIv E) (c : ℝ) :
    P.aDx c ≤ P.complexity := by
  classical
  by_cases hc : P.aDx c = 0
  · rw [hc]
    exact Nat.zero_le _
  · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (P.finite_support.mem_toFinset.mpr hc)
theorem rHJ (P : aIv E) :
    P.complexity = 0 ↔ ∀ c, P.aDx c = 0 := by
  classical
  constructor
  · intro h c
    exact Nat.eq_zero_of_le_zero (h ▸ P.acMM c)
  · intro h
    simp only [complexity, h, Finset.sum_const_zero]
theorem acMN (P : aIv E)
    (hP : P.complexity ≠ 0) : ∃ c : ℝ, P.aDx c ≠ 0 := by
  classical
  by_contra h
  push Not at h
  exact hP (P.rHJ.mpr h)
variable [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem abSh {Admissible : aIv E → Prop}
    {Q : Set E → Prop}
    (base : ∀ P, Admissible P → (∀ c, P.aDx c = 0) → Q P.carrier)
    (split : ∀ P, Admissible P → ∀ c, P.aDx c ≠ 0 →
      ∃ L R : aIv E,
        Admissible L ∧ Admissible R ∧
        L.complexity + R.complexity < P.complexity ∧
        (Q L.carrier → Q R.carrier → Q P.carrier))
    (P : aIv E) (hP : Admissible P) : Q P.carrier := by
  have hrec : ∀ k : ℕ, ∀ T : aIv E,
      T.complexity = k → Admissible T → Q T.carrier := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro T hTk hT
        by_cases hz : T.complexity = 0
        · exact base T hT (T.rHJ.mp hz)
        · obtain ⟨c, hc⟩ := T.acMN hz
          obtain ⟨L, R, hL, hR, hlt, assemble⟩ := split T hT c hc
          have hLlt : L.complexity < k := by omega
          have dl9 : R.complexity < k := by omega
          exact assemble (ih L.complexity hLlt L rfl hL)
            (ih R.complexity dl9 R rfl hR)
  exact hrec P.complexity P rfl hP
end aIv
end Geometry
end
section
open Set Geometry NormedSpace
namespace AbstractSimplicialComplex
variable {ι E F : Type*} [Finite ι] [Qa E] [Qc ℝ E]
  [Qa F] [Qc ℝ F]
theorem rFt (A : AbstractSimplicialComplex ι)
    (b : Module.Basis ι ℝ E) (Q : E →L[ℝ] F)
    (hQ : InjOn Q (A.dva b).cone.space) :
    A.bVf (fun i => Q (b i)) := by
  classical
  let v := A.dva b
  let K := v.complex
  have frN : ∀ s ∈ A.faces,
      convexHull ℝ (insert 0 (b '' (s : Set ι))) ⊆ v.cone.space := by
    intro s hs
    rw [v.i3Q]
    exact subset_iUnion₂_of_subset s (mem_insert_of_mem _ hs) Subset.rfl
  have hbase : K.space ⊆ v.cone.space := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
    exact SimplicialComplex.convexHull_subset_space
      (SimplicialComplex.dhh v.ekn v.fy6 hs) hxs
  have hzero : (0 : E) ∈ v.cone.space :=
    SimplicialComplex.vertices_subset_space
      (SimplicialComplex.dJm
        v.ekn v.fy6)
  have aeu : ∀ i, b i ∈ v.cone.space := by
    intro i
    apply hbase
    apply SimplicialComplex.vertices_subset_space
    rw [v.rGN]
    exact mem_range_self i
  have hspan : ∀ t ∈ K.faces, InjOn Q (Submodule.span ℝ (t : Set E)) := by
    intro t ht
    rw [v.gZ6] at ht
    obtain ⟨s, hs, hts⟩ := ht
    change (t : Set E) = b '' (s : Set ι) at hts
    rw [hts]
    exact b.acKn Q (hQ.mono (frN s hs))
  let L := K.i3R v.ekn Q hspan (hQ.mono hbase)
  have q7 : L.faces = {t : Finset F |
      ∃ s ∈ A.faces, (t : Set F) = (fun i => Q (b i)) '' (s : Set ι)} := by
    rw [SimplicialComplex.kue, v.gZ7, Set.image_image]
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, hs, by simp only [Finset.coe_image, Set.image_image]; rfl⟩
    · rintro ⟨s, hs, he⟩
      refine ⟨s, hs, Finset.coe_injective ?_⟩
      simpa only [Finset.coe_image, Set.image_image] using
        (show (fun i => Q (v.val i)) '' (s : Set ι) = (t : Set F) from he.symm)
  refine ⟨fun i j he => b.injective (hQ (aeu i) (aeu j) he), L, q7,
    fun t ht => SimplicialComplex.acKo
      v.ekn Q hspan (hQ.mono hbase) ht, ?_⟩
  intro x hx y hy he
  rw [SimplicialComplex.acKp] at hx hy
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨w, hw, rfl⟩ := hy
  obtain ⟨s', hs', hus⟩ := SimplicialComplex.mem_space_iff.mp hu
  obtain ⟨t', ht', hwt⟩ := SimplicialComplex.mem_space_iff.mp hw
  have hu0 : u ≠ 0 := fun he =>
    (v.ekn s' hs').b8f (he ▸ hus)
  have hw0 : w ≠ 0 := fun he =>
    (v.ekn t' ht').b8f (he ▸ hwt)
  have hQu : Q u ≠ 0 := fun he => hu0 (hQ (hbase hu) hzero (he.trans (map_zero Q).symm))
  have hQw : Q w ≠ 0 := fun he => hw0 (hQ (hbase hw) hzero (he.trans (map_zero Q).symm))
  rw [v.gZ6] at hs' ht'
  obtain ⟨s, hs, hss'⟩ := hs'
  obtain ⟨t, ht, htt'⟩ := ht'
  have huc : u ∈ b.eEY (s : Set ι) := by
    rw [b.i3S, ← ConvexCone.e5N]
    apply ConvexCone.subset_hull
    exact convexHull_mono (subset_insert 0 (b '' (s : Set ι))) (hss' ▸ hus)
  have hwc : w ∈ b.eEY (t : Set ι) := by
    rw [b.i3S, ← ConvexCone.e5N]
    apply ConvexCone.subset_hull
    exact convexHull_mono (subset_insert 0 (b '' (t : Set ι))) (htt' ▸ hwt)
  have hru : 0 < ‖Q u‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hQu)
  have hrw : 0 < ‖Q w‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hQw)
  have hdir : ‖Q u‖⁻¹ • u = ‖Q w‖⁻¹ • w := by
    apply sub_eq_zero.mp
    apply b.nje (s := s) (t := t) Q
      (hQ.mono (union_subset (frN s hs) (frN t ht)))
    · exact (b.njf _ _ _).mpr
        ⟨_, (b.eEY s).smul_mem hru huc,
          _, (b.eEY t).smul_mem hrw hwc, rfl⟩
    · simpa only [map_sub, map_smul, NormedSpace.normalize] using sub_eq_zero.mpr he
  have hnorm : normalize u = normalize w := by
    calc
      normalize u = normalize (‖Q u‖⁻¹ • u) := (normalize_smul_of_pos hru u).symm
      _ = normalize (‖Q w‖⁻¹ • w) := congrArg NormedSpace.normalize hdir
      _ = normalize w := normalize_smul_of_pos hrw w
  exact congrArg Q (v.fy6 hu hw hnorm)
end AbstractSimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
  [Qf E] [Qf F] {K : SimplicialComplex ℝ E} {f : E → F}
omit [Qf E] in
theorem n9.aNm (hf : K.n9 f)
    (hinj : InjOn f K.space) {s : Finset E} (hs : (s : Set E) ⊆ K.space) :
    s.image f ∈ (hf.afc hinj).faces ↔ s ∈ K.faces := by
  rw [hf.aq0 hinj]
  constructor
  · rintro ⟨t, ht, he⟩
    have hset : f '' (t : Set E) = f '' (s : Set E) := by
      simpa only [Finset.coe_image] using congrArg (fun u : Finset F => (u : Set F)) he
    have hts := (hinj.image_eq_image_iff (K.subset_space ht) hs).mp hset
    exact Finset.coe_injective hts ▸ ht
  · exact fun hs => ⟨s, hs, rfl⟩
omit [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F] [Qf E] in
private theorem rIh (hinj : InjOn f K.space) {s t : Finset E}
    (hs : (s : Set E) ⊆ K.space) (ht : (t : Set E) ⊆ K.space) :
    Disjoint (s.image f) (t.image f) ↔ Disjoint s t := by
  constructor
  · intro h
    exact Finset.disjoint_left.mpr fun x hx hy => Finset.disjoint_left.mp h
      (Finset.mem_image.mpr ⟨x, hx, rfl⟩) (Finset.mem_image.mpr ⟨x, hy, rfl⟩)
  · intro h
    apply Finset.disjoint_left.mpr
    intro y hy hz
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
    obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp hz
    have he := hinj (hs hx) (ht hz) (hxy.trans hzy.symm)
    exact Finset.disjoint_left.mp h hx (he.symm ▸ hz)
theorem n9.rHw (hf : K.n9 f)
    (hinj : InjOn f K.space) {s : Finset E} (hs : s ∈ K.faces) :
    ((hf.afc hinj).ags (s.image f)).faces =
      (fun t : Finset E => t.image f) '' (K.ags s).faces := by
  ext u
  constructor
  · rintro ⟨hu, hsu⟩
    rw [hf.aq0 hinj] at hu
    obtain ⟨t, ht, rfl⟩ := hu
    refine ⟨t, ⟨ht, ?_⟩, rfl⟩
    apply (hf.aNm hinj
      (show ((s ∪ t : Finset E) : Set E) ⊆ K.space by
        simpa only [Finset.coe_union] using
          union_subset (K.subset_space hs) (K.subset_space ht))).mp
    simpa only [Finset.image_union] using hsu
  · rintro ⟨t, ⟨ht, hst⟩, rfl⟩
    refine ⟨(hf.aNm hinj (K.subset_space ht)).mpr ht, ?_⟩
    simpa only [Finset.image_union] using
      (hf.aNm hinj (K.subset_space hst)).mpr hst
theorem n9.acL7 (hf : K.n9 f)
    (hinj : InjOn f K.space) {s : Finset E} (hs : s ∈ K.faces) :
    ((hf.afc hinj).aaQ (s.image f)).faces =
      (fun t : Finset E => t.image f) '' (K.aaQ s).faces := by
  ext u
  constructor
  · rintro ⟨hu, hd, hsu⟩
    rw [hf.aq0 hinj] at hu
    obtain ⟨t, ht, rfl⟩ := hu
    refine ⟨t, ⟨ht, (rIh hinj (K.subset_space hs) (K.subset_space ht)).mp hd,
      ?_⟩, rfl⟩
    apply (hf.aNm hinj
      (show ((s ∪ t : Finset E) : Set E) ⊆ K.space by
        simpa only [Finset.coe_union] using
          union_subset (K.subset_space hs) (K.subset_space ht))).mp
    simpa only [Finset.image_union] using hsu
  · rintro ⟨t, ⟨ht, hd, hst⟩, rfl⟩
    refine ⟨(hf.aNm hinj (K.subset_space ht)).mpr ht,
      (rIh hinj (K.subset_space hs) (K.subset_space ht)).mpr hd, ?_⟩
    simpa only [Finset.image_union] using
      (hf.aNm hinj (K.subset_space hst)).mpr hst
end Geometry.SimplicialComplex
end
section
open Set
variable {ι E F : Type*} [Finite ι]
  [Qa E] [Qc ℝ E]
  [Qa F] [Qc ℝ F]
theorem LinearIndependent.kuq {v : ι → E}
    (hv : LinearIndependent ℝ v) (faces : Set (Finset ι)) (Q : E →L[ℝ] F)
    (hQ : InjOn Q (⋃ s ∈ faces, convexHull ℝ (insert 0 (v '' (s : Set ι))))) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ (⋃ s ∈ faces, convexHull ℝ (insert 0 (v '' (s : Set ι)))),
      ∀ y ∈ (⋃ s ∈ faces, convexHull ℝ (insert 0 (v '' (s : Set ι)))),
      c * ‖x - y‖ ≤ ‖Q x - Q y‖ := by
  let V := Submodule.span ℝ (range v)
  let b : Module.Basis ι ℝ V := Module.Basis.span hv
  let S : Set V := ⋃ s ∈ faces, convexHull ℝ (insert 0 (b '' (s : Set ι)))
  have hb : (fun i => V.subtype (b i)) = v :=
    funext (fun i => Module.Basis.coe_span_apply hv i)
  have himage : V.subtype '' S =
      ⋃ s ∈ faces, convexHull ℝ (insert 0 (v '' (s : Set ι))) := by
    simp only [S, image_iUnion, V.subtype.image_convexHull, image_insert_eq,
      map_zero, image_image, hb]
  have hQV : InjOn (Q.comp V.subtypeL) S := by
    intro x hx y hy he
    apply Subtype.ext
    apply hQ
    · rw [← himage]
      exact mem_image_of_mem _ hx
    · rw [← himage]
      exact mem_image_of_mem _ hy
    · exact he
  obtain ⟨c, hc, hbound⟩ := b.kuq faces (Q.comp V.subtypeL) hQV
  refine ⟨c, hc, ?_⟩
  rw [← himage]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact hbound x hx y hy
namespace AbstractSimplicialComplex
theorem aKx.rHl
    {A : AbstractSimplicialComplex ι} (v : A.aKx E)
    (hv : LinearIndependent ℝ v.val) (Q : E →L[ℝ] F) (hQ : InjOn Q v.cone.space) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ v.cone.space, ∀ y ∈ v.cone.space,
      c * ‖x - y‖ ≤ ‖Q x - Q y‖ := by
  rw [aKx.i3Q] at hQ ⊢
  exact hv.kuq (insert ∅ A.faces) Q hQ
end AbstractSimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [Qf E]
theorem khs (K : SimplicialComplex 𝕜 E) (s t : Finset E)
    (hst : Disjoint s t) : (K.aaQ s).aaQ t = K.aaQ (s ∪ t) := by
  ext u
  change ((u ∈ K.faces ∧ Disjoint s u ∧ s ∪ u ∈ K.faces) ∧ Disjoint t u ∧
      (t ∪ u ∈ K.faces ∧ Disjoint s (t ∪ u) ∧ s ∪ (t ∪ u) ∈ K.faces)) ↔
    (u ∈ K.faces ∧ Disjoint (s ∪ t) u ∧ (s ∪ t) ∪ u ∈ K.faces)
  constructor
  · rintro ⟨hu, htu, hstu⟩
    exact ⟨hu.1, Finset.disjoint_union_left.mpr ⟨hu.2.1, htu⟩,
      by simpa only [Finset.union_assoc] using hstu.2.2⟩
  · rintro ⟨hu, hsu, hstu⟩
    obtain ⟨hsu, htu⟩ := Finset.disjoint_union_left.mp hsu
    have hne := K.nonempty_of_mem_faces hu
    refine ⟨⟨hu, hsu, ?_⟩, htu, ?_, Finset.disjoint_union_right.mpr ⟨hst, hsu⟩, ?_⟩
    · exact K.down_closed hstu
        (Finset.union_subset_union Finset.subset_union_left (Finset.Subset.refl u))
        (Finset.union_nonempty.mpr (Or.inr hne))
    · exact K.down_closed hstu
        (Finset.union_subset_union Finset.subset_union_right (Finset.Subset.refl u))
        (Finset.union_nonempty.mpr (Or.inr hne))
    · simpa only [Finset.union_assoc] using hstu
theorem mGW (K : SimplicialComplex 𝕜 E) (u v : K.vertices) :
    K.lJ.pZ.Adj u v ↔ v.val ∈ (K.aaQ {u.val}).vertices := by
  change (u ≠ v ∧ ({u, v} : Finset K.vertices).map (Function.Embedding.subtype _) ∈ K.faces) ↔
    ({v.val} ∈ K.faces ∧ Disjoint ({u.val} : Finset E) {v.val} ∧
      ({u.val} : Finset E) ∪ {v.val} ∈ K.faces)
  simp only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype,
    Finset.singleton_union, Finset.disjoint_singleton_left, Finset.mem_singleton]
  constructor
  · rintro ⟨huv, n8⟩
    exact ⟨v.property, fun h => huv (Subtype.ext h), n8⟩
  · rintro ⟨_, huv, n8⟩
    exact ⟨fun h => huv (congrArg Subtype.val h), n8⟩
theorem iPn (K : SimplicialComplex 𝕜 E) (u : K.vertices) :
    Subtype.val '' K.lJ.pZ.neighborSet u =
      (K.aaQ {u.val}).vertices := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (K.mGW u v).mp hv
  · intro hx
    let v : K.vertices := ⟨x, (K.cwm {u.val} hx).1⟩
    exact ⟨v, (K.mGW u v).mpr hx, rfl⟩
theorem cpl (K : SimplicialComplex 𝕜 E) (u : K.vertices) :
    (K.lJ.pZ.neighborSet u).ncard =
      (K.aaQ {u.val}).vertices.ncard := by
  rw [← K.iPn u, ncard_image_of_injective _ Subtype.val_injective]
theorem mNv (K : SimplicialComplex 𝕜 E)
    (s : Finset E) (u : (K.aaQ s).vertices) :
    ((K.aaQ s).lJ.pZ.neighborSet u).ncard =
      (K.aaQ (s ∪ {u.val})).vertices.ncard := by
  rw [(K.aaQ s).cpl u,
    K.khs s {u.val} u.property.2.1]
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qf E]
theorem acWk (K : SimplicialComplex ℝ E)
    {A : Finset E → E →ᵃ[ℝ] ℝ} (hA : K.cjk A)
    (hK : K.faces.Finite)
    (dJJ : ∀ e ∈ K.faces, e.card = 2 → ∃ q ∈ e, q ∉ K.cpT A)
    (k9 : ∀ e : K.bVp A,
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e.val ⊆ t}.ncard = 2)
    (iXZ : ∀ q : K.cpT A, ∃ a b u v : E,
      ({q.val, a, u} : Finset E) ∈ K.faces ∧ ({q.val, a, u} : Finset E).card = 3 ∧
      ({q.val, a, v} : Finset E) ∈ K.faces ∧ ({q.val, a, v} : Finset E).card = 3 ∧
      ({q.val, b, u} : Finset E) ∈ K.faces ∧ ({q.val, b, u} : Finset E).card = 3 ∧
      ({q.val, b, v} : Finset E) ∈ K.faces ∧ ({q.val, b, v} : Finset E).card = 3 ∧
      (∀ t ∈ K.faces, t.card = 3 → q.val ∈ t →
        t = {q.val, a, u} ∨ t = {q.val, a, v} ∨ t = {q.val, b, u} ∨ t = {q.val, b, v}) ∧
      a ≠ b ∧
      A {q.val, a, u} a ≠ 0 ∧ A {q.val, a, u} a = A {q.val, a, v} a ∧
      A {q.val, b, u} b ≠ 0 ∧ A {q.val, b, u} b = A {q.val, b, v} b ∧
      A {q.val, a, u} u < 0 ∧ 0 < A {q.val, a, v} v ∧
      A {q.val, b, u} u < 0 ∧ 0 < A {q.val, b, v} v) :
    ∃ (n : (K.cFt A).ConnectedComponent → ℕ)
      (P : ∀ C, Polygon E (n C + 3)),
      (∀ C, Function.Injective (P C) ∧ (P C).vH) ∧
      K.c5M A = ⋃ C, (P C).boundary ℝ ∧
      Pairwise (fun C D => Disjoint ((P C).boundary ℝ) ((P D).boundary ℝ)) := by
  classical
  have aeu : K.vertices.Finite := hK.preimage Finset.singleton_injective.injOn
  have aUI : (K.cpT A).Finite := aeu.subset (fun _ hq => hq.1)
  let : Finite (K.cpT A) := aUI.to_subtype
  let : Finite (K.bVp A) := (K.rLq A hK).to_subtype
  have hdegree : ∀ w : K.eE5 A,
      ((K.cFt A).neighborSet w).ncard = 2 := by
    intro w
    cases w with
    | inl q =>
      obtain ⟨a, b, u, v, hau, g0t, hav, g0u, hbu, i4Q, hbv, kvD,
        b3D, hab, ha, haa, hb, hbb, hua, hva, hub, hvb⟩ := iXZ q
      obtain ⟨e, f, hef, hpair⟩ := K.acWl hA q.property
        hau g0t hav g0u hbu i4Q hbv kvD b3D hab ha haa hb hbb hua hva hub hvb
      have hset : (K.cFt A).neighborSet (.inl q) =
          ({.inr e, .inr f} : Set (K.eE5 A)) := by
        ext w
        exact hpair w
      rw [hset]
      exact ncard_pair (fun h => hef (Sum.inr.inj h))
    | inr e => exact K.acWh hA k9 e
  have hcover : K.c5M A =
      (K.cFt A).akK (K.cXj A) := by
    rw [K.acWm hA dJJ]
    apply union_eq_right.mpr
    intro q hq
    have hnonempty : ((K.cFt A).neighborSet (.inl ⟨q, hq⟩)).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by rw [hdegree]; decide)
    obtain ⟨w, hw⟩ := hnonempty
    exact ⟨.inl ⟨q, hq⟩, w, hw, left_mem_segment ℝ q _⟩
  obtain ⟨n, P, hP, fq, hdisjoint⟩ :=
    (K.cFt A).f6X
      (K.cXj A) hdegree (K.acWn A)
      (fun {_ _ _ _} hab hcd => K.acWo hA hab hcd)
  exact ⟨n, P, fun C => ⟨(hP C).1, (hP C).2.1⟩, hcover.trans fq, hdisjoint⟩
end Geometry.SimplicialComplex
end
section
open Set Metric bbn
open scoped BigOperators
namespace Polygon
variable {n : ℕ} (P : Polygon (ℝ × ℝ) n)
theorem rKv (hnv : P.cjG)
    {S : Set (ℝ × ℝ)} (hS : IsPreconnected S) (hsub : S ⊆ (P.boundary ℝ)ᶜ)
    {x y : ℝ × ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    P.aV3 x = P.aV3 y := by
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  let f : S → ↥((P.boundary ℝ)ᶜ) := fun q => ⟨q.val, hsub q.property⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  exact ((P.rKI hnv).comp_continuous hf).apply_eq_of_preconnectedSpace
    ⟨x, hx⟩ ⟨y, hy⟩
theorem acUR {q : ℝ × ℝ}
    (hq : ∀ i, q.1 < (P i).1) : P.aV3 q = 0 := by
  unfold aV3
  apply Finset.sum_eq_zero
  intro i _
  simp only [b8l, b8k, if_neg (not_le_of_gt (hq i)),
    if_neg (not_le_of_gt (hq (finRotate n i))), sub_self, zero_mul]
theorem acUn (hnv : P.cjG)
    {x : ℝ × ℝ} (hx : x ∈ (P.boundary ℝ)ᶜ)
    (aFo : ¬ Bornology.IsBounded (connectedComponentIn (P.boundary ℝ)ᶜ x)) :
    P.aV3 x = 0 := by
  obtain ⟨r, hr, hbound⟩ := P.bJ6.isBounded.subset_closedBall_lt 0 (0 : ℝ × ℝ)
  have hdim : 1 < Module.rank ℝ (ℝ × ℝ) := by
    rw [← Module.finrank_eq_rank]
    norm_num [Module.finrank_prod]
  have hinter : ((closedBall (0 : ℝ × ℝ) r)ᶜ ∩
      connectedComponentIn (P.boundary ℝ)ᶜ x).Nonempty := by
    by_contra h
    apply aFo
    apply (isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := r)).subset
    intro y hy
    by_contra hyr
    exact h ⟨y, hyr, hy⟩
  have hc := (rIC hdim r).isPreconnected
  have hext : (closedBall (0 : ℝ × ℝ) r)ᶜ ⊆
      connectedComponentIn (P.boundary ℝ)ᶜ x :=
    hc.rH4
      (compl_subset_compl.mpr hbound) hinter
  let q : ℝ × ℝ := (-r - 1, 0)
  have bHB : r < ‖q‖ := by
    have hfst := norm_fst_le q
    have hneg : -r - 1 < 0 := by linarith
    simp only [q, Real.norm_eq_abs, abs_of_neg hneg] at hfst
    linarith
  have hqC : q ∈ connectedComponentIn (P.boundary ℝ)ᶜ x :=
    hext (by simpa only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] using bHB)
  have hleft (i : Fin n) : q.1 < (P i).1 := by
    have hi : P i ∈ P.boundary ℝ := mem_iUnion.mpr ⟨i, left_mem_affineSegment ℝ _ _⟩
    have hnorm : ‖P i‖ ≤ r := by simpa only [mem_closedBall, dist_zero_right] using hbound hi
    have hfst : |(P i).1| ≤ r := (norm_fst_le (P i)).trans hnorm
    have nW := (abs_le.mp hfst).1
    change -r - 1 < (P i).1
    linarith
  calc
    P.aV3 x = P.aV3 q :=
      P.rKv hnv isPreconnected_connectedComponentIn
        (connectedComponentIn_subset _ _) (mem_connectedComponentIn hx) hqC
    _ = 0 := P.acUR hleft
end Polygon
end
section
open Set AffineMap
namespace Polygon
variable {E : Type*} [Qa E] [Qc ℝ E] {n : ℕ}
def atc (P : Polygon E n) (t : Fin n → ℝ) (i : Fin n) : E :=
  lineMap (P i) (P (finRotate n i)) (t i)
def aT2 (P : Polygon E n) (t : Fin n → ℝ) (i : Fin n) : Set E :=
  (lineMap (P i) (P (finRotate n i)) '' Icc (t i) 1) ∪
    (lineMap (P (finRotate n i)) (P (finRotate n (finRotate n i))) ''
      Icc 0 (t (finRotate n i)))
theorem rjb (P : Polygon E n) (t : Fin n → ℝ)
    {i : Fin n} (ht : t i ∈ Icc (0 : ℝ) 1) : P.atc t i ∈ P.edgeSet ℝ i :=
  ⟨t i, ht, rfl⟩
theorem gXc (P : Polygon E (n + 3))
    (hP : P.vH) (hinj : Function.Injective P)
    (t : Fin (n + 3) → ℝ) (ht : ∀ i, t i ∈ Ioo (0 : ℝ) 1) :
    Function.Injective (P.atc t) := by
  intro i j hij
  exact (P.nld hP hinj
    ⟨(ht i).1.le, (ht i).2⟩ ⟨(ht j).1.le, (ht j).2⟩ hij).1
theorem kuV (P : Polygon E (n + 3))
    (hP : P.vH) (hinj : Function.Injective P)
    (t : Fin (n + 3) → ℝ) {i : Fin (n + 3)} (ht : t i ∈ Ioo (0 : ℝ) 1) :
    P.atc t i ∉ range P := by
  rintro ⟨j, hj⟩
  have heq : lineMap (P i) (P (finRotate (n + 3) i)) (t i) =
      lineMap (P j) (P (finRotate (n + 3) j)) (0 : ℝ) := by
    rw [lineMap_apply_zero]
    exact hj.symm
  have h := P.nld hP hinj
    ⟨ht.1.le, ht.2⟩ ⟨le_rfl, zero_lt_one⟩ heq
  exact ht.1.ne' h.2
theorem acUh (P : Polygon E n) (t : Fin n → ℝ)
    (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1) (i : Fin n) :
    P.aT2 t i ⊆ P.edgeSet ℝ i ∪ P.edgeSet ℝ (finRotate n i) := by
  rintro x (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
  · exact Or.inl ⟨r, ⟨(ht i).1.trans hr.1, hr.2⟩, rfl⟩
  · exact Or.inr ⟨r, ⟨hr.1, hr.2.trans (ht _).2⟩, rfl⟩
theorem i4t (P : Polygon E n) (t : Fin n → ℝ)
    (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1) :
    (⋃ i, P.aT2 t i) = P.boundary ℝ := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    rcases P.acUh t ht i hi with hx | hx
    · exact mem_iUnion.mpr ⟨i, hx⟩
    · exact mem_iUnion.mpr ⟨finRotate n i, hx⟩
  · intro x hx
    obtain ⟨i, r, hr, rfl⟩ := mem_iUnion.mp hx
    by_cases hrt : t i ≤ r
    · exact mem_iUnion.mpr ⟨i, Or.inl ⟨r, ⟨hrt, hr.2⟩, rfl⟩⟩
    · apply mem_iUnion.mpr
      refine ⟨(finRotate n).symm i, Or.inr ?_⟩
      simpa only [Equiv.apply_symm_apply] using
        (show lineMap (P i) (P (finRotate n i)) r ∈
          lineMap (P i) (P (finRotate n i)) '' Icc 0 (t i) from
          ⟨r, ⟨hr.1, (lt_of_not_ge hrt).le⟩, rfl⟩)
end Polygon
end
section
open Set
namespace Polygon
variable {E : Type*} [Qa E] [Qc ℝ E] {n : ℕ}
def inside (P : Polygon E n) : Set E :=
  {q | q ∈ (P.boundary ℝ)ᶜ ∧ Bornology.IsBounded (connectedComponentIn (P.boundary ℝ)ᶜ q)}
def outside (P : Polygon E n) : Set E :=
  {q | q ∈ (P.boundary ℝ)ᶜ ∧ ¬ Bornology.IsBounded (connectedComponentIn (P.boundary ℝ)ᶜ q)}
theorem cwy (P : Polygon E n) :
    (P.boundary ℝ)ᶜ = P.inside ∪ P.outside := by
  classical
  ext q
  simp only [inside, outside, mem_union, mem_ofPred_eq]
  tauto
theorem bjK (P : Polygon E n) : Disjoint P.inside P.outside :=
  Set.disjoint_left.mpr fun _ hi ho => ho.2 hi.2
theorem fzs (P : Polygon (ℝ × ℝ) (n + 3))
    (hP : P.vH) (hinj : Function.Injective P) :
    ∃ a ∈ (P.boundary ℝ)ᶜ, ∃ b ∈ (P.boundary ℝ)ᶜ,
      P.inside = connectedComponentIn (P.boundary ℝ)ᶜ a ∧
      P.outside = connectedComponentIn (P.boundary ℝ)ᶜ b ∧
      Bornology.IsBounded (connectedComponentIn (P.boundary ℝ)ᶜ a) ∧
      ¬ Bornology.IsBounded (connectedComponentIn (P.boundary ℝ)ᶜ b) := by
  obtain ⟨a, ha, b, hb, aHQ, rLm, hcover⟩ :=
    P.rKu hP hinj
  refine ⟨a, ha, b, hb, ?_, ?_, aHQ, rLm⟩
  · apply Subset.antisymm
    · intro q hq
      rcases hcover ▸ hq.1 with hqa | hqb
      · exact hqa
      · exact (rLm (by rw [connectedComponentIn_eq hqb]; exact hq.2)).elim
    · intro q hq
      exact ⟨connectedComponentIn_subset _ _ hq, by rwa [← connectedComponentIn_eq hq]⟩
  · apply Subset.antisymm
    · intro q hq
      rcases hcover ▸ hq.1 with hqa | hqb
      · exact (hq.2 (by rwa [← connectedComponentIn_eq hqa])).elim
      · exact hqb
    · intro q hq
      exact ⟨connectedComponentIn_subset _ _ hq, by rwa [← connectedComponentIn_eq hq]⟩
variable (P : Polygon (ℝ × ℝ) (n + 3))
  (hP : P.vH) (hinj : Function.Injective P)
include hP hinj
theorem aP6 : IsOpen P.inside := by
  obtain ⟨a, _, _, _, hI, _⟩ := P.fzs hP hinj
  rw [hI]
  exact P.isClosed_boundary.isOpen_compl.connectedComponentIn
theorem c4H : IsOpen P.outside := by
  obtain ⟨_, _, b, _, _, hO, _⟩ := P.fzs hP hinj
  rw [hO]
  exact P.isClosed_boundary.isOpen_compl.connectedComponentIn
theorem q9c : IsConnected P.inside := by
  obtain ⟨a, ha, _, _, hI, _⟩ := P.fzs hP hinj
  rw [hI]
  exact isConnected_connectedComponentIn_iff.mpr ha
theorem acUu : IsConnected P.outside := by
  obtain ⟨_, _, b, hb, _, hO, _⟩ := P.fzs hP hinj
  rw [hO]
  exact isConnected_connectedComponentIn_iff.mpr hb
theorem acV5 : Bornology.IsBounded P.inside := by
  obtain ⟨_, _, _, _, hI, _, hbound, _⟩ := P.fzs hP hinj
  rwa [hI]
theorem acUv : ¬ Bornology.IsBounded P.outside := by
  obtain ⟨_, _, _, _, _, hO, _, afBX⟩ := P.fzs hP hinj
  rwa [hO]
theorem aDc : frontier P.inside = P.boundary ℝ := by
  obtain ⟨a, ha, _, _, hI, _⟩ := P.fzs hP hinj
  rw [hI]
  exact P.rKP hP hinj ha
theorem iU3 : frontier P.outside = P.boundary ℝ := by
  obtain ⟨_, _, b, hb, _, hO, _⟩ := P.fzs hP hinj
  rw [hO]
  exact P.rKP hP hinj hb
theorem dgE : closure P.inside = P.outsideᶜ :=
  e1v P.cwy
    P.bjK (P.aDc hP hinj)
theorem bF3 : interior (closure P.inside) = P.inside :=
  acV6 P.cwy
    P.bjK (P.aDc hP hinj) (P.iU3 hP hinj)
theorem bJb : frontier (closure P.inside) = P.boundary ℝ :=
  acV7 P.cwy
    P.bjK (P.aDc hP hinj) (P.iU3 hP hinj)
theorem iNp : Qi (closure P.inside) :=
  (P.acV5 hP hinj).isCompact_closure
end Polygon
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem dtt {ι : Type*} [Finite ι]
    (T : ι → Finset E) (hT : ∀ i, AffineIndependent ℝ ((↑) : T i → E)) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧
      L.space = ⋃ i, convexHull ℝ (T i : Set E) ∧
      ∀ s ∈ L.faces, ∃ i, convexHull ℝ (s : Set E) ⊆ convexHull ℝ (T i : Set E) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hcompact : Qi (⋃ i, convexHull ℝ (T i : Set E)) :=
    isCompact_iUnion fun i => (T i).finite_toSet.isCompact_convexHull ℝ
  obtain ⟨K, hK, hUK, _⟩ := a3s
    hcompact isOpen_univ (subset_univ _)
  choose H hH using fun i => (T i).cLO (hT i)
  let ccW := Finset.univ.biUnion H
  let N := hK.toFinset.sup Finset.card
  have hN (s : Finset E) (hs : s ∈ K.faces) : s.card ≤ N + 1 :=
    (Finset.le_sup (hK.mem_toFinset.mpr hs)).trans (Nat.le_succ N)
  obtain ⟨R, hR, hRK, _, hRH⟩ :=
    K.bNi hK hN ccW
  let L : SimplicialComplex ℝ E := {
    faces := {s | s ∈ R.faces ∧
      ∃ i, convexHull ℝ (s : Set E) ⊆ convexHull ℝ (T i : Set E)}
    indep := fun hs => R.indep hs.1
    isRelLowerSet_faces := by
      intro s hs
      refine ⟨R.nonempty_of_mem_faces hs.1, ?_⟩
      intro t hts ht
      obtain ⟨i, hi⟩ := hs.2
      exact ⟨R.down_closed hs.1 hts ht, i, (convexHull_mono hts).trans hi⟩
    inter_subset_convexHull := fun hs ht => R.inter_subset_convexHull hs.1 ht.1 }
  refine ⟨L, hR.subset (fun _ hs => hs.1), ?_, fun _ hs => hs.2⟩
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    obtain ⟨i, hi⟩ := hs.2
    exact mem_iUnion.mpr ⟨i, hi hxs⟩
  · intro hx
    have hxR : x ∈ R.space := by
      rw [hRK.aaN]
      exact interior_subset (hUK hx)
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    have hHi : ∀ A ∈ H i, R.aTV A := fun A hA =>
      hRH A (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hA⟩)
    have hxiH : ∀ A ∈ H i, A x ≤ 0 := by rwa [hH i] at hxi
    obtain ⟨s, hs, hxs, am4⟩ := R.eD8 (H i) hHi hxR hxiH
    have hsT : (s : Set E) ⊆ convexHull ℝ (T i : Set E) := by
      intro v hv
      rw [hH i]
      exact am4 v hv
    exact mem_space_iff.mpr ⟨s,
      ⟨hs, i, convexHull_min hsT (convex_convexHull ℝ _)⟩, hxs⟩
theorem bcW {ι : Type*} [Finite ι]
    (K : ι → SimplicialComplex ℝ E) (hK : ∀ i, (K i).faces.Finite) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ L.space = ⋃ i, (K i).space ∧
      ∀ s ∈ L.faces, ∃ i, ∃ t ∈ (K i).faces,
        convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
  classical
  let : ∀ i, Finite (K i).faces := fun i => (hK i).to_subtype
  let T : (Σ i, (K i).faces) → Finset E := fun p => p.2.val
  obtain ⟨L, hL, oD, q7⟩ := dtt T
    (fun p => (K p.1).indep p.2.property)
  refine ⟨L, hL, oD.trans ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨p, hp⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨p.1, (K p.1).convexHull_subset_space p.2.property hp⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hi
      exact mem_iUnion.mpr ⟨⟨i, s, hs⟩, hxs⟩
  · intro s hs
    obtain ⟨p, hp⟩ := q7 s hs
    exact ⟨p.1, p.2.val, p.2.property, hp⟩
theorem a8k (K J : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (hJ : J.faces.Finite) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ L.space = K.space ∪ J.space := by
  let C : Bool → SimplicialComplex ℝ E := fun b => if b then K else J
  have hC (b : Bool) : (C b).faces.Finite := by cases b <;> assumption
  obtain ⟨L, hL, oD, _⟩ := bcW C hC
  refine ⟨L, hL, oD.trans ?_⟩
  ext x
  simp only [mem_iUnion, Bool.exists_bool, C, Bool.false_eq_true, if_false, if_true,
    mem_union]
  exact or_comm
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
section Combinatorial
variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [Qf E]
theorem gU0 (K : SimplicialComplex 𝕜 E)
    {m : ℕ} (hbound : ∀ t ∈ K.faces, t.card ≤ m) (s : Finset E)
    {t : Finset E} (ht : t ∈ (K.aaQ s).faces) : s.card + t.card ≤ m := by
  have h := hbound (s ∪ t) ht.2.2
  rwa [Finset.card_union_of_disjoint ht.2.1] at h
theorem abTu (K : SimplicialComplex 𝕜 E)
    {m : ℕ} (hbound : ∀ t ∈ K.faces, t.card ≤ m) {s : Finset E} (hs : s.card = m) :
    (K.aaQ s).faces = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro t ht
  have h := K.gU0 hbound s ht
  have htpos := Finset.card_pos.mpr ((K.aaQ s).nonempty_of_mem_faces ht)
  omega
omit [Qf E] in
theorem abTt (K : SimplicialComplex 𝕜 E)
    (hbound : ∀ t ∈ K.faces, t.card ≤ 1) (aeu : K.vertices.ncard = 2) :
    ∃ u v : E, u ≠ v ∧ K.faces = {({u} : Finset E), {v}} := by
  classical
  obtain ⟨u, v, huv, he⟩ := Set.ncard_eq_two.mp aeu
  refine ⟨u, v, huv, ?_⟩
  ext t
  constructor
  · intro ht
    have htpos := Finset.card_pos.mpr (K.nonempty_of_mem_faces ht)
    have dOh := hbound t ht
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (show t.card = 1 by omega)
    have hx : x ∈ K.vertices := ht
    rw [he] at hx
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · change u ∈ K.vertices
      rw [he]
      exact Or.inl rfl
    · change v ∈ K.vertices
      rw [he]
      exact Or.inr rfl
end Combinatorial
variable {E : Type*} [Qa E] [Qc ℝ E]
theorem bzb (K : SimplicialComplex ℝ E)
    {s : Finset E} (hs : s ∈ K.faces) {n : ℕ} (hcard : s.card = n + 1) :
    Module.finrank ℝ (affineSpan ℝ (s : Set E)).direction = n := by
  have h := (K.indep hs).finrank_vectorSpan (n := n) (by simpa using hcard)
  have hrange : range ((↑) : s → E) = (s : Set E) := by
    ext x
    simp
  rw [hrange] at h
  rw [direction_affineSpan]
  exact h
end Geometry.SimplicialComplex
end
section
open Set AbstractSimplicialComplex
namespace Submodule
variable {E : Type*} [Qa E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
noncomputable def cWN (L : Submodule ℝ E) (p : E) : E →ᵃ[ℝ] ↥(Lᗮ) :=
  Lᗮ.orthogonalProjectionOnto.toLinearMap.toAffineMap.comp
    (AffineEquiv.vaddConst ℝ p).symm.toAffineMap
theorem m7r (L : Submodule ℝ E) (p : E) {x : E}
    (hx : x - p ∈ L) : L.cWN p x = 0 :=
  L.orthogonalProjectionOnto_orthogonal_apply_eq_zero hx
end Submodule
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Qf E]
theorem iZq (K : SimplicialComplex ℝ E)
    (hv : AffineIndependent ℝ ((↑) : K.vertices → E))
    {s : Finset E} (hs : s ∈ K.faces) {p : E}
    (hp : p ∈ affineSpan ℝ (s : Set E)) :
    LinearIndependent ℝ (fun v : (K.aaQ s).vertices =>
      (affineSpan ℝ (s : Set E)).direction.cWN p v) := by
  let central : Set K.vertices := {v | v.val ∈ s}
  have g0x : (s : Set E) ⊆ K.vertices := by
    intro x hx
    rw [vertices_eq]
    exact mem_iUnion₂.mpr ⟨s, hs, hx⟩
  have agO : ((↑) : K.vertices → E) '' central = (s : Set E) := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · intro hx
      exact ⟨⟨x, g0x hx⟩, hx, rfl⟩
  have hcne : central.Nonempty := by
    obtain ⟨x, hx⟩ := K.nonempty_of_mem_faces hs
    exact ⟨⟨x, g0x hx⟩, hx⟩
  have hp' : p ∈ affineSpan ℝ (((↑) : K.vertices → E) '' central) := by
    rwa [agO]
  have hnormal := hv.acYy hcne hp'
  rw [agO] at hnormal
  let outer : (K.aaQ s).vertices → {v : K.vertices // v ∉ central} :=
    fun v => ⟨⟨v.val, (K.cwm s v.property).1⟩,
      (K.cwm s v.property).2⟩
  have o9 : Function.Injective outer := by
    intro v w hvw
    exact Subtype.ext (congrArg
      (fun z : {v : K.vertices // v ∉ central} => z.val.val) hvw)
  exact hnormal.comp outer o9
noncomputable def koL (K : SimplicialComplex ℝ E)
    (hv : AffineIndependent ℝ ((↑) : K.vertices → E))
    {s : Finset E} (hs : s ∈ K.faces) {p : E}
    (hp : p ∈ affineSpan ℝ (s : Set E)) :
    (K.aaQ s).lJ.aKx
      ↥((affineSpan ℝ (s : Set E)).directionᗮ) :=
  ⟨_, (K.aaQ s).lJ.m7u
    (K.iZq hv hs hp)⟩
theorem m7v (K : SimplicialComplex ℝ E)
    (hv : AffineIndependent ℝ ((↑) : K.vertices → E))
    {s : Finset E} (hs : s ∈ K.faces) {p : E}
    (hp : p ∈ affineSpan ℝ (s : Set E)) :
    (affineSpan ℝ (s : Set E)).direction.cWN p ''
      (K.ags s).space =
        (aKx.cone (K.koL hv hs hp)).space := by
  apply K.acYx hs
  intro x hx
  exact Submodule.m7r _ p
    ((affineSpan ℝ (s : Set E)).vsub_mem_direction (mem_affineSpan ℝ hx) hp)
end Geometry.SimplicialComplex
end
section
open Set Metric
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E] [Qf E]
theorem acXH (K : SimplicialComplex ℝ E)
    {δ : ℝ} (hdiam : ∀ s ∈ K.faces, diam (convexHull ℝ (s : Set E)) ≤ δ) (p : E) :
    (K.ags {p}).space ⊆ closedBall p δ := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
  have ht : insert p s ∈ K.faces := by
    simpa only [Finset.singleton_union] using hs.2
  have hxt : x ∈ convexHull ℝ (↑(insert p s) : Set E) :=
    convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert p s)) hxs
  have hpt : p ∈ convexHull ℝ (↑(insert p s) : Set E) :=
    subset_convexHull ℝ _ (Finset.mem_insert_self p s)
  exact (dist_le_diam_of_mem
    ((insert p s).finite_toSet.isCompact_convexHull ℝ).isBounded hxt hpt).trans
    (hdiam _ ht)
theorem mHB (K : SimplicialComplex ℝ E)
    (hfinite : K.faces.Finite) {ι : Type*} (U : ι → Set K.space)
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x : K.space, ∃ i, x ∈ U i) :
    ∃ δ > 0, ∀ L : SimplicialComplex ℝ E, L.aqi K →
      (∀ s ∈ L.faces, diam (convexHull ℝ (s : Set E)) ≤ δ) →
      ∀ p : E, {p} ∈ L.faces → ∃ i, ∀ x : K.space,
        (x : E) ∈ (L.ags {p}).space → x ∈ U i := by
  let : CompactSpace K.space := isCompact_iff_compactSpace.mp (K.adC hfinite)
  obtain ⟨r, hr, hLeb⟩ := lebesgue_number_lemma_of_metric
    (isCompact_univ : Qi (univ : Set K.space)) hU (by
      intro x _
      obtain ⟨i, hi⟩ := hcover x
      exact mem_iUnion.mpr ⟨i, hi⟩)
  refine ⟨r / 2, half_pos hr, fun L hLK hdiam p hp => ?_⟩
  have hpL : p ∈ L.space := convexHull_subset_space hp (by simp)
  have hpK : p ∈ K.space := hLK.aaN ▸ hpL
  obtain ⟨i, hi⟩ := hLeb ⟨p, hpK⟩ (mem_univ _)
  refine ⟨i, fun x hx => hi ?_⟩
  change dist (x : E) p < r
  exact (L.acXH hdiam p hx).trans_lt (half_lt_self hr)
end Geometry.SimplicialComplex
end
section
open Set
namespace PoincareMT.aY.Smoothing
variable {E : Type*} [Qa E] [Qc ℝ E]
abbrev koT (n : ℕ) (b : Module.Basis (Fin (n + 3)) ℝ E) (theta : ℝ) :=
  (bbA n).rni b
    ({0, 1} : Set (Fin (n + 3))) (dJX n theta)
theorem abUe (n : ℕ) (b : Module.Basis (Fin (n + 3)) ℝ E)
    {theta : ℝ} (lX : theta ∈ Ioo (0 : ℝ) Real.pi) :
    ContractibleSpace (koT n b theta) := by
  let := abUf n lX
  exact (AbstractSimplicialComplex.abUg
    (bbA n) b ({0, 1} : Set (Fin (n + 3)))
    (dJX n theta)).contractibleSpace
end PoincareMT.aY.Smoothing
end
section
open Set Topology
open scoped Manifold ContDiff
namespace PoincareMT.M38
variable (phi : Diffeomorph (𝓡 2) (𝓡 2) aZ aZ ∞)
theorem aajE
    {g : aVW → aVW}
    {W : Set aVW} (hW : IsOpen W) (hg : ContinuousOn g W)
    (aiS : ∀ x ∈ W,
      (Quotient.mk (cDR phi) (g x) : aSY phi) =
        Quotient.mk (cDR phi) x)
    {x : aVW} (hx : x ∈ W) :
    ∃ n : ℤ, g =ᶠ[𝓝 x] bQH phi n := by
  obtain ⟨n, hn⟩ := (f5v phi (g x) x).mp (aiS x hx)
  let f : aVW → ℝ :=
    fun y => a3p (g y) - a3p y
  have hcont : ContinuousAt g x := (hg x hx).continuousAt (hW.mem_nhds hx)
  have hc : ContinuousAt f x :=
    (f5c.continuous.continuousAt.comp hcont).sub
      f5c.continuous.continuousAt
  have hfn : f x = (n : ℝ) := by
    dsimp [f]
    rw [← hn, dHx]
    ring
  have iJ : f ⁻¹' Ioo ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) ∈ 𝓝 x :=
    hc (isOpen_Ioo.mem_nhds (by rw [hfn]; constructor <;> linarith))
  refine ⟨n, ?_⟩
  filter_upwards [hW.mem_nhds hx, iJ] with y hy hfy
  obtain ⟨m, hm⟩ := (f5v phi (g y) y).mp (aiS y hy)
  have hfm : f y = (m : ℝ) := by
    dsimp [f]
    rw [← hm, dHx]
    ring
  change (n : ℝ) - 1 / 2 < f y ∧ f y < (n : ℝ) + 1 / 2 at hfy
  rw [hfm] at hfy
  have hlo : n - 1 < m := by
    have hh : (n : ℝ) - 1 < (m : ℝ) := by linarith [hfy.1]
    exact_mod_cast hh
  have hhi : m < n + 1 := by
    have hh : (m : ℝ) < (n : ℝ) + 1 := by linarith [hfy.2]
    exact_mod_cast hh
  have hmn : m = n := by omega
  simpa only [hmn] using hm.symm
theorem aajF
    {g : aVW → aVW}
    {W : Set aVW} (hW : IsOpen W) (hg : ContinuousOn g W)
    (aiS : ∀ x ∈ W,
      (Quotient.mk (cDR phi) (g x) : aSY phi) =
        Quotient.mk (cDR phi) x) :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ g W := by
  intro x hx
  obtain ⟨n, hn⟩ := aajE phi hW hg aiS hx
  exact ((mA1 phi n x).congr_of_eventuallyEq hn).contMDiffWithinAt
theorem mCs (a : aVW) :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞
      ((bBk phi).localInverseAt a ∘
        (Quotient.mk (cDR phi) :
          aVW → aSY phi))
      ((Quotient.mk (cDR phi) :
          aVW → aSY phi) ⁻¹'
        ((bBk phi).localInverseAt a).source) := by
  let e := (bBk phi).localInverseAt a
  have hc := (dsU phi).continuous
  apply aajF phi (e.open_source.preimage hc)
    (e.continuousOn.comp hc.continuousOn (fun _ hx => hx))
  intro x hx
  exact (bBk phi).apply_localInverseAt_of_mem hx
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.M38
private instance cDL :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
noncomputable def blF (a : vG) :
    Qb ℝ (Fin 3) → vG := (stereographic' 3 a).symm
theorem efG (a : vG) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (blF a) := by
  let e := stereographic' 3 a
  have bIQ : e ∈ atlas (Qb ℝ (Fin 3)) vG := ⟨a, rfl⟩
  have hmax : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ vG :=
    IsManifold.subset_maximalAtlas bIQ
  let d : PartialDiffeomorph (𝓡 3) (𝓡 3)
      (Qb ℝ (Fin 3)) vG ∞ :=
    { toPartialEquiv := e.symm.toPartialEquiv
      open_source := e.symm.open_source
      open_target := e.symm.open_target
      contMDiffOn_toFun := by
        convert! contMDiffOn_symm_of_mem_maximalAtlas hmax using 1
      contMDiffOn_invFun := by
        convert! contMDiffOn_of_mem_maximalAtlas hmax using 1 }
  intro z
  refine ⟨d, ?_, fun _ _ => rfl⟩
  change z ∈ e.target
  simp only [e, stereographic'_target, Set.mem_univ]
theorem aae0 (x : vG) :
    ∃ a z, blF a z = x := by
  refine ⟨-x, stereographic' 3 (-x) x, ?_⟩
  apply (stereographic' 3 (-x)).left_inv
  simpa only [stereographic'_source, Set.mem_compl_iff, Set.mem_singleton_iff] using
    ne_neg_of_mem_unit_sphere ℝ x
noncomputable def iKW : aO cwc := by
  let h (a : vG) : RiemannianMetric 3 (Qb ℝ (Fin 3)) :=
    cwc.atF (blF a)
      (efG a)
  refine cwc.eJE h
    (fun a => (h a).a6k) blF
    (fun a => (efG a).contMDiff) ?_
    (fun _ _ _ _ => rfl) aae0
  intro a z
  change ((efG a).mfderivToContinuousLinearEquiv
    (by simp) z).toContinuousLinearMap.IsInvertible
  exact ContinuousLinearMap.isInvertible_equiv
end PoincareMT.M38
end
section
noncomputable section
open Set Metric
open scoped BigOperators Manifold ContDiff Topology NNReal
universe u v
namespace Poincare.Topology
theorem zY4
    {I : Type u} [PartialOrder I] [Fintype I]
    {E : Type v} [Qa E] [Qc Real E]
    (c d : I → E) (hinj : Function.Injective (a3o I c))
    (t : Finset I) (hchain : ∀ i ∈ t, ∀ j ∈ t, i ≤ j ∨ j ≤ i)
    (y : E) (hy : y ∈ convexHull Real (d '' (t : Set I))) :
    ∃ x ∈ convexHull Real (c '' (t : Set I)), efr c d hinj x = y := by
  obtain ⟨w, hw, hzero, hsum, hval⟩ := mxA d t y hy
  refine ⟨∑ i ∈ t, w i • c i, ?_, ?_⟩
  · rw [← Finset.centerMass_eq_of_sum_1 _ _ hsum]
    exact t.centerMass_mem_convexHull (fun i _ => hw i) (by rw [hsum]; exact zero_lt_one)
      (fun i hi => Set.mem_image_of_mem c hi)
  · exact (mxB c d hinj t hchain w hw hzero hsum).trans hval
namespace dfv
variable {N : Nat} {M : Type u} [Qd M]
  [ChartedSpace (Qb Real (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {e : C(M, Qb Real (Fin N))} {epsilon : NNReal}
  (G : dfv e epsilon)
theorem zY5 (p : M) :
    Set.range (a3o (G.bQz p) (G.eAP p)) ⊆
      Set.range (a3o G.bDI G.dHi) := by
  classical
  intro y hy
  obtain ⟨t, ht, hchain, hyt⟩ :=
    (eZm (G.eAP p) y).mp hy
  let inc (s : G.bQz p) : G.bDI := ⟨s.val, s.property.1⟩
  apply (eZm G.dHi y).mpr
  refine ⟨t.image inc, ht.image inc, ?_, ?_⟩
  · intro i hi j hj
    obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hj
    exact hchain i' hi' j' hj'
  · apply convexHull_mono _ hyt
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨inc i, Finset.mem_image.mpr ⟨i, hi, rfl⟩, rfl⟩
theorem zY6 (y : Qb Real (Fin N))
    (hy : y ∈ Set.range (a3o G.bDI G.dHi)) :
    ∃ s : G.bDI, y ∈ convexHull Real (s.val : Set (Qb Real (Fin N))) := by
  obtain ⟨t, ht, hchain, hyt⟩ := (eZm G.dHi y).mp hy
  obtain ⟨s, hs, aJh⟩ := Finset.exists_maximal ht
  refine ⟨s, ?_⟩
  apply convexHull_min _ (convex_convexHull Real _) hyt
  rintro _ ⟨i, hi, rfl⟩
  have his : i ≤ s := by
    rcases hchain i hi s hs with h | h
    · exact h
    · exact aJh hi h
  exact convexHull_mono his (G.qAY i)
theorem qAZ (p : M)
    (y : Qb Real (Fin N))
    (hy : y ∈ Set.range (a3o G.bDI G.dHi))
    (iJ : ‖y - e p‖ ≤ 2 * (N + 1 : Real) * G.h) :
    ∃ x : Qb Real (Fin N),
      bt8 (aP3 e p) (e p) x = 0 ∧
      ‖x - e p‖ ≤ 4 * (N + 1 : Real) * G.h ∧ G.ch6 p x = y := by
  classical
  let E := Qb Real (Fin N)
  obtain ⟨t, ht, hchain, hyt⟩ := (eZm G.dHi y).mp hy
  obtain ⟨s, hs, aJh⟩ := Finset.exists_maximal ht
  have hsub (i : G.bDI) (hi : i ∈ t) : i.val ⊆ s.val := by
    rcases hchain i hi s hs with h | h
    · exact h
    · exact aJh hi h
  have hys : y ∈ convexHull Real (s.val : Set E) := by
    apply convexHull_min _ (convex_convexHull Real _) hyt
    rintro _ ⟨i, hi, rfl⟩
    exact convexHull_mono (hsub i hi) (G.qAY i)
  have hsize : ∀ x ∈ convexHull Real (s.val : Set E),
      ‖x - e p‖ ≤ 4 * (N + 1 : Real) * G.h := by
    intro x hx
    have hxy : ‖x - y‖ ≤ 2 * (N + 1 : Real) * G.h := by
      rw [← dist_eq_norm x y]
      exact (dist_le_diam_of_mem (s.val.finite_toSet.isCompact_convexHull Real).isBounded
        hx hys).trans (G.geometry s s.property.1).2.1
    have htri := dist_triangle x y (e p)
    rw [dist_eq_norm x (e p), dist_eq_norm x y, dist_eq_norm y (e p)] at htri
    linarith
  have hlocal (i : G.bDI) (hi : i ∈ t) : i.val ∈ G.bQz p := by
    refine ⟨i.property, ?_⟩
    intro x hx
    have h := hsize x (convexHull_mono (hsub i hi) hx)
    have mo := mul_pos (show (0 : Real) < N + 1 by positivity) G.h_pos
    linarith
  let inc (i : G.bQz p) : G.bDI := ⟨i.val, i.property.1⟩
  let t' : Finset (G.bQz p) := Finset.univ.filter (fun i => inc i ∈ t)
  have ht' (i : G.bQz p) : i ∈ t' ↔ inc i ∈ t := by
    simp only [t', Finset.mem_filter, Finset.mem_univ, true_and]
  have dw3 : ∀ i ∈ t', ∀ j ∈ t', i ≤ j ∨ j ≤ i := by
    intro i hi j hj
    exact hchain (inc i) ((ht' i).mp hi) (inc j) ((ht' j).mp hj)
  have hy' : y ∈ convexHull Real ((G.eAP p) '' (t' : Set (G.bQz p))) := by
    apply convexHull_mono _ hyt
    rintro _ ⟨i, hi, rfl⟩
    let j : G.bQz p := ⟨i.val, hlocal i hi⟩
    refine ⟨j, (ht' j).mpr ?_, rfl⟩
    have heq : inc j = i := Subtype.ext rfl
    exact heq.symm ▸ hi
  obtain ⟨x, hxc, cIG⟩ := zY4
    (G.c32 p) (G.eAP p) (G.iJN p)
    t' dw3 y hy'
  refine ⟨x, ?_, ?_, cIG⟩
  · apply convexHull_min _
      ((convex_singleton (0 : (aP3 e p)ᗮ)).affine_preimage
        (bt8 (aP3 e p) (e p))) hxc
    rintro _ ⟨i, _, rfl⟩
    exact (G.gPd p i).1
  · apply hsize x
    apply convexHull_min _ (convex_convexHull Real _) hxc
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨w, hw, hsum, hval⟩ := G.mxC p i
    apply convexHull_mono (hsub (inc i) ((ht' i).mp hi))
    exact Finset.mem_convexHull'.mpr ⟨w, fun v hv => (hw v hv).le, hsum, hval⟩
end dfv
end Poincare.Topology
end
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.Topology.Surface.Euler
open PoincareMT.Surface.Combinatorial.Incidence
universe u v
variable {M : Type u} [Qd M] [T2Space M]
  [ChartedSpace (Qb ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  [PreconnectedSpace M] {I : Type v} [Finite I]
theorem adKe (face : I → auq M)
    (coordinates : I → Qe (Qb ℝ (Fin 2)) M)
    (basis : I → AffineBasis (Fin 3) ℝ (Qb ℝ (Fin 2)))
    (hsource : ∀ i, convexHull ℝ (range (basis i)) ⊆ (coordinates i).source)
    (o7 : ∀ i, (face i).carrier = coordinates i '' convexHull ℝ (range (basis i)))
    (hcover : (⋃ i, (face i).carrier) = univ)
    (hinter : ∀ i j, i ≠ j →
      (∃ k l : Fin 3, (face i).carrier ∩ (face j).carrier =
          ((face i).boundary k).map '' Icc (0 : ℝ) 1 ∧
        ((face i).boundary k).map '' Icc (0 : ℝ) 1 =
          ((face j).boundary l).map '' Icc (0 : ℝ) 1) ∨
      ∃ w : Fin 3, (face i).carrier ∩ (face j).carrier ⊆ {coordinates i (basis i w)})
    (adjacent : aSA face → I × I)
    (aJE : ∀ e i, (∃ k, au9 face i k = e) ↔
      i = (adjacent e).1 ∨ i = (adjacent e).2) :
    ghw adjacent := by
  let V : Set M := range (fun p : I × Fin 3 => coordinates p.1 (basis p.1 p.2))
  have hV : V.Finite := finite_range _
  have hne (i : I) : (Vᶜ ∩ (face i).carrier).Nonempty := by
    have hni : (interior (face i).carrier).Nonempty := by
      rw [o7 i]
      exact adKf (coordinates i) (basis i) (hsource i)
    obtain ⟨p, hpi, hpV⟩ := (r2b hV).inter_open_nonempty
      _ isOpen_interior hni
    exact ⟨p, hpV, interior_subset hpi⟩
  intro i j
  have hchain := adKg (adKh hV)
    (fun i => (face i).carrier) (fun i => (face i).aoL)
    (by rw [hcover]; exact subset_univ _) hne i j
  induction hchain with
  | refl i => exact Relation.EqvGen.refl i
  | symm i j h ih => exact ih.symm
  | trans i j k hij hjk ihij ihjk => exact Relation.EqvGen.trans _ _ _ ihij ihjk
  | rel i j h =>
    by_cases hij : i = j
    · subst j
      exact Relation.EqvGen.refl i
    obtain ⟨p, hpV, hpi, hpj⟩ := h
    rcases hinter i j hij with ⟨k, l, _, hkl⟩ | ⟨w, hw⟩
    · let e := au9 face i k
      have hi := (aJE e i).mp ⟨k, rfl⟩
      have hj := (aJE e j).mp
        ⟨l, ((dkW face i j k l).mpr hkl).symm⟩
      rcases hi with hi | hi <;> rcases hj with hj | hj
      · exact (hij (hi.trans hj.symm)).elim
      · exact Relation.EqvGen.rel i j ⟨e, Prod.ext hi.symm hj.symm⟩
      · exact (Relation.EqvGen.rel j i ⟨e, Prod.ext hj.symm hi.symm⟩).symm
      · exact (hij (hi.trans hj.symm)).elim
    · exact (hpV ⟨(i, w), (mem_singleton_iff.mp (hw ⟨hpi, hpj⟩)).symm⟩).elim
end PoincareMT.Topology.Surface.Euler
end
section
open Set Metric
open scoped Topology Manifold ContDiff
namespace PoincareMT.Topology.Surface
namespace aeO
def e60 (c w : ℝ) (i : Bool) : Set ℝ :=
  if i then Ioo c (c + w) else Ioo (c - w) c
def dK9 (c w : ℝ) (i : Bool) : Set ℝ :=
  if i then Icc c (c + w) else Icc (c - w) c
theorem r2E (c w : ℝ) (i : Bool) :
    e60 c w i ⊆ dK9 c w i := by
  cases i <;> exact Ioo_subset_Icc_self
theorem r2F (c w : ℝ) (i : Bool) (hw : 0 ≤ w) :
    dK9 c w i ⊆ Icc (c - w) (c + w) := by
  cases i <;> intro x hx <;> change _ ≤ x ∧ x ≤ _ at hx ⊢ <;>
    constructor <;> linarith [hx.1, hx.2]
theorem adLr (c : ℝ) {w : ℝ} (hw : 0 < w) (i : Bool) :
    closure (e60 c w i) = dK9 c w i := by
  cases i <;> exact closure_Ioo (by linarith)
theorem r2G (c : ℝ) {w : ℝ} (hw : 0 < w) (i : Bool) :
    IsPathConnected (e60 c w i) := by
  cases i <;> exact (convex_Ioo _ _).isPathConnected (nonempty_Ioo.mpr (by linarith))
theorem r2H (c : ℝ) {w : ℝ} (hw : 0 ≤ w) (i : Bool) :
    c ∈ dK9 c w i := by
  cases i <;> constructor <;> linarith
theorem r2I {c w x : ℝ} {i : Bool}
    (hx : x ∈ e60 c w i) : x ≠ c := by
  cases i
  · exact ne_of_lt hx.2
  · exact ne_of_gt hx.1
theorem r2J {c w x : ℝ}
    (hx : x ∈ Icc (c - w) (c + w)) : ∃ i, x ∈ dK9 c w i := by
  by_cases hcx : c ≤ x
  · exact ⟨true, hcx, hx.2⟩
  · exact ⟨false, hx.1, (lt_of_not_ge hcx).le⟩
universe u
variable {M : Type u} [Qd M]
  [ChartedSpace (Qb ℝ (Fin 2)) M]
  {r : M → ℝ} {p : M}
variable (P : aeO r p)
noncomputable def bxL : Qe (ℝ × ℝ) M :=
  m8.symm.toHomeomorph.toOpenPartialHomeomorph.trans P.coordinates
def i8E (i : Bool × Bool) : Set (ℝ × ℝ) :=
  e60 P.center.1 P.width i.1 ×ˢ e60 P.center.2 P.width i.2
def ghD (i : Bool × Bool) : Set (ℝ × ℝ) :=
  dK9 P.center.1 P.width i.1 ×ˢ
    dK9 P.center.2 P.width i.2
def ab0 (i : Bool × Bool) : Set M := P.bxL '' P.i8E i
def a3F (i : Bool × Bool) : Set M := P.bxL '' P.ghD i
theorem kzU (i : Bool × Bool) : P.i8E i ⊆ P.ghD i :=
  prod_mono (r2E _ _ _) (r2E _ _ _)
theorem r2K (i : Bool × Bool) {q : ℝ × ℝ}
    (hq : q ∈ P.ghD i) :
    m8.symm q ∈ d1q P.center.1 P.center.2 P.width := by
  change m8 (m8.symm q) ∈ closedBall P.center P.width
  rw [m8.apply_symm_apply, ← closedBall_prod_same,
    Real.closedBall_eq_Icc, Real.closedBall_eq_Icc]
  exact ⟨r2F _ _ _ P.anr.le hq.1,
    r2F _ _ _ P.anr.le hq.2⟩
theorem e61 (i : Bool × Bool) :
    P.ghD i ⊆ P.bxL.source :=
  fun _ hq => ⟨mem_univ _, P.rectangle_subset (P.r2K i hq)⟩
theorem i8D (i : Bool × Bool) : P.a3F i ⊆ P.carrier := by
  rw [P.r2s]
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨m8.symm q, P.r2K i hq, rfl⟩
theorem kzV (i : Bool × Bool) : P.ab0 i ⊆ P.a3F i :=
  image_mono (P.kzU i)
theorem r2L (i : Bool × Bool) : IsPathConnected (P.ab0 i) :=
  ((r2G _ P.anr i.1).prod
    (r2G _ P.anr i.2)).image'
      (P.bxL.continuousOn.mono
        ((P.kzU i).trans (P.e61 i)))
theorem r2M (i : Bool × Bool) : p ∈ P.a3F i := by
  refine ⟨P.center, ⟨r2H _ P.anr.le i.1,
    r2H _ P.anr.le i.2⟩, ?_⟩
  change P.coordinates (m8.symm P.center) = p
  rw [← P.bfG]
  exact P.coordinates.right_inv (P.dys
    (P.dK7 P.eld))
theorem nxd : (⋃ i, P.a3F i) = P.carrier := by
  apply Subset.antisymm (iUnion_subset P.i8D)
  rw [P.r2s]
  rintro _ ⟨z, hz, rfl⟩
  rw [adLj] at hz
  obtain ⟨i, hi⟩ := r2J hz.1
  obtain ⟨j, hj⟩ := r2J hz.2
  refine mem_iUnion.mpr ⟨(i, j), m8 z, ⟨hi, hj⟩, ?_⟩
  change P.coordinates (m8.symm (m8 z)) = _
  rw [m8.symm_apply_apply]
theorem kzW (i : Bool × Bool) : Disjoint (P.ab0 i) P.circles := by
  apply disjoint_left.mpr
  rintro _ ⟨q, hq, rfl⟩ a8Y
  have hsource := (P.e61 i (P.kzU i hq)).2
  have aQm := (P.nxa hsource).mp a8Y
  have hne₁ := r2I hq.1
  have hne₂ := r2I hq.2
  have he : (m8.symm q) 0 = P.center.1 ∨
      (m8.symm q) 1 = P.center.2 := by
    cases P with
    | single x Q => exact Or.inl aQm
    | crossing x y hxy Q => exact aQm
  change q.1 = P.center.1 ∨ q.2 = P.center.2 at he
  exact he.elim hne₁ hne₂
variable [T2Space M]
omit [T2Space M] in
theorem r2N (i : Bool × Bool) : Qi (P.a3F i) := by
  have ahM (c : ℝ) (j : Bool) : Qi (dK9 c P.width j) := by
    cases j <;> exact isCompact_Icc
  exact ((ahM _ i.1).prod (ahM _ i.2)).image_of_continuousOn
    (P.bxL.continuousOn.mono (P.e61 i))
theorem r2O (i : Bool × Bool) : closure (P.ab0 i) = P.a3F i := by
  apply Subset.antisymm
  · exact closure_minimal (P.kzV i) (P.r2N i).isClosed
  · rintro _ ⟨q, hq, rfl⟩
    have bH5 : q ∈ closure (P.i8E i) := by
      simpa only [i8E, closure_prod_eq, adLr _ P.anr,
        ghD] using hq
    exact mem_closure_image
      (P.bxL.continuousAt (P.e61 i hq)) bH5
end aeO
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Topology Manifold ContDiff
namespace PoincareMT.Topology.Surface.afO
universe u
variable {M : Type u} [Qd M]
  [ChartedSpace (Qb ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  (D : afO (M := M))
theorem nw1 (R : D.regions) :
    frontier (connectedComponentIn (acU D.centers D.radius)ᶜ R) ⊆
      acU D.centers D.radius := by
  rw [D.nxD, ← D.cGI]
  rintro p hp
  obtain ⟨e, he⟩ := mem_iUnion.mp hp
  exact mem_iUnion.mpr ⟨e.1, he⟩
theorem d4r (R : D.regions) :
    closure (connectedComponentIn (acU D.centers D.radius)ᶜ R) \
      acU D.centers D.radius ⊆
        connectedComponentIn (acU D.centers D.radius)ᶜ R := by
  rintro p ⟨hp, hK⟩
  by_contra hn
  exact hK (D.nw1 R ⟨hp, fun hi => hn (interior_subset hi)⟩)
theorem adNk (R : D.regions) :
    closure (connectedComponentIn (acU D.centers D.radius)ᶜ R) \
      acU D.centers D.radius ⊆
        interior (connectedComponentIn (acU D.centers D.radius)ᶜ R) := by
  rintro p ⟨hp, hK⟩
  by_contra hn
  exact hK (D.nw1 R ⟨hp, hn⟩)
theorem b2H {R S : D.regions} (hne : R ≠ S) :
    Disjoint (connectedComponentIn (acU D.centers D.radius)ᶜ R)
      (connectedComponentIn (acU D.centers D.radius)ᶜ S) := by
  apply disjoint_left.mpr
  intro p hp hp'
  exact hne (Subtype.ext (D.i8J R R.property S S.property
    ((connectedComponentIn_eq hp).trans (connectedComponentIn_eq hp').symm)))
theorem r3O {R S : D.regions} (hne : R ≠ S)
    {A B : Set M}
    (hA : A \ acU D.centers D.radius ⊆ connectedComponentIn
      (acU D.centers D.radius)ᶜ R)
    (hB : B \ acU D.centers D.radius ⊆ connectedComponentIn
      (acU D.centers D.radius)ᶜ S) :
    A ∩ B = (A ∩ acU D.centers D.radius) ∩
      (B ∩ acU D.centers D.radius) := by
  ext p
  constructor
  · rintro ⟨hpA, hpB⟩
    have hpK : p ∈ acU D.centers D.radius := by
      by_contra hpK
      exact disjoint_left.mp (D.b2H hne) (hA ⟨hpA, hpK⟩) (hB ⟨hpB, hpK⟩)
    exact ⟨⟨hpA, hpK⟩, hpB, hpK⟩
  · exact fun hp => ⟨hp.1.1, hp.2.1⟩
theorem r3P
    {ι : Type*} [Finite ι] (region : ι → D.regions) (piece : ι → Set M)
    (hclosed : ∀ i, IsClosed (piece i))
    (wD : ∀ i, piece i ⊆ closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ (region i)))
    {N : Set M} (hN : IsOpen N) (hcover : N ⊆ ⋃ i, piece i) (R : D.regions) :
    N ∩ closure (connectedComponentIn (acU D.centers D.radius)ᶜ R) ⊆
      ⋃ i : {i : ι // region i = R}, piece i.1 := by
  have hsub : N ∩ connectedComponentIn (acU D.centers D.radius)ᶜ R ⊆
      ⋃ i : {i : ι // region i = R}, piece i.1 := by
    rintro p ⟨hpN, hpR⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hpN)
    have hpK : p ∉ acU D.centers D.radius :=
      connectedComponentIn_subset _ _ hpR
    have hpi := D.d4r (region i) ⟨wD i hi, hpK⟩
    have hiR : region i = R := by
      by_contra hne
      exact disjoint_left.mp (D.b2H hne) hpi hpR
    exact mem_iUnion.mpr ⟨⟨i, hiR⟩, hi⟩
  exact hN.inter_closure.trans
    (closure_minimal hsub (isClosed_iUnion_of_finite (fun i => hclosed i.1)))
theorem r3g
    {ι : Type*} [Finite ι] (region : ι → D.regions) (piece : ι → Set M)
    (hclosed : ∀ i, IsClosed (piece i))
    (wD : ∀ i, piece i ⊆ closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ (region i))) (R : D.regions) :
    frontier (⋃ i : {i : ι // region i = R}, piece i.1) ⊆
      acU D.centers D.radius ∪ frontier (⋃ i, piece i) := by
  intro p hp
  by_cases hpK : p ∈ acU D.centers D.radius
  · exact Or.inl hpK
  apply Or.inr
  have adNl := (isClosed_iUnion_of_finite (fun i : {i : ι // region i = R} =>
    hclosed i.1)).frontier_subset hp
  obtain ⟨i, hi⟩ := mem_iUnion.mp adNl
  have adNm : p ∈ ⋃ j, piece j := mem_iUnion.mpr ⟨i.1, hi⟩
  have hpR : p ∈ closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ R) := by
    simpa only [i.2] using wD i.1 hi
  have adNn := D.adNk R ⟨hpR, hpK⟩
  refine ⟨subset_closure adNm, ?_⟩
  intro f8o
  apply hp.2
  have hcover := D.r3P region piece hclosed wD
    isOpen_interior interior_subset R
  apply ((isOpen_interior.inter isOpen_interior).subset_interior_iff.mpr
    (show interior (⋃ j, piece j) ∩ interior (connectedComponentIn
      (acU D.centers D.radius)ᶜ R) ⊆
        ⋃ j : {j : ι // region j = R}, piece j.1 from
      fun _ h => hcover ⟨h.1, subset_closure (interior_subset h.2)⟩))
  exact ⟨f8o, adNn⟩
end PoincareMT.Topology.Surface.afO
end
section
open Set Classical
open scoped Manifold ContDiff Topology
namespace Poincare.Topology
universe u v
variable {X : Type u} [Qd X] {U K A : Set X}
theorem h9i
    (hcover : ∀ p ∈ closure U ∩ K,
      ∃ V : Set X, IsOpen V ∧ p ∈ V ∧ V ∩ closure U ⊆ A) :
    Disjoint (closure (U \ A)) K := by
  apply disjoint_left.mpr
  intro p hp hpK
  obtain ⟨V, hV, hpV, hVA⟩ := hcover p ⟨closure_mono sdiff_subset hp, hpK⟩
  obtain ⟨q, hqV, hq⟩ := mem_closure_iff.mp hp V hV hpV
  exact hq.2 (hVA ⟨hqV, subset_closure hq.1⟩)
theorem r3K (hU : IsOpen U)
    (cW : frontier U ⊆ K)
    (hcover : ∀ p ∈ closure U ∩ K,
      ∃ V : Set X, IsOpen V ∧ p ∈ V ∧ V ∩ closure U ⊆ A) :
    closure (U \ A) ⊆ U := by
  intro p hp
  have hpc : p ∈ closure U := closure_mono sdiff_subset hp
  by_contra hpU
  apply disjoint_left.mp (h9i hcover) hp
  apply cW
  rw [hU.frontier_eq]
  exact ⟨hpc, hpU⟩
theorem jw1 (hAU : A ⊆ K) :
    closure (U \ K) ∩ A ⊆ frontier A := by
  rintro p ⟨hp, hpA⟩
  refine ⟨subset_closure hpA, ?_⟩
  intro aMk
  obtain ⟨q, aEo, hq⟩ := mem_closure_iff.mp hp (interior A) isOpen_interior aMk
  exact hq.2 (hAU (interior_subset aEo))
theorem adNc
    {I : Type v} [Finite I] (pieces interfaces : I → Set X)
    (hU : IsOpen U) (hclosed : ∀ i, IsClosed (pieces i))
    (cW : frontier U ⊆ K)
    (aiE : ∀ i, frontier (pieces i) ⊆ K ∪ interfaces i)
    (hcover : ∀ p ∈ closure U ∩ K,
      ∃ V : Set X, IsOpen V ∧ p ∈ V ∧ V ∩ closure U ⊆ ⋃ i, pieces i) :
    frontier (U \ ⋃ i, pieces i) ⊆ ⋃ i, interfaces i := by
  have hopen : IsOpen (U \ ⋃ i, pieces i) :=
    hU.sdiff (isClosed_iUnion_of_finite hclosed)
  have hsubset := r3K hU cW hcover
  have hdisjoint := h9i hcover
  intro p hp
  have a4g := frontier_subset_closure hp
  have hpU := hsubset a4g
  have adNd : p ∉ K := fun hpK => disjoint_left.mp hdisjoint a4g hpK
  have b0E : p ∈ ⋃ i, pieces i := by
    by_contra aKQ
    exact hp.2 (hopen.interior_eq.symm ▸ And.intro hpU aKQ)
  obtain ⟨i, hpi⟩ := mem_iUnion.mp b0E
  have ah0 : p ∈ frontier (pieces i) :=
    jw1 (subset_iUnion pieces i) ⟨a4g, hpi⟩
  exact mem_iUnion.mpr ⟨i, (aiE i ah0).resolve_left adNd⟩
theorem adNe
    {I : Type v} [Finite I] (pieces : I → Set X)
    (hclosed : ∀ i, IsClosed (pieces i)) (hsub : ∀ i, pieces i ⊆ closure U) :
    closure U = (⋃ i, pieces i) ∪ closure (U \ ⋃ i, pieces i) := by
  apply subset_antisymm
  · apply closure_minimal ?_
      ((isClosed_iUnion_of_finite hclosed).union isClosed_closure)
    intro p hp
    by_cases b0E : p ∈ ⋃ i, pieces i
    · exact Or.inl b0E
    · exact Or.inr (subset_closure ⟨hp, b0E⟩)
  · exact union_subset (iUnion_subset hsub) (closure_mono sdiff_subset)
end Poincare.Topology
namespace PoincareMT.Topology.Surface
universe u v
variable {M : Type u} [Qd M] [T2Space M]
  [ChartedSpace (Qb ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
omit [T2Space M] [IsManifold (𝓡 2) ∞ M] in
theorem iaA
    {I : Type v} [Finite I] (p : M) {U K : Set M}
    (hU : IsOpen U) (hcompact : Qi (closure U))
    (hsource : closure U ⊆ (chartAt (Qb ℝ (Fin 2)) p).source)
    (pieces : I → Set M) (hclosed : ∀ i, IsClosed (pieces i))
    (hsub : ∀ i, pieces i ⊆ closure U) (cW : frontier U ⊆ K)
    (lines : List (Poincare.Topology.Plane.anf.Plane →ᵃ[ℝ] ℝ))
    (hsurj : ∀ l ∈ lines, Function.Surjective l)
    (aiE : ∀ i, frontier (pieces i) ⊆ K ∪
      (chartAt (Qb ℝ (Fin 2)) p) ⁻¹' (⋃ l ∈ lines, {z | l z = 0}))
    (hcover : ∀ q ∈ closure U ∩ K,
      ∃ V : Set M, IsOpen V ∧ q ∈ V ∧ V ∩ closure U ⊆ ⋃ i, pieces i) :
    ∃ T : Poincare.Topology.Plane.anf.vE,
      T.tobzA.support =
        closure ((chartAt (Qb ℝ (Fin 2)) p) '' (U \ ⋃ i, pieces i)) ∧
      T.tobzA.support ⊆ (chartAt (Qb ℝ (Fin 2)) p).target ∧
      (chartAt (Qb ℝ (Fin 2)) p).symm '' T.tobzA.support =
        closure (U \ ⋃ i, pieces i) ∧
      (chartAt (Qb ℝ (Fin 2)) p).symm '' T.tobzA.support ⊆ U ∧
      closure U = (⋃ i, pieces i) ∪
        ((chartAt (Qb ℝ (Fin 2)) p).symm '' T.tobzA.support) ∧
      (∀ i, ((chartAt (Qb ℝ (Fin 2)) p).symm '' T.tobzA.support) ∩ pieces i ⊆
        frontier (pieces i) ∩
          (chartAt (Qb ℝ (Fin 2)) p) ⁻¹' (⋃ l ∈ lines, {z | l z = 0})) ∧
      ∃ (b : AffineBasis (Fin 3) ℝ (Poincare.Topology.Plane.anf.Plane))
        (a9W : List (Poincare.Topology.Plane.anf.Plane →ᵃ[ℝ] ℝ))
        (P : Finset ((Poincare.Topology.Plane.anf.vE.single b b.ind).ac7
          a9W).Vertex → Prop),
        T = ((Poincare.Topology.Plane.anf.vE.single b b.ind).ac7
          a9W).amV P ∧
        T.tobzA.support ⊆ interior (convexHull ℝ (range b)) := by
  let e := chartAt (Qb ℝ (Fin 2)) p
  let C := U \ ⋃ i, pieces i
  have hCopen : IsOpen C := hU.sdiff (isClosed_iUnion_of_finite hclosed)
  have hCU : closure C ⊆ U :=
    Poincare.Topology.r3K hU cW hcover
  have r3L : closure C ⊆ closure U := closure_mono sdiff_subset
  have a1D : Qi (closure C) :=
    hcompact.of_isClosed_subset isClosed_closure r3L
  have bth : closure C ⊆ e.source := r3L.trans hsource
  have bao : frontier C ⊆ e ⁻¹' (⋃ l ∈ lines, {z | l z = 0}) := by
    have hf := Poincare.Topology.adNc pieces
      (fun _ => e ⁻¹' (⋃ l ∈ lines, {z | l z = 0})) hU hclosed cW aiE hcover
    intro q hq
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hf hq)
    exact hi
  have hopen : IsOpen (e '' C) :=
    e.isOpen_image_of_subset_source hCopen (subset_closure.trans bth)
  have hbounded : Bornology.IsBounded (e '' C) :=
    (a1D.image_of_continuousOn (e.continuousOn.mono bth)).isBounded.subset
      (image_mono subset_closure)
  have afW : frontier (e '' C) ⊆ ⋃ l ∈ lines, {z | l z = 0} := by
    rw [← r3M p a1D bth]
    rintro z ⟨q, hq, rfl⟩
    exact bao hq
  obtain ⟨T, hT, b, P, aIG, hinterior⟩ :=
    Poincare.Topology.Plane.anf.adFc
      hopen hbounded lines hsurj afW
  have hclosure : e '' closure C = closure (e '' C) :=
    image_closure_of_isCompact a1D (e.continuousOn.mono bth)
  have htarget : T.tobzA.support ⊆ e.target := by
    rw [hT, ← hclosure]
    rintro z ⟨q, hq, rfl⟩
    exact e.map_source (bth hq)
  have wL : e.symm '' T.tobzA.support = closure C := by
    rw [hT, ← hclosure, image_image]
    apply subset_antisymm
    · rintro q ⟨z, hz, rfl⟩
      simpa only [e.left_inv (bth hz)] using hz
    · intro q hq
      exact ⟨q, hq, e.left_inv (bth hq)⟩
  refine ⟨T, hT, htarget, wL, wL ▸ hCU, ?_, ?_, b, lines, P, aIG, hinterior⟩
  · rw [wL]
    exact Poincare.Topology.adNe pieces hclosed hsub
  · intro i q hq
    rw [wL] at hq
    have hqi := Poincare.Topology.jw1
      (subset_iUnion pieces i) hq
    refine ⟨hqi, (aiE i hqi).resolve_left ?_⟩
    exact fun hqK => disjoint_left.mp
      (Poincare.Topology.h9i hcover) hq.1 hqK
namespace afO
end afO
end PoincareMT.Topology.Surface
end
section
open Set Metric
open scoped Manifold ContDiff Topology
namespace PoincareMT.Topology.Surface
universe u
variable {M : Type u} [Qd M] [T2Space M]
  [ChartedSpace (Qb ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
namespace afO
variable (D : afO (M := M))
abbrev ajr := Σ i, Fin (D.dv4 i)
noncomputable def vertices : Finset M := by
  classical
  exact Finset.univ.biUnion fun a : D.ajr =>
    {(D.edge a.1 a.2).map 0, (D.edge a.1 a.2).map 1}
omit [T2Space M] in
theorem mem_vertices {x : M} : x ∈ D.vertices ↔
    ∃ a : D.ajr, x = (D.edge a.1 a.2).map 0 ∨ x = (D.edge a.1 a.2).map 1 := by
  classical
  simp [vertices]
omit [T2Space M] in
theorem g2D (a : D.ajr) :
    (D.edge a.1 a.2).map 0 ∈ D.vertices ∧ (D.edge a.1 a.2).map 1 ∈ D.vertices :=
  ⟨D.mem_vertices.mpr ⟨a, Or.inl rfl⟩, D.mem_vertices.mpr ⟨a, Or.inr rfl⟩⟩
omit [T2Space M] in
theorem r47 : (D.vertices : Set M) ⊆
    acU D.centers D.radius := by
  intro x hx
  rw [← D.cGI]
  obtain ⟨a, rfl | rfl⟩ := D.mem_vertices.mp hx
  · exact mem_iUnion.mpr ⟨a, mem_image_of_mem _ (by norm_num)⟩
  · exact mem_iUnion.mpr ⟨a, mem_image_of_mem _ (by norm_num)⟩
omit [T2Space M] in
theorem r48 (a : D.ajr) :
    (D.edge a.1 a.2).map 0 ≠ (D.edge a.1 a.2).map 1 := by
  intro h
  have := D.bzX a.1 a.2 (by norm_num) (by norm_num) h
  norm_num at this
omit [T2Space M] in
theorem r46 (a : D.ajr) :
    Disjoint ((D.edge a.1 a.2).map '' Ioo (0 : ℝ) 1) (D.vertices : Set M) := by
  apply disjoint_left.mpr
  rintro _ ⟨t, ht, rfl⟩ hv
  obtain ⟨b, hb⟩ := D.mem_vertices.mp hv
  by_cases hab : a = b
  · subst b
    rcases hb with hb | hb
    · exact ht.1.ne' (D.bzX a.1 a.2 ⟨ht.1.le, ht.2.le⟩ (by norm_num) hb)
    · exact ht.2.ne (D.bzX a.1 a.2 ⟨ht.1.le, ht.2.le⟩ (by norm_num) hb)
  · have hdis := Poincare.Topology.nxI
      (D.bzX a.1 a.2) (fun z hz => (D.fbo a b hab hz).1)
    apply disjoint_left.mp hdis (mem_image_of_mem _ ht)
    rcases hb with hb | hb
    · exact hb ▸ mem_image_of_mem _ (by norm_num : (0 : ℝ) ∈ Icc 0 1)
    · exact hb ▸ mem_image_of_mem _ (by norm_num : (1 : ℝ) ∈ Icc 0 1)
omit [T2Space M] in
theorem i8N (a : D.ajr) :
    Qi ((D.edge a.1 a.2).map '' Icc (0 : ℝ) 1) :=
  isCompact_Icc.image_of_continuousOn (D.edge a.1 a.2).smooth.continuousOn
theorem adQJ :
    ∃ P : ∀ p : D.vertices, aeO D.radius p,
      (∀ p, (P p).centers ⊆ (D.centers : Set M)) ∧
      (∀ p q, p ≠ q → Disjoint (P p).carrier (P q).carrier) ∧
      (∀ (p : D.vertices) (a : D.ajr), (p : M) ∉ (D.edge a.1 a.2).map '' Icc (0 : ℝ) 1 →
        Disjoint (P p).carrier ((D.edge a.1 a.2).map '' Icc (0 : ℝ) 1)) ∧
      (∀ p q, q ∈ (P p).carrier →
        (q ∈ acU D.centers D.radius ↔ q ∈ (P p).circles)) := by
  classical
  let N (p : M) := (⋃ a : {a : D.ajr |
    p ∉ (D.edge a.1 a.2).map '' Icc (0 : ℝ) 1},
      (D.edge a.val.1 a.val.2).map '' Icc (0 : ℝ) 1)ᶜ
  have hN (p : M) : N p ∈ 𝓝 p := by
    change (⋃ a : {a : D.ajr | p ∉ (D.edge a.1 a.2).map '' Icc (0 : ℝ) 1},
      (D.edge a.val.1 a.val.2).map '' Icc (0 : ℝ) 1)ᶜ ∈ 𝓝 p
    apply IsOpen.mem_nhds
    · exact (isClosed_iUnion_of_finite fun
        (a : {a : D.ajr | p ∉ (D.edge a.1 a.2).map '' Icc (0 : ℝ) 1}) =>
          (D.i8N a.val).isClosed).isOpen_compl
    · simp only [mem_compl_iff, mem_iUnion, not_exists]
      exact fun a => a.property
  have a8Y := nxb D.centers D.radius
    D.radius_pos D.closedBall_subset_target
  obtain ⟨P, akf, _, bqs, hdis, _, adQK⟩ :=
    adLb D.centers D.radius D.radius_pos
      D.closedBall_subset_target D.r3Q D.r3R D.vertices
      (fun p hp => a8Y ▸ D.r47 hp) N (fun p _ => hN p)
  refine ⟨P, akf, hdis, ?_, ?_⟩
  · intro p a ha
    apply disjoint_left.mpr
    intro z hz hza
    exact bqs p hz (mem_iUnion.mpr ⟨⟨a, ha⟩, hza⟩)
  · intro p q hq
    rw [a8Y]
    exact adQK p q hq
end afO
end PoincareMT.Topology.Surface
end
