/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright (c) 2026 The PoincareLib contributors. -/
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Tactic.FinCases
import Mathlib.Topology.LocallyFinite
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Algebra.Module.Cardinality
import PoincareCore.Part065
import PoincareCore.Part063
local notation:max "Qa" => NormedAddCommGroup
local notation:max "Qb" => EuclideanSpace
local notation:max "Qc" => NormedSpace
local notation:max "Qd" => OpenPartialHomeomorph
local notation:max "Qe" => TopologicalSpace
local notation:max "Qf" => ConnectedSpace
local notation:max "Qg" => IsCompact
local notation:max "Qh" => Continuous
local notation:max "Qi" => DecidableEq
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.ahp
private abbrev E2 := Qb Real (Fin 2)
variable {M : Type*} [Qe M]
def coq (e : Qd E2 M) (r t : Real) (i : Fin 2) : Set M :=
  e '' (a9v t i '' Icc (-aFW r t) (aFW r t))
def bM1 (e : Qd E2 M) (r t : Real) (i : Fin 2) : Set M :=
  e '' (aUW t i '' Icc (-aFW r t) (aFW r t))
theorem zLB {r t : Real}
    (hr : 0 < r) (ht : 0 < t) (htr : t < r ^ 2) (i : Fin 2) :
    a9v t i '' Icc (-aFW r t) (aFW r t) ⊆
      agC r := by
  rintro x ⟨s, hs, rfl⟩
  exact (gON hr ht htr i s).mpr hs
theorem zLC {r t : Real}
    (hr : 0 < r) (ht : 0 < t) (htr : t < r ^ 2) (i : Fin 2) :
    aUW t i '' Icc (-aFW r t) (aFW r t) ⊆
      agC r := by
  rintro x ⟨s, hs, rfl⟩
  exact (gNU hr ht htr i s).mpr hs
theorem qvU (e : Qd E2 M) {r t : Real}
    (hr : 0 < r) (ht : 0 < t) (htr : t < r ^ 2)
    (hrs : agC r ⊆ e.source) :
    (∀ i, Qg (coq e r t i) ∧ IsConnected (coq e r t i)) ∧
      Pairwise (fun i j => Disjoint (coq e r t i) (coq e r t j)) := by
  have hsub (i : Fin 2) := (zLB hr ht htr i).trans hrs
  have hrad := bUy htr
  constructor
  · intro i
    exact ⟨(zLv ht i _ _).image_of_continuousOn
      (e.continuousOn.mono (hsub i)),
      ((isConnected_Icc (by linarith : -aFW r t ≤ aFW r t)).image
        (a9v t i) (muz ht i).continuous.continuousOn).image
        e (e.continuousOn.mono (hsub i))⟩
  · intro i j hij
    apply disjoint_left.mpr
    rintro q ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
    have hyx : y = x := e.injOn (hsub j hy) (hsub i hx) heq
    exact disjoint_left.mp (qvR ht hij)
      (image_subset_range _ _ hx) (hyx ▸ image_subset_range _ _ hy)
theorem qvV (e : Qd E2 M) {r t : Real}
    (hr : 0 < r) (ht : 0 < t) (htr : t < r ^ 2)
    (hrs : agC r ⊆ e.source) :
    (∀ i, Qg (bM1 e r t i) ∧ IsConnected (bM1 e r t i)) ∧
      Pairwise (fun i j => Disjoint (bM1 e r t i) (bM1 e r t j)) := by
  have hsub (i : Fin 2) := (zLC hr ht htr i).trans hrs
  have hrad := bUy htr
  constructor
  · intro i
    exact ⟨(zLz ht i _ _).image_of_continuousOn
      (e.continuousOn.mono (hsub i)),
      ((isConnected_Icc (by linarith : -aFW r t ≤ aFW r t)).image
        (aUW t i) (mqy ht i).continuous.continuousOn).image
        e (e.continuousOn.mono (hsub i))⟩
  · intro i j hij
    apply disjoint_left.mpr
    rintro q ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
    have hyx : y = x := e.injOn (hsub j hy) (hsub i hx) heq
    exact disjoint_left.mp (zLy ht hij)
      (image_subset_range _ _ hx) (hyx ▸ image_subset_range _ _ hy)
theorem zLD (e : Qd E2 M) {r t : Real}
    (hr : 0 < r) (htr : t < r ^ 2) (i j : Fin 2) :
    e (eAl r t (i, j)) ∈ coq e r t i := by
  have hrad := bUy htr
  apply mem_image_of_mem
  refine ⟨if j = 0 then -aFW r t else aFW r t,
    ?_, f3S hr htr i j⟩
  split_ifs <;> constructor <;> linarith
theorem zLE (e : Qd E2 M) {r t : Real}
    (hr : 0 < r) (htr : t < r ^ 2) (i j : Fin 2) :
    e (f3R r t (i, j)) ∈ bM1 e r t i := by
  have hrad := bUy htr
  apply mem_image_of_mem
  refine ⟨if j = 0 then -aFW r t else aFW r t,
    ?_, gOO hr htr i j⟩
  split_ifs <;> constructor <;> linarith
theorem zLF (e : Qd E2 M)
    {h : M → Real} {c r t : Real} (hr : 0 < r) (ht : 0 < t) (htr : t < r ^ 2)
    (hrs : agC r ⊆ e.source)
    (zF : ∀ x ∈ e.source, h (e x) = c - x 0 ^ 2 + x 1 ^ 2) :
    (e '' agC r) ∩ (h ⁻¹' {c + t}) = ⋃ i, coq e r t i := by
  have heq : (e '' agC r) ∩ (h ⁻¹' {c + t}) =
      e '' (agC r ∩ {x : E2 | -(x 0) ^ 2 + (x 1) ^ 2 = t}) := by
    ext q
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, oW⟩
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      change h (e x) = c + t at oW
      rw [zF x (hrs hx)] at oW
      change -(x 0) ^ 2 + (x 1) ^ 2 = t
      linarith
    · rintro ⟨x, ⟨hx, oW⟩, rfl⟩
      refine ⟨⟨x, hx, rfl⟩, ?_⟩
      change h (e x) = c + t
      rw [zF x (hrs hx)]
      change -(x 0) ^ 2 + (x 1) ^ 2 = t at oW
      linarith
  rw [heq, muD hr ht htr, image_iUnion]
  rfl
theorem zLG (e : Qd E2 M)
    {h : M → Real} {c r t : Real} (hr : 0 < r) (ht : 0 < t) (htr : t < r ^ 2)
    (hrs : agC r ⊆ e.source)
    (zF : ∀ x ∈ e.source, h (e x) = c - x 0 ^ 2 + x 1 ^ 2) :
    (e '' agC r) ∩ (h ⁻¹' {c - t}) = ⋃ i, bM1 e r t i := by
  have heq : (e '' agC r) ∩ (h ⁻¹' {c - t}) =
      e '' (agC r ∩ {x : E2 | -(x 0) ^ 2 + (x 1) ^ 2 = -t}) := by
    ext q
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, oW⟩
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      change h (e x) = c - t at oW
      rw [zF x (hrs hx)] at oW
      change -(x 0) ^ 2 + (x 1) ^ 2 = -t
      linarith
    · rintro ⟨x, ⟨hx, oW⟩, rfl⟩
      refine ⟨⟨x, hx, rfl⟩, ?_⟩
      change h (e x) = c - t
      rw [zF x (hrs hx)]
      change -(x 0) ^ 2 + (x 1) ^ 2 = -t at oW
      linarith
  rw [heq, qvT hr ht htr, image_iUnion]
  rfl
theorem qvW (e : Qd E2 M)
    {h : M → Real} {c r t : Real} (hr : 0 < r) (ht : 0 < t) (htr : t < r ^ 2)
    (hrs : agC r ⊆ e.source)
    (zF : ∀ x ∈ e.source, h (e x) = c - x 0 ^ 2 + x 1 ^ 2) :
    h ⁻¹' {c + t} = (⋃ i, coq e r t i) ∪
      ((h ⁻¹' {c + t}) \ e '' aiU r) := by
  rw [← zLF e hr ht htr hrs zF]
  have hsub := image_mono (f := e) (bJP r)
  ext q
  constructor
  · intro hq
    by_cases hp : q ∈ e '' aiU r
    · exact Or.inl ⟨hsub hp, hq⟩
    · exact Or.inr ⟨hq, hp⟩
  · rintro (hq | hq)
    · exact hq.2
    · exact hq.1
theorem qvX (e : Qd E2 M)
    {h : M → Real} {c r t : Real} (hr : 0 < r) (ht : 0 < t) (htr : t < r ^ 2)
    (hrs : agC r ⊆ e.source)
    (zF : ∀ x ∈ e.source, h (e x) = c - x 0 ^ 2 + x 1 ^ 2) :
    h ⁻¹' {c - t} = (⋃ i, bM1 e r t i) ∪
      ((h ⁻¹' {c - t}) \ e '' aiU r) := by
  rw [← zLG e hr ht htr hrs zF]
  have hsub := image_mono (f := e) (bJP r)
  ext q
  constructor
  · intro hq
    by_cases hp : q ∈ e '' aiU r
    · exact Or.inl ⟨hsub hp, hq⟩
    · exact Or.inr ⟨hq, hp⟩
  · rintro (hq | hq)
    · exact hq.2
    · exact hq.1
theorem zLH (e : Qd E2 M)
    {h : M → Real} {c r t : Real} (hr : 0 < r) (ht : 0 < t) (htr : t < r ^ 2)
    (i : Fin 2) :
    coq e r t i ∩ ((h ⁻¹' {c + t}) \ e '' aiU r) ⊆
      range (fun j : Fin 2 × Fin 2 => e (eAl r t j)) := by
  rintro q ⟨⟨x, ⟨s, hs, rfl⟩, rfl⟩, _, hnot⟩
  have fq : a9v t i s ∈ agC r \ aiU r :=
    ⟨(gON hr ht htr i s).mpr hs,
      fun hx => hnot (mem_image_of_mem e hx)⟩
  rcases (j7z hr ht htr i s).mp fq with he | he
  · exact ⟨(i, 0), congrArg e (by simpa [he] using (f3S hr htr i 0).symm)⟩
  · exact ⟨(i, 1), congrArg e (by simpa [he] using (f3S hr htr i 1).symm)⟩
theorem zLI (e : Qd E2 M)
    {h : M → Real} {c r t : Real} (hr : 0 < r) (ht : 0 < t) (htr : t < r ^ 2)
    (i : Fin 2) :
    bM1 e r t i ∩ ((h ⁻¹' {c - t}) \ e '' aiU r) ⊆
      range (fun j : Fin 2 × Fin 2 => e (f3R r t j)) := by
  rintro q ⟨⟨x, ⟨s, hs, rfl⟩, rfl⟩, _, hnot⟩
  have fq : aUW t i s ∈ agC r \ aiU r :=
    ⟨(gNU hr ht htr i s).mpr hs,
      fun hx => hnot (mem_image_of_mem e hx)⟩
  rcases (muG hr ht htr i s).mp fq with he | he
  · exact ⟨(i, 0), congrArg e (by simpa [he] using (gOO hr htr i 0).symm)⟩
  · exact ⟨(i, 1), congrArg e (by simpa [he] using (gOO hr htr i 1).symm)⟩
end Poincare.Manifold.kG.ahp
end
end
section
noncomputable section
open Set Metric
namespace Poincare.Manifold.kG.Saddle.Nested
private abbrev E2 := Qb Real (Fin 2)
def b7r (q : E2) : Real := 13 / 10 - (q 0)^2 - (q 1)^2 - (3 / 10) * q 0
def eAi : Set E2 := {q | ‖q‖^2 + (b7r q)^2 = 1}
def cDr (σ z : Real) : E2 :=
  bbk z • EuclideanSpace.single 0 1 +
    (σ * Real.sqrt (dfi z)) • EuclideanSpace.single 1 1
@[simp] theorem j7u (σ z : Real) : cDr σ z 0 = bbk z := by
  simp [cDr]
@[simp] theorem zKX (σ z : Real) : cDr σ z 1 = σ * Real.sqrt (dfi z) := by
  simp [cDr]
theorem qvt (σ : Real) : Qh (cDr σ) := by
  unfold cDr dfi bbk
  fun_prop
theorem qvu {σ z : Real} (hσ : σ^2 = 1) (hz : 0 ≤ dfi z) :
    ‖cDr σ z‖^2 = 1 - z^2 := by
  rw [bBd, j7u, zKX, mul_pow, hσ, one_mul, Real.sq_sqrt hz]
  dsimp [dfi]
  ring
theorem zKY {σ z : Real} (hσ : σ^2 = 1) (hz : 0 ≤ dfi z) :
    b7r (cDr σ z) = z := by
  have hn := qvu hσ hz
  rw [bBd] at hn
  dsimp [b7r]
  simp only [j7u] at *
  dsimp [bbk] at *
  nlinarith
theorem qvv {σ z : Real} (hσ : σ^2 = 1) (hz : 0 ≤ dfi z) :
    cDr σ z ∈ eAi := by
  change ‖cDr σ z‖^2 + (b7r (cDr σ z))^2 = 1
  rw [qvu hσ hz, zKY hσ hz]
  ring
theorem qvw {q : E2} (hq : q ∈ eAi) :
    q 0 = bbk (b7r q) ∧
      (q 1)^2 = dfi (b7r q) := by
  change ‖q‖^2 + (b7r q)^2 = 1 at hq
  rw [bBd] at hq
  have hsource : b7r q = 13 / 10 - (q 0)^2 - (q 1)^2 - (3 / 10) * q 0 := rfl
  have hx : q 0 = bbk (b7r q) := by
    dsimp [bbk]
    nlinarith
  refine ⟨hx, ?_⟩
  dsimp [dfi]
  rw [← hx]
  nlinarith
theorem zKZ {q : E2} (hq : q ∈ eAi) :
    q = cDr 1 (b7r q) ∨ q = cDr (-1) (b7r q) := by
  obtain ⟨hx, hy⟩ := qvw hq
  have hs : Real.sqrt (dfi (b7r q)) = |q 1| := by
    rw [← hy, Real.sqrt_sq_eq_abs]
  by_cases hpos : 0 ≤ q 1
  · left
    ext i
    fin_cases i
    · change q 0 = cDr 1 (b7r q) 0
      rw [j7u]
      exact hx
    · simp [hs, abs_of_nonneg hpos]
  · right
    ext i
    fin_cases i
    · change q 0 = cDr (-1) (b7r q) 0
      rw [j7u]
      exact hx
    · simp [hs, abs_of_neg (lt_of_not_ge hpos)]
theorem zK0 : eAi =
    cDr 1 '' Icc 0 eYV ∪ cDr (-1) '' Icc 0 eYV := by
  apply Subset.antisymm
  · intro q hq
    have hz : b7r q ∈ Icc 0 eYV :=
      (mui _).mp (by
        rw [← (qvw hq).2]
        exact sq_nonneg _)
    rcases zKZ hq with he | he
    · exact Or.inl ⟨b7r q, hz, he.symm⟩
    · exact Or.inr ⟨b7r q, hz, he.symm⟩
  · rintro q (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact qvv (by norm_num) ((mui z).mpr hz)
    · exact qvv (by norm_num) ((mui z).mpr hz)
theorem zKW : IsConnected eAi := by
  rw [zK0]
  apply ((isConnected_Icc gOI.le).image _
    (qvt 1).continuousOn).union ?_
      ((isConnected_Icc gOI.le).image _ (qvt (-1)).continuousOn)
  refine ⟨cDr 1 0, ⟨0, ⟨le_rfl, gOI.le⟩, rfl⟩,
    ⟨0, ⟨le_rfl, gOI.le⟩, ?_⟩⟩
  simp [cDr]
end Poincare.Manifold.kG.Saddle.Nested
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Terminal
open ahp
private abbrev E2 := Qb Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
theorem qpV
    (C : Fin 2 → S1 → E2) (hC : ∀ i, Qh (C i))
    (hdis : Disjoint (range (C 0)) (range (C 1)))
    (A : Set E2) (hcover : (⋃ i, range (C i)) = A)
    (R : Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
    {r t : Real} (hr : 0 < r) (ht : 0 < t) (htr : t < r ^ 2)
    (oW : ∀ x ∈ agC r, R x ∈ A ↔ -(x 0)^2 + (x 1)^2 = -t)
    (hcenter : ∀ i, R (aUW t i 0) ∈ range (C i)) :
    ∀ i s, s ∈ Icc (-aFW r t) (aFW r t) →
      R (aUW t i s) ∈ range (C i) := by
  intro i s hs
  let β : Real → E2 := R ∘ aUW t i
  let I := Icc (-aFW r t) (aFW r t)
  have hβ : Qh β := R.continuous.comp (mqy ht i).continuous
  have hconn : IsPreconnected (β '' I) := isPreconnected_Icc.image β hβ.continuousOn
  have hsub : β '' I ⊆ range (C 0) ∪ range (C 1) := by
    rintro x ⟨u, hu, rfl⟩
    have hx : β u ∈ A := (oW _ ((gNU hr ht htr i u).mpr hu)).mpr
      (iHu ht i u)
    rw [← hcover] at hx
    simpa only [mem_iUnion, Fin.exists_fin_two, mem_union] using hx
  have aqU := isPreconnected_iff_subset_of_disjoint_closed.mp hconn
    (range (C 0)) (range (C 1)) (isCompact_range (hC 0)).isClosed
    (isCompact_range (hC 1)).isClosed hsub (by rw [hdis.inter_eq, inter_empty])
  have hzero : (0 : Real) ∈ I :=
    ⟨neg_nonpos.mpr (bUy htr).le, (bUy htr).le⟩
  have hmid : β 0 ∈ β '' I := mem_image_of_mem β hzero
  have hpoint : β s ∈ β '' I := mem_image_of_mem β hs
  have hc : β 0 ∈ range (C i) := hcenter i
  change β s ∈ range (C i)
  fin_cases i
  · rcases aqU with h | h
    · exact h hpoint
    · exact (disjoint_left.mp hdis hc (h hmid)).elim
  · rcases aqU with h | h
    · exact (disjoint_left.mp hdis (h hmid) hc).elim
    · exact h hpoint
end Poincare.Manifold.kG.akl.Terminal
end
end
section
open Set
namespace Poincare.Manifold.kG.Plane
theorem qsA {N : ℕ} (hN : 2 ≤ N) (k : Fin N) :
    atr (finRotate N k) k = N - 1 := by
  have yI : atr k (finRotate N k) = 1 := by
    simpa only [Function.iterate_one] using j6Q k 1 (by omega)
  have hk : k ≠ finRotate N k := by
    intro h
    rw [← h, gOm] at yI
    omega
  have hsum := iIj (finRotate N k) k hk
  omega
variable {n : ℕ}
theorem qsB (k : Fin (n + 4)) :
    aN4 (finRotate (n + 4) k) (n + 2) (Fin.last (n + 2)) =
      (finRotate (n + 4)).symm k := by
  have hd : atr (finRotate (n + 4) k) k = n + 3 := by
    simpa using qsA (by omega) k
  have hreach : (finRotate (n + 4))^[n + 3] (finRotate (n + 4) k) = k := by
    rw [← hd]
    exact cUs _ _
  rw [f3w]
  apply (finRotate (n + 4)).injective
  rw [Equiv.apply_symm_apply]
  simpa only [Function.iterate_succ_apply'] using hreach
theorem zFm (k : Fin (n + 4)) :
    range (fun j : Fin (n + 2) =>
      aN4 (finRotate (n + 4) k) (n + 2) j.castSucc) =
      ({k, (finRotate (n + 4)).symm k} : Set (Fin (n + 4)))ᶜ := by
  have hd : atr (finRotate (n + 4) k) k = n + 3 := by
    simpa using qsA (by omega) k
  have hlast := qsB k
  rw [f3w] at hlast
  have hpred : atr (finRotate (n + 4) k) ((finRotate (n + 4)).symm k) = n + 2 := by
    rw [← hlast]
    exact j6Q _ _ (by omega)
  have hinj : Function.Injective (atr (finRotate (n + 4) k)) := by
    intro i j hij
    have h := congrArg (fun m => (finRotate (n + 4))^[m] (finRotate (n + 4) k)) hij
    simpa only [cUs] using h
  ext i
  rw [fre _ _ (by omega)]
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
  constructor
  · intro hi
    constructor
    · intro hik
      subst i
      omega
    · intro hip
      subst i
      omega
  · intro hi
    have hbound := cK1 (finRotate (n + 4) k) i
    by_contra hlt
    have hcases : atr (finRotate (n + 4) k) i = n + 2 ∨
        atr (finRotate (n + 4) k) i = n + 3 := by omega
    rcases hcases with heq | heq
    · exact hi.2 (hinj (heq.trans hpred.symm))
    · exact hi.1 (hinj (heq.trans hd.symm))
def cvN {E : Type*} (p : Polygon E (n + 4)) (k : Fin (n + 4)) :
    Polygon E (n + 3) := bM3 p (finRotate (n + 4) k) (n + 2)
variable {E : Type*} [Qa E] [Qc ℝ E]
theorem amq.zvj {p : Polygon E (n + 4)}
    (hp : amq p) (k : Fin (n + 4))
    (aQu : p k ∈ segment ℝ (p ((finRotate (n + 4)).symm k)) (p (finRotate (n + 4) k))) :
    amq (cvN p k) := by
  have hsplit := (gOk aQu).1
  have hT : aBo p k ⊆
      segment ℝ (p ((finRotate (n + 4)).symm k)) (p (finRotate (n + 4) k)) := by
    apply convexHull_min _ (convex_segment (𝕜 := ℝ) _ _)
    rintro z (hz | hz | hz)
    · exact hz.symm ▸ aQu
    · exact hz.symm ▸ left_mem_segment ℝ _ _
    · exact hz.symm ▸ right_mem_segment ℝ _ _
  have had : eez p k := by
    change aBo p k ∩ p.boundary ℝ = _
    apply subset_antisymm _ (msu p k)
    rintro z ⟨hz, _⟩
    exact hsplit.symm ▸ hT hz
  have hDT : segment ℝ (p ((finRotate (n + 4)).symm k)) (p (finRotate (n + 4) k)) ⊆
      aBo p k := segment_subset_convexHull (by simp) (by simp)
  have hinj := iIh (finRotate (n + 4) k) (show n + 2 < n + 4 by omega)
  have hnext (i : Fin (n + 2)) :
      (bM3 p (finRotate (n + 4) k) (n + 2)) (finRotate (n + 3) i.castSucc) =
        p (finRotate (n + 4) (aN4 (finRotate (n + 4) k) (n + 2) i.castSucc)) := by
    change p (aN4 (finRotate (n + 4) k) (n + 2)
      (finRotate (n + 3) i.castSucc)) = _
    rw [show finRotate (n + 3) i.castSucc = i.succ from finRotate_of_lt i.isLt,
      ez6]
  have iIl := qsB k
  have hlast : (bM3 p (finRotate (n + 4) k) (n + 2)) (Fin.last (n + 2)) =
      p ((finRotate (n + 4)).symm k) := congrArg p iIl
  have hzero : (bM3 p (finRotate (n + 4) k) (n + 2))
      (finRotate (n + 3) (Fin.last (n + 2))) = p (finRotate (n + 4) k) := by
    rw [finRotate_last]
    rfl
  rw [f3w] at iIl
  have lZ (i : Fin (n + 2)) :
      (bM3 p (finRotate (n + 4) k) (n + 2)).edgeSet ℝ (Fin.last (n + 2)) ∩
        (bM3 p (finRotate (n + 4) k) (n + 2)).edgeSet ℝ i.castSucc ⊆
      {(bM3 p (finRotate (n + 4) k) (n + 2)) (Fin.last (n + 2)),
        (bM3 p (finRotate (n + 4) k) (n + 2)) (finRotate (n + 3) (Fin.last (n + 2)))} ∩
      {(bM3 p (finRotate (n + 4) k) (n + 2)) i.castSucc,
        (bM3 p (finRotate (n + 4) k) (n + 2)) (finRotate (n + 3) i.castSucc)} := by
    rw [iIi, ez7, iIl, hlast, hzero, hnext]
    have hr : aN4 (finRotate (n + 4) k) (n + 2) i.castSucc ∈
        range (fun j : Fin (n + 2) => aN4 (finRotate (n + 4) k) (n + 2) j.castSucc) :=
      ⟨i, rfl⟩
    rw [zFm] at hr
    have hne := not_or.mp hr
    rintro z ⟨hzD, hzi⟩
    exact hp.ee0 k had _ hne.1 hne.2 ⟨hDT hzD, hzi⟩
  change amq (bM3 p (finRotate (n + 4) k) (n + 2))
  refine ⟨by omega, hp.aTP.comp hinj, ?_⟩
  intro i j
  refine Fin.lastCases ?_ (fun a => ?_) i
  · refine Fin.lastCases ?_ (fun b => ?_) j
    · intro hne
      exact (hne rfl).elim
    · intro _
      exact lZ b
  · refine Fin.lastCases ?_ (fun b => ?_) j
    · intro _ z hz
      exact ⟨(lZ a ⟨hz.2, hz.1⟩).2, (lZ a ⟨hz.2, hz.1⟩).1⟩
    · intro hne
      rw [ez7, ez7, hnext, hnext]
      exact hp.bt3 _ _ (fun hab => hne (hinj hab))
end Poincare.Manifold.kG.Plane
end
section
open Set
open scoped ContDiff
namespace Poincare.Manifold.kG.Plane
section Module
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
noncomputable def bry (p : Polygon E n) (k : Fin n) (t : ℝ) : Polygon E n :=
  eeZ p k (de9 (p k) (p ((finRotate n).symm k))
    (p (finRotate n k)) t)
theorem j5l (p : Polygon E n) (k : Fin n) :
    bry p k 0 = p := by
  rw [bry, zEV, zEW]
theorem qn0 (p : Polygon E n) (k : Fin n) :
    bry p k 1 k = midpoint ℝ (p ((finRotate n).symm k)) (p (finRotate n k)) := by
  rw [bry, eYJ, zEX]
end Module
theorem amq.iGQ {E : Type*}
    [Qa E] [Qc ℝ E] {n : ℕ} {p : Polygon E n}
    (hp : amq p) (k : Fin n) (had : eez p k)
    {t : ℝ} (ht : t ∈ Icc 0 1) : amq (bry p k t) := by
  have hpk : (finRotate n).symm k ≠ k := by
    intro h
    have alH := congrArg (finRotate n) h
    rw [Equiv.apply_symm_apply] at alH
    exact hp.hasNondegenerateEdges k (congrArg p alH)
  have ha : p ((finRotate n).symm k) ≠ p k := fun h => hpk (hp.aTP h)
  have hb : p (finRotate n k) ≠ p k := (hp.hasNondegenerateEdges k).symm
  have ccA := j5e hp.three_le k
  have hinter : segment ℝ (p k) (p ((finRotate n).symm k)) ∩
      segment ℝ (p k) (p (finRotate n k)) ⊆ {p k} := by
    rintro z ⟨hzp, hzs⟩
    have j6T : z ∈ p.edgeSet ℝ ((finRotate n).symm k) := by
      rw [aRu, Equiv.apply_symm_apply, segment_symm]
      exact hzp
    have rP := hp.bt3 _ k hpk
      ⟨j6T, (aRu p k).symm ▸ hzs⟩
    rw [Equiv.apply_symm_apply] at rP
    rcases rP.1 with hzp | hzk
    · rcases rP.2 with hzk | hzs
      · exact hzk
      · exact (ccA (hp.aTP (hzp.symm.trans hzs))).elim
    · exact hzk
  have aij := qsu ha hb hinter ht
  exact hp.mso k had _
    (j6U _ _ _ ht) aij.1 aij.2.1 aij.2.2
theorem qn1 {W E : Type*}
    [Qa W] [Qc ℝ W]
    [Qa E] [Qc ℝ E] {n : ℕ} {s : ℕ∞ω}
    {p : W → Polygon E n} {tau : W → ℝ} (k i : Fin n)
    (hp : ∀ j, ContDiff ℝ s (fun z => p z j)) (kB : ContDiff ℝ s tau) :
    ContDiff ℝ s (fun z => bry (p z) k (tau z) i) := by
  by_cases hik : i = k
  · subst i
    simpa only [bry, eYJ] using
      zEY (hp k) (hp ((finRotate n).symm k)) (hp (finRotate n k)) kB
  · simpa only [bry, deU _ _ _ hik] using hp i
end Poincare.Manifold.kG.Plane
end
section
open Set
namespace Poincare.Manifold.kG.Plane
variable {E : Type*} [Qa E] [Qc ℝ E] {n : ℕ}
  {p : Polygon E n}
theorem amq.qsJ
    (hp : amq p) (k : Fin n) (f : E ≃ᴬ[ℝ] (ℝ × ℝ))
    (hfk : f (p k) = (0, 0))
    (hfp : f (p ((finRotate n).symm k)) = (1, 0))
    (hfs : f (p (finRotate n k)) = (0, 1))
    (hempty : ∀ j, f (p j) ∈ aFX →
      j = k ∨ j = (finRotate n).symm k ∨ j = finRotate n k) :
    Disjoint (interior aFX) (f '' p.boundary ℝ) := by
  apply Set.disjoint_left.mpr
  intro w hwT hwB
  obtain ⟨z, hzB, rfl⟩ := hwB
  have aae := hwT
  rw [coj] at aae
  have hzC : f z ∉ by5 := by
    intro h
    rcases (b7q _).mp h with h | h
    · exact aae.2.1.ne' h.2.2
    · exact aae.1.ne' h.1
  obtain ⟨i, hi⟩ := (cK0 p z).mp hzB
  have himage : f '' p.edgeSet ℝ i =
      segment ℝ (f (p i)) (f (p (finRotate n i))) := by
    rw [aRu]
    exact image_segment ℝ f.toAffineEquiv.toAffineMap _ _
  have hzi : f z ∈ segment ℝ (f (p i)) (f (p (finRotate n i))) :=
    himage ▸ mem_image_of_mem f hi
  have hik : i ≠ k := by
    intro heq
    rw [heq, hfk, hfs] at hzi
    exact hzC (Or.inr hzi)
  have hip : i ≠ (finRotate n).symm k := by
    intro heq
    rw [heq, (finRotate n).apply_symm_apply, hfp, hfk, segment_symm] at hzi
    exact hzC (Or.inl hzi)
  obtain ⟨c, hc, hcT, _⟩ := iIk hzi hwT
    (hp.j6V k f hfk hfp hfs i hik hip)
  obtain ⟨l, hcl⟩ : ∃ l : Fin n, c = f (p l) := by
    rcases hc with hc | hc
    · exact ⟨i, hc⟩
    · exact ⟨finRotate n i, hc⟩
  rw [hcl] at hcT
  rcases hempty l (interior_subset hcT) with rfl | rfl | rfl
  · rw [hfk, coj] at hcT
    exact (lt_irrefl 0) hcT.1
  · rw [hfp, coj] at hcT
    exact (lt_irrefl 0) hcT.2.1
  · rw [hfs, coj] at hcT
    exact (lt_irrefl 0) hcT.1
theorem amq.zFG
    (hp : amq p) (hn : 3 < n) (k : Fin n) (f : E ≃ᴬ[ℝ] (ℝ × ℝ))
    (hfk : f (p k) = (0, 0))
    (hfp : f (p ((finRotate n).symm k)) = (1, 0))
    (hfs : f (p (finRotate n k)) = (0, 1))
    (hempty : ∀ j, f (p j) ∈ aFX →
      j = k ∨ j = (finRotate n).symm k ∨ j = finRotate n k) :
    aFX ∩ (f '' p.boundary ℝ) = by5 := by
  have himage (i : Fin n) : f '' p.edgeSet ℝ i =
      segment ℝ (f (p i)) (f (p (finRotate n i))) := by
    rw [aRu]
    exact image_segment ℝ f.toAffineEquiv.toAffineMap _ _
  have hpred : f '' p.edgeSet ℝ ((finRotate n).symm k) =
      segment ℝ (0, 0) (1, 0) := by
    rw [himage, (finRotate n).apply_symm_apply, hfp, hfk, segment_symm]
  have hsucc : f '' p.edgeSet ℝ k = segment ℝ (0, 0) (0, 1) := by
    rw [himage, hfk, hfs]
  apply subset_antisymm
  · intro w hw
    by_contra hwC
    have hx : 0 < w.1 := by
      by_contra! h
      have heq : w.1 = 0 := le_antisymm h hw.1.1
      exact hwC ((b7q w).mpr
        (Or.inr ⟨heq, hw.1.2.1, by linarith [hw.1.2.2]⟩))
    have hy : 0 < w.2 := by
      by_contra! h
      have heq : w.2 = 0 := le_antisymm h hw.1.2.1
      exact hwC ((b7q w).mpr
        (Or.inl ⟨hw.1.1, by linarith [hw.1.2.2], heq⟩))
    have hdis := hp.qsJ k f hfk hfp hfs hempty
    have hH : w.1 + w.2 = 1 := by
      apply le_antisymm hw.1.2.2
      by_contra! h
      have cib : w ∈ interior aFX := by
        rw [coj]
        exact ⟨hx, hy, h⟩
      exact Set.disjoint_left.mp hdis cib hw.2
    obtain ⟨z, hzB, hzw⟩ := hw.2
    obtain ⟨i, hi⟩ := (cK0 p z).mp hzB
    have hwi : w ∈ segment ℝ (f (p i)) (f (p (finRotate n i))) := by
      rw [← himage]
      exact ⟨z, hi, hzw⟩
    have hik : i ≠ k := by
      intro heq
      rw [heq, hfk, hfs] at hwi
      exact hwC (Or.inr hwi)
    have hip : i ≠ (finRotate n).symm k := by
      intro heq
      rw [heq, (finRotate n).apply_symm_apply, hfp, hfk, segment_symm] at hwi
      exact hwC (Or.inl hwi)
    have msF : p k ∉ p.edgeSet ℝ i := by
      intro h
      rcases (hp.aVV k i).mp h with heq | heq
      · exact hik heq.symm
      · exact hip ((finRotate n).injective
          (heq.symm.trans ((finRotate n).apply_symm_apply k).symm))
    have cUu : segment ℝ (f (p i)) (f (p (finRotate n i))) ⊆ f '' p.boundary ℝ := by
      rw [← himage]
      exact image_mono (bGN p i)
    have msG : Disjoint (segment ℝ (f (p i)) (f (p (finRotate n i))))
        (interior aFX) := hdis.symm.mono_left cUu
    have j6 : ∀ c ∈ ({f (p i), f (p (finRotate n i))} : Set (ℝ × ℝ)),
        c ∈ aFX → c ∈ ({(1, 0), (0, 1)} : Set (ℝ × ℝ)) := by
      intro c hc hcT
      obtain ⟨l, hl, hcl⟩ : ∃ l : Fin n, p l ∈ p.edgeSet ℝ i ∧ c = f (p l) := by
        rcases hc with hc | hc
        · exact ⟨i, iIg p i, hc⟩
        · exact ⟨finRotate n i, msf p i, hc⟩
      rw [hcl] at hcT ⊢
      rcases hempty l hcT with rfl | rfl | rfl
      · exact (msF hl).elim
      · exact Or.inl hfp
      · exact Or.inr hfs
    have hinc : segment ℝ (f (p i)) (f (p (finRotate n i))) ∩ {(1, 0), (0, 1)} ⊆
        {f (p i), f (p (finRotate n i))} := by
      intro c hc
      obtain ⟨l, hcl⟩ : ∃ l : Fin n, c = f (p l) := by
        rcases hc.2 with hc | hc
        · exact ⟨(finRotate n).symm k, hc.trans hfp.symm⟩
        · exact ⟨finRotate n k, hc.trans hfs.symm⟩
      have hl : p l ∈ p.edgeSet ℝ i := by
        have hmem := hc.1
        rw [hcl, ← himage] at hmem
        obtain ⟨v, hv, heq⟩ := hmem
        exact f.injective heq ▸ hv
      rcases (hp.aVV l i).mp hl with heq | heq
      · exact Or.inl (by rw [hcl, heq])
      · right
        change c = f (p (finRotate n i))
        rw [hcl, heq]
    rcases qsH hwi ⟨hx, hy⟩ hH msG j6 hinc with
      ⟨ha, _⟩ | ⟨ha, hb⟩
    · exact hip (hp.aTP (f.injective (ha.trans hfp.symm)))
    · have hi : i = finRotate n k := hp.aTP (f.injective (ha.trans hfs.symm))
      have hnext : finRotate n i = (finRotate n).symm k :=
        hp.aTP (f.injective (hb.trans hfp.symm))
      have aGy : finRotate n (finRotate n (finRotate n k)) = k := by
        rw [← hi, hnext, (finRotate n).apply_symm_apply]
      let : NeZero n := ⟨by omega⟩
      simp only [finRotate_apply, add_assoc] at aGy
      have hzero : (1 : Fin n) + (1 + 1) = 0 :=
        add_left_cancel (aGy.trans (add_zero k).symm)
      have hval := congrArg Fin.val hzero
      norm_num [Fin.add_def, Fin.val_natCast, Nat.mod_eq_of_lt (show 1 < n by omega),
        Nat.mod_eq_of_lt (show 2 < n by omega), Nat.mod_eq_of_lt hn] at hval
  · intro w hw
    refine ⟨?_, ?_⟩
    · rcases (b7q w).mp hw with h | h
      · exact ⟨h.1, by linarith [h.2.2], by linarith [h.2.1, h.2.2]⟩
      · exact ⟨by linarith [h.1], h.2.1, by linarith [h.1, h.2.2]⟩
    · rcases hw with hw | hw
      · exact image_mono (bGN p _) (hpred.symm ▸ hw)
      · exact image_mono (bGN p _) (hsucc.symm ▸ hw)
theorem amq.zFe
    [FiniteDimensional ℝ E] (hp : amq p)
    (hdim : Module.finrank ℝ E = 2) (hn : 3 < n) (k : Fin n)
    (hli : LinearIndependent ℝ
      ![p ((finRotate n).symm k) - p k, p (finRotate n k) - p k])
    (X : E →L[ℝ] ℝ) (hX : Function.Surjective X)
    (hsupport : ∀ j, X (p k) ≤ X (p j))
    (hempty : ∀ j, p j ∈ convexHull ℝ {p k, p ((finRotate n).symm k), p (finRotate n k)} →
      j = k ∨ j = (finRotate n).symm k ∨ j = finRotate n k) :
    (convexHull ℝ {p k, p ((finRotate n).symm k), p (finRotate n k)} ∩ p.boundary ℝ =
      segment ℝ (p k) (p ((finRotate n).symm k)) ∪ segment ℝ (p k) (p (finRotate n k))) ∧
    convexHull ℝ {p k, p ((finRotate n).symm k), p (finRotate n k)} ⊆
      closure (awZ p) := by
  let C := convexHull ℝ {p k, p ((finRotate n).symm k), p (finRotate n k)}
  let D := segment ℝ (p k) (p ((finRotate n).symm k)) ∪ segment ℝ (p k) (p (finRotate n k))
  obtain ⟨f, hfk, hfp, hfs, r, hr, hr1, dmA, _⟩ :=
    hp.qsy hdim k hli X hX hsupport
  have hnorm : f '' C = aFX := by
    have him := f.toAffineEquiv.toAffineMap.image_convexHull
      {p k, p ((finRotate n).symm k), p (finRotate n k)}
    change f '' C =
      convexHull ℝ (f '' {p k, p ((finRotate n).symm k), p (finRotate n k)}) at him
    rw [him, image_insert_eq, image_insert_eq, image_singleton, hfk, hfp, hfs,
      ← f3y]
  have aLJ : C = f ⁻¹' aFX := by
    ext z
    constructor
    · intro hz
      exact hnorm ▸ mem_image_of_mem f hz
    · intro hz
      have zFH : f z ∈ f '' C := hnorm.symm ▸ hz
      obtain ⟨w, hw, heq⟩ := zFH
      exact f.injective heq ▸ hw
  have hmem (c z : E) : z ∈ segment ℝ (p k) c ↔
      f z ∈ segment ℝ (0, 0) (f c) := by
    have him := image_segment ℝ f.toAffineEquiv.toAffineMap (p k) c
    change f '' segment ℝ (p k) c = segment ℝ (f (p k)) (f c) at him
    rw [hfk] at him
    rw [← him]
    constructor
    · exact mem_image_of_mem f
    · rintro ⟨w, hw, heq⟩
      exact f.injective heq ▸ hw
  have b90 : D = f ⁻¹' by5 := by
    ext z
    change z ∈ segment ℝ (p k) (p ((finRotate n).symm k)) ∪
      segment ℝ (p k) (p (finRotate n k)) ↔ f z ∈ by5
    simpa only [by5, mem_union, hfp, hfs] using
      or_congr (hmem (p ((finRotate n).symm k)) z) (hmem (p (finRotate n k)) z)
  have qsK : ∀ j, f (p j) ∈ aFX →
      j = k ∨ j = (finRotate n).symm k ∨ j = finRotate n k := by
    intro j hj
    apply hempty j
    change p j ∈ C
    rw [aLJ]
    exact hj
  have hinc := hp.zFG hn k f hfk hfp hfs qsK
  have fq : C ∩ p.boundary ℝ = D := by
    rw [aLJ, b90]
    ext z
    change (f z ∈ aFX ∧ z ∈ p.boundary ℝ) ↔ f z ∈ by5
    rw [← hinc]
    constructor
    · intro hz
      exact ⟨hz.1, mem_image_of_mem f hz.2⟩
    · rintro ⟨hzT, w, hw, heq⟩
      exact ⟨hzT, f.injective heq ▸ hw⟩
  have hdis := hp.qsJ k f hfk hfp hfs qsK
  obtain ⟨hI, hO, _, _, hIO, hcover, _⟩ := hp.cK2 hdim
  have lU : f ⁻¹' interior aFX ⊆ awZ p := by
    apply IsPreconnected.subset_left_of_subset_union hI hO hIO
    · rw [hcover]
      intro z hz hzB
      exact Set.disjoint_left.mp hdis hz (mem_image_of_mem f hzB)
    · refine ⟨f.symm (r / 4, r / 4), ?_, ?_⟩
      · change f (f.symm (r / 4, r / 4)) ∈ interior aFX
        rw [f.apply_symm_apply, coj]
        change 0 < r / 4 ∧ 0 < r / 4 ∧ r / 4 + r / 4 < 1
        constructor
        · linarith
        constructor <;> linarith
      · apply dmA
        change f (f.symm (r / 4, r / 4)) ∈ Ioo 0 r ×ˢ Ioo 0 r
        rw [f.apply_symm_apply]
        constructor <;> constructor <;> dsimp <;> linarith
    · exact f.toHomeomorph.isPreconnected_preimage.mpr msD.interior.isPreconnected
  refine ⟨fq, ?_⟩
  have hclosure := closure_mono lU
  change closure (f.toHomeomorph ⁻¹' interior aFX) ⊆ closure (awZ p)
    at hclosure
  rw [← f.toHomeomorph.preimage_closure] at hclosure
  change f ⁻¹' closure (interior aFX) ⊆ closure (awZ p) at hclosure
  rw [zFz] at hclosure
  change C ⊆ closure (awZ p)
  rw [aLJ]
  exact hclosure
end Poincare.Manifold.kG.Plane
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  {K : SimplicialComplex ℝ E} {f : E → ℝ}
theorem n9.kl4 (hf : K.n9 f)
    {s : Finset E} (hs : s ∈ K.faces) (A : Set E)
    (ae5 : ∀ v ∈ s, (v ∈ A → f v = 1) ∧ (v ∉ A → f v = 0)) :
    (1 / 2 : ℝ) ≤ f (s.br3 A) ↔ ∃ v ∈ s, v ∈ A := by
  classical
  by_cases hpos : ∃ v ∈ s, v ∈ A
  · have hge : (1 / 2 : ℝ) ≤ f (s.br3 A) := by
      by_cases hneg : ∃ v ∈ s, v ∉ A
      · have hm : (s.filter (fun x => x ∈ A)).Nonempty ∧
            (s.filter (fun x => x ∉ A)).Nonempty := by
          constructor
          · obtain ⟨v, hv, hvA⟩ := hpos
            exact ⟨v, Finset.mem_filter.mpr ⟨hv, hvA⟩⟩
          · obtain ⟨v, hv, hvA⟩ := hneg
            exact ⟨v, Finset.mem_filter.mpr ⟨hv, hvA⟩⟩
        rw [hf.kl1 hs A hm ae5]
      · have hone : f (s.br3 A) = 1 :=
          hf.gWp hs A 1 (fun v hv =>
            (ae5 v hv).1 (by by_contra h; exact hneg ⟨v, hv, h⟩))
        rw [hone]
        norm_num
    exact ⟨fun _ => hpos, fun _ => hge⟩
  · have hzero : f (s.br3 A) = 0 :=
      hf.gWp hs A 0 (fun v hv =>
        (ae5 v hv).2 (fun h => hpos ⟨v, hv, h⟩))
    rw [hzero]
    constructor
    · intro h
      norm_num at h
    · intro h
      exact (hpos h).elim
theorem n9.rdW (hf : K.n9 f)
    {s : Finset E} (hs : s ∈ K.faces) (A : Set E)
    (ae5 : ∀ v ∈ s, (v ∈ A → f v = 1) ∧ (v ∉ A → f v = 0))
    (hneg : ∃ v ∈ s, v ∉ A) : f (s.br3 A) ≤ (1 / 2 : ℝ) := by
  classical
  by_cases hpos : ∃ v ∈ s, v ∈ A
  · have hm : (s.filter (fun x => x ∈ A)).Nonempty ∧
        (s.filter (fun x => x ∉ A)).Nonempty := by
      constructor
      · obtain ⟨v, hv, hvA⟩ := hpos
        exact ⟨v, Finset.mem_filter.mpr ⟨hv, hvA⟩⟩
      · obtain ⟨v, hv, hvA⟩ := hneg
        exact ⟨v, Finset.mem_filter.mpr ⟨hv, hvA⟩⟩
    rw [hf.kl1 hs A hm ae5]
  · have hzero : f (s.br3 A) = 0 :=
      hf.gWp hs A 0 (fun v hv =>
        (ae5 v hv).2 (fun h => hpos ⟨v, hv, h⟩))
    rw [hzero]
    norm_num
theorem n9.abAS [Fintype K.faces]
    (hf : K.n9 f) (A : Set E)
    (ae5 : ∀ v ∈ K.vertices, (v ∈ A → f v = 1) ∧ (v ∉ A → f v = 0)) :
    ∀ t ∈ (K.aK3 (fun s => s.val.br3 A)
      (K.eD3 A)).faces,
      (∀ v ∈ t, f v ≤ (1 / 2 : ℝ)) ∨ (∀ v ∈ t, (1 / 2 : ℝ) ≤ f v) := by
  classical
  have n8 (s : K.faces) (v : E) (hv : v ∈ s.val) :
      (v ∈ A → f v = 1) ∧ (v ∉ A → f v = 0) :=
    ae5 v (K.down_closed s.property (Finset.singleton_subset_iff.mpr hv)
      (Finset.singleton_nonempty v))
  intro t ht
  obtain ⟨a, _, hchain, rfl⟩ := (K.bwX
    (fun s => s.val.br3 A) (K.eD3 A) t).mp ht
  by_cases hall : ∀ s ∈ a, ∃ v ∈ s.val, v ∈ A
  · right
    intro x hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    exact (hf.kl4 s.property A (n8 s)).mpr (hall s hs)
  · push Not at hall
    obtain ⟨u, hu, hnone⟩ := hall
    left
    intro x hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    apply hf.rdW s.property A (n8 s)
    rcases hchain s hs u hu with hsu | hus
    · obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces s.property
      exact ⟨v, hv, hnone v (hsu hv)⟩
    · obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces u.property
      exact ⟨v, hus hv, hnone v hv⟩
theorem n9.abxY [Fintype K.faces]
    (hf : K.n9 f) (A : Set E)
    (ae5 : ∀ v ∈ K.vertices, (v ∈ A → f v = 1) ∧ (v ∉ A → f v = 0)) :
    ((K.aK3 (fun s => s.val.br3 A)
      (K.eD3 A)).ayT
        {x | (1 / 2 : ℝ) ≤ f x}).space = K.space ∩ {x | (1 / 2 : ℝ) ≤ f x} := by
  have hsub := K.kmQ (fun s => s.val.br3 A)
    (K.eD3 A)
  rw [(hsub.a50 hf).m0L (1 / 2)
    (hf.abAS A ae5)]
  rw [K.e4e]
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
theorem abyD
    {E : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (S : Finset E)
    (hS : (S : Set E) ⊆ K.space) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ L.aqi K ∧
      ∀ p ∈ S, p ∈ L.vertices := by
  classical
  choose H hH using fun p : E =>
    ({p} : Finset E).cLO
      (affineIndependent_of_subsingleton ℝ _)
  have hpoint (p : E) : ({p} : Set E) = {x | ∀ A ∈ H p, A x ≤ 0} := by
    simpa only [Finset.coe_singleton, convexHull_singleton] using hH p
  let forms := S.biUnion H
  let n := hK.toFinset.sup Finset.card
  have hbound (s : Finset E) (hs : s ∈ K.faces) : s.card ≤ n + 1 :=
    (Finset.le_sup (hK.mem_toFinset.mpr hs)).trans (Nat.le_succ n)
  obtain ⟨L, hL, hLK, _, cmr⟩ :=
    K.bNi hK hbound forms
  refine ⟨L, hL, hLK, ?_⟩
  intro p hp
  have hpL : p ∈ L.space := hLK.aaN.symm.subset (hS hp)
  have hpH : ∀ A ∈ H p, A p ≤ 0 := (hpoint p).subset (mem_singleton p)
  obtain ⟨s, hs, _, am4⟩ := L.eD8 (H p)
    (fun A hA => cmr A (Finset.mem_biUnion.mpr ⟨p, hp, hA⟩)) hpL hpH
  have hsp : s = {p} := Finset.eq_singleton_iff_nonempty_unique_mem.mpr
    ⟨L.nonempty_of_mem_faces hs, fun v hv =>
      (hpoint p).symm.subset (am4 v hv)⟩
  change {p} ∈ L.faces
  rwa [← hsp]
end Geometry.SimplicialComplex
end
section
open Set
open scoped BigOperators
namespace PreAbstractSimplicialComplex.afK
variable {ι : Type*} (A : PreAbstractSimplicialComplex ι)
abbrev Edge := {s : Finset ι // s ∈ A.faces ∧ s.card = 2}
abbrev Triangle := {s : Finset ι // s ∈ A.faces ∧ s.card = 3}
open Classical in
theorem e2n {s : Finset ι} (hs : s ∈ A.faces)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) : {i, j} ∈ A.faces :=
  (A.isRelLowerSet_faces hs).2 (by simpa only [Finset.insert_subset_iff,
    Finset.singleton_subset_iff] using And.intro hi hj) (Finset.insert_nonempty i {j})
open Classical in
noncomputable def cEC (i j : ι) (n8 : {i, j} ∈ A.faces) (hne : i ≠ j) : Edge A :=
  ⟨{i, j}, n8, Finset.card_pair hne⟩
noncomputable def apR : (ι → ZMod 2) →ₗ[ZMod 2] (Edge A → ZMod 2) :=
  LinearMap.pi fun e => ∑ i ∈ e.val, LinearMap.proj i
theorem e2o (a : ι → ZMod 2) (e : Edge A) :
    apR A a e = ∑ i ∈ e.val, a i := by
  simp [apR]
open Classical in
theorem gTP (a : ι → ZMod 2) (i j : ι)
    (n8 : {i, j} ∈ A.faces) (hne : i ≠ j) :
    apR A a (cEC A i j n8 hne) = a i + a j := by
  rw [e2o]
  simp [cEC, hne]
variable [Fintype ι]
open Classical in
noncomputable def dYN (t : Triangle A) : Finset (Edge A) :=
  Finset.univ.filter (fun e => e.val ⊆ t.val)
noncomputable def ak5 : (Edge A → ZMod 2) →ₗ[ZMod 2] (Triangle A → ZMod 2) :=
  LinearMap.pi fun t => ∑ e ∈ dYN A t, LinearMap.proj e
theorem f8C (z : Edge A → ZMod 2) (t : Triangle A) :
    ak5 A z t = ∑ e ∈ dYN A t, z e := by
  simp [ak5]
omit [Fintype ι] in
open Classical in
private theorem aa2E {s : Finset ι} {i j k : ι}
    (hcard : s.card = 2) (hsub : s ⊆ {i, j, k}) :
    s = {i, j} ∨ s = {j, k} ∨ s = {i, k} := by
  obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.mp hcard
  have ha : a ∈ ({i, j, k} : Finset ι) := hsub (by rw [hs]; simp)
  have hb : b ∈ ({i, j, k} : Finset ι) := hsub (by rw [hs]; simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl
  · rcases hb with rfl | rfl | rfl
    · exact (hab rfl).elim
    · exact Or.inl hs
    · exact Or.inr (Or.inr hs)
  · rcases hb with rfl | rfl | rfl
    · exact Or.inl (hs.trans (Finset.pair_comm _ _))
    · exact (hab rfl).elim
    · exact Or.inr (Or.inl hs)
  · rcases hb with rfl | rfl | rfl
    · exact Or.inr (Or.inr (hs.trans (Finset.pair_comm _ _)))
    · exact Or.inr (Or.inl (hs.trans (Finset.pair_comm _ _)))
    · exact (hab rfl).elim
open Classical in
theorem aa2F (t : Triangle A) {i j k : ι}
    (ht : t.val = {i, j, k}) (eij ejk eik : Edge A)
    (hij : eij.val = {i, j}) (hjk : ejk.val = {j, k}) (hik : eik.val = {i, k}) :
    dYN A t = {eij, ejk, eik} := by
  ext e
  simp only [dYN, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro he
    rw [ht] at he
    rcases aa2E e.property.2 he with h | h | h
    · exact Or.inl (Subtype.ext (h.trans hij.symm))
    · exact Or.inr (Or.inl (Subtype.ext (h.trans hjk.symm)))
    · exact Or.inr (Or.inr (Subtype.ext (h.trans hik.symm)))
  · rintro (rfl | rfl | rfl)
    · rw [hij, ht]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl <;> simp
    · rw [hjk, ht]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl <;> simp
    · rw [hik, ht]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl <;> simp
open Classical in
theorem q1j (z : Edge A → ZMod 2) (t : Triangle A) {i j k : ι}
    (ht : t.val = {i, j, k}) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (eij ejk eik : Edge A)
    (eg0 : eij.val = {i, j}) (mQa : ejk.val = {j, k}) (mQb : eik.val = {i, k}) :
    ak5 A z t = z eij + z ejk + z eik := by
  have h01 : eij ≠ ejk := by
    intro h
    have hmem := congrArg (fun e : Edge A => i ∈ e.val) h
    simp [eg0, mQa, hij, hik] at hmem
  have h02 : eij ≠ eik := by
    intro h
    have hmem := congrArg (fun e : Edge A => j ∈ e.val) h
    simp [eg0, mQb, hij.symm, hjk] at hmem
  have h12 : ejk ≠ eik := by
    intro h
    have hmem := congrArg (fun e : Edge A => j ∈ e.val) h
    simp [mQa, mQb, hij.symm, hjk] at hmem
  rw [f8C, aa2F A t ht eij ejk eik eg0 mQa mQb]
  have he0 : eij ∉ ({ejk, eik} : Finset (Edge A)) := by simp [h01, h02]
  have he1 : ejk ∉ ({eik} : Finset (Edge A)) := by simp [h12]
  rw [Finset.sum_insert he0, Finset.sum_insert he1, Finset.sum_singleton, add_assoc]
theorem dgW (a : ι → ZMod 2) :
    ak5 A (apR A a) = 0 := by
  classical
  funext t
  obtain ⟨i, j, k, hij, hik, hjk, ht⟩ := Finset.card_eq_three.mp t.property.2
  have hi : i ∈ t.val := by rw [ht]; simp
  have hj : j ∈ t.val := by rw [ht]; simp
  have hk : k ∈ t.val := by rw [ht]; simp
  let eij := cEC A i j (e2n A t.property.1 hi hj) hij
  let ejk := cEC A j k (e2n A t.property.1 hj hk) hjk
  let eik := cEC A i k (e2n A t.property.1 hi hk) hik
  rw [q1j A _ t ht hij hik hjk eij ejk eik rfl rfl rfl,
    gTP, gTP, gTP]
  change (a i + a j) + (a j + a k) + (a i + a k) = 0
  calc
    _ = (a i + a i) + (a j + a j) + (a k + a k) := by ac_rfl
    _ = 0 := by simp only [CharTwo.add_self_eq_zero]
end PreAbstractSimplicialComplex.afK
end
section
open Set
namespace Geometry.SimplicialComplex
theorem abhi
    {E : Type*} [Qa E] [Qc ℝ E]
    (K A : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hAK : A ≤ K) :
    ∃ (n : ℕ) (f : Fin n → Finset E),
      Function.Injective f ∧ range f = K.faces ∧
      (∀ i j, f j ⊂ f i → j < i) ∧
      (∀ i j, j < i → f i ∈ A.faces → f j ∈ A.faces) ∧
      (⋃ i, convexHull ℝ (f i : Set E)) = K.space ∧
      ∀ i : Fin n,
        Qg (⋃ j ∈ Iio i, convexHull ℝ (f j : Set E)) ∧
        intrinsicFrontier ℝ (convexHull ℝ (f i : Set E)) ⊆
          ⋃ j ∈ Iio i, convexHull ℝ (f j : Set E) ∧
        Disjoint (⋃ j ∈ Iio i, convexHull ℝ (f j : Set E))
          (intrinsicInterior ℝ (convexHull ℝ (f i : Set E))) := by
  classical
  let N : ℕ := hK.toFinset.sup Finset.card
  have hbound {s : Finset E} (hs : s ∈ K.faces) : s.card ≤ N :=
    Finset.le_sup (hK.mem_toFinset.mpr hs)
  let w (s : Finset E) : ℕ := if s ∈ A.faces then s.card else N + 1 + s.card
  have kZ {s t : Finset E} (hs : s ∈ K.faces)
      (hst : s ⊂ t) : w s < w t := by
    have hcard := Finset.card_lt_card hst
    by_cases htA : t ∈ A.faces
    · have hsA : s ∈ A.faces := A.down_closed htA hst.le (K.nonempty_of_mem_faces hs)
      simpa only [w, if_pos hsA, if_pos htA] using hcard
    · by_cases hsA : s ∈ A.faces
      · have ca2 := hbound hs
        simp only [w, if_pos hsA, if_neg htA]
        omega
      · simpa only [w, if_neg hsA, if_neg htA] using Nat.add_lt_add_left hcard (N + 1)
  let rel : Finset E → Finset E → Prop := fun s t => w s ≤ w t
  let : Std.Total rel := ⟨fun s t => le_total (w s) (w t)⟩
  let : IsTrans (Finset E) rel := ⟨fun _ _ _ hst htu => le_trans hst htu⟩
  let l : List (Finset E) := hK.toFinset.toList.mergeSort (rel · ·)
  have hperm : l.Perm hK.toFinset.toList := List.mergeSort_perm _ _
  have hnodup : l.Nodup := hperm.nodup_iff.mpr hK.toFinset.nodup_toList
  have mWS : l.Pairwise rel := List.pairwise_mergeSort' rel _
  have hmem (s : Finset E) : s ∈ l ↔ s ∈ K.faces := by
    rw [hperm.mem_iff]
    simp only [Finset.mem_toList, hK.mem_toFinset]
  let f : Fin l.length → Finset E := l.get
  have hinj : Function.Injective f := hnodup.injective_get
  have n8 (i : Fin l.length) : f i ∈ K.faces :=
    (hmem _).mp (List.mem_iff_get.mpr ⟨i, rfl⟩)
  have hsurj (s : Finset E) (hs : s ∈ K.faces) : ∃ i, f i = s :=
    List.mem_iff_get.mp ((hmem s).mpr hs)
  have hmono : Monotone (fun i : Fin l.length => w (f i)) := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hij
    · exact le_rfl
    · exact mWS.rel_get_of_lt hij
  have aeP (i j : Fin l.length) (hji : f j ⊂ f i) : j < i := by
    by_contra hn
    exact (not_lt_of_ge (hmono (le_of_not_gt hn)))
      (kZ (n8 j) hji)
  refine ⟨l.length, f, hinj, ?_, aeP, ?_, ?_, ?_⟩
  · ext s
    exact ⟨fun ⟨i, hi⟩ => hi ▸ n8 i, hsurj s⟩
  · intro i j hji hiA
    by_contra hjA
    have hle := hmono hji.le
    have hibound := hbound (hAK hiA)
    simp only [w, if_pos hiA, if_neg hjA] at hle
    omega
  · ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact K.convexHull_subset_space (n8 i) hi
    · intro hx
      obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
      obtain ⟨i, rfl⟩ := hsurj s hs
      exact mem_iUnion.mpr ⟨i, hxs⟩
  · intro i
    refine ⟨(Set.finite_univ.subset (subset_univ (Iio i))).isCompact_biUnion
      (fun j _ => (f j).finite_toSet.isCompact_convexHull ℝ), ?_, ?_⟩
    · intro x hx
      obtain ⟨s, hs, abhj, hxs⟩ :=
        K.iUn (n8 i) hx
      obtain ⟨j, rfl⟩ := hsurj s hs
      exact mem_iUnion₂.mpr ⟨j, aeP i j abhj, hxs⟩
    · apply disjoint_left.mpr
      intro x hx aga
      obtain ⟨j, hji, hxj⟩ := mem_iUnion₂.mp hx
      have hne : f i ≠ f j := fun heq => (ne_of_gt hji) (hinj heq)
      have eZp : ¬f i ⊆ f j := by
        intro hsub
        exact (not_lt_of_ge hji.le) (aeP j i
          (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩))
      have a3J : f j ∩ f i ⊂ f i :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right,
          fun heq => eZp (heq ▸ Finset.inter_subset_left)⟩
      have c9Z : x ∈ convexHull ℝ ((f j ∩ f i : Finset E) : Set E) := by
        simpa only [Finset.coe_inter] using
          (K.inter_subset_convexHull (n8 j) (n8 i)
            ⟨hxj, intrinsicInterior_subset aga⟩)
      have ag8 := (K.indep (n8 i)).bGV
        a3J c9Z
      rw [← intrinsicClosure_sdiff_intrinsicInterior] at ag8
      exact ag8.2 aga
end Geometry.SimplicialComplex
end
section
open Set
namespace PreAbstractSimplicialComplex.aAa
variable {ι : Type*} [Fintype ι] {A : PreAbstractSimplicialComplex ι}
private def dZk (a b : Bool) : ℕ :=
  (if a = false then 1 else 0) + (if b = false then 1 else 0)
private theorem q8p {a b : Bool} :
    dZk a b = 0 ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide
private theorem abg8 {a b : Bool} :
    dZk a b = 1 ↔ a ≠ b := by
  cases a <;> cases b <;> decide
private theorem q8q {a b : Bool} :
    dZk a b = 2 ↔ a = false ∧ b = false := by
  cases a <;> cases b <;> decide
private theorem gVn (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl
private theorem abg9 (f : ZMod 2 → Bool) (a : ZMod 2) :
    dZk (f (0 + a)) (f (1 + a)) = dZk (f 0) (f 1) := by
  rcases gVn a with rfl | rfl
  · simp only [add_zero]
  · rw [zero_add, show (1 : ZMod 2) + 1 = 0 by decide]
    exact Nat.add_comm _ _
private theorem q8r (f : ZMod 2 → Bool)
    (h : dZk (f 0) (f 1) = 0) (b : ZMod 2) : f b = true := by
  rcases gVn b with rfl | rfl
  · exact (q8p.mp h).1
  · exact (q8p.mp h).2
private theorem q8s (f : ZMod 2 → Bool)
    (h : dZk (f 0) (f 1) = 2) (b : ZMod 2) : f b = false := by
  rcases gVn b with rfl | rfl
  · exact (q8q.mp h).1
  · exact (q8q.mp h).2
private theorem q8t (f : ZMod 2 → Bool)
    (h : dZk (f 0) (f 1) = 1) : ∃! b, f b = false := by
  have hne := abg8.mp h
  cases h0 : f 0 with
  | false =>
    refine ⟨0, h0, ?_⟩
    intro b hb
    rcases gVn b with rfl | rfl
    · rfl
    · exact (hne (h0.trans hb.symm)).elim
  | true =>
    have h1 : f 1 = false := by
      cases hval : f 1 with
      | false => rfl
      | true => exact (hne (h0.trans hval.symm)).elim
    refine ⟨1, h1, ?_⟩
    intro b hb
    rcases gVn b with rfl | rfl
    · cases h0.symm.trans hb
    · rfl
noncomputable def sheet (c : A.aAa) (i : ι) (b : ZMod 2) :
    C(A.bEf i, c.bundle.TotalSpace) where
  toFun q := (c.bundle.localTriv i).toOpenPartialHomeomorph.symm (q, b)
  continuous_toFun := continuous_subtype_val.comp
    ((c.bundle.localTriv i).sourceHomeomorphBaseSetProd.symm.continuous.comp
      (continuous_id.prodMk continuous_const))
private def eir (c : A.aAa)
    (h : c.bundle.TotalSpace → Bool) (q : A.asf) : ℕ :=
  dZk (h ⟨q, (0 : ZMod 2)⟩) (h ⟨q, (1 : ZMod 2)⟩)
private theorem q8u (c : A.aAa)
    (h : c.bundle.TotalSpace → Bool) (i : ι) (q : A.asf) :
    eir c h q =
      dZk (h ((c.bundle.localTriv i).toOpenPartialHomeomorph.symm (q, 0)))
        (h ((c.bundle.localTriv i).toOpenPartialHomeomorph.symm (q, 1))) := by
  exact (abg9 (fun b => h ⟨q, b⟩) (c.value i (c.bundle.indexAt q))).symm
private theorem abha (c : A.aAa)
    {h : c.bundle.TotalSpace → Bool} (hh : Qh h) :
    Qh (eir c h) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  obtain ⟨i, hi⟩ := A.f9d q
  have hlocal : ContinuousOn (eir c h) (A.bEf i) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hcount : Qh (fun z : Bool × Bool => dZk z.1 z.2) :=
      continuous_of_discreteTopology
    exact (hcount.comp ((hh.comp (c.sheet i 0).continuous).prodMk
      (hh.comp (c.sheet i 1).continuous))).congr
      (fun x => (q8u c h i x).symm)
  exact hlocal.continuousAt ((A.gUD i).mem_nhds hi)
private theorem abhb (c : A.aAa)
    [Qf A.asf] {h : c.bundle.TotalSpace → Bool}
    (hh : Qh h) {x y : c.bundle.TotalSpace} (hne : h x ≠ h y)
    (q : A.asf) : eir c h q = 1 := by
  have hconstant (a b : A.asf) :
      eir c h a = eir c h b :=
    PreconnectedSpace.constant inferInstance (abha c hh)
  have ae5 : eir c h q = 0 ∨ eir c h q = 1 ∨
      eir c h q = 2 := by
    unfold eir
    cases h ⟨q, (0 : ZMod 2)⟩ <;> cases h ⟨q, (1 : ZMod 2)⟩ <;> decide
  rcases ae5 with hzero | hone | htwo
  · have hx : h x = true := q8r (fun b => h ⟨x.1, b⟩)
      ((hconstant x.1 q).trans hzero) x.2
    have hy : h y = true := q8r (fun b => h ⟨y.1, b⟩)
      ((hconstant y.1 q).trans hzero) y.2
    exact (hne (hx.trans hy.symm)).elim
  · exact hone
  · have hx : h x = false := q8s (fun b => h ⟨x.1, b⟩)
      ((hconstant x.1 q).trans htwo) x.2
    have hy : h y = false := q8s (fun b => h ⟨y.1, b⟩)
      ((hconstant y.1 q).trans htwo) y.2
    exact (hne (hx.trans hy.symm)).elim
theorem abhc (c : A.aAa)
    (agu : ∀ i : ι, {i} ∈ A.faces) [Qf A.asf]
    {h : c.bundle.TotalSpace → Bool} (hh : Qh h)
    {x y : c.bundle.TotalSpace} (hne : h x ≠ h y) : c.IsCoboundary := by
  classical
  have hone (q : A.asf) : eir c h q = 1 :=
    abhb c hh hne q
  have q8v (i : ι) (q : A.asf) :
      dZk (h ((c.bundle.localTriv i).toOpenPartialHomeomorph.symm (q, 0)))
        (h ((c.bundle.localTriv i).toOpenPartialHomeomorph.symm (q, 1))) = 1 :=
    (q8u c h i q).symm.trans (hone q)
  let vertex (i : ι) := A.cWh i (agu i)
  choose a ha using fun i => q8t
    (fun b => h ((c.bundle.localTriv i).toOpenPartialHomeomorph.symm (vertex i, b)))
      (q8v i (vertex i))
  have q8w (i : ι) {q : A.asf} (hq : q ∈ A.bEf i) :
      h ((c.bundle.localTriv i).toOpenPartialHomeomorph.symm (q, a i)) = false := by
    have hcont : ContinuousOn
        (fun z => h ((c.bundle.localTriv i).toOpenPartialHomeomorph.symm (z, a i)))
        (A.bEf i) :=
      continuousOn_iff_continuous_domRestrict.mpr (hh.comp (c.sheet i (a i)).continuous)
    have hconn := (A.abhd i (agu i)).isConnected.isPreconnected
    exact (hconn.constant hcont hq (A.q8x i (agu i))).trans
      (ha i).1
  refine ⟨a, ?_⟩
  intro s hs i hi j hj
  obtain ⟨q, hqi, hqj⟩ := A.abhe hs hi hj
  have apo : (c.bundle.localTriv j).toOpenPartialHomeomorph.symm (q, a i + c.value i j) =
      (c.bundle.localTriv i).toOpenPartialHomeomorph.symm (q, a i) := by
    rw [← c.abgW hqi hqj (a i)]
    apply (c.bundle.localTriv j).toOpenPartialHomeomorph.left_inv
    exact hqj
  have abZ : h ((c.bundle.localTriv j).toOpenPartialHomeomorph.symm
      (q, a i + c.value i j)) = false := by
    rw [apo]
    exact q8w i hqi
  obtain ⟨b, _, huniq⟩ := q8t
    (fun b => h ((c.bundle.localTriv j).toOpenPartialHomeomorph.symm (q, b))) (q8v j q)
  have heq : a i + c.value i j = a j :=
    (huniq _ abZ).trans (huniq _ (q8w j hqj)).symm
  have aEM : a i + a i = 0 := by
    rcases gVn (a i) with hzero | hunit
    · rw [hzero]
      decide
    · rw [hunit]
      decide
  simpa only [← add_assoc, aEM, zero_add] using congrArg (a i + ·) heq
theorem iQ9 (c : A.aAa)
    (agu : ∀ i : ι, {i} ∈ A.faces) [Qf A.asf]
    (hc : ¬c.IsCoboundary) : Qf c.bundle.TotalSpace := by
  classical
  have hpre : PreconnectedSpace c.bundle.TotalSpace :=
    preconnectedSpace_of_forall_constant fun h hh x y => by
      by_contra hne
      exact hc (c.abhc agu hh hne)
  exact
    { toPreconnectedSpace := hpre
      toNonempty := ⟨⟨Classical.arbitrary A.asf, (0 : ZMod 2)⟩⟩ }
end PreAbstractSimplicialComplex.aAa
end
section
open Set
namespace Set
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [Qa F] [Qc ℝ F]
theorem aP9.affine_image {S : Set E} {a : ℕ}
    (h : aP9 S a) (f : E →ᵃ[ℝ] F)
    (hf : Function.Injective f) : aP9 (f '' S) a := by
  obtain ⟨m, n, P, r, hP, hr, hcover, hpair, hcount⟩ := h
  let Q := fun i => (P i).aUZ f
  have hQb (i : Fin m) : (Q i).boundary ℝ = f '' (P i).boundary ℝ :=
    (P i).bYD f
  refine ⟨m, n, Q, f '' r, ?_, hr.image f, ?_, ?_, ?_⟩
  · intro i
    exact ⟨hf.comp (hP i).1, (P i).dXC (hP i).2 f hf⟩
  · rw [hcover, image_union, image_iUnion]
    simp only [hQb]
  · intro i j hij
    rw [hQb i, hQb j, ← image_inter hf]
    exact image_mono (hpair hij)
  · simp only [hQb]
    exact (i34 (fun i => (P i).boundary ℝ)
      (s := univ) (fun _ => subset_univ _) f hf.injOn).trans hcount
end Set
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
def ehr (K : SimplicialComplex ℝ E)
    (H : Finset (E →ᵃ[ℝ] ℝ)) : SimplicialComplex ℝ E where
  faces := {s | s ∈ K.faces ∧ ∀ v ∈ s, ∀ A ∈ H, A v ≤ 0}
  indep hs := K.indep hs.1
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨K.nonempty_of_mem_faces hs.1, ?_⟩
    intro t hts ht
    exact ⟨K.down_closed hs.1 hts ht, fun v hv => hs.2 v (hts hv)⟩
  inter_subset_convexHull hs ht := K.inter_subset_convexHull hs.1 ht.1
theorem gTM (K : SimplicialComplex ℝ E)
    (H : Finset (E →ᵃ[ℝ] ℝ)) (hK : K.faces.Finite) :
    (K.ehr H).faces.Finite := hK.subset (fun _ hs => hs.1)
theorem fuU (K : SimplicialComplex ℝ E)
    (H : Finset (E →ᵃ[ℝ] ℝ)) (hH : ∀ A ∈ H, K.aTV A) :
    (K.ehr H).space = K.space ∩ {x | ∀ A ∈ H, A x ≤ 0} := by
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    refine ⟨K.convexHull_subset_space hs.1 hxs, fun A hA => ?_⟩
    exact convexHull_min (fun v hv => hs.2 v hv A hA)
      ((convex_Iic (0 : ℝ)).affine_preimage A) hxs
  · rintro ⟨hxK, hxH⟩
    obtain ⟨s, hs, hxs, am4⟩ := K.eD8 H hH hxK hxH
    exact mem_space_iff.mpr ⟨s, ⟨hs, am4⟩, hxs⟩
theorem bKa [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (H : Finset (E →ᵃ[ℝ] ℝ)) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧
      L.space = K.space ∩ {x | ∀ A ∈ H, A x ≤ 0} := by
  classical
  let N := hK.toFinset.sup Finset.card
  have hN (s : Finset E) (hs : s ∈ K.faces) : s.card ≤ N + 1 :=
    (Finset.le_sup (hK.mem_toFinset.mpr hs)).trans (Nat.le_succ N)
  obtain ⟨R, hR, hRK, _, hRH⟩ := K.bNi hK hN H
  exact ⟨R.ehr H, R.gTM H hR,
    (R.fuU H hRH).trans (by rw [hRK.aaN])⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E F G : Type*} [Qa E] [Qc ℝ E]
  [Qa F] [Qc ℝ F] [Qa G] [Qc ℝ G]
  {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F} {f : E → F} {g : F → G}
theorem n9.rd5 (hf : K.n9 f)
    (hg : L.n9 g)
    (q7 : ∀ s ∈ K.faces, ∃ t ∈ L.faces,
      MapsTo f (convexHull ℝ (s : Set E)) (convexHull ℝ (t : Set F))) :
    K.n9 (g ∘ f) := by
  intro s hs
  obtain ⟨t, ht, hst⟩ := q7 s hs
  obtain ⟨a, ha⟩ := hf s hs
  obtain ⟨b, hb⟩ := hg t ht
  exact ⟨b.comp a, fun x hx => (hb (hst hx)).trans (congrArg b (ha hx))⟩
theorem n9.rMO [FiniteDimensional ℝ F]
    (hf : K.n9 f) (hg : L.n9 g)
    (hK : K.faces.Finite) (hL : L.faces.Finite) (hmap : MapsTo f K.space L.space)
    {N : ℕ} (hN : ∀ s ∈ K.faces, s.card ≤ N + 1) :
    ∃ R : SimplicialComplex ℝ E, R.faces.Finite ∧ R.aqi K ∧
      (∀ s ∈ R.faces, s.card ≤ N + 1) ∧ R.n9 (g ∘ f) := by
  classical
  let : Fintype L.faces := hL.fintype
  have hcover (x : E) (hx : x ∈ K.space) :
      ∃ i : L.faces, f x ∈ convexHull ℝ (i.val : Set F) := by
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp (hmap hx)
    exact ⟨⟨t, ht⟩, hxt⟩
  obtain ⟨R, hR, hRK, hRN, q7⟩ := hf.rD2 hK hN
    ((↑) : L.faces → Finset F) (fun i => L.indep i.property) hcover
  refine ⟨R, hR, hRK, hRN, (hRK.a50 hf).rd5 hg ?_⟩
  intro s hs
  obtain ⟨i, hi⟩ := q7 s hs
  exact ⟨i.val, i.property, hi⟩
end Geometry.SimplicialComplex
end
section
open Set
open scoped BigOperators
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]
omit [Fintype K.faces] in
theorem aGt [Finite K.faces] :
    Function.Injective (fun s : K.faces => s.val.centroid ℝ id) := by
  apply K.du0
  intro s
  have hs := K.nonempty_of_mem_faces s.property
  refine ⟨s.val.centroidWeights ℝ, ?_,
    s.val.sum_centroidWeights_eq_one_of_nonempty ℝ hs, ?_⟩
  · intro v _
    simp only [Finset.centroidWeights_apply, inv_pos]
    exact_mod_cast hs.card_pos
  · rw [Finset.e33 _ hs]
    simp only [Finset.centroidWeights_apply, Finset.smul_sum, id_eq]
theorem bD8 [Qi E] (t : Finset E) :
    t ∈ K.aaB.faces ↔
      ∃ a : Finset (Finset E), a.Nonempty ∧ (∀ s ∈ a, s ∈ K.faces) ∧
        (∀ s ∈ a, ∀ u ∈ a, s ⊆ u ∨ u ⊆ s) ∧
        t = a.image (fun s => s.centroid ℝ id) := by
  classical
  rw [K.dhs]
  constructor
  · rintro ⟨a, ha, hchain, rfl⟩
    refine ⟨a.image Subtype.val, ha.image _, ?_, ?_, ?_⟩
    · intro s hs
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
      exact i.property
    · intro s hs u hu
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact hchain i hi j hj
    · rw [Finset.image_image]
      rfl
  · rintro ⟨a, ha, q7, hchain, rfl⟩
    let v : a → K.faces := fun s => ⟨s.val, q7 s.val s.property⟩
    refine ⟨a.attach.image v, ha.attach.image v, ?_, ?_⟩
    · intro i hi j hj
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hj
      exact hchain s.val s.property u.val u.property
    · rw [Finset.image_image]
      change a.image (fun s => s.centroid ℝ id) =
        a.attach.image ((fun s => s.centroid ℝ id) ∘ ((↑) : a → Finset E))
      rw [← Finset.image_image, Finset.attach_image_val]
theorem c44 {L : SimplicialComplex ℝ E} [Fintype L.faces]
    (hKL : K ≤ L) : K.aaB ≤ L.aaB := by
  classical
  intro t ht
  obtain ⟨a, ha, q7, hchain, rfl⟩ :=
    (K.bD8 t).mp ht
  exact (L.bD8 _).mpr
    ⟨a, ha, fun s hs => hKL (q7 s hs), hchain, rfl⟩
theorem cEE (x : E) :
    x ∈ K.aaB.vertices ↔
      ∃ s ∈ K.faces, s.centroid ℝ id = x := by
  classical
  constructor
  · intro hx
    obtain ⟨a, ha, q7, _, heq⟩ :=
      (K.bD8 {x}).mp hx
    obtain ⟨s, hs⟩ := ha
    refine ⟨s, q7 s hs, ?_⟩
    apply Finset.mem_singleton.mp
    rw [heq]
    exact Finset.mem_image.mpr ⟨s, hs, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    apply (K.bD8 _).mpr
    refine ⟨{s}, Finset.singleton_nonempty s, ?_, ?_, ?_⟩
    · intro u hu
      simpa only [Finset.mem_singleton.mp hu] using hs
    · intro u hu v hv
      have hu' := Finset.mem_singleton.mp hu
      have hv' := Finset.mem_singleton.mp hv
      subst u
      subst v
      exact Or.inl Subset.rfl
    · rw [Finset.image_singleton]
omit [Fintype K.faces] in
theorem kkQ [Finite K.faces]
    {L : SimplicialComplex ℝ E} [Fintype L.faces] (hLK : L ≤ K)
    (s : K.faces) :
    s.val.centroid ℝ id ∈ L.aaB.vertices ↔ s.val ∈ L.faces := by
  constructor
  · intro hx
    obtain ⟨t, ht, hts⟩ := (L.cEE _).mp hx
    have heq : (⟨t, hLK ht⟩ : K.faces) = s := K.aGt hts
    exact congrArg Subtype.val heq ▸ ht
  · intro hs
    exact (L.cEE _).mpr ⟨s.val, hs, rfl⟩
theorem kjX {L : SimplicialComplex ℝ E} [Fintype L.faces]
    (hLK : L ≤ K) {t : Finset E} (ht : t ∈ K.aaB.faces)
    (am4 : ∀ v ∈ t, v ∈ L.aaB.vertices) :
    t ∈ L.aaB.faces := by
  classical
  obtain ⟨a, ha, q7, hchain, rfl⟩ :=
    (K.bD8 t).mp ht
  apply (L.bD8 _).mpr
  refine ⟨a, ha, ?_, hchain, rfl⟩
  intro s hs
  apply (K.kkQ hLK ⟨s, q7 s hs⟩).mp
  exact am4 _ (Finset.mem_image.mpr ⟨s, hs, rfl⟩)
end Geometry.SimplicialComplex
end
section
open Set Topology
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E] [Qi E]
  {K D : SimplicialComplex ℝ E} {c : Finset E → E}
theorem ac3F
    (hc : ∀ s ∈ K.faces, c s ∈ convexHull ℝ (s : Set E))
    (hD : ∀ t ∈ D.faces, ∃ a : Finset (Finset E), a.Nonempty ∧
      (∀ s ∈ a, s ∈ K.faces) ∧ (∀ s ∈ a, ∀ u ∈ a, s ⊆ u ∨ u ⊆ s) ∧ t = a.image c)
    {U : Set E}
    (hU : {s : K.faces | (convexHull ℝ (s.val : Set E) ∩ U).Nonempty}.Finite) :
    {t : D.faces | (convexHull ℝ (t.val : Set E) ∩ U).Nonempty}.Finite := by
  classical
  have hfinite := hU.biUnion fun s _ =>
    (s.val.powerset.powerset.image (fun a : Finset (Finset E) => a.image c)).finite_toSet
  apply (hfinite.preimage (f := (Subtype.val : D.faces → Finset E))
    Subtype.val_injective.injOn).subset
  intro t ht
  obtain ⟨a, ha, q7, hchain, he⟩ := hD t.val t.property
  obtain ⟨m, hm, hmax⟩ := Finset.exists_maximal ha
  have ham (s : Finset E) (hs : s ∈ a) : s ⊆ m := by
    rcases hchain s hs m hm with h | h
    · exact h
    · exact hmax hs h
  have hsub : convexHull ℝ (t.val : Set E) ⊆ convexHull ℝ (m : Set E) := by
    rw [he]
    apply convexHull_min _ (convex_convexHull ℝ _)
    intro x hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    exact convexHull_mono (ham s hs) (hc s (q7 s hs))
  refine mem_iUnion₂.mpr ⟨⟨m, q7 m hm⟩, ?_, ?_⟩
  · obtain ⟨x, hxt, hxU⟩ := ht
    exact ⟨x, hsub hxt, hxU⟩
  · exact Finset.mem_image.mpr ⟨a,
      Finset.mem_powerset.mpr (fun s hs => Finset.mem_powerset.mpr (ham s hs)), he.symm⟩
theorem ac3r
    (hc : ∀ s ∈ K.faces, c s ∈ convexHull ℝ (s : Set E))
    (hD : ∀ t ∈ D.faces, ∃ a : Finset (Finset E), a.Nonempty ∧
      (∀ s ∈ a, s ∈ K.faces) ∧ (∀ s ∈ a, ∀ u ∈ a, s ⊆ u ∨ u ⊆ s) ∧ t = a.image c)
    (hK : LocallyFinite (fun s : K.faces => convexHull ℝ (s.val : Set E))) :
    LocallyFinite (fun t : D.faces => convexHull ℝ (t.val : Set E)) := by
  intro x
  obtain ⟨U, hxU, hU⟩ := hK x
  exact ⟨U, hxU, ac3F hc hD hU⟩
end Geometry.SimplicialComplex
end
section
open Set
open scoped BigOperators
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E] [Qi E]
theorem ac3u (K : SimplicialComplex ℝ E)
    {p q : E} (hno : {p, q} ∉ K.faces) :
    (K.jZ p).space ∩ (K.jZ q).space ⊆
      (K.link p).space ∩ (K.link q).space := by
  intro x hx
  obtain ⟨t, htp, htq, hxt⟩ :=
    K.gU6 (K.jZ p) (K.jZ q)
      (fun _ h => h.1) (fun _ h => h.1) hx
  have hp : p ∉ t := by
    intro hp
    apply hno
    apply K.down_closed htq.2 _ (Finset.insert_nonempty p {q})
    exact Finset.insert_subset_iff.mpr
      ⟨Finset.mem_insert_of_mem hp,
        Finset.singleton_subset_iff.mpr (Finset.mem_insert_self q t)⟩
  have hq : q ∉ t := by
    intro hq
    apply hno
    apply K.down_closed htp.2 _ (Finset.insert_nonempty p {q})
    exact Finset.insert_subset_iff.mpr
      ⟨Finset.mem_insert_self p t,
        Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem hq)⟩
  exact ⟨(K.link p).convexHull_subset_space ⟨htp.1, hp, htp.2⟩ hxt,
    (K.link q).convexHull_subset_space ⟨htq.1, hq, htq.2⟩ hxt⟩
variable (K : SimplicialComplex ℝ E) [Fintype K.faces]
  (c : K.faces → E)
  (hc : ∀ s : K.faces, ∃ w : E → ℝ, (∀ v ∈ s.val, 0 < w v) ∧
    (∑ v ∈ s.val, w v) = 1 ∧ (∑ v ∈ s.val, w v • v) = c s)
theorem ac3v {p q : E}
    (hp : {p} ∈ K.faces) (hq : {q} ∈ K.faces) (hpq : p ≠ q) :
    {p, q} ∉ (K.aK3 c hc).faces := by
  classical
  intro he
  obtain ⟨a, _, hchain, ha⟩ := (K.bwX c hc _).mp he
  let p₀ : K.faces := ⟨{p}, hp⟩
  let q₀ : K.faces := ⟨{q}, hq⟩
  have hcp : c p₀ = p := K.i43 c hc hp
  have hcq : c q₀ = q := K.i43 c hc hq
  have hinj := K.du0 c hc
  have hp₀ : p₀ ∈ a := by
    have hmem : c p₀ ∈ a.image c := by rw [hcp, ← ha]; simp
    obtain ⟨i, hi, hip⟩ := Finset.mem_image.mp hmem
    exact hinj hip ▸ hi
  have hq₀ : q₀ ∈ a := by
    have hmem : c q₀ ∈ a.image c := by rw [hcq, ← ha]; simp
    obtain ⟨i, hi, hiq⟩ := Finset.mem_image.mp hmem
    exact hinj hiq ▸ hi
  rcases hchain p₀ hp₀ q₀ hq₀ with h | h
  · exact hpq (Finset.mem_singleton.mp (h (Finset.mem_singleton_self p)))
  · exact hpq (Finset.mem_singleton.mp (h (Finset.mem_singleton_self q))).symm
theorem ac28 {p q : E}
    (hp : {p} ∈ K.faces) (hq : {q} ∈ K.faces) (hpq : p ≠ q) :
    ((K.aK3 c hc).jZ p).space ∩
        ((K.aK3 c hc).jZ q).space ⊆
      ((K.aK3 c hc).link p).space ∩
        ((K.aK3 c hc).link q).space :=
  (K.aK3 c hc).ac3u
    (K.ac3v c hc hp hq hpq)
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem e1E (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (P : Finset E) (hP : (P : Set E) ⊆ K.space) :
    ∃ D : SimplicialComplex ℝ E, D.faces.Finite ∧ D.aqi K ∧
      (P : Set E) ⊆ D.vertices := by
  classical
  let n := Module.finrank ℝ E
  let c : E ≃L[ℝ] (Fin n → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [n])
  let A (p : E) (i : Fin n) : E →ᵃ[ℝ] ℝ :=
    ((LinearMap.proj i).comp c.toLinearMap).toAffineMap - AffineMap.const ℝ E (c p i)
  let Hp (p : E) : Finset (E →ᵃ[ℝ] ℝ) :=
    Finset.univ.biUnion fun i : Fin n => {A p i, -A p i}
  let H := P.biUnion Hp
  let N := hK.toFinset.sup Finset.card
  have hN (s : Finset E) (hs : s ∈ K.faces) : s.card ≤ N + 1 :=
    (Finset.le_sup (hK.mem_toFinset.mpr hs)).trans (Nat.le_succ N)
  obtain ⟨D, hD, hDK, _, hDH⟩ := K.bNi hK hN H
  refine ⟨D, hD, hDK, fun p hp => ?_⟩
  have hHD (B : E →ᵃ[ℝ] ℝ) (hB : B ∈ Hp p) : D.aTV B :=
    hDH B (Finset.mem_biUnion.mpr ⟨p, hp, hB⟩)
  have hpH (B : E →ᵃ[ℝ] ℝ) (hB : B ∈ Hp p) : B p ≤ 0 := by
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hB
    rcases Finset.mem_insert.mp hi with rfl | hi
    · change c p i - c p i ≤ 0
      simp
    · have he := Finset.mem_singleton.mp hi
      rw [he]
      change -(c p i - c p i) ≤ 0
      simp
  obtain ⟨s, hs, _, am4⟩ := D.eD8 (Hp p) hHD
    (hDK.aaN.symm ▸ hP hp) hpH
  have af9 (v : E) (hv : v ∈ s) : v = p := by
    apply c.injective
    funext i
    have aeB : A p i ∈ Hp p := Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, Finset.mem_insert_self _ _⟩
    have aec : -A p i ∈ Hp p := Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    have hpv := am4 v hv (A p i) aeB
    have hmv := am4 v hv (-A p i) aec
    change c v i - c p i ≤ 0 at hpv
    change -(c v i - c p i) ≤ 0 at hmv
    linarith
  obtain ⟨v, hv⟩ := D.nonempty_of_mem_faces hs
  have hvD : v ∈ D.vertices := by
    rw [vertices_eq]
    exact subset_biUnion_of_mem hs hv
  exact af9 v hv ▸ hvD
end Geometry.SimplicialComplex
end
section
open Set
namespace Set
theorem rH8 {X : Type*}
    {s s' b d R Z : Set X} (adi : (s ∪ s') ∩ Z = b ∪ R)
    (hbd : b ⊆ d) (hdR : Disjoint d R) :
    ((s ∪ d) ∩ Z) \ d = R ∩ s := by
  ext x
  constructor
  · rintro ⟨⟨hxs | hxd, hxZ⟩, fzc⟩
    · have hxR := (adi.subset ⟨Or.inl hxs, hxZ⟩).resolve_left
        (fun hxb => fzc (hbd hxb))
      exact ⟨hxR, hxs⟩
    · exact (fzc hxd).elim
  · intro hx
    exact ⟨⟨Or.inl hx.2, (adi.symm.subset (Or.inr hx.1)).2⟩,
      fun hxd => disjoint_left.mp hdR hxd hx.1⟩
end Set
namespace Polygon
variable {E ι : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Finite ι]
omit [Finite ι] in
theorem acNM
    (n : ι → ℕ) (P : ∀ i, Polygon E (n i + 3))
    (hPe : ∀ i, (P i).vH) (hPi : ∀ i, Function.Injective (P i))
    (j : ι) {s₀ s₁ d Z : Set E} (hs₀ : IsClosed s₀) (hs₁ : IsClosed s₁)
    (j8 : s₀ ∩ s₁ = (P j).boundary ℝ) (hbd : (P j).boundary ℝ ⊆ d)
    (adi : (s₀ ∪ s₁) ∩ Z = ⋃ i, (P i).boundary ℝ)
    (hdP : ∀ i, i ≠ j → Disjoint d ((P i).boundary ℝ)) :
    ∃ I : Set {i : ι // i ≠ j},
      (((s₀ ∪ d) ∩ Z) \ d) = ⋃ i : I, (P i.val.val).boundary ℝ ∧
      (((s₁ ∪ d) ∩ Z) \ d) =
        ⋃ i : (Iᶜ : Set {i : ι // i ≠ j}), (P i.val.val).boundary ℝ := by
  let D (i : {i : ι // i ≠ j}) := (P i.val).boundary ℝ
  have i4f : (s₀ ∪ s₁) ∩ Z = (P j).boundary ℝ ∪ ⋃ i, D i := by
    rw [adi]
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      by_cases hij : i = j
      · exact Or.inl (hij ▸ hi)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨i, hij⟩, hi⟩)
    · rintro (hx | hx)
      · exact mem_iUnion.mpr ⟨j, hx⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨i.val, hi⟩
  have hpre (i : {i : ι // i ≠ j}) : IsPreconnected (D i) := by
    obtain ⟨e⟩ := (P i.val).blL (hPe i.val) (hPi i.val)
    exact (isConnected_iff_connectedSpace.mpr
      (e.connectedSpace_iff.mpr inferInstance)).isPreconnected
  have hcover (i : {i : ι // i ≠ j}) : D i ⊆ s₀ ∪ s₁ := fun x hx =>
    (i4f.symm.subset (Or.inr (mem_iUnion.mpr ⟨i, hx⟩))).1
  have hinter (i : {i : ι // i ≠ j}) : D i ∩ (s₀ ∩ s₁) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact disjoint_left.mp (hdP i.val i.property) (hbd (j8.subset hx.2)) hx.1
  obtain ⟨I, _, _, h₀, h₁⟩ := njy hs₀ hs₁ D hpre hcover hinter
  have hdR : Disjoint d (⋃ i, D i) := by
    apply disjoint_left.mpr
    intro x hxd hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact disjoint_left.mp (hdP i.val i.property) hxd hi
  refine ⟨I, (rH8 i4f hbd hdR).trans h₀, ?_⟩
  have acNN : (s₁ ∪ s₀) ∩ Z = (P j).boundary ℝ ∪ ⋃ i, D i := by
    rw [union_comm s₁ s₀]
    exact i4f
  exact (rH8 acNN hbd hdR).trans h₁
theorem acNO
    (n : ι → ℕ) (P : ∀ i, Polygon E (n i + 3))
    (hP : ∀ i, Function.Injective (P i) ∧ (P i).vH)
    {r : Set E} (hr : r.Subsingleton)
    (hpair : Pairwise (fun i k => (P i).boundary ℝ ∩ (P k).boundary ℝ ⊆ r))
    (ajQ : ¬ Pairwise (fun i k => Disjoint ((P i).boundary ℝ) ((P k).boundary ℝ)))
    (j : ι) {s₀ s₁ d Z : Set E} (hs₀ : IsClosed s₀) (hs₁ : IsClosed s₁)
    (j8 : s₀ ∩ s₁ = (P j).boundary ℝ) (hbd : (P j).boundary ℝ ⊆ d)
    (adi : (s₀ ∪ s₁) ∩ Z = ⋃ i, (P i).boundary ℝ)
    (hdP : ∀ i, i ≠ j → Disjoint d ((P i).boundary ℝ)) :
    ∃ a₀ a₁ : ℕ,
      aP9 (((s₀ ∪ d) ∩ Z) \ d) a₀ ∧
      aP9 (((s₁ ∪ d) ∩ Z) \ d) a₁ ∧
      a₀ + a₁ < aJW (fun i => (P i).boundary ℝ) ∧
      (Disjoint r s₀ → a₀ = 0) ∧ (Disjoint r s₁ → a₁ = 0) := by
  obtain ⟨I, h₀, h₁⟩ := acNM n P
    (fun i => (hP i).2) (fun i => (hP i).1) j hs₀ hs₁ j8 hbd adi hdP
  have i4g (J : Set {i : ι // i ≠ j}) :
      aP9 (⋃ i : J, (P i.val.val).boundary ℝ)
        (aJW (fun i : J => (P i.val.val).boundary ℝ)) := by
    let R : Set E := r ∩ ⋃ i : J, (P i.val.val).boundary ℝ
    apply i3V
      (fun i : J => n i.val.val) (fun i => P i.val.val) (fun i => hP i.val.val)
      (r := R) (hr.anti inter_subset_left)
    · exact (union_eq_self_of_subset_left inter_subset_right).symm
    · intro i k hik x hx
      exact ⟨hpair (fun h => hik (Subtype.ext (Subtype.ext h))) hx,
        mem_iUnion.mpr ⟨i, hx.1⟩⟩
  have aRe := rHx
    (fun i => (P i).boundary ℝ) ajQ j I
  have d7l (J : Set {i : ι // i ≠ j}) (s : Set E)
      (hJs : (⋃ i : J, (P i.val.val).boundary ℝ) ⊆ s) (hrs : Disjoint r s) :
      aJW (fun i : J => (P i.val.val).boundary ℝ) = 0 := by
    apply (gbP _).mpr
    intro i k hik
    apply disjoint_left.mpr
    intro x hxi hxk
    exact disjoint_left.mp hrs
      (hpair (fun h => hik (Subtype.ext (Subtype.ext h))) ⟨hxi, hxk⟩)
      (hJs (mem_iUnion.mpr ⟨i, hxi⟩))
  refine ⟨_, _, h₀.symm ▸ i4g I, h₁.symm ▸ i4g Iᶜ,
    lt_of_lt_of_le (Nat.lt_succ_self _) aRe.1, ?_, ?_⟩
  · intro hrs
    apply d7l I s₀ _ hrs
    intro x hx
    have hxd := h₀.symm.subset hx
    exact hxd.1.1.resolve_right hxd.2
  · intro hrs
    apply d7l Iᶜ s₁ _ hrs
    intro x hx
    have hxd := h₁.symm.subset hx
    exact hxd.1.1.resolve_right hxd.2
end Polygon
end
section
open Set
namespace Polygon
variable {E ι : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Finite ι]
theorem acOe
    (n : ι → ℕ) (P : ∀ i, Polygon E (n i + 3))
    (hP : ∀ i, Function.Injective (P i) ∧ (P i).vH)
    (q : E)
    (hpair : Pairwise (fun i k => (P i).boundary ℝ ∩ (P k).boundary ℝ ⊆ {q}))
    (ajQ : ¬ Pairwise (fun i k => Disjoint ((P i).boundary ℝ) ((P k).boundary ℝ)))
    (j : ι) (hqP : q ∈ (P j).boundary ℝ)
    {s s' d Z : Set E} (hs : IsClosed s) (hs' : IsClosed s')
    (hinter : s ∩ s' = (P j).boundary ℝ)
    (hcap : d ∩ (s ∪ s') = (P j).boundary ℝ)
    (kL : (s ∪ s') ∩ Z = ⋃ i, (P i).boundary ℝ) :
    ∃ a₀ a₁ : ℕ,
      aP9 ((((s ∪ d) ∩ Z) \ d) ∪ (d ∩ {q})) a₀ ∧
      aP9 ((((s' ∪ d) ∩ Z) \ d) ∪ (d ∩ {q})) a₁ ∧
      a₀ + a₁ < aJW (fun i => (P i).boundary ℝ) := by
  have hbd : (P j).boundary ℝ ⊆ d := hcap.symm.subset.trans inter_subset_left
  have adi : (s ∪ s') ∩ Z =
      (P j).boundary ℝ ∪ ⋃ i : {i : ι // i ≠ j}, (P i.val).boundary ℝ := by
    rw [kL]
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      by_cases hij : i = j
      · exact Or.inl (hij ▸ hi)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨i, hij⟩, hi⟩)
    · rintro (hx | hx)
      · exact mem_iUnion.mpr ⟨j, hx⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨i.val, hi⟩
  have hdP (i : {i : ι // i ≠ j}) : d ∩ (P i.val).boundary ℝ ⊆ {q} := by
    intro x hx
    have hxS : x ∈ s ∪ s' :=
      (kL.symm.subset (mem_iUnion.mpr ⟨i.val, hx.2⟩)).1
    exact hpair i.property.symm ⟨hcap.subset ⟨hx.1, hxS⟩, hx.2⟩
  obtain ⟨I, _, _, hzero, hzero', _⟩ := acOf
    (fun i : {i : ι // i ≠ j} => n i.val) (fun i => P i.val)
    (fun i => (hP i.val).2) (fun i => (hP i.val).1)
    hs hs' hinter q hqP hbd adi hdP
  have i4g (J : Set {i : ι // i ≠ j}) :
      aP9 ((⋃ i : J, (P i.val.val).boundary ℝ) ∪ {q})
        (aJW (fun i : J => (P i.val.val).boundary ℝ)) := by
    apply i3V
      (fun i : J => n i.val.val) (fun i => P i.val.val)
      (fun i => hP i.val.val) (subsingleton_singleton (a := q))
    · exact union_comm _ _
    · intro i k hik
      exact hpair (fun h => hik (Subtype.ext (Subtype.ext h)))
  refine ⟨_, _, hzero.symm ▸ i4g I, hzero'.symm ▸ i4g Iᶜ, ?_⟩
  exact lt_of_lt_of_le (Nat.lt_succ_self _)
    (rHx
      (fun i => (P i).boundary ℝ) ajQ j I).1
end Polygon
end
section
open Set
namespace Set
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem aP9.aaFq
    {S : Set E} {a : ℕ} (h : aP9 S a)
    {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E))
    (hsub : convexHull ℝ (s : Set E) ⊆ S) : s.card ≤ 2 := by
  classical
  obtain rfl | hsne := s.eq_empty_or_nonempty
  · simp
  obtain ⟨m, n, P, r, _, hr, hcover, _, _⟩ := h
  let : Finite r := hr.finite.to_subtype
  let I := r ⊕ (Σ i : Fin m, Fin (n i + 3))
  let v : I → Finset E := fun i => match i with
    | Sum.inl x => {x.val}
    | Sum.inr ij => {P ij.1 ij.2, P ij.1 (finRotate (n ij.1 + 3) ij.2)}
  have hv (i : I) : (v i).card ≤ 2 := by
    rcases i with x | ⟨i, j⟩
    · simp [v]
    · calc
        (v (Sum.inr ⟨i, j⟩)).card ≤
            ({P i (finRotate (n i + 3) j)} : Finset E).card + 1 :=
          Finset.card_insert_le _ _
        _ = 2 := by simp
  have nj3 : S ⊆ ⋃ i : I, (affineSpan ℝ (v i : Set E) : Set E) := by
    intro x hx
    rcases hcover.subset hx with hxr | hxP
    · exact mem_iUnion.mpr ⟨Sum.inl ⟨x, hxr⟩,
        subset_affineSpan ℝ _ (by simp [v])⟩
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp hxP
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hxi
      have heq : convexHull ℝ (v (Sum.inr ⟨i, j⟩) : Set E) = (P i).edgeSet ℝ j := by
        simp only [v, Finset.coe_pair, convexHull_pair, Polygon.edgeSet,
          affineSegment_eq_segment]
      exact mem_iUnion.mpr ⟨Sum.inr ⟨i, j⟩,
        convexHull_subset_affineSpan _ (heq.symm ▸ hxj)⟩
  have hne : (convexHull ℝ (s : Set E)).Nonempty :=
    hsne.to_set.mono (subset_convexHull ℝ _)
  have hcv := convex_convexHull ℝ (s : Set E)
  obtain ⟨i, hi⟩ := hcv.f6F hne
    (fun i : I => affineSpan ℝ (v i : Set E)) (hsub.trans nj3)
  exact (hs.card_le_card_of_subset_affineSpan
    ((subset_convexHull ℝ _).trans hi)).trans (hv i)
end Set
namespace Geometry.SimplicialComplex
end Geometry.SimplicialComplex
end
section
open Set
namespace Set
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem aP9.acMZ
    {S : Set E} {a : ℕ} (h : aP9 S a) (ha : a ≠ 0) :
    ∃ (m : ℕ) (n : Fin m → ℕ) (P : ∀ i, Polygon E (n i + 3)) (q : E),
      0 < m ∧
      (∀ i, Function.Injective (P i) ∧ (P i).vH) ∧
      S = ⋃ i, (P i).boundary ℝ ∧
      Pairwise (fun i j => (P i).boundary ℝ ∩ (P j).boundary ℝ ⊆ {q}) ∧
      (¬ Pairwise (fun i j => Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ))) ∧
      aJW (fun i => (P i).boundary ℝ) = a ∧
      q ∈ S ∧ q ∈ closure (S \ {q}) := by
  classical
  obtain ⟨m, n, P, r, hP, hr, hcover, hpair, hcount⟩ := h
  have ajQ : ¬ Pairwise (fun i j =>
      Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ)) := by
    intro hd
    exact ha (hcount.symm.trans ((gbP _).mpr hd))
  have nZ := ajQ
  change ¬ ∀ i j, i ≠ j → Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ) at nZ
  push Not at nZ
  obtain ⟨i, j, hij, nZ⟩ := nZ
  obtain ⟨q, hqi, hqj⟩ := not_disjoint_iff.mp nZ
  have hrq : r = {q} := hr.eq_singleton_of_mem (hpair hij ⟨hqi, hqj⟩)
  have gWQ : q ∈ ⋃ k, (P k).boundary ℝ := mem_iUnion.mpr ⟨i, hqi⟩
  have kL : S = ⋃ k, (P k).boundary ℝ := by
    rw [hcover, hrq, union_eq_self_of_subset_left (singleton_subset_iff.mpr gWQ)]
  have iX7 : Pairwise (fun i j =>
      (P i).boundary ℝ ∩ (P j).boundary ℝ ⊆ {q}) := hrq ▸ hpair
  refine ⟨m, n, P, q, lt_of_le_of_lt (Nat.zero_le i.val) i.isLt,
    hP, kL, iX7, ajQ, hcount, kL.symm ▸ gWQ, ?_⟩
  exact Polygon.rhB n P hP q iX7 ajQ
    (fun k x hx => kL.symm ▸ mem_iUnion.mpr ⟨k, hx⟩)
end Set
end
section
open Set
namespace AbstractSimplicialComplex
variable {ι κ E : Type*} [Qa E] [Qc ℝ E]
  {A : AbstractSimplicialComplex ι} {B : AbstractSimplicialComplex κ}
theorem aKx.acNr (v : A.aKx E)
    (w : B.aKx E) (e : κ ≃ ι)
    (q7 : ∀ s : Finset κ, s ∈ B.faces ↔ s.map e.toEmbedding ∈ A.faces)
    (aeu : ∀ i, w.val i = v.val (e i)) : w.complex = v.complex := by
  classical
  have himage : ∀ s : Finset κ, w.val '' (s : Set κ) =
      v.val '' (s.map e.toEmbedding : Set ι) := by
    intro s
    simp only [Finset.coe_map, image_image, Equiv.coe_toEmbedding, ← aeu]
  ext t
  rw [w.gZ6, v.gZ6]
  constructor
  · rintro ⟨s, hs, ht⟩
    exact ⟨s.map e.toEmbedding, (q7 s).mp hs, ht.trans (himage s)⟩
  · rintro ⟨s, hs, ht⟩
    obtain ⟨r, hr⟩ := e.finsetCongr.surjective s
    have hr' : r.map e.toEmbedding = s := hr
    refine ⟨r, (q7 r).mpr (hr'.symm ▸ hs), ?_⟩
    exact ht.trans (hr' ▸ (himage r).symm)
theorem aKx.abTw (v : A.aKx E)
    (w : B.aKx E) (e : κ ≃ ι)
    (q7 : ∀ s : Finset κ, s ∈ B.faces ↔ s.map e.toEmbedding ∈ A.faces)
    (aeu : ∀ i, w.val i = v.val (e i)) : w.cone = v.cone := by
  classical
  have he := v.acNr w e q7 aeu
  ext t
  change (t.Nonempty ∧ (t.erase 0 = ∅ ∨ t.erase 0 ∈ w.complex.faces)) ↔
    (t.Nonempty ∧ (t.erase 0 = ∅ ∨ t.erase 0 ∈ v.complex.faces))
  rw [he]
theorem aKx.abTx (v : A.aKx E)
    (hv : LinearIndependent ℝ v.val) :
    (Submodule.span ℝ (range v.val)).subtype ''
      (A.dva (Module.Basis.span hv)).cone.space = v.cone.space := by
  let V := Submodule.span ℝ (range v.val)
  let b : Module.Basis ι ℝ V := Module.Basis.span hv
  have hb : (fun i => V.subtype (b i)) = v.val :=
    funext (fun i => Module.Basis.coe_span_apply hv i)
  change V.subtype '' (A.dva b).cone.space = v.cone.space
  simp only [aKx.i3Q, image_iUnion, V.subtype.image_convexHull,
    image_insert_eq, map_zero, image_image, dva, hb]
end AbstractSimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  {K : SimplicialComplex ℝ E} {f : E → E}
theorem n9.acNv
    (hf : K.n9 f) (r : E → ℝ) (hr : ∀ x ∈ K.vertices, 0 < r x)
    (agu : EqOn f (fun x => r x • x) K.vertices)
    (C : E →ₗ[ℝ] ℝ) (hC : K.aTV C.toAffineMap) :
    ∀ x ∈ K.space, 0 ≤ C (f x) ↔ 0 ≤ C x := by
  intro x hx
  have hzero := hf.kuC r hr agu C hC x hx
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
  obtain ⟨a, ha⟩ := hf s hs
  have mo (L : E →ₗ[ℝ] ℝ) (hL : ∀ v ∈ s, 0 ≤ L v) : 0 ≤ L (f x) := by
    rw [ha hxs]
    apply convexHull_min (t := (L.toAffineMap.comp a.toAffineMap) ⁻¹' Ici 0) ?_
      ((convex_Ici (0 : ℝ)).affine_preimage (L.toAffineMap.comp a.toAffineMap)) hxs
    intro v hv
    change 0 ≤ L (a v)
    rw [← ha (subset_convexHull ℝ _ hv), agu (K.ala hs hv),
      map_smul, smul_eq_mul]
    exact mul_nonneg (hr v (K.ala hs hv)).le (hL v hv)
  rcases hC s hs with hneg | hpos
  · have hnx : C x ≤ 0 := hneg x hxs
    have hnf : C (f x) ≤ 0 := by
      have h := mo (-C) (fun v hv =>
        neg_nonneg.mpr (hneg v (subset_convexHull ℝ _ hv)))
      exact neg_nonneg.mp h
    constructor
    · intro h
      exact (hzero.mp (le_antisymm hnf h)).ge
    · intro h
      exact (hzero.mpr (le_antisymm hnx h)).ge
  · exact iff_of_true
      (mo C (fun v hv => hpos v (subset_convexHull ℝ _ hv))) (hpos x hxs)
end Geometry.SimplicialComplex
end
section
open Set
namespace Module.Basis
variable {ι E F : Type*} [Finite ι]
  [Qa E] [Qc ℝ E]
  [Qa F] [Qc ℝ F]
theorem kuq (b : Basis ι ℝ E)
    (faces : Set (Finset ι)) (Q : E →L[ℝ] F)
    (hQ : InjOn Q (⋃ s ∈ faces, convexHull ℝ (insert 0 (b '' (s : Set ι))))) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ (⋃ s ∈ faces, convexHull ℝ (insert 0 (b '' (s : Set ι)))),
      ∀ y ∈ (⋃ s ∈ faces, convexHull ℝ (insert 0 (b '' (s : Set ι)))),
      c * ‖x - y‖ ≤ ‖Q x - Q y‖ := by
  classical
  let := Fintype.ofFinite ι
  let := b.finiteDimensional_of_finite
  let C : Set E := ⋃ s ∈ faces, ⋃ t ∈ faces, b.gfa (s : Set ι) (t : Set ι)
  have hclosed : IsClosed C :=
    (Set.toFinite faces).isClosed_biUnion (fun s _ =>
      (Set.toFinite faces).isClosed_biUnion (fun t _ => b.acLU s t))
  have hsmul : ∀ x ∈ C, ∀ r : ℝ, 0 < r → r • x ∈ C := by
    intro x hx r hr
    obtain ⟨s, hs, hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨s, hs, mem_iUnion₂.mpr
      ⟨t, ht, b.acLV hxt hr.le⟩⟩
  have hker : ∀ x ∈ C, Q x = 0 → x = 0 := by
    intro x hx he
    obtain ⟨s, hs, hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx
    apply b.nje Q (hQ.mono ?_) hxt he
    exact union_subset (subset_iUnion₂_of_subset s hs Subset.rfl)
      (subset_iUnion₂_of_subset t ht Subset.rfl)
  obtain ⟨c, hc, hb⟩ := Q.acLW hclosed hsmul hker
  refine ⟨c, hc, fun x hx y hy => ?_⟩
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
  obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.mp hy
  have hxc : x ∈ b.eEY (s : Set ι) := by
    rw [b.i3S, ← ConvexCone.e5N]
    exact ConvexCone.subset_hull hxs
  have hyc : y ∈ b.eEY (t : Set ι) := by
    rw [b.i3S, ← ConvexCone.e5N]
    exact ConvexCone.subset_hull hyt
  have hxy : x - y ∈ C := mem_iUnion₂.mpr ⟨s, hs, mem_iUnion₂.mpr ⟨t, ht,
    (b.njf s t (x - y)).mpr ⟨x, hxc, y, hyc, rfl⟩⟩⟩
  simpa only [map_sub] using hb (x - y) hxy
end Module.Basis
namespace AbstractSimplicialComplex
variable {ι E F : Type*} [Finite ι]
  [Qa E] [Qc ℝ E]
  [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
  {A : AbstractSimplicialComplex ι} {b : Module.Basis ι ℝ E}
theorem e4G.acH9 (Q : A.e4G b F) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ (A.dva b).cone.space,
      ∀ y ∈ (A.dva b).cone.space,
      c * ‖x - y‖ ≤ ‖Q.val x - Q.val y‖ := by
  have hQ := Q.acLX
  rw [aKx.i3Q] at hQ ⊢
  exact b.kuq (insert ∅ A.faces) Q.val hQ
end AbstractSimplicialComplex
end
section
open Set Filter
open scoped Topology
namespace Set
variable {E : Type*} [Qa E] [Qc ℝ E]
theorem aP9.acK1
    {S : Set E} (h : aP9 S 0)
    {q : E} (hq : q ∈ S) (hacc : q ∈ closure (S \ {q})) :
    ∃ (n : ℕ) (P : Polygon E (n + 3)),
      Function.Injective P ∧ P.vH ∧ q ∈ P.boundary ℝ ∧
      P.boundary ℝ ⊆ S ∧
      ∀ᶠ x in 𝓝 q, x ∈ S ↔ x ∈ P.boundary ℝ := by
  classical
  obtain ⟨m, n, P, r, hP, hr, hcover, _, hcount⟩ := h
  have hpair := (gbP (fun i => (P i).boundary ℝ)).mp hcount
  have hclosed : IsClosed (⋃ i, (P i).boundary ℝ) :=
    isClosed_iUnion_of_finite (fun i => (P i).isClosed_boundary)
  have gWQ : q ∈ ⋃ i, (P i).boundary ℝ := by
    by_contra hnot
    have hqr : q ∈ r := ((hcover ▸ hq) : q ∈ r ∪ ⋃ i, (P i).boundary ℝ).resolve_right hnot
    have hrq := hr.eq_singleton_of_mem hqr
    have hsub : S \ {q} ⊆ ⋃ i, (P i).boundary ℝ := by
      intro x hx
      rcases hcover.subset hx.1 with hxr | hxP
      · exact (hx.2 (hrq ▸ hxr)).elim
      · exact hxP
    exact hnot (closure_minimal hsub hclosed hacc)
  obtain ⟨i, hqi⟩ := mem_iUnion.mp gWQ
  have abZ (j : Fin m) : ∀ᶠ x in 𝓝 q,
      x ∈ (P j).boundary ℝ → x ∈ (P i).boundary ℝ := by
    by_cases hji : j = i
    · subst j
      exact Eventually.of_forall fun _ hx => hx
    · have hqj : q ∉ (P j).boundary ℝ :=
        fun hqj => disjoint_left.mp (hpair hji) hqj hqi
      filter_upwards [(P j).isClosed_boundary.isOpen_compl.mem_nhds hqj] with x hx
      exact fun hxj => (hx hxj).elim
  have iX6 : ∀ᶠ x in 𝓝 q, x ∈ r → x ∈ (P i).boundary ℝ := by
    by_cases hqr : q ∈ r
    · exact Eventually.of_forall fun x hx => (hr hx hqr).symm ▸ hqi
    · filter_upwards [hr.finite.isClosed.isOpen_compl.mem_nhds hqr] with x hx
      exact fun hxr => (hx hxr).elim
  have hsub : (P i).boundary ℝ ⊆ S :=
    fun x hx => hcover.symm.subset (Or.inr (mem_iUnion.mpr ⟨i, hx⟩))
  refine ⟨n i, P i, (hP i).1, (hP i).2, hqi, hsub, ?_⟩
  filter_upwards [Filter.eventually_all.mpr abZ, iX6] with x hx hrx
  constructor
  · intro hxS
    rcases hcover.subset hxS with hxr | hxP
    · exact hrx hxr
    · obtain ⟨j, hxj⟩ := mem_iUnion.mp hxP
      exact hx j hxj
  · exact fun hxP => hsub hxP
theorem aP9.acK2
    {S : Set E} (h : aP9 S 0)
    {q : E} (hq : q ∈ S) (hacc : q ∈ closure (S \ {q})) :
    ∃ u v : E, u ≠ q ∧ v ≠ q ∧
      segment ℝ q u ∩ segment ℝ q v = {q} ∧
      segment ℝ q u ∪ segment ℝ q v ⊆ S ∧
      ∀ᶠ x in 𝓝 q, x ∈ S ↔ x ∈ segment ℝ q u ∪ segment ℝ q v := by
  obtain ⟨n, P, hinj, hP, hqP, hsub, hlocal⟩ :=
    h.acK1 hq hacc
  obtain ⟨u, v, hu, hv, hinter, hpair, iJ⟩ := P.fwl hP hinj hqP
  refine ⟨u, v, hu, hv, hinter, hpair.trans hsub, ?_⟩
  filter_upwards [hlocal, iJ] with x hx hy
  exact hx.trans hy
end Set
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Qi E]
theorem acWq (K : SimplicialComplex ℝ E)
    (A : Finset E → E →ᵃ[ℝ] ℝ)
    (dJJ : ∀ e ∈ K.faces, e.card = 2 → ∃ q ∈ e, q ∉ K.cpT A)
    {t : Finset E} (ht : t ∈ K.faces) (htc : t.card = 3)
    {q v : E} (hqt : q ∈ t) (hvt : v ∈ t) (hq : A t q = 0) (hv : A t v = 0) : v = q := by
  by_contra hvq
  have he : ({q, v} : Finset E) ∈ K.faces := K.down_closed ht
    (by simp [Finset.insert_subset_iff, hqt, hvt]) (by simp)
  have hqK : q ∈ K.vertices := K.down_closed ht
    (Finset.singleton_subset_iff.mpr hqt) (Finset.singleton_nonempty q)
  have hvK : v ∈ K.vertices := K.down_closed ht
    (Finset.singleton_subset_iff.mpr hvt) (Finset.singleton_nonempty v)
  obtain ⟨w, hw, diy⟩ := dJJ {q, v} he (by simp [Ne.symm hvq])
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl
  · exact diy ⟨hqK, t, ht, htc, hqt, hq⟩
  · exact diy ⟨hvK, t, ht, htc, hvt, hv⟩
theorem acWm (K : SimplicialComplex ℝ E)
    {A : Finset E → E →ᵃ[ℝ] ℝ} (hA : K.cjk A)
    (dJJ : ∀ e ∈ K.faces, e.card = 2 → ∃ q ∈ e, q ∉ K.cpT A) :
    K.c5M A = K.cpT A ∪
      (K.cFt A).akK (K.cXj A) := by
  ext x
  constructor
  · rintro ⟨t, ht, htc, hxt, hAx⟩
    have hvK (v : E) (hv : v ∈ t) : v ∈ K.vertices :=
      K.down_closed ht (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
    by_cases hz : ∃ q ∈ t, A t q = 0
    · obtain ⟨q, hqt, ajO⟩ := hz
      have hreg : ∀ v ∈ t, v ≠ q → A t v ≠ 0 := by
        intro v hvt hvq aom
        exact hvq (K.acWq A dJJ ht htc hqt hvt ajO aom)
      let q' : K.cpT A := ⟨q, hvK q hqt, t, ht, htc, hqt, ajO⟩
      rcases (A t).nj6 htc hqt ajO hreg with
          af9 | ⟨he, sO⟩
      · have hxq : x = q := mem_singleton_iff.mp (af9 ▸ And.intro hxt hAx)
        exact Or.inl (hxq.symm ▸ q'.property)
      · have heK : t.erase q ∈ K.faces := K.down_closed ht (Finset.erase_subset _ _)
          (Finset.card_pos.mp (by rw [he.card]; decide))
        let e : K.bVp A :=
          ⟨t.erase q, heK, t, ht, htc, Finset.erase_subset _ _, he⟩
        have hadj : (K.cFt A).Adj (.inl q') (.inr e) := by
          change ({q} ∪ t.erase q ∈ K.faces ∧ ({q} ∪ t.erase q).card = 3)
          rw [Finset.singleton_union, Finset.insert_erase hqt]
          exact ⟨ht, htc⟩
        refine Or.inr ⟨.inl q', .inr e, hadj, ?_⟩
        change x ∈ segment ℝ q (K.dvO A e)
        rw [K.g0r hA e ht htc (Finset.erase_subset _ _) he, ← sO]
        exact ⟨hxt, hAx⟩
    · have hreg : ∀ v ∈ t, A t v ≠ 0 := fun v hv aom => hz ⟨v, hv, aom⟩
      obtain ⟨e, f, he, hf, het, hft, hef, sO⟩ :=
        (A t).iOh htc hreg ⟨x, hxt, hAx⟩
      have heK : e ∈ K.faces := K.down_closed ht het
        (Finset.card_pos.mp (by rw [he.card]; decide))
      have hfK : f ∈ K.faces := K.down_closed ht hft
        (Finset.card_pos.mp (by rw [hf.card]; decide))
      let e' : K.bVp A := ⟨e, heK, t, ht, htc, het, he⟩
      let f' : K.bVp A := ⟨f, hfK, t, ht, htc, hft, hf⟩
      have hunion := Finset.gfe he.card hf.card htc het hft hef
      have hadj : (K.cFt A).Adj (.inr e') (.inr f') := by
        change e ∪ f ∈ K.faces ∧ (e ∪ f).card = 3
        rw [hunion]
        exact ⟨ht, htc⟩
      refine Or.inr ⟨.inr e', .inr f', hadj, ?_⟩
      change x ∈ segment ℝ (K.dvO A e') (K.dvO A f')
      rw [K.g0r hA e' ht htc het he,
        K.g0r hA f' ht htc hft hf, ← sO]
      exact ⟨hxt, hAx⟩
  · rintro (hx | ⟨a, b, hab, hx⟩)
    · exact K.acWr A (.inl ⟨x, hx⟩)
    · rw [K.i4R hA hab] at hx
      exact hx.2
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qi E]
theorem acWo (K : SimplicialComplex ℝ E)
    {A : Finset E → E →ᵃ[ℝ] ℝ} (hA : K.cjk A)
    {a b c d : K.eE5 A}
    (hab : (K.cFt A).Adj a b) (hcd : (K.cFt A).Adj c d) :
    segment ℝ (K.cXj A a) (K.cXj A b) ∩
      segment ℝ (K.cXj A c) (K.cXj A d) ⊆
        convexHull ℝ (({K.cXj A a, K.cXj A b} : Set E) ∩
          {K.cXj A c, K.cXj A d}) := by
  apply rIg
  · rw [K.i4R hA hab, K.i4R hA hcd]
    exact K.kuH hab.1 hcd.1 (K.c5M A)
  · rw [K.i4R hA hab, K.i4R hA hcd,
      inter_comm (convexHull ℝ (↑(K.c6j A a ∪
        K.c6j A b) : Set E) ∩ _)]
    exact K.kuH hcd.1 hab.1 (K.c5M A)
end Geometry.SimplicialComplex
end
section
open Set
namespace Polygon
theorem bJ6 {E : Type*} [Qa E] [Qc ℝ E]
    {n : ℕ} (P : Polygon E n) : Qg (P.boundary ℝ) := by
  apply isCompact_iUnion
  intro i
  rw [P.brM]
  exact (P.aq4 i).finite_toSet.isCompact_convexHull ℝ
variable {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 3))
  (hP : P.vH) (hinj : Function.Injective P)
include hP hinj
theorem rKu :
    ∃ a ∈ (P.boundary ℝ)ᶜ, ∃ b ∈ (P.boundary ℝ)ᶜ,
      Bornology.IsBounded (connectedComponentIn (P.boundary ℝ)ᶜ a) ∧
      ¬ Bornology.IsBounded (connectedComponentIn (P.boundary ℝ)ᶜ b) ∧
      (P.boundary ℝ)ᶜ = connectedComponentIn (P.boundary ℝ)ᶜ a ∪
        connectedComponentIn (P.boundary ℝ)ᶜ b := by
  have hdim : 1 < Module.rank ℝ (ℝ × ℝ) := by
    rw [← Module.finrank_eq_rank]
    norm_num [Module.finrank_prod]
  obtain ⟨x, hx, m0v, abZ⟩ :=
    P.bJ6.isBounded.rdx hdim
  obtain ⟨a, ha, b, hb, hne, hcover⟩ := P.acVX hP hinj
  have bci : x ∈ connectedComponentIn (P.boundary ℝ)ᶜ a ∪
      connectedComponentIn (P.boundary ℝ)ᶜ b := hcover ▸ hx
  rcases bci with hxa | hxb
  · have heq := connectedComponentIn_eq hxa
    refine ⟨b, hb, a, ha, abZ b ?_, ?_, ?_⟩
    · exact fun h => hne (heq.trans h.symm)
    · rwa [heq]
    · rwa [union_comm]
  · have heq := connectedComponentIn_eq hxb
    refine ⟨a, ha, b, hb, abZ a ?_, ?_, hcover⟩
    · exact fun h => hne (h.trans heq.symm)
    · rwa [heq]
end Polygon
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
theorem a3s {S U : Set E}
    (hS : Qg S) (hU : IsOpen U) (hSU : S ⊆ U) :
    ∃ K : SimplicialComplex ℝ E,
      K.faces.Finite ∧ S ⊆ interior K.space ∧ K.space ⊆ U := by
  let e : Qb ℝ (Fin (Module.finrank ℝ E)) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨J, hJ, hSJ, hJU⟩ := acWX
    (hS.image e.symm.continuous) (e.symm.toHomeomorph.isOpen_image.mpr hU)
    (image_mono hSU)
  have hf : J.n9 e :=
    J.wY e.toContinuousLinearMap.toContinuousAffineMap
  refine ⟨hf.afc e.injective.injOn, hf.apx _ hJ, ?_, ?_⟩
  · intro x hx
    rw [hf.akX]
    apply e.toHomeomorph.isOpenMap.image_interior_subset
    exact ⟨e.symm x, hSJ (mem_image_of_mem e.symm hx), e.apply_symm_apply x⟩
  · intro x hx
    rw [hf.akX] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨z, hz, he⟩ := hJU hy
    change e.symm z = y at he
    rwa [← he, e.apply_symm_apply]
theorem iLY (J K : SimplicialComplex ℝ E)
    (hJ : J.faces.Finite) (hK : K.faces.Finite) (hJK : J.space ⊆ K.space) :
    ∃ R : SimplicialComplex ℝ E, R.faces.Finite ∧ R.aqi J ∧
      ∀ s ∈ R.faces, ∃ t ∈ K.faces,
        convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
  classical
  let : Fintype K.faces := hK.fintype
  let N := hJ.toFinset.sup Finset.card
  have hN (s : Finset E) (hs : s ∈ J.faces) : s.card ≤ N + 1 :=
    (Finset.le_sup (hJ.mem_toFinset.mpr hs)).trans (Nat.le_succ N)
  have hcover (x : E) (hx : x ∈ J.space) :
      ∃ i : K.faces, x ∈ convexHull ℝ (i.val : Set E) := by
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp (hJK hx)
    exact ⟨⟨s, hs⟩, hxs⟩
  obtain ⟨R, hR, hRJ, _, href⟩ := J.i1t hJ hN
    ((↑) : K.faces → Finset E) (fun i => K.indep i.property) hcover
  refine ⟨R, hR, hRJ, fun s hs => ?_⟩
  obtain ⟨i, hi⟩ := href s hs
  exact ⟨i.val, i.property, hi⟩
theorem n9.e3k {K : SimplicialComplex ℝ E}
    {f : E → F} (hf : K.n9 f) (hK : K.faces.Finite)
    {S U : Set E} (hS : Qg S) (hU : IsOpen U)
    (hSU : S ⊆ interior K.space ∩ U) :
    ∃ R : SimplicialComplex ℝ E, R.faces.Finite ∧ S ⊆ interior R.space ∧
      R.space ⊆ interior K.space ∩ U ∧ R.n9 f := by
  obtain ⟨J, hJ, hSJ, hJU⟩ :=
    a3s hS (isOpen_interior.inter hU) hSU
  obtain ⟨R, hR, hRJ, href⟩ := J.iLY K hJ hK
    (fun _ hx => interior_subset (hJU hx).1)
  refine ⟨R, hR, ?_, ?_, hf.cVI href⟩
  · rwa [hRJ.aaN]
  · rwa [hRJ.aaN]
end Geometry.SimplicialComplex
end
section
open Set AbstractSimplicialComplex
namespace Geometry.SimplicialComplex
section Algebraic
variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [Qi E]
def aaQ (K : SimplicialComplex 𝕜 E) (s : Finset E) : SimplicialComplex 𝕜 E where
  faces := {t | t ∈ K.faces ∧ Disjoint s t ∧ s ∪ t ∈ K.faces}
  indep ht := K.indep ht.1
  isRelLowerSet_faces := by
    intro t ht
    refine ⟨K.nonempty_of_mem_faces ht.1, ?_⟩
    intro u hut hu
    exact ⟨K.down_closed ht.1 hut hu, ht.2.1.mono_right hut,
      K.down_closed ht.2.2 (Finset.union_subset_union Subset.rfl hut)
        (Finset.union_nonempty.mpr (Or.inr hu))⟩
  inter_subset_convexHull ht hu := K.inter_subset_convexHull ht.1 hu.1
theorem cwM {K : SimplicialComplex 𝕜 E}
    (hK : K.faces.Finite) (s : Finset E) : (K.aaQ s).faces.Finite :=
  hK.subset (fun _ ht => ht.1)
theorem cwm (K : SimplicialComplex 𝕜 E) (s : Finset E) :
    (K.aaQ s).vertices ⊆ K.vertices \ (s : Set E) := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  intro hxs
  exact Finset.disjoint_left.mp hx.2.1 hxs (Finset.mem_singleton_self x)
theorem rL6 (K : SimplicialComplex 𝕜 E) (s : Finset E)
    {t : Finset E} (ht : t ∈ (K.ags s).faces) :
    t \ s ∈ insert ∅ (K.aaQ s).faces := by
  by_cases he : t \ s = ∅
  · exact Or.inl he
  · exact Or.inr ⟨K.down_closed ht.1 Finset.sdiff_subset
      (Finset.nonempty_iff_ne_empty.mpr he),
      Finset.disjoint_left.mpr (fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx),
      by simpa only [Finset.union_sdiff_self_eq_union] using ht.2⟩
end Algebraic
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [Qa F] [Qc ℝ F] [Qi E]
private theorem rL7 (f : E →ᵃ[ℝ] F) {s : Finset E}
    (hs : s.Nonempty) (hf : ∀ x ∈ s, f x = 0) (t : Finset E) :
    f '' ((s ∪ t : Finset E) : Set E) = insert 0 (f '' (t : Set E)) := by
  rw [Finset.coe_union, image_union]
  have bSy : f '' (s : Set E) = {0} := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hf x hx
    · obtain ⟨x, hx⟩ := hs
      rintro _ rfl
      exact ⟨x, hx, hf x hx⟩
  rw [bSy, singleton_union]
theorem nlU (K : SimplicialComplex ℝ E)
    {s : Finset E} (hs : s ∈ K.faces) (f : E →ᵃ[ℝ] F)
    (hf : ∀ x ∈ s, f x = 0) :
    f '' (K.ags s).space =
      ⋃ t ∈ insert ∅ (K.aaQ s).faces,
        convexHull ℝ (insert 0 (f '' (t : Set E))) := by
  have hsne := K.nonempty_of_mem_faces hs
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
    refine mem_iUnion₂.mpr ⟨t \ s, K.rL6 s ht, ?_⟩
    have hsub : (t : Set E) ⊆ ((s ∪ (t \ s) : Finset E) : Set E) := by
      rw [Finset.union_sdiff_self_eq_union]
      exact Finset.subset_union_right
    have aIa : f x ∈ f '' convexHull ℝ ((s ∪ (t \ s) : Finset E) : Set E) :=
      mem_image_of_mem f (convexHull_mono hsub hxt)
    rwa [f.image_convexHull, rL7 f hsne hf] at aIa
  · intro hy
    obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.mp hy
    have hst : s ∪ t ∈ (K.ags s).faces := by
      rcases ht with rfl | ht
      · change s ∪ ∅ ∈ K.faces ∧ s ∪ (s ∪ ∅) ∈ K.faces
        simpa only [Finset.union_empty, Finset.union_self] using And.intro hs hs
      · exact ⟨ht.2.2, by simpa only [← Finset.union_assoc, Finset.union_self] using ht.2.2⟩
    rw [← rL7 f hsne hf, ← f.image_convexHull] at hyt
    obtain ⟨x, hx, rfl⟩ := hyt
    exact mem_image_of_mem f (convexHull_subset_space hst hx)
theorem acYx (K : SimplicialComplex ℝ E)
    {s : Finset E} (hs : s ∈ K.faces) (f : E →ᵃ[ℝ] F)
    (hf : ∀ x ∈ s, f x = 0)
    (hr : (K.aaQ s).lJ.bVf
      (fun v : (K.aaQ s).vertices => f v)) :
    f '' (K.ags s).space =
      (aKx.cone
        (⟨_, hr⟩ : (K.aaQ s).lJ.aKx F)).space := by
  rw [K.nlU hs f hf, AbstractSimplicialComplex.aKx.i3Q]
  ext y
  constructor
  · intro hy
    obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.mp hy
    rcases ht with rfl | ht
    · exact mem_iUnion₂.mpr ⟨∅, Or.inl rfl, by simpa only [Finset.coe_empty, image_empty] using hyt⟩
    · rw [(K.aaQ s).gUE] at ht
      obtain ⟨r, hr, htr⟩ := ht
      refine mem_iUnion₂.mpr ⟨r, Or.inr hr, ?_⟩
      simpa only [htr, image_image, Function.comp_def] using hyt
  · intro hy
    obtain ⟨r, hr, hyr⟩ := mem_iUnion₂.mp hy
    let t := r.map (Function.Embedding.subtype (fun x => x ∈ (K.aaQ s).vertices))
    have ht : t ∈ insert ∅ (K.aaQ s).faces := by
      rcases hr with rfl | hr
      · exact Or.inl (Finset.map_empty _)
      · exact Or.inr hr
    refine mem_iUnion₂.mpr ⟨t, ht, ?_⟩
    simpa only [t, Finset.coe_map, Function.Embedding.coe_subtype, image_image,
      Function.comp_def] using hyr
end Geometry.SimplicialComplex
end
section
open Set
namespace PoincareMT.aY.aeQ
theorem aaUS
    {X Y A : Type*} [Qe X] [T2Space X] [CompactSpace X]
    [Qe Y] [T2Space Y] [Qe A] [LocallyPathConnectedSpace A]
    {D : Set X} {B M S O K : Set Y}
    [SimplyConnectedSpace S] [LocallyPathConnectedSpace S]
    (f : X → Y) (hf : Qh f) (hS : IsClosed S)
    (H : D ≃ₜ B) (hH : ∀ x : D, f x = H x)
    (W : (A × unitInterval) ≃ₜ K)
    (hO : IsOpen O) (hOK : O ⊆ K) (hOM : O ⊆ M) (hSO : S ⊆ O)
    (hcenter : ∀ z, (W z : Y) ∈ S ↔ (z.2 : ℝ) = 1/2)
    (y₀ : Y) (hcover : connectedComponentIn (M \ S) y₀ ⊆ B)
    (hfinite : ∀ a, (f ⁻¹' {(W (a,⟨1/2,by norm_num,by norm_num⟩) : Y)}).Finite)
    (x₀ : X) (hx₀ : f x₀ ∈ S)
    (Γ : C(connectedComponentIn (f ⁻¹' S) x₀ × unitInterval,X))
    (bsF : ∀ p, Γ (p,0) = p)
    (az2 : ∀ p (t : unitInterval), 0 < (t : ℝ) → (t : ℝ) < 1 →
      Γ (p,t) ∈ D ∧ f (Γ (p,t)) ∈ connectedComponentIn (M \ S) y₀) :
    ∃ P : connectedComponentIn (f ⁻¹' S) x₀ ≃ₜ S, ∀ p, (P p : Y) = f p := by
  let : CompactSpace (f ⁻¹' S) := isCompact_iff_compactSpace.mp (hS.preimage hf).isCompact
  have hcompact : Qg (connectedComponentIn (f ⁻¹' S) x₀) := by
    rw [connectedComponentIn_eq_image (show x₀ ∈ f ⁻¹' S from hx₀)]
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  let : CompactSpace (connectedComponentIn (f ⁻¹' S) x₀) :=
    isCompact_iff_compactSpace.mp hcompact
  let : Qf (connectedComponentIn (f ⁻¹' S) x₀) :=
    isConnected_iff_connectedSpace.mp (isConnected_connectedComponentIn_iff.mpr
      (show x₀ ∈ f ⁻¹' S from hx₀))
  obtain ⟨π,hπ,hlocal⟩ := aaV6 f hf H hH W
    hO hOK hOM hSO hcenter y₀ hcover hfinite x₀ Γ bsF az2
  have hbij := Poincare.Topology.aaWF hlocal π.continuous.isProperMap
  exact ⟨hlocal.toHomeomorphOfBijective hbij,hπ⟩
end PoincareMT.aY.aeQ
end
section
open Set
namespace PoincareMT.aY.Smoothing
noncomputable def dJX (n : ℕ) (theta : ℝ) (i : Fin (n + 3)) : ℂ :=
  if i = 0 then 1 else Circle.exp theta
theorem rnf {n : ℕ} {theta : ℝ}
    (v : (bbA n).aKx ℂ) :
    EqOn v.val (dJX n theta) ({0, 1} : Set (Fin (n + 3))) ↔
      v.val 0 = 1 ∧ v.val 1 = (Circle.exp theta : ℂ) := by
  have hne : (1 : Fin (n + 3)) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_one, Fin.val_zero] at hv
    omega
  constructor
  · intro h
    exact ⟨by simpa [dJX] using h (by simp : (0 : Fin (n + 3)) ∈
      ({0, 1} : Set (Fin (n + 3)))),
      by simpa only [dJX, if_neg hne] using h (by simp : (1 : Fin (n + 3)) ∈
        ({0, 1} : Set (Fin (n + 3))))⟩
  · rintro ⟨hzero, hone⟩ i (rfl | hi)
    · simpa [dJX] using hzero
    · rw [mem_singleton_iff] at hi
      subst i
      simpa only [dJX, if_neg hne] using hone
abbrev abUh (n : ℕ) (theta : ℝ) :=
  (bbA n).cjr ({0, 1} : Set (Fin (n + 3))) (dJX n theta)
noncomputable def abUi (n : ℕ) (theta : ℝ) :
    (bbA n).dhP ({0, 1} : Set (Fin (n + 3)))
      (dJX n theta) ≃ₜ koR n theta := by
  apply Homeomorph.setCongr
  ext v
  change EqOn v.val.val (dJX n theta) ({0, 1} : Set (Fin (n + 3))) ↔
    a9I v 0 = 1 ∧ a9I v 1 = Circle.exp theta
  rw [rnf]
  constructor
  · rintro ⟨hzero, hone⟩
    exact ⟨Circle.ext hzero, Circle.ext hone⟩
  · rintro ⟨hzero, hone⟩
    exact ⟨congrArg (fun z : Circle => (z : ℂ)) hzero,
      congrArg (fun z : Circle => (z : ℂ)) hone⟩
theorem abUf (n : ℕ) {theta : ℝ}
    (lX : theta ∈ Ioo (0 : ℝ) Real.pi) : ContractibleSpace (abUh n theta) := by
  apply (AbstractSimplicialComplex.abUj
    (bbA n) ({0, 1} : Set (Fin (n + 3))) (dJX n theta) ?_).mpr
  · let := abT3 n lX
    exact (abUi n theta).contractibleSpace
  · intro i _
    dsimp only [dJX]
    split_ifs
    · exact norm_one
    · exact Circle.norm_coe _
end PoincareMT.aY.Smoothing
end
section
open Set Topology
open scoped Manifold ContDiff
namespace PoincareMT.M38
variable (phi : Diffeomorph (𝓡 2) (𝓡 2) aZ aZ ∞)
theorem qKK :
    letI := dHy phi
    ContinuousConstVAdd ℤ aVW := by
  let := dHy phi
  exact ⟨fun n => (mA1 phi n).continuous⟩
theorem aajr :
    letI := dHy phi
    IsCancelVAdd ℤ aVW := by
  let := dHy phi
  constructor
  intro m n x h
  have heq := congrArg a3p h
  change a3p (bQH phi m x) =
    a3p (bQH phi n x) at heq
  rw [dHx, dHx] at heq
  exact Int.cast_injective (add_right_cancel heq)
theorem qKL :
    letI := dHy phi
    ProperlyDiscontinuousVAdd ℤ aVW := by
  let := dHy phi
  constructor
  intro K L hK hL
  have hc := f5c.continuous
  obtain ⟨aK, haK⟩ := hK.bddBelow_image hc.continuousOn
  obtain ⟨bK, hbK⟩ := hK.bddAbove_image hc.continuousOn
  obtain ⟨aL, haL⟩ := hL.bddBelow_image hc.continuousOn
  obtain ⟨bL, hbL⟩ := hL.bddAbove_image hc.continuousOn
  apply (Set.finite_Icc (⌊aL - bK⌋ : ℤ) ⌈bL - aK⌉).subset
  rintro n ⟨y, ⟨x, hx, rfl⟩, hy⟩
  have hax := haK (mem_image_of_mem a3p hx)
  have hbx := hbK (mem_image_of_mem a3p hx)
  have hay := haL (mem_image_of_mem a3p hy)
  have hby := hbL (mem_image_of_mem a3p hy)
  change aL ≤ a3p (bQH phi n x) at hay
  change a3p (bQH phi n x) ≤ bL at hby
  rw [dHx] at hay hby
  constructor
  · apply (Int.cast_le (R := ℝ)).mp
    have := Int.floor_le (aL - bK)
    linarith
  · apply (Int.cast_le (R := ℝ)).mp
    have := Int.le_ceil (bL - aK)
    linarith
noncomputable def cDR : Setoid aVW :=
  letI := dHy phi
  AddAction.orbitRel ℤ aVW
abbrev aSY := Quotient (cDR phi)
instance afxu : LocallyCompactSpace aVW :=
  aVW.isOpen.locallyCompactSpace
theorem mCr :
    letI := dHy phi
    IsAddQuotientCoveringMap
      (Quotient.mk (cDR phi)) ℤ := by
  let := dHy phi
  have := qKK phi
  have := aajr phi
  have := qKL phi
  exact isAddQuotientCoveringMap_quotientMk_of_properlyDiscontinuousVAdd
instance afxv : T2Space (aSY phi) := by
  let := dHy phi
  have := qKK phi
  have := qKL phi
  exact inferInstanceAs (T2Space (Quotient (AddAction.orbitRel ℤ aVW)))
theorem dsU :
    IsOpenQuotientMap
      (Quotient.mk (cDR phi) : aVW → aSY phi) := by
  let := dHy phi
  exact (mCr phi).isOpenQuotientMap
instance afxw :
    SecondCountableTopology (aSY phi) :=
  TopologicalSpace.Quotient.secondCountableTopology (dsU phi).isOpenMap
theorem bBk :
    IsLocalHomeomorph
      (Quotient.mk (cDR phi) : aVW → aSY phi) := by
  let := dHy phi
  exact (mCr phi).isCoveringMap.isLocalHomeomorph
theorem f5v (x y : aVW) :
    (Quotient.mk (cDR phi) x : aSY phi) =
      Quotient.mk (cDR phi) y ↔
        ∃ n : ℤ, bQH phi n y = x := by
  let := dHy phi
  exact (mCr phi).apply_eq_iff_mem_orbit
instance afxx : Qf aVW :=
  isConnected_iff_connectedSpace.mp
    (isConnected_compl_singleton_of_one_lt_rank
      (Module.one_lt_rank_of_one_lt_finrank (by simp [cZ])) 0)
instance afxy : Qf (aSY phi) :=
  (dsU phi).surjective.connectedSpace
    (dsU phi).continuous
def kbv : Set aVW :=
  {x | 1 ≤ ‖x.val‖ ∧ ‖x.val‖ ≤ Real.exp 1}
theorem aajs : Qg kbv := by
  apply Subtype.isCompact_iff.mpr
  have heq : Subtype.val '' kbv =
      {x : cZ | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ Real.exp 1} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      have hzero : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hx.1)
      exact ⟨⟨x, hzero⟩, hx, rfl⟩
  rw [heq]
  have hc := (isCompact_closedBall (0 : cZ) (Real.exp 1)).inter_left
    (isClosed_le continuous_const continuous_norm : IsClosed {x : cZ | 1 ≤ ‖x‖})
  have hset : {x : cZ | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ Real.exp 1} =
      {x : cZ | 1 ≤ ‖x‖} ∩ Metric.closedBall 0 (Real.exp 1) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
  exact hset.symm ▸ hc
theorem aajt (x : aVW)
    (hx : a3p x ∈ Icc (0 : ℝ) 1) :
    x ∈ kbv := by
  have he : Real.exp (a3p x) = ‖x.val‖ :=
    Real.exp_log (norm_pos_iff.mpr x.property)
  constructor
  · simpa only [Real.exp_zero, he] using Real.exp_le_exp.mpr hx.1
  · simpa only [he] using Real.exp_le_exp.mpr hx.2
theorem aaju :
    (Quotient.mk (cDR phi) : aVW → aSY phi) ''
      kbv = univ := by
  apply Set.eq_univ_of_forall
  intro q
  obtain ⟨x, rfl⟩ := (dsU phi).surjective q
  let n : ℤ := -⌊a3p x⌋
  refine ⟨bQH phi n x, aajt _ ?_, ?_⟩
  · rw [dHx]
    have nW := Int.floor_le (a3p x)
    have apz := Int.lt_floor_add_one (a3p x)
    dsimp [n]
    rw [Int.cast_neg]
    constructor <;> linarith
  · exact (f5v phi _ _).mpr ⟨n, rfl⟩
instance afxz : CompactSpace (aSY phi) := by
  constructor
  exact (aaju phi) ▸
    aajs.image (dsU phi).continuous
end PoincareMT.M38
end
section
noncomputable section
open Set Metric
open scoped BigOperators Manifold ContDiff Topology NNReal
universe u
namespace Poincare.Topology.dfv
variable {N : Nat} {M : Type u} [Qe M]
  [ChartedSpace (Qb Real (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {e : C(M, Qb Real (Fin N))} {epsilon : NNReal}
  (G : dfv e epsilon)
def ch6 (p : M) : Qb Real (Fin N) → Qb Real (Fin N) :=
  efr (G.c32 p) (G.eAP p)
    (G.iJN p)
set_option maxHeartbeats 3000000 in
theorem qA2 (p : M) (kappa : NNReal) (aaS : kappa < 1)
    (aB6 :
      96 * (N + 1 : Real) ^ 2 * (epsilon : Real) / brC N (N - 4) *
        ((1 + (brC N (N - 4) /
          (4 * (N + 1 : Real) * (2 : Real) ^ (N + 1)))⁻¹) ^ 4 - 1) ≤
            (kappa : Real)) :
    ∃ y : Qb Real (Fin N),
      y ∈ Set.range (a3o (G.bQz p) (G.eAP p)) ∧
      ‖y - e p‖ ≤ 2 * (N + 1 : Real) * G.h ∧
      (aP3 e p).orthogonalProjectionOnto (y - e p) = 0 ∧
      ∀ x : Qb Real (Fin N),
        bt8 (aP3 e p) (e p) x = 0 →
        ‖x - e p‖ ≤ 4 * (N + 1 : Real) * G.h →
        (aP3 e p).orthogonalProjectionOnto
          (G.ch6 p x - e p) = 0 → G.ch6 p x = y := by
  classical
  let E := Qb Real (Fin N)
  let T := aP3 e p
  let L : Real := N + 1
  let b : Real := brC N (N - 4)
  let eta : Real := b / (4 * L * (2 : Real) ^ (N + 1))
  let delta : Real := 24 * L ^ 2 * (epsilon : Real) * G.h / b
  let U : Set E := {x | bt8 T (e p) x = 0} ∩
    closedBall (e p) (4 * L * G.h)
  have hL : 0 < L := by dsimp [L]; positivity
  have hb : 0 < b := by
    dsimp [b, brC, b2R, dWO]
    positivity
  have jh : 0 < eta := by dsimp [eta]; positivity
  have hh : 0 < G.h := G.h_pos
  have hdelta : 0 ≤ delta := by dsimp [delta]; positivity
  have oQ : (epsilon : Real) * (1000 * L) ≤ b :=
    (le_div_iff₀ (by positivity : (0 : Real) < 1000 * L)).mp G.gyM
  have zZa : delta ≤ L * G.h := by
    apply (div_le_iff₀ hb).mpr
    have hmul := mul_le_mul_of_nonneg_right oQ (mul_pos hL hh).le
    have hnonneg : 0 ≤ L ^ 2 * (epsilon : Real) * G.h := by positivity
    nlinarith
  have hU : Convex Real U :=
    ((convex_singleton (0 : Tᗮ)).affine_preimage
      (bt8 T (e p))).inter (convex_closedBall _ _)
  have hUr : U ⊆ Set.range
      (a3o (G.bQz p) (G.c32 p)) := by
    intro x hx
    exact G.zZb p x hx.1
      (by
        have hd := mem_closedBall.mp hx.2
        rw [dist_eq_norm x (e p)] at hd
        exact hd)
  have hbound : delta / (G.h / 4) * ((1 + eta⁻¹) ^ 4 - 1) ≤ (kappa : Real) := by
    have heq : delta / (G.h / 4) = 96 * L ^ 2 * (epsilon : Real) / b := by
      dsimp [delta]
      field_simp [ne_of_gt hh, ne_of_gt hb]
      ring
    rw [heq]
    exact aB6
  have hlip : LipschitzOnWith kappa (fun x => G.ch6 p x - x) U := by
    apply zZc
      (fun s : G.bQz p => s.val) (fun _ _ => Iff.rfl)
      (fun s => G.K.nonempty_of_mem_faces s.property.1.1)
      (G.h / 4) (by positivity) ?_
      (G.c32 p) (G.eAP p) eta jh
      (fun s => (G.gPd p s).2.1)
      delta hdelta (fun s => (G.gPd p s).2.2)
      4 (G.zZd p) (G.iJN p)
      kappa hbound U hU hUr
    intro s v hv
    have hcard : 2 ≤ s.val.card := by
      have nW := (G.centers s s.property.1.1 s.property.1.2).1
      have hN := G.j8U
      omega
    simpa only [Finset.coe_erase] using
      (G.geometry s s.property.1.1).2.2 hcard v hv
  have zL (x : E) (hx : x ∈ U) : ‖G.ch6 p x - x‖ ≤ L * G.h :=
    (zZe (G.c32 p) (G.eAP p)
      (G.iJN p) delta
      (fun s => (G.gPd p s).2.2) x (hUr hx)).trans zZa
  have aXZ (v : T) (hv : ‖v‖ ≤ 4 * L * G.h) : e p + (v : E) ∈ U := by
    refine ⟨?_, ?_⟩
    · change Tᗮ.orthogonalProjectionOnto (e p + (v : E) - e p) = 0
      rw [add_sub_cancel_left]
      exact T.orthogonalProjectionOnto_orthogonal_apply_eq_zero v.property
    · apply mem_closedBall.mpr
      rw [dist_eq_norm (e p + (v : E)) (e p), add_sub_cancel_left]
      exact hv
  let f (v : T) := G.ch6 p (e p + (v : E))
  have yJ (v : T) : f v - e p - (v : E) =
      G.ch6 p (e p + (v : E)) - (e p + (v : E)) := by
    dsimp only [f]
    abel
  have fb6 (v : T) (hv : ‖v‖ ≤ 4 * L * G.h) :
      ‖f v - e p - (v : E)‖ ≤ L * G.h := by
    rw [yJ]
    exact zL _ (aXZ v hv)
  have aCw : LipschitzOnWith kappa
      (fun v : T => f v - e p - (v : E)) (closedBall 0 (4 * L * G.h)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro v hv w hw
    rw [yJ, yJ]
    have h := hlip.dist_le_mul _ (aXZ v (mem_closedBall_zero_iff.mp hv))
      _ (aXZ w (mem_closedBall_zero_iff.mp hw))
    rw [dist_add_left] at h
    exact h
  have hr : 0 < L * G.h := mul_pos hL hh
  have hrR : L * G.h ≤ 4 * L * G.h := by nlinarith
  obtain ⟨v, hv, hnormal, huniq⟩ := zZf T (e p)
    (L * G.h) (4 * L * G.h) hr hrR f kappa aaS fb6 aCw
  refine ⟨f v, ?_, ?_, hnormal, ?_⟩
  · exact zZg (G.c32 p) (G.eAP p)
      (G.iJN p) _ (hUr (aXZ v (hv.trans hrR)))
  · have hd := fb6 v (hv.trans hrR)
    have htri := norm_add_le (f v - e p - (v : E)) (v : E)
    rw [sub_add_cancel, Submodule.norm_coe] at htri
    change ‖f v - e p‖ ≤ 2 * L * G.h
    linarith
  · intro x adH hx zZh
    have hxT : x - e p ∈ T := by
      change Tᗮ.orthogonalProjectionOnto (x - e p) = 0 at adH
      have h := Tᗮ.orthogonalProjectionOnto_eq_zero_iff.mp adH
      simpa only [T.orthogonal_orthogonal] using h
    let w : T := ⟨x - e p, hxT⟩
    have hxw : e p + (w : E) = x := add_sub_cancel _ _
    have hw : ‖w‖ ≤ 4 * L * G.h := hx
    have ara : T.orthogonalProjectionOnto (f w - e p) = 0 := by
      simpa only [f, hxw] using zZh
    have hwv := huniq w hw ara
    change G.ch6 p x = f v
    rw [← hxw]
    exact congrArg f hwv
end Poincare.Topology.dfv
end
end
section
open Set Metric
open scoped Manifold ContDiff Topology
namespace PoincareMT.Topology.Surface.Euler
theorem adKg {X I : Type*} [Qe X] [Finite I]
    {S : Set X} (hS : IsPreconnected S) (A : I → Set X)
    (hclosed : ∀ i, IsClosed (A i)) (hcover : S ⊆ ⋃ i, A i)
    (hne : ∀ i, (S ∩ A i).Nonempty) (i j : I) :
    Relation.EqvGen (fun a b => (S ∩ (A a ∩ A b)).Nonempty) i j := by
  classical
  let R := Relation.EqvGen (fun a b => (S ∩ (A a ∩ A b)).Nonempty)
  let U : Set X := ⋃ a : {a // R i a}, A a
  let V : Set X := ⋃ a : {a // ¬ R i a}, A a
  have hU : IsClosed U := isClosed_iUnion_of_finite (fun a => hclosed a)
  have hV : IsClosed V := isClosed_iUnion_of_finite (fun a => hclosed a)
  have hUV : S ⊆ U ∪ V := by
    intro x hx
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hcover hx)
    by_cases h : R i a
    · exact Or.inl (mem_iUnion.mpr ⟨⟨a, h⟩, ha⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨a, h⟩, ha⟩)
  by_contra hij
  obtain ⟨x, hxS, hxU, hxV⟩ := isPreconnected_closed_iff.mp hS U V hU hV hUV
    (by obtain ⟨x, hxS, hxi⟩ := hne i
        exact ⟨x, hxS, mem_iUnion.mpr ⟨⟨i, Relation.EqvGen.refl i⟩, hxi⟩⟩)
    (by obtain ⟨x, hxS, hxj⟩ := hne j
        exact ⟨x, hxS, mem_iUnion.mpr ⟨⟨j, hij⟩, hxj⟩⟩)
  obtain ⟨a, ha⟩ := mem_iUnion.mp hxU
  obtain ⟨b, hb⟩ := mem_iUnion.mp hxV
  exact b.property (Relation.EqvGen.trans _ _ _ a.property
    (Relation.EqvGen.rel _ _ ⟨x, hxS, ha, hb⟩))
private theorem g54 {X : Type*} [Qe X]
    [PreconnectedSpace X] {S : Set X} (hS : Dense S)
    (hlocal : ∀ p : X, ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ IsPreconnected (U ∩ S)) :
    IsPreconnected S := by
  apply isPreconnected_closed_iff.mpr
  intro A B hA hB hcover f2w eX5
  by_contra hnone
  have hsep : ∀ x ∈ S, x ∈ A → x ∈ B → False :=
    fun x hx ha hb => hnone ⟨x, hx, ha, hb⟩
  have f2x (p : X) : p ∈ interior A ∪ interior B := by
    obtain ⟨U, hU, hpU, hconn⟩ := hlocal p
    have kH : U ∩ S ⊆ A ∨ U ∩ S ⊆ B := by
      by_cases nZ : (U ∩ S ∩ A).Nonempty
      · left
        intro x hx
        rcases hcover hx.2 with ha | hb
        · exact ha
        · obtain ⟨y, hy, hya, hyb⟩ := isPreconnected_closed_iff.mp hconn A B hA hB
            (fun z hz => hcover hz.2) nZ ⟨x, hx, hb⟩
          exact (hsep y hy.2 hya hyb).elim
      · right
        intro x hx
        exact (hcover hx.2).resolve_left (fun ha => nZ ⟨x, hx, ha⟩)
    have hclosure : U ⊆ closure (U ∩ S) := by
      intro x hx
      apply _root_.mem_closure_iff.mpr
      intro W hW hxW
      obtain ⟨y, ⟨hyW, hyU⟩, hyS⟩ :=
        hS.inter_open_nonempty (W ∩ U) (hW.inter hU) ⟨x, hxW, hx⟩
      exact ⟨y, hyW, hyU, hyS⟩
    rcases kH with ha | hb
    · exact Or.inl (interior_maximal (hclosure.trans (closure_minimal ha hA)) hU hpU)
    · exact Or.inr (interior_maximal (hclosure.trans (closure_minimal hb hB)) hU hpU)
  have hinter : (interior A ∩ interior B).Nonempty := by
    apply nonempty_inter isOpen_interior isOpen_interior
    · exact eq_univ_of_forall f2x
    · obtain ⟨x, hxS, hxA⟩ := f2w
      exact ⟨x, (f2x x).resolve_right (fun hxB => hsep x hxS hxA (interior_subset hxB))⟩
    · obtain ⟨x, hxS, hxB⟩ := eX5
      exact ⟨x, (f2x x).resolve_left (fun hxA => hsep x hxS (interior_subset hxA) hxB)⟩
  obtain ⟨x, ⟨hxA, hxB⟩, hxS⟩ :=
    hS.inter_open_nonempty _ (isOpen_interior.inter isOpen_interior) hinter
  exact hsep x hxS (interior_subset hxA) (interior_subset hxB)
variable {M : Type*} [Qe M]
  [ChartedSpace (Qb ℝ (Fin 2)) M]
theorem r2b {V : Set M} (hV : V.Finite) : Dense Vᶜ := by
  apply dense_iff_inter_open.mpr
  intro U hU ⟨p, hp⟩
  let c := chartAt (Qb ℝ (Fin 2)) p
  have hpc : p ∈ c.source := mem_chart_source _ p
  have hO : IsOpen (c.target ∩ c.symm ⁻¹' U) := c.symm.isOpen_inter_preimage hU
  have hpO : c p ∈ c.target ∩ c.symm ⁻¹' U := by
    exact ⟨c.map_source hpc, by simpa only [mem_preimage, c.left_inv hpc] using hp⟩
  obtain ⟨z, hzO, hzV⟩ := ((hV.image c).countable.dense_compl (𝕜 := ℝ)).inter_open_nonempty
    _ hO ⟨c p, hpO⟩
  refine ⟨c.symm z, hzO.2, ?_⟩
  intro hz
  exact hzV ⟨c.symm z, hz, c.right_inv hzO.1⟩
theorem adKh [PreconnectedSpace M] {V : Set M} (hV : V.Finite) :
    IsPreconnected Vᶜ := by
  apply g54 (r2b hV)
  intro p
  obtain ⟨r, hr, htarget⟩ := r2d p
  let U := (chartAt (Qb ℝ (Fin 2)) p).symm ''
    ball (chartAt (Qb ℝ (Fin 2)) p p) r
  exact ⟨U, nw3 p htarget, r2e p hr,
    lfk p hr (ball_subset_closedBall.trans htarget) hV⟩
end PoincareMT.Topology.Surface.Euler
end
section
open Set Metric
open scoped Manifold ContDiff Topology
namespace PoincareMT.Topology.Surface
universe u
variable {M : Type u} [Qe M]
  [ChartedSpace (Qb ℝ (Fin 2)) M]
inductive aeO (r : M → ℝ) (p : M)
  | single (x : M) (patch : g2s x (r x) p)
  | crossing (x y : M) (distinct : x ≠ y)
      (patch : g2u x y (r x) (r y) p)
namespace aeO
variable {r : M → ℝ} {p : M}
def centers : aeO r p → Set M
  | .single x _ => {x}
  | .crossing x y _ _ => {x, y}
def circles (P : aeO r p) : Set M :=
  ⋃ x ∈ P.centers, ar0 x (r x)
def coordinates : aeO r p →
    Qd (Qb ℝ (Fin 2)) M
  | .single _ P => P.coordinates
  | .crossing _ _ _ P => P.coordinates
def center : aeO r p → ℝ × ℝ
  | .single _ _ => (0, 0)
  | .crossing x y _ _ => ((r y) ^ 2, (r x) ^ 2)
def width : aeO r p → ℝ
  | .single _ P => P.width
  | .crossing _ _ _ P => P.width
def bcU : aeO r p → Set M
  | .single _ P => P.bcU
  | .crossing _ _ _ P => P.bcU
def carrier : aeO r p → Set M
  | .single _ P => P.carrier
  | .crossing _ _ _ P => P.carrier
def axes : aeO r p → Set (Qb ℝ (Fin 2))
  | .single _ _ => {z | z 0 = 0}
  | .crossing x y _ _ => {z | z 0 = (r y) ^ 2 ∨ z 1 = (r x) ^ 2}
variable (P : aeO r p)
theorem r2s :
    P.carrier = P.coordinates '' d1q P.center.1 P.center.2 P.width := by
  cases P <;> rfl
theorem adK8 :
    P.bcU = P.coordinates '' ghy P.center.1 P.center.2 P.width := by
  cases P <;> rfl
theorem nxa {z : Qb ℝ (Fin 2)}
    (hz : z ∈ P.coordinates.source) : P.coordinates z ∈ P.circles ↔ z ∈ P.axes := by
  cases P with
  | single x P =>
    simpa only [coordinates, circles, centers, biUnion_singleton, axes, mem_ofPred_eq]
      using P.circle z hz
  | crossing x y _ P =>
    simp only [coordinates, circles, centers, biUnion_insert, biUnion_singleton,
      mem_union, axes, mem_ofPred_eq]
    rw [P.r2t z hz, P.r2u z hz]
    exact or_comm
theorem anr : 0 < P.width := by
  cases P with
  | single _ P => exact P.anr
  | crossing _ _ _ P => exact P.anr
theorem rectangle_subset :
    d1q P.center.1 P.center.2 P.width ⊆ P.coordinates.source := by
  cases P with
  | single _ P => exact P.rectangle_subset
  | crossing _ _ _ P => exact P.rectangle_subset
theorem bfG : P.coordinates.symm p = m8.symm P.center := by
  cases P with
  | single _ P =>
    change P.coordinates.symm p = m8.symm (0 : ℝ × ℝ)
    rw [map_zero]
    exact P.bfG
  | crossing _ _ _ P => exact P.bfG
theorem smooth : ContMDiffOn (𝓡 2) (𝓡 2) ∞ P.coordinates P.coordinates.source := by
  cases P with
  | single _ P => exact P.smooth
  | crossing _ _ _ P => exact P.smooth
theorem ce9 :
    ContMDiffOn (𝓡 2) (𝓡 2) ∞ P.coordinates.symm P.coordinates.target := by
  cases P with
  | single _ P => exact P.ce9
  | crossing _ _ _ P => exact P.ce9
theorem dK7 : P.bcU ⊆ P.carrier := by
  cases P with
  | single _ P => exact P.dK7
  | crossing _ _ _ P => exact P.dK7
theorem ghz : IsOpen P.bcU := by
  cases P with
  | single _ P => exact P.ghz
  | crossing _ _ _ P => exact P.ghz
theorem eld : p ∈ P.bcU := by
  cases P with
  | single _ P => exact P.eld
  | crossing _ _ _ P => exact P.eld
theorem dys : P.carrier ⊆ P.coordinates.target := by
  cases P with
  | single _ P => exact P.dys
  | crossing _ _ _ P => exact P.dys
end aeO
variable [T2Space M] [IsManifold (𝓡 2) ∞ M]
theorem adK9
    (s : Finset M) (r : M → ℝ) (hpos : ∀ x ∈ s, 0 < r x)
    (htarget : ∀ x ∈ s,
      closedBall (chartAt (Qb ℝ (Fin 2)) x x) (r x) ⊆
        (chartAt (Qb ℝ (Fin 2)) x).target)
    (a4A : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≠ y → x ≠ z → y ≠ z →
      ∀ p ∈ ar0 x (r x), p ∈ ar0 y (r y) →
        p ∉ ar0 z (r z))
    (l7 : ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      cjO x (r x) y (r y) ∨
        cjO y (r y) x (r x))
    {p : M} (hp : p ∈ ⋃ x ∈ s, ar0 x (r x))
    {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ P : aeO r p,
      P.centers ⊆ (s : Set M) ∧
      (∀ x ∈ s, p ∈ ar0 x (r x) ↔ x ∈ P.centers) ∧
      P.carrier ⊆ N ∧
      (∀ x ∈ s, x ∉ P.centers → Disjoint P.carrier (ar0 x (r x))) := by
  classical
  let absent := s.filter (fun x => p ∉ ar0 x (r x))
  let A := ⋃ x ∈ absent, ar0 x (r x)
  have hA : Qg A := absent.isCompact_biUnion fun x hx =>
    r2v x (htarget x (Finset.mem_filter.mp hx).1)
  have hpA : p ∉ A := by
    intro h
    obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.mp h
    exact (Finset.mem_filter.mp hx).2 hpx
  have hNA : N ∩ Aᶜ ∈ 𝓝 p :=
    Filter.inter_mem hN (hA.isClosed.isOpen_compl.mem_nhds hpA)
  have amm : ∃ P : aeO r p,
      P.centers ⊆ (s : Set M) ∧
      (∀ x ∈ s, p ∈ ar0 x (r x) ↔ x ∈ P.centers) ∧
      P.carrier ⊆ N ∩ Aᶜ := by
    obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.mp hp
    by_cases htwo : ∃ y ∈ s, y ≠ x ∧ p ∈ ar0 y (r y)
    · obtain ⟨y, hy, hyx, hpy⟩ := htwo
      have hpair : ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧
          p ∈ ar0 x (r x) ∩ ar0 y (r y) ∧
          cjO x (r x) y (r y) := by
        rcases l7 x hx y hy hyx.symm with h | h
        · exact ⟨x, hx, y, hy, hyx.symm, ⟨hpx, hpy⟩, h⟩
        · exact ⟨y, hy, x, hx, hyx, ⟨hpy, hpx⟩, h⟩
      obtain ⟨i, hi, j, hj, hij, hpij, hreg⟩ := hpair
      obtain ⟨Q, hQ⟩ := adLa i j
        (hpos i hi) (hpos j hj) (htarget i hi) (htarget j hj)
        hpij.1 hpij.2 hreg hNA
      refine ⟨.crossing i j hij Q, ?_, ?_, hQ⟩
      · rintro z (rfl | rfl)
        · exact hi
        · exact hj
      · intro z hz
        change p ∈ ar0 z (r z) ↔ z = i ∨ z = j
        constructor
        · intro hpz
          by_cases hzi : z = i
          · exact Or.inl hzi
          by_cases hzj : z = j
          · exact Or.inr hzj
          exact (a4A i hi j hj z hz hij (Ne.symm hzi) (Ne.symm hzj)
            p hpij.1 hpij.2 hpz).elim
        · rintro (rfl | rfl)
          · exact hpij.1
          · exact hpij.2
    · obtain ⟨Q, hQ⟩ := adK1 x (hpos x hx) (htarget x hx) hpx hNA
      refine ⟨.single x Q, ?_, ?_, hQ⟩
      · intro z hz
        have hzx : z = x := hz
        exact hzx.symm ▸ hx
      · intro z hz
        change p ∈ ar0 z (r z) ↔ z = x
        constructor
        · intro hpz
          by_contra hzx
          exact htwo ⟨z, hz, hzx, hpz⟩
        · rintro rfl
          exact hpx
  obtain ⟨P, akf, bcq, hP⟩ := amm
  refine ⟨P, akf, bcq, fun q hq => (hP hq).1, ?_⟩
  intro x hx hnot
  apply disjoint_left.mpr
  intro q hq hqx
  exact (hP hq).2 (mem_iUnion₂.mpr
    ⟨x, Finset.mem_filter.mpr ⟨hx, fun hpx => hnot ((bcq x hx).mp hpx)⟩, hqx⟩)
theorem adLb
    (s : Finset M) (r : M → ℝ) (hpos : ∀ x ∈ s, 0 < r x)
    (htarget : ∀ x ∈ s,
      closedBall (chartAt (Qb ℝ (Fin 2)) x x) (r x) ⊆
        (chartAt (Qb ℝ (Fin 2)) x).target)
    (a4A : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≠ y → x ≠ z → y ≠ z →
      ∀ p ∈ ar0 x (r x), p ∈ ar0 y (r y) →
        p ∉ ar0 z (r z))
    (l7 : ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      cjO x (r x) y (r y) ∨
        cjO y (r y) x (r x))
    (V : Finset M) (hV : ∀ p ∈ V, p ∈ ⋃ x ∈ s, ar0 x (r x))
    (N : M → Set M) (hN : ∀ p ∈ V, N p ∈ 𝓝 p) :
    ∃ P : ∀ p : V, aeO r p,
      (∀ p, (P p).centers ⊆ (s : Set M)) ∧
      (∀ p : V, ∀ x ∈ s, (p : M) ∈ ar0 x (r x) ↔ x ∈ (P p).centers) ∧
      (∀ p, (P p).carrier ⊆ N p) ∧
      (∀ p q, p ≠ q → Disjoint (P p).carrier (P q).carrier) ∧
      (∀ p, ∀ x ∈ s, x ∉ (P p).centers →
        Disjoint (P p).carrier (ar0 x (r x))) ∧
      (∀ p q, q ∈ (P p).carrier →
        (q ∈ ⋃ x ∈ s, ar0 x (r x) ↔ q ∈ (P p).circles)) := by
  classical
  obtain ⟨U, hU, hdisjoint⟩ := V.finite_toSet.t2_separation
  have amm (p : V) : ∃ P : aeO r p,
      P.centers ⊆ (s : Set M) ∧
      (∀ x ∈ s, (p : M) ∈ ar0 x (r x) ↔ x ∈ P.centers) ∧
      P.carrier ⊆ N p ∩ U p ∧
      (∀ x ∈ s, x ∉ P.centers → Disjoint P.carrier (ar0 x (r x))) := by
    apply adK9 s r hpos htarget a4A l7
      (hV p p.property)
    exact Filter.inter_mem (hN p p.property) ((hU p).2.mem_nhds (hU p).1)
  choose P akf bcq hP kO using amm
  refine ⟨P, akf, bcq, fun p q hq => (hP p hq).1, ?_, kO, ?_⟩
  · intro p q hpq
    exact (hdisjoint p.property q.property (fun h => hpq (Subtype.ext h))).mono
      (fun z hz => (hP p hz).2) (fun z hz => (hP q hz).2)
  · intro p q hq
    constructor
    · intro hqK
      obtain ⟨x, hx, hqx⟩ := mem_iUnion₂.mp hqK
      by_cases hxP : x ∈ (P p).centers
      · exact mem_iUnion₂.mpr ⟨x, hxP, hqx⟩
      · exact (disjoint_left.mp (kO p x hx hxP) hq hqx).elim
    · intro hqP
      obtain ⟨x, hx, hqx⟩ := mem_iUnion₂.mp hqP
      exact mem_iUnion₂.mpr ⟨x, akf p hx, hqx⟩
end PoincareMT.Topology.Surface
end
section
open Set Metric
open scoped Manifold ContDiff Topology
namespace PoincareMT.Topology.Surface
universe u
variable {M : Type u} [Qe M] [T2Space M]
  [ChartedSpace (Qb ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M]
structure afO where
  centers : Finset M
  radius : M → ℝ
  radius_pos : ∀ p ∈ centers, 0 < radius p
  closedBall_subset_target : ∀ p ∈ centers,
    closedBall (chartAt (Qb ℝ (Fin 2)) p p) (radius p) ⊆
      (chartAt (Qb ℝ (Fin 2)) p).target
  cMr : (⋃ p ∈ centers, (chartAt (Qb ℝ (Fin 2)) p).symm ''
    ball (chartAt (Qb ℝ (Fin 2)) p p) (radius p)) = (univ : Set M)
  adNx : ∀ p ∈ centers, ∀ q ∈ centers, p ≠ q →
    (ar0 p (radius p) ∩ ar0 q (radius q)).Finite
  r3Q : ∀ p ∈ centers, ∀ q ∈ centers, ∀ z ∈ centers, p ≠ q → p ≠ z → q ≠ z →
    ∀ x ∈ ar0 p (radius p), x ∈ ar0 q (radius q) →
      x ∉ ar0 z (radius z)
  r3R : ∀ p ∈ centers, ∀ q ∈ centers, p ≠ q →
    cjO p (radius p) q (radius q) ∨
      cjO q (radius q) p (radius p)
  dv4 : (centers × Fin 2) → ℕ
  cut : ∀ i, Fin (dv4 i + 1) → ℝ
  edge : ∀ i, Fin (dv4 i) → aVx M
  adNy : ∀ i, 0 < dv4 i
  bzX : ∀ i k, InjOn (edge i k).map (Icc (0 : ℝ) 1)
  adNz : ∀ p : centers,
    (⋃ i : Fin 2, ⋃ k, (edge (p, i) k).map '' Icc (0 : ℝ) 1) =
      frontier ((chartAt (Qb ℝ (Fin 2)) (p : M)).symm ''
        closedBall (chartAt (Qb ℝ (Fin 2)) (p : M) p) (radius p))
  fbo : ∀ a b : Σ i, Fin (dv4 i), a ≠ b →
    (edge a.1 a.2).map '' Icc (0 : ℝ) 1 ∩ (edge b.1 b.2).map '' Icc (0 : ℝ) 1 ⊆
      {(edge a.1 a.2).map 0, (edge a.1 a.2).map 1} ∩
        {(edge b.1 b.2).map 0, (edge b.1 b.2).map 1}
  aof : ∀ i, StrictMono (cut i) ∧ cut i 0 = 0 ∧
    cut i (Fin.last (dv4 i)) = 1
  r3S : ∀ i k t, (edge i k).map t =
    (chartAt (Qb ℝ (Fin 2)) (i.1 : M)).symm
      (bxc (chartAt (Qb ℝ (Fin 2)) (i.1 : M) i.1)
        (radius i.1) ((i.2 : ℝ) * Real.pi)
        (cut i k.castSucc + t * (cut i k.succ - cut i k.castSucc)))
  cGI : (⋃ a : Σ i, Fin (dv4 i),
    (edge a.1 a.2).map '' Icc (0 : ℝ) 1) = acU centers radius
  dsM :
    Finite (ConnectedComponents ((acU centers radius)ᶜ : Set M))
  regions : Finset M
  nwZ : ∀ x ∈ regions, x ∉ acU centers radius
  i8J : ∀ x ∈ regions, ∀ y ∈ regions,
    connectedComponentIn (acU centers radius)ᶜ x =
      connectedComponentIn (acU centers radius)ᶜ y → x = y
  hoF :
    (⋃ x ∈ regions, closure (connectedComponentIn
      (acU centers radius)ᶜ x)) = univ
  kAb : ∀ x ∉ acU centers radius,
    ∃ y : regions, connectedComponentIn (acU centers radius)ᶜ x =
      connectedComponentIn (acU centers radius)ᶜ y
  nwY : ∀ x ∉ acU centers radius, ∃ p ∈ centers,
    connectedComponentIn (acU centers radius)ᶜ x ⊆
      (chartAt (Qb ℝ (Fin 2)) p).symm ''
        ball (chartAt (Qb ℝ (Fin 2)) p p) (radius p) ∧
    closure (connectedComponentIn (acU centers radius)ᶜ x) ⊆
      (chartAt (Qb ℝ (Fin 2)) p).symm ''
        closedBall (chartAt (Qb ℝ (Fin 2)) p p) (radius p) ∧
    Qg (closure (connectedComponentIn (acU centers radius)ᶜ x)) ∧
    closure (connectedComponentIn (acU centers radius)ᶜ x) ⊆
      (chartAt (Qb ℝ (Fin 2)) p).source
  adNA : ∀ x ∉ acU centers radius,
    ∃ (a : Σ i, Fin (dv4 i)) (t : ℝ), t ∈ Ioo (0 : ℝ) 1 ∧
      (edge a.1 a.2).map t ∈
        frontier (connectedComponentIn (acU centers radius)ᶜ x) ∧
      ∀ b : Σ i, Fin (dv4 i),
        (edge a.1 a.2).map t ≠ (edge b.1 b.2).map 0 ∧
          (edge a.1 a.2).map t ≠ (edge b.1 b.2).map 1
  biG : (Σ i, Fin (dv4 i)) → regions
  biH : (Σ i, Fin (dv4 i)) → regions
  eJU : ∀ a, biG a ≠ biH a
  fF8 : ∀ a, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : regions,
    (edge a.1 a.2).map t ∈
      frontier (connectedComponentIn (acU centers radius)ᶜ x) ↔
        x = biG a ∨ x = biH a
  adNB : ∀ a (x : regions),
    (edge a.1 a.2).map '' Icc (0 : ℝ) 1 ⊆
      frontier (connectedComponentIn (acU centers radius)ᶜ x) ↔
        x = biG a ∨ x = biH a
  adNC : ∀ x : M,
    frontier (connectedComponentIn (acU centers radius)ᶜ x) =
      ⋃ a : {a : Σ i, Fin (dv4 i) |
        (edge a.1 a.2).map '' Icc (0 : ℝ) 1 ⊆
          frontier (connectedComponentIn (acU centers radius)ᶜ x)},
        (edge a.val.1 a.val.2).map '' Icc (0 : ℝ) 1
  nxD : ∀ x : regions,
    frontier (connectedComponentIn (acU centers radius)ᶜ x) =
      ⋃ a : {a : Σ i, Fin (dv4 i) | x = biG a ∨ x = biH a},
        (edge a.val.1 a.val.2).map '' Icc (0 : ℝ) 1
theorem adJl [CompactSpace M] :
    Nonempty (afO (M := M)) := by
  classical
  obtain ⟨s, r, hpos, htarget, hcover, hfinite, a4A, l7⟩ :=
    adLh (M := M)
  obtain ⟨n, c, edge, hn, hinj, fq, nZ, ahw, hmaps⟩ :=
    adKy
      s r hpos htarget hfinite
  have adND :=
    r2x s r hpos htarget hcover a4A l7
  obtain ⟨regions, adNE, nxE, r3T⟩ :=
    adNg
      s r hpos htarget hcover a4A l7
  have aMn := fun (x : M) (hx : x ∉ acU s r) =>
    r2f s r hpos htarget hcover x hx
  have g2B : (⋃ p : Σ i, Fin (n i),
      (edge p.1 p.2).map '' Icc (0 : ℝ) 1) = acU s r := by
    ext z
    simp only [acU, mem_iUnion]
    constructor
    · rintro ⟨⟨⟨x, i⟩, k⟩, hz⟩
      refine ⟨x, x.property, ?_⟩
      rw [← fq x]
      exact mem_iUnion₂.mpr ⟨i, k, hz⟩
    · rintro ⟨x, hx, hz⟩
      rw [← fq ⟨x, hx⟩] at hz
      obtain ⟨i, k, hz⟩ := mem_iUnion₂.mp hz
      exact ⟨⟨(⟨x, hx⟩, i), k⟩, hz⟩
  have adNF := fun (x : M) (hx : x ∉ acU s r) =>
    adNG s r hpos htarget hcover
      (fun p : Σ i, Fin (n i) => (edge p.1 p.2).map) g2B x hx
  have hpair (a : Σ i, Fin (n i)) :
      ∃ u v : M, u ∉ acU s r ∧ v ∉ acU s r ∧
        connectedComponentIn (acU s r)ᶜ u ≠
          connectedComponentIn (acU s r)ᶜ v ∧
        ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : M,
          (edge a.1 a.2).map t ∈
              frontier (connectedComponentIn (acU s r)ᶜ x) ↔
            connectedComponentIn (acU s r)ᶜ x =
                connectedComponentIn (acU s r)ᶜ u ∨
              connectedComponentIn (acU s r)ᶜ x =
                connectedComponentIn (acU s r)ᶜ v := by
    let p : s := a.1.1
    have afW : frontier ((chartAt (Qb ℝ (Fin 2)) (p : M)).symm ''
        Metric.closedBall (chartAt (Qb ℝ (Fin 2)) (p : M) p) (r p)) =
        ar0 (p : M) (r p) := by
      rw [i8A (p : M) (isCompact_closedBall _ _) (htarget p p.property),
        frontier_closedBall _ (hpos p p.property).ne']
      rfl
    have u6 : (edge a.1 a.2).map '' Icc (0 : ℝ) 1 ⊆ ar0 (p : M) (r p) := by
      rw [← afW, ← fq p]
      exact fun z hz => mem_iUnion₂.mpr ⟨a.1.2, a.2, hz⟩
    have agL : ar0 (p : M) (r p) ⊆ acU s r := by
      rw [← afW]
      exact fun z hz => mem_iUnion₂.mpr ⟨p, p.property, hz⟩
    have h := adNH
      (fun b : Σ i, Fin (n i) => edge b.1 b.2) a (p : M) (p : M)
      (hinj a.1 a.2)
      (u6.trans (eFC (p : M) (htarget p p.property)))
      (fun b hba z hz => (nZ a b hba.symm hz).1) (hpos p p.property)
      (htarget p p.property) u6 (by rw [g2B]; exact agL)
    simpa only [g2B] using h
  choose kAc kAd hleft hright aDj a2U using hpair
  have : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (Qb ℝ (Fin 2)) M
  have fDP (x : ((acU s r)ᶜ : Set M)) :
      ∃ y : regions, connectedComponentIn (acU s r)ᶜ x =
        connectedComponentIn (acU s r)ᶜ y := by
    obtain ⟨y, hy, hxy⟩ := Poincare.Topology.adNI
      (d4p s r).isOpen_compl regions r3T x.property
    exact ⟨⟨y, hy⟩, hxy⟩
  choose eZt i8K using fDP
  let biG (a : Σ i, Fin (n i)) := eZt ⟨kAc a, hleft a⟩
  let biH (a : Σ i, Fin (n i)) := eZt ⟨kAd a, hright a⟩
  have eJU (a : Σ i, Fin (n i)) : biG a ≠ biH a := by
    intro h
    apply aDj a
    exact (i8K ⟨kAc a, hleft a⟩).trans
      ((congrArg (fun y : regions => connectedComponentIn (acU s r)ᶜ y) h).trans
        (i8K ⟨kAd a, hright a⟩).symm)
  have nxF (a : Σ i, Fin (n i)) (x : M) :
      (edge a.1 a.2).map '' Icc (0 : ℝ) 1 ⊆
          frontier (connectedComponentIn (acU s r)ᶜ x) ↔
        connectedComponentIn (acU s r)ᶜ x =
            connectedComponentIn (acU s r)ᶜ (kAc a) ∨
          connectedComponentIn (acU s r)ᶜ x =
            connectedComponentIn (acU s r)ᶜ (kAd a) := by
    rw [(edge a.1 a.2).r2m isClosed_frontier]
    constructor
    · intro h
      exact (a2U a (1 / 2) (by norm_num) x).mp (h ⟨1 / 2, by norm_num, rfl⟩)
    · rintro h z ⟨t, ht, rfl⟩
      exact (a2U a t ht x).mpr h
  have kAe (a : Σ i, Fin (n i)) (x : regions) :
      (edge a.1 a.2).map '' Icc (0 : ℝ) 1 ⊆
          frontier (connectedComponentIn (acU s r)ᶜ x) ↔
        x = biG a ∨ x = biH a := by
    rw [nxF a x, i8K ⟨kAc a, hleft a⟩,
      i8K ⟨kAd a, hright a⟩]
    constructor
    · rintro (h | h)
      · exact Or.inl (Subtype.ext (nxE x x.property (biG a)
          (biG a).property h))
      · exact Or.inr (Subtype.ext (nxE x x.property (biH a)
          (biH a).property h))
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
  have r3U (x : M) :
      frontier (connectedComponentIn (acU s r)ᶜ x) =
        ⋃ a : {a : Σ i, Fin (n i) | (edge a.1 a.2).map '' Icc (0 : ℝ) 1 ⊆
          frontier (connectedComponentIn (acU s r)ᶜ x)},
          (edge a.val.1 a.val.2).map '' Icc (0 : ℝ) 1 := by
    have h := adNv
      (fun a : Σ i, Fin (n i) => edge a.1 a.2) (fun a => hinj a.1 a.2) x
      (fun a t ht hp => by
        rw [g2B] at hp ⊢
        exact (nxF a x).mpr ((a2U a t ht x).mp hp))
    have adNJ := congrArg (fun K : Set M =>
      frontier (connectedComponentIn Kᶜ x) =
        ⋃ a : {a : Σ i, Fin (n i) | (edge a.1 a.2).map '' Icc (0 : ℝ) 1 ⊆
          frontier (connectedComponentIn Kᶜ x)},
          (edge a.val.1 a.val.2).map '' Icc (0 : ℝ) 1) g2B
    exact adNJ ▸ h
  have adNK (x : regions) :
      frontier (connectedComponentIn (acU s r)ᶜ x) =
        ⋃ a : {a : Σ i, Fin (n i) | x = biG a ∨ x = biH a},
          (edge a.val.1 a.val.2).map '' Icc (0 : ℝ) 1 := by
    rw [r3U x]
    ext z
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, hz⟩
      exact mem_iUnion.mpr ⟨⟨a.val, (kAe a.val x).mp a.property⟩, hz⟩
    · rintro ⟨_, ⟨a, rfl⟩, hz⟩
      exact mem_iUnion.mpr ⟨⟨a.val, (kAe a.val x).mpr a.property⟩, hz⟩
  refine ⟨{
    centers := s
    radius := r
    radius_pos := hpos
    closedBall_subset_target := htarget
    cMr := hcover
    adNx := hfinite
    r3Q := a4A
    r3R := l7
    dv4 := n
    cut := c
    edge := edge
    adNy := hn
    bzX := hinj
    adNz := fq
    fbo := nZ
    aof := ahw
    r3S := hmaps
    cGI := g2B
    dsM := adND
    regions := regions
    nwZ := adNE
    i8J := nxE
    hoF := r3T
    kAb := fun x hx => ⟨eZt ⟨x, hx⟩, i8K ⟨x, hx⟩⟩
    nwY := aMn
    adNA := adNF
    biG := biG
    biH := biH
    eJU := eJU
    fF8 := ?_
    adNB := kAe
    adNC := r3U
    nxD := adNK }⟩
  intro a t ht x
  rw [← kAe a x, nxF a x]
  exact a2U a t ht x
end PoincareMT.Topology.Surface
end
