/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import PoincareCore.Part277
import PoincareCore.Part278
import PoincareCore.Part279
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ContMDiffOn
local notation:max "Qd" => TangentSpace
local notation:max "Qe" => ChartedSpace
local notation:max "Qf" => IsManifold
local notation:max "Qg" => OpenPartialHomeomorph
local notation:max "Qh" => NormedAddCommGroup
local notation:max "Qi" => ContDiffOn
local notation:max "Qj" => ContMDiff
local notation:max "Qk" => MeasurableSpace
local notation:max "Ql" => NormedSpace
local notation:max "Qm" => IsCompact
local notation:max "Qn" => ConnectedSpace
local notation:max "Qo" => ContDiffAt
local notation:max "Qp" => ContinuousOn
local notation:max "Qq" => BorelSpace
local notation:max "Qr" => ContinuousAt
local notation:max "Qs" => AffineBasis
local notation:max "Qt" => IntervalIntegrable
local notation:max "Qu" => IsContinuousRiemannianBundle
local notation:max "Qv" => Continuous
local notation:max "Qw" => DifferentiableAt
local notation:max "Qx" => HasDerivAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aaz
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qk M] [Qq M]
  [T3Space M] {g : RiemannianMetric 3 M} {epsilon : ℝ}
open Classical in
theorem va5
    (C : aaz g epsilon)
    (hsep : ∀ i ∈ C.shape.active, (C.b9 i).IsSeparating)
    (e : ℤ → OpenPartialHomeomorph e8 M)
    (A : ℤ → Diffeomorph (𝓡 2) (𝓡 2)
      aZ aZ ∞)
    (D : ℤ → Diffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ))
      ((𝓡 2).prod 𝓘(ℝ, ℝ)) e8 e8 ∞)
    (he : ∀ i ∈ C.shape.active,
      (e i).source = univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹ ∧
      (e i).target = (C.b9 i).carrier ∧
      (∀ z ∈ univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹,
        ((C.b9 i).dD (e i z)).2 = z.2))
    (fO : ∀ i : ℤ, ∀ z : e8, (D i z).1 = A i z.1)
    (j8 : ∀ i ∈ C.shape.active, i + 1 ∈ C.shape.active →
      ∀ q : aZ,
        D i (q, 23 * epsilon⁻¹ / 32) ∈
          univ ×ˢ Ioo (-epsilon⁻¹) (epsilon⁻¹ / 2) ∧
        D i (q, 23 * epsilon⁻¹ / 32) =
          (e (i + 1)).symm (e i (q, 23 * epsilon⁻¹ / 32)) ∧
        e (i + 1) (D i (q, 23 * epsilon⁻¹ / 32)) =
          e i (q, 23 * epsilon⁻¹ / 32)) :
    let L := epsilon⁻¹
    let a := 23 * L / 32
    let b := 25 * L / 32
    let q0 : ℤ → aZ := fun i =>
      ((C.b9 i).dD (C.b9 i).center).1
    let S : ℤ → ℝ → Set M := fun i t =>
      range (fun q : aZ => (C.b9 i).cO (q, t))
    let bkH : ℤ → ℝ → Set M := fun i t =>
      connectedComponentIn (S i t)ᶜ
        ((C.b9 i).cO (q0 i, (t - L) / 2))
    let bmJ : ℤ → ℝ → Set M := fun i t =>
      connectedComponentIn (S i t)ᶜ
        ((C.b9 i).cO (q0 i, (t + L) / 2))
    let W : ℤ → Set M := fun i => if i ∈ C.shape.active then
      ((C.b9 i).carrier ∩
        (if i - 1 ∈ C.shape.active then bmJ (i - 1) a else univ)) ∩
        (if i + 1 ∈ C.shape.active then bkH i b else univ) else ∅
    let f : ℤ → aZ → ℝ := fun i q =>
      (D (i - 1) ((A (i - 1)).symm q, a)).2
    let lo : ℤ → aZ → ℝ := fun i q =>
      if i - 1 ∈ C.shape.active then f i q else -L
    let hi : ℤ → ℝ := fun i => if i + 1 ∈ C.shape.active then b else L
    let Q : ℤ → Set e8 := fun i =>
      {z | lo i z.1 < z.2 ∧ z.2 < hi i}
    (∀ i : ℤ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (f i)) ∧
    (∀ i ∈ C.shape.active, i - 1 ∈ C.shape.active →
      (∀ q : aZ, f i q ∈ Ioo (-L) (L / 2)) ∧
      S (i - 1) a = range (fun q : aZ => e i (q, f i q))) ∧
    (∀ i ∈ C.shape.active,
      (e i).symm '' W i = Q i ∧
      (e i).source ∩ (e i) ⁻¹' W i = Q i ∧
      Q i ⊆ (e i).source ∧
      (∀ q : aZ, lo i q < 3 * L / 4 ∧ 3 * L / 4 < hi i) ∧
      (∀ q : aZ, e i (q, 3 * L / 4) ∈ W i)) := by
  classical
  let L : ℝ := epsilon⁻¹
  let a : ℝ := 23 * L / 32
  let b : ℝ := 25 * L / 32
  let q0 : ℤ → aZ := fun i =>
    ((C.b9 i).dD (C.b9 i).center).1
  let S : ℤ → ℝ → Set M := fun i t =>
    range (fun q : aZ => (C.b9 i).cO (q, t))
  let bkH : ℤ → ℝ → Set M := fun i t =>
    connectedComponentIn (S i t)ᶜ
      ((C.b9 i).cO (q0 i, (t - L) / 2))
  let bmJ : ℤ → ℝ → Set M := fun i t =>
    connectedComponentIn (S i t)ᶜ
      ((C.b9 i).cO (q0 i, (t + L) / 2))
  let W : ℤ → Set M := fun i => if i ∈ C.shape.active then
    ((C.b9 i).carrier ∩
      (if i - 1 ∈ C.shape.active then bmJ (i - 1) a else univ)) ∩
      (if i + 1 ∈ C.shape.active then bkH i b else univ) else ∅
  let f : ℤ → aZ → ℝ := fun i q =>
    (D (i - 1) ((A (i - 1)).symm q, a)).2
  let lo : ℤ → aZ → ℝ := fun i q =>
    if i - 1 ∈ C.shape.active then f i q else -L
  let hi : ℤ → ℝ := fun i => if i + 1 ∈ C.shape.active then b else L
  let Q : ℤ → Set e8 := fun i =>
    {z | lo i z.1 < z.2 ∧ z.2 < hi i}
  change (∀ i : ℤ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (f i)) ∧
    (∀ i ∈ C.shape.active, i - 1 ∈ C.shape.active →
      (∀ q : aZ, f i q ∈ Ioo (-L) (L / 2)) ∧
      S (i - 1) a = range (fun q : aZ => e i (q, f i q))) ∧
    (∀ i ∈ C.shape.active,
      (e i).symm '' W i = Q i ∧
      (e i).source ∩ (e i) ⁻¹' W i = Q i ∧
      Q i ⊆ (e i).source ∧
      (∀ q : aZ, lo i q < 3 * L / 4 ∧ 3 * L / 4 < hi i) ∧
      (∀ q : aZ, e i (q, 3 * L / 4) ∈ W i))
  obtain ⟨i0, hi0⟩ := C.aBj
  have aqp : 0 < epsilon := C.aaX i0 hi0 ▸ (C.b9 i0).epsilon_pos
  have hL : 0 < L := inv_pos.mpr aqp
  have ha : a ∈ Ioo (-L) L := by
    dsimp only [a]
    constructor <;> linarith
  have iem : a ∈ Ioo (L / 2) L := by
    dsimp only [a]
    constructor <;> linarith
  have hb : b ∈ Ioo (-L) L := by
    dsimp only [b]
    constructor <;> linarith
  have agh (i : ℤ) (hci : i ∈ C.shape.active) :
      (C.b9 i).acG = univ ×ˢ Ioo (-L) L := by
    simp only [d9.acG, C.aaX i hci, L]
  have hes (i : ℤ) (hci : i ∈ C.shape.active) :
      (e i).source = (C.b9 i).acG :=
    (he i hci).1.trans (agh i hci).symm
  have a5D (i : ℤ) (hci : i ∈ C.shape.active) (z : e8)
      (hz : z ∈ (e i).source) :
      ((C.b9 i).dD (e i z)).2 = z.2 :=
    (he i hci).2.2 z ((he i hci).1 ▸ hz)
  have b52 (i : ℤ) (hci : i ∈ C.shape.active) (z : e8)
      (hz : z ∈ (e i).source) : e i z ∈ (C.b9 i).carrier :=
    (he i hci).2.1 ▸ (e i).map_source hz
  have hf (i : ℤ) : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (f i) :=
    contMDiff_snd.comp ((D (i - 1)).contMDiff.comp
      ((A (i - 1)).symm.contMDiff.prodMk contMDiff_const))
  have fN6 (i : ℤ) (hci : i ∈ C.shape.active)
      (aeH : i - 1 ∈ C.shape.active) (q : aZ) :
      D (i - 1) (q, a) ∈ univ ×ˢ Ioo (-L) (L / 2) ∧
      D (i - 1) (q, a) = (e i).symm (e (i - 1) (q, a)) ∧
      e i (D (i - 1) (q, a)) = e (i - 1) (q, a) := by
    simpa only [sub_add_cancel] using
      j8 (i - 1) aeH (by simpa only [sub_add_cancel] using hci) q
  have sO (i : ℤ) (hci : i ∈ C.shape.active) :
      S i a = range (fun q : aZ => e i (q, a)) := by
    have han : a ∈ Ioo (-(C.b9 i).epsilon⁻¹) (C.b9 i).epsilon⁻¹ := by
      simpa only [C.aaX i hci] using ha
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      let x := (C.b9 i).cO (q, a)
      have hx : x ∈ (C.b9 i).carrier :=
        (C.b9 i).acj ⟨mem_univ _, han⟩
      have hxt : x ∈ (e i).target := (he i hci).2.1.symm ▸ hx
      have hinv : (e i).symm x ∈ (e i).source := (e i).map_target hxt
      have hh := a5D i hci ((e i).symm x) hinv
      rw [(e i).right_inv hxt] at hh
      have hh0 : ((C.b9 i).dD x).2 = a :=
        congrArg Prod.snd ((C.b9 i).aon (q, a) han)
      have hv : ((e i).symm x).2 = a := hh.symm.trans hh0
      refine ⟨((e i).symm x).1, ?_⟩
      change e i (((e i).symm x).1, a) = x
      rw [show (((e i).symm x).1, a) = (e i).symm x from Prod.ext rfl hv.symm]
      exact (e i).right_inv hxt
    · rintro ⟨q, rfl⟩
      have hz : (q, a) ∈ (e i).source :=
        (he i hci).1.symm ▸ ⟨mem_univ _, ha⟩
      have hx := b52 i hci (q, a) hz
      have hh := a5D i hci (q, a) hz
      refine ⟨((C.b9 i).dD (e i (q, a))).1, ?_⟩
      change (C.b9 i).cO
        (((C.b9 i).dD (e i (q, a))).1, a) = e i (q, a)
      rw [show (((C.b9 i).dD (e i (q, a))).1, a) =
        (C.b9 i).dD (e i (q, a)) from Prod.ext rfl hh.symm]
      exact (C.b9 i).an7 hx
  have r7 (i : ℤ) (hci : i ∈ C.shape.active)
      (aeH : i - 1 ∈ C.shape.active) :
      (∀ q : aZ, f i q ∈ Ioo (-L) (L / 2)) ∧
      S (i - 1) a = range (fun q : aZ => e i (q, f i q)) := by
    refine ⟨fun q => (fN6 i hci aeH ((A (i - 1)).symm q)).1.2, ?_⟩
    rw [sO (i - 1) aeH]
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      refine ⟨A (i - 1) q, ?_⟩
      have hp : D (i - 1) (q, a) =
          (A (i - 1) q, f i (A (i - 1) q)) := by
        apply Prod.ext
        · exact fO (i - 1) (q, a)
        · simp only [f, Diffeomorph.symm_apply_apply]
      change e i (A (i - 1) q, f i (A (i - 1) q)) = e (i - 1) (q, a)
      rw [← hp]
      exact (fN6 i hci aeH q).2.2
    · rintro ⟨q, rfl⟩
      refine ⟨(A (i - 1)).symm q, ?_⟩
      have hp : D (i - 1) ((A (i - 1)).symm q, a) = (q, f i q) := by
        apply Prod.ext
        · rw [fO, Diffeomorph.apply_symm_apply]
        · rfl
      have hv := (fN6 i hci aeH ((A (i - 1)).symm q)).2.2
      rw [hp] at hv
      exact hv.symm
  have mo (i : ℤ) (hci : i ∈ C.shape.active)
      (aeH : i - 1 ∈ C.shape.active) (x : M) (hx : x ∈ (C.b9 i).carrier) :
      x ∈ bmJ (i - 1) a ↔ f i ((e i).symm x).1 < ((e i).symm x).2 := by
    have hn : i - 1 + 1 ∈ C.shape.active := by
      simpa only [sub_add_cancel] using hci
    have aiw : (C.b9 (i - 1)).region ((C.b9 (i - 1)).epsilon⁻¹ / 2)
        (C.b9 (i - 1)).epsilon⁻¹ ⊆ (C.b9 i).carrier := by
      simpa only [sub_add_cancel, C.aaX (i - 1) aeH] using
        (C.aBY (i - 1) aeH hn).1
    have adq : (C.b9 (i - 1)).carrier ∩ (C.b9 i).carrier ⊆
        (C.b9 (i - 1)).region (-(C.b9 (i - 1)).epsilon⁻¹ / 2)
          (C.b9 (i - 1)).epsilon⁻¹ ∩
        (C.b9 i).region (-(C.b9 i).epsilon⁻¹) ((C.b9 i).epsilon⁻¹ / 2) := by
      simpa only [sub_add_cancel, C.aaX (i - 1) aeH, C.aaX i hci] using
        C.aGi (i - 1) aeH hn
    have ju : ∀ z ∈ (C.b9 i).acG,
        ((C.b9 i).dD (e i z)).2 = z.2 := by
      intro z hz
      exact a5D i hci z ((hes i hci).symm ▸ hz)
    have hta : a ∈ Ioo ((C.b9 (i - 1)).epsilon⁻¹ / 2)
        (C.b9 (i - 1)).epsilon⁻¹ := by
      simpa only [C.aaX (i - 1) aeH] using iem
    have avs (q : aZ) :
        f i q ∈ Ioo (-(C.b9 i).epsilon⁻¹) (C.b9 i).epsilon⁻¹ := by
      rw [C.aaX i hci]
      have hq := (r7 i hci aeH).1 q
      exact ⟨hq.1, by change f i q < L; linarith [hq.2]⟩
    obtain ⟨_, ao6⟩ :=
      (C.b9 (i - 1)).oQz (C.b9 i)
        (hsep (i - 1) aeH) aiw adq (e i) (hes i hci)
        (he i hci).2.1 ju hta (f i) (hf i).continuous avs
        (r7 i hci aeH).2
    simpa only [bmJ, S, q0, L, C.aaX (i - 1) aeH] using (ao6 x hx).2
  obtain ⟨H, _, hH, _, _, lmC, _⟩ := C.fgI hsep
  have abH (i : ℤ) (hci : i ∈ C.shape.active)
      (x : M) (hx : x ∈ (C.b9 i).carrier) :
      x ∈ bkH i b ↔ ((C.b9 i).dD x).2 < b := by
    have kH : bkH i b =
        connectedComponent (C.b9 i).center ∩ (H i) ⁻¹' Iio b :=
      (lmC i hci b hb).1
    rw [kH]
    change (x ∈ connectedComponent (C.b9 i).center ∧ H i x < b) ↔
      ((C.b9 i).dD x).2 < b
    rw [(hH i hci).2.1 x hx]
    exact and_iff_right ((C.b9 i).a86 hx)
  have b1h (i : ℤ) (hci : i ∈ C.shape.active) : Q i ⊆ (e i).source := by
    intro z hz
    change lo i z.1 < z.2 ∧ z.2 < hi i at hz
    have nW : -L < z.2 := by
      by_cases aeH : i - 1 ∈ C.shape.active
      · have hfz := (r7 i hci aeH).1 z.1
        have hlt : f i z.1 < z.2 := by simpa only [lo, if_pos aeH] using hz.1
        exact hfz.1.trans hlt
      · simpa only [lo, if_neg aeH] using hz.1
    have apz : z.2 < L := by
      by_cases hnext : i + 1 ∈ C.shape.active
      · have hlt : z.2 < b := by simpa only [hi, if_pos hnext] using hz.2
        exact hlt.trans hb.2
      · simpa only [hi, if_neg hnext] using hz.2
    exact (he i hci).1.symm ▸ ⟨mem_univ _, nW, apz⟩
  have hmem (i : ℤ) (hci : i ∈ C.shape.active)
      (z : e8) (hz : z ∈ (e i).source) :
      e i z ∈ W i ↔ z ∈ Q i := by
    have hx := b52 i hci z hz
    have aa9 : z.2 ∈ Ioo (-L) L := ((he i hci).1 ▸ hz).2
    have fgJ :
        e i z ∈ (if i - 1 ∈ C.shape.active then bmJ (i - 1) a else univ) ↔
          lo i z.1 < z.2 := by
      by_cases aeH : i - 1 ∈ C.shape.active
      · have hs := mo i hci aeH (e i z) hx
        simpa only [if_pos aeH, lo, (e i).left_inv hz] using hs
      · simpa only [if_neg aeH, lo, mem_univ, true_iff] using aa9.1
    have dRl :
        e i z ∈ (if i + 1 ∈ C.shape.active then bkH i b else univ) ↔
          z.2 < hi i := by
      by_cases hnext : i + 1 ∈ C.shape.active
      · have hs := abH i hci (e i z) hx
        simpa only [if_pos hnext, hi, a5D i hci z hz] using hs
      · simpa only [if_neg hnext, hi, mem_univ, true_iff] using aa9.2
    simpa only [W, if_pos hci, mem_inter_iff, hx, true_and, Q, mem_ofPred_eq] using
      and_congr fgJ dRl
  have fgK (i : ℤ) (hci : i ∈ C.shape.active) : W i ⊆ (C.b9 i).carrier := by
    intro x hx
    have hx' :
        (x ∈ (C.b9 i).carrier ∧
          x ∈ (if i - 1 ∈ C.shape.active then bmJ (i - 1) a else univ)) ∧
          x ∈ (if i + 1 ∈ C.shape.active then bkH i b else univ) := by
      simpa only [W, if_pos hci, mem_inter_iff] using hx
    exact hx'.1.1
  have hmid (i : ℤ) (hci : i ∈ C.shape.active) (q : aZ) :
      lo i q < 3 * L / 4 ∧ 3 * L / 4 < hi i := by
    constructor
    · by_cases aeH : i - 1 ∈ C.shape.active
      · have hq := ((r7 i hci aeH).1 q).2
        simp only [lo, if_pos aeH]
        linarith
      · simp only [lo, if_neg aeH]
        linarith
    · by_cases hnext : i + 1 ∈ C.shape.active
      · simp only [hi, if_pos hnext, b]
        linarith
      · simp only [hi, if_neg hnext]
        linarith
  refine ⟨hf, r7, ?_⟩
  intro i hci
  refine ⟨?_, ?_, b1h i hci, hmid i hci, ?_⟩
  · ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxt : x ∈ (e i).target := (he i hci).2.1.symm ▸ fgK i hci hx
      have hz := (e i).map_target hxt
      apply (hmem i hci ((e i).symm x) hz).mp
      simpa only [(e i).right_inv hxt] using hx
    · intro hz
      have hs := b1h i hci hz
      exact ⟨e i z, (hmem i hci z hs).mpr hz, (e i).left_inv hs⟩
  · ext z
    constructor
    · rintro ⟨hz, hw⟩
      exact (hmem i hci z hz).mp hw
    · intro hz
      have hs := b1h i hci hz
      exact ⟨hs, (hmem i hci z hs).mpr hz⟩
  · intro q
    have hq : (q, 3 * L / 4) ∈ Q i := hmid i hci q
    exact (hmem i hci (q, 3 * L / 4) (b1h i hci hq)).mpr hq
end PoincareMT.aaz
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff Bundle NNReal ENNReal
universe u v
namespace PoincareMT.nF
variable {n : ℕ} {M : Type u} {N : Type v}
  [Qb M] [Qk M] [Qq M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Qb N] [Qk N] [Qq N] [T3Space N]
  [Qe (Qa ℝ (Fin n)) N] [Qf (𝓡 n) ∞ N]
theorem u8Q
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (f : M → N) (C : ℝ≥0)
    (hdist : ∀ x y, h.edist (f x) (f y) ≤ (C : ℝ≥0∞) * g.edist x y)
    (A : Set M) :
    h.e6 (f '' A) ≤ (C : ℝ≥0∞) ^ n * g.e6 A := by
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : N → Type _) :=
    ⟨h.toRiemannianMetric⟩
  let : Qu (Qa ℝ (Fin n))
      (Qd (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : Qu (Qa ℝ (Fin n))
      (Qd (𝓡 n) : N → Type _) :=
    ⟨⟨h.inner, h.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : EMetricSpace N := EMetricSpace.ofRiemannianMetric (𝓡 n) N
  have zO : LipschitzWith C f := by
    intro x y
    change h.edist (f x) (f y) ≤ (C : ℝ≥0∞) * g.edist x y
    exact hdist x y
  have aE4 := zO.hausdorffMeasure_image_le (Nat.cast_nonneg n) A
  rw [ENNReal.rpow_natCast] at aE4
  rw [gyw, gyw]
  change (aO1 n • Measure.hausdorffMeasure (n : ℝ)) (f '' A) ≤
    (C : ℝ≥0∞) ^ n *
      (aO1 n • Measure.hausdorffMeasure (n : ℝ)) A
  simp only [Measure.smul_apply, smul_eq_mul]
  calc
    _ ≤ aO1 n *
        ((C : ℝ≥0∞) ^ n * Measure.hausdorffMeasure (n : ℝ) A) :=
      mul_le_mul_right aE4 _
    _ = _ := by ac_rfl
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Function Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
theorem u7C
    (F : uO.{u}) (P : kD.{u})
    {epsilon C t : ℝ} (htF : t ∈ F.interval) (x : (F.slice t).carrier)
    (hdense : c0I F epsilon C t x)
    (γ : ℝ → (F.slice t).carrier) (hγ : Qj 𝓘(ℝ) (𝓡 3) 1 γ)
    {idF idG L : ℝ}
    (hstart : F.scalar ⟨t, γ 0⟩ < idF)
    (j6 : idG < F.scalar ⟨t, γ 1⟩)
    (uj : (F.metric t).pathELength γ 0 1 < ENNReal.ofReal L) :
    ∃ s, s ∈ F.interval ∧ ∃ η : ℝ → (F.slice s).carrier,
      Qc 𝓘(ℝ) (𝓡 3) 1 η (Icc 0 1) ∧
      F.scalar ⟨s, η 0⟩ < idF ∧ idG < F.scalar ⟨s, η 1⟩ ∧
      (F.metric s).pathELength η 0 1 < ENNReal.ofReal L ∧
      cIf F epsilon C (4 * F.scalar ⟨t, x⟩) s := by
  obtain ⟨δ, hδ, Γ, hΓ, hΓt, hscalar, hlen⟩ :=
    vfS F P t htF γ hγ
  let J := F.interval ∩ Ioo (t - δ) (t + δ)
  have htJ : t ∈ J := ⟨htF, by constructor <;> linarith⟩
  let tJ : J := ⟨t, htJ⟩
  have h0 : Qv (fun s : J => F.scalar ⟨s.val, Γ s 0⟩) :=
    hscalar.comp (f := fun s : J => (s, (0 : unitInterval)))
      (continuous_id.prodMk continuous_const)
  have h1 : Qv (fun s : J => F.scalar ⟨s.val, Γ s 1⟩) :=
    hscalar.comp (f := fun s : J => (s, (1 : unitInterval)))
      (continuous_id.prodMk continuous_const)
  have ht0 : F.scalar ⟨tJ.val, Γ tJ 0⟩ < idF := by
    simpa only [tJ, hΓt htJ 0 ⟨le_rfl, zero_le_one⟩] using hstart
  have ht1 : idG < F.scalar ⟨tJ.val, Γ tJ 1⟩ := by
    simpa only [tJ, hΓt htJ 1 ⟨zero_le_one, le_rfl⟩] using j6
  have loO : (F.metric tJ.val).pathELength (Γ tJ) 0 1 < ENNReal.ofReal L := by
    have heq : (F.metric t).pathELength (Γ tJ) 0 1 =
        (F.metric t).pathELength γ 0 1 := by
      let : Bundle.RiemannianBundle (Qd (𝓡 3) : (F.slice t).carrier → Type _) :=
        ⟨(F.metric t).toRiemannianMetric⟩
      exact Manifold.pathELength_congr (hΓt htJ)
    exact heq.trans_lt uj
  have ae3 : ∀ᶠ s : J in 𝓝 tJ,
      F.scalar ⟨s.val, Γ s 0⟩ < idF ∧ idG < F.scalar ⟨s.val, Γ s 1⟩ ∧
      (F.metric s.val).pathELength (Γ s) 0 1 < ENNReal.ofReal L :=
    (h0.continuousAt.eventually_lt_const ht0).and
      ((h1.continuousAt.eventually_const_lt ht1).and
        (hlen.continuousAt.eventually_lt_const loO))
  obtain ⟨ε, hε, iJ⟩ := Metric.eventually_nhds_iff.mp ae3
  have hmin : 0 < min δ ε := lt_min hδ hε
  obtain ⟨s, hsF, dL9, hst, adX⟩ :=
    hdense t htF le_rfl (t - min δ ε) (by linarith)
  have hsJ : s ∈ J := by
    refine ⟨hsF, ?_, ?_⟩
    · linarith [min_le_left δ ε]
    · linarith
  have hdist : dist (⟨s, hsJ⟩ : J) tJ < ε := by
    change |s - t| < ε
    rw [abs_of_nonpos (sub_nonpos.mpr hst)]
    linarith [min_le_right δ ε]
  obtain ⟨hs0, hs1, eOb⟩ := iJ hdist
  exact ⟨s, hsF, Γ ⟨s, hsJ⟩, hΓ _, hs0, hs1, eOb, adX⟩
end PoincareMT.nF
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
private theorem lsY {X : Type*} [Qb X]
    {U : Set X} (hU : IsOpen U) {γ : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hγ : Qp γ (Icc a b)) (ha : γ a ∉ U) (hb : γ b ∈ U) :
    ∃ t ∈ Icc a b, γ t ∈ frontier U := by
  have hconn : IsPreconnected (γ '' Icc a b) :=
    isPreconnected_Icc.image γ hγ
  by_contra mD
  push Not at mD
  have hsubset : γ '' Icc a b ⊆ U := by
    apply hconn.subset_of_closure_inter_subset hU
      ⟨γ b, ⟨b, right_mem_Icc.mpr hab, rfl⟩, hb⟩
    rintro x ⟨an3, t, ht, rfl⟩
    by_contra hxnot
    exact mD t ht (hU.frontier_eq.symm ▸ And.intro an3 hxnot)
  exact ha (hsubset ⟨a, left_mem_Icc.mpr hab, rfl⟩)
namespace PoincareMT.nJ
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qk M] [Qq M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem vrl (N : nJ g) {q : ℝ}
    (eQf : -N.epsilon⁻¹ < q) (hq : q < 0)
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : Qp γ (Icc a b))
    (ha : γ a ∈ N.j9.lK) (hb : γ b ∈ N.vQ) :
    ∃ v u : ℝ, a ≤ v ∧ v < u ∧ u ≤ b ∧
      γ v ∈ N.j9.lK ∧
      γ u ∈ N.j9.cO '' (univ ×ˢ ({q} : Set ℝ)) ∧
      MapsTo γ (Icc v u)
        (N.j9.cO '' (univ ×ˢ Icc q 0)) := by
  let Wq : Set M := N.vQ ∪ N.j9.region (-N.epsilon⁻¹) q
  let W0 : Set M := N.vQ ∪ N.j9.region (-N.epsilon⁻¹) 0
  have ihD : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have fPp : -N.epsilon⁻¹ < 0 := neg_neg_of_pos ihD
  have ihE : q < N.epsilon⁻¹ := hq.trans ihD
  have hWq : IsOpen Wq := N.ifg eQf ihE
  have hW0 : IsOpen W0 := N.ifg fPp ihD
  have ihF : frontier Wq =
      N.j9.cO '' (univ ×ˢ ({q} : Set ℝ)) :=
    N.jEr eQf ihE
  have boM : frontier W0 = N.j9.lK := by
    rw [N.j9.amF]
    exact N.jEr fPp ihD
  have haN : γ a ∈ N.j9.carrier := N.j9.abQ ha
  have ha0 : (N.j9.dD (γ a)).2 = 0 :=
    (N.j9.bqW haN).mp ha
  have oWY : γ a ∉ Wq := by
    rintro (lP | wD)
    · rw [N.al8] at lP
      exact lP.2 haN
    · have hlt := wD.2.2
      rw [ha0] at hlt
      exact (not_lt_of_ge hq.le) hlt
  obtain ⟨t₀, ht₀, aJg⟩ :=
    lsY hWq hab hγ oWY (Or.inl hb)
  let Kq : Set ℝ := Icc a b ∩ γ ⁻¹' frontier Wq
  have hKq : Qm Kq := isCompact_Icc.of_isClosed_subset
    (hγ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_frontier) inter_subset_left
  obtain ⟨u, hu, vuh⟩ := hKq.exists_isLeast ⟨t₀, ht₀, aJg⟩
  have huq : γ u ∈ N.j9.cO '' (univ ×ˢ ({q} : Set ℝ)) :=
    ihF ▸ hu.2
  obtain ⟨z, hz, hzγ⟩ := huq
  have hzq : z.2 = q := hz.2
  have hzN : z.2 ∈ Ioo (-N.j9.epsilon⁻¹) N.j9.epsilon⁻¹ := by
    rw [N.afa, hzq]
    exact ⟨eQf, ihE⟩
  have huN : γ u ∈ N.j9.carrier :=
    hzγ ▸ N.j9.btu z hzN
  have oWZ : (N.j9.dD (γ u)).2 = q := by
    rw [← hzγ, N.j9.b1l z hzN]
    exact hzq
  have oW0 : γ u ∈ W0 := Or.inr ⟨huN, by rw [oWZ]; exact ⟨eQf, hq⟩⟩
  have vui : γ u ∉ frontier W0 := by
    intro h
    exact (hW0.frontier_eq ▸ h).2 oW0
  let K0 : Set ℝ := Icc a u ∩ γ ⁻¹' frontier W0
  have vuj : Qp γ (Icc a u) :=
    hγ.mono (Icc_subset_Icc le_rfl hu.1.2)
  have hK0 : Qm K0 := isCompact_Icc.of_isClosed_subset
    (vuj.preimage_isClosed_of_isClosed isClosed_Icc isClosed_frontier) inter_subset_left
  obtain ⟨v, hv, vuk⟩ := hK0.exists_isGreatest
    ⟨a, left_mem_Icc.mpr hu.1.1, boM.symm ▸ ha⟩
  have hvu : v < u := lt_of_le_of_ne hv.1.2 (by
    intro heq
    exact vui (heq ▸ hv.2))
  refine ⟨v, u, hv.1.1, hvu, hu.1.2, boM ▸ hv.2,
    ⟨z, hz, hzγ⟩, ?_⟩
  intro t ht
  have htab : t ∈ Icc a b := ⟨hv.1.1.trans ht.1, ht.2.trans hu.1.2⟩
  have lsZ : γ t ∉ Wq := by
    intro oW1
    have htu : t < u := lt_of_le_of_ne ht.2 (by
      intro heq
      exact (hWq.frontier_eq ▸ hu.2).2 (heq ▸ oW1))
    obtain ⟨s, hs, cQN⟩ := lsY hWq htab.1
      (hγ.mono (Icc_subset_Icc le_rfl htab.2)) oWY oW1
    have hus : u ≤ s := vuh ⟨⟨hs.1, hs.2.trans htab.2⟩, cQN⟩
    exact (not_lt_of_ge (hus.trans hs.2)) htu
  have fMf : γ t ∈ closure W0 := by
    by_contra fhJ
    have hvt : v < t := lt_of_le_of_ne ht.1 (by
      intro heq
      exact fhJ (heq ▸ frontier_subset_closure hv.2))
    obtain ⟨s, hs, cQN⟩ := lsY hW0 ht.2
      (hγ.mono (Icc_subset_Icc htab.1 hu.1.2))
      (fun ls0 => fhJ (subset_closure ls0)) oW0
    have hsv : s ≤ v := vuk ⟨⟨htab.1.trans hs.1, hs.2⟩, cQN⟩
    exact (not_lt_of_ge hsv) (hvt.trans_le hs.1)
  have fhX : γ t ∈ N.carrier :=
    (N.gyl fPp ihD).2.2 fMf
  have htN : γ t ∈ N.j9.carrier := by
    by_contra vul
    apply lsZ
    apply Or.inl
    rw [N.al8]
    exact ⟨fhX, vul⟩
  have bya : -N.epsilon⁻¹ < (N.j9.dD (γ t)).2 := by
    simpa only [N.afa] using
      (N.j9.aa3 (γ t) htN).2.1
  have htq : q ≤ (N.j9.dD (γ t)).2 := by
    by_contra h
    exact lsZ (Or.inr ⟨htN, bya, lt_of_not_ge h⟩)
  have aBR : (N.j9.dD (γ t)).2 ≤ 0 := by
    rw [closure_eq_self_union_frontier] at fMf
    rcases fMf with ls0 | dbF
    · rcases ls0 with ls1 | vum
      · exact False.elim (lsZ (Or.inl ls1))
      · exact vum.2.2.le
    · exact ((N.j9.bqW htN).mp (boM ▸ dbF)).le
  exact ⟨N.j9.dD (γ t), ⟨mem_univ _, htq, aBR⟩,
    N.j9.aif htN⟩
end PoincareMT.nJ
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF
private abbrev E := Qa ℝ (Fin 3)
private abbrev bvN := (𝓡 2).prod 𝓘(ℝ, ℝ)
private instance : Fact (Module.finrank ℝ E = 2 + 1) := ⟨by simp⟩
def bhv : TopologicalSpace.Opens E :=
  ⟨{v | 1 < ‖v‖ ∧ ‖v‖ < 2},
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)⟩
def b6a (z : e8) : E :=
  (1 + z.2) • (z.1 : E)
theorem ihd {z : e8} (hz : 0 < z.2) :
    ‖b6a z‖ = 1 + z.2 := by
  have hq : ‖(z.1 : E)‖ = 1 := by simp
  simp only [b6a, norm_smul, hq, mul_one, Real.norm_eq_abs]
  exact abs_of_pos (by linarith)
theorem jEk {z : e8} (hz : z.2 ∈ Ioo (0 : ℝ) 1) :
    b6a z ∈ bhv := by
  change 1 < ‖b6a z‖ ∧ ‖b6a z‖ < 2
  rw [ihd hz.1]
  constructor <;> linarith [hz.1, hz.2]
theorem lsJ : Qj bvN (𝓡 3) ∞ b6a := by
  have hs : Qj (𝓡 2) (𝓡 3) ∞ (Subtype.val : aZ → E) :=
    contMDiff_coe_sphere
  have hq : Qj bvN (𝓡 3) ∞ (fun z : e8 => (z.1 : E)) :=
    hs.comp contMDiff_fst
  exact (contMDiff_const.add contMDiff_snd).smul hq
private theorem jEl (v : bhv) : 0 < ‖(v : E)‖ :=
  lt_trans zero_lt_one v.property.1
private theorem lsK (v : bhv) :
    ‖(v : E)‖⁻¹ • (v : E) ∈ Metric.sphere (0 : E) 1 := by
  simp [norm_smul, (jEl v).ne']
def etZ (v : bhv) : e8 :=
  (⟨‖(v : E)‖⁻¹ • (v : E), lsK v⟩, ‖(v : E)‖ - 1)
theorem jEh (v : bhv) :
    (etZ v).2 ∈ Ioo (0 : ℝ) 1 := by
  change 0 < ‖(v : E)‖ - 1 ∧ ‖(v : E)‖ - 1 < 1
  constructor <;> linarith [v.property.1, v.property.2]
theorem vtt (v : bhv) :
    b6a (etZ v) = (v : E) := by
  simp [b6a, etZ, smul_smul,
    (jEl v).ne']
theorem vtu {z : e8}
    (hz : z.2 ∈ Ioo (0 : ℝ) 1) :
    etZ ⟨b6a z, jEk hz⟩ = z := by
  have hp : 0 < 1 + z.2 := by linarith [hz.1]
  apply Prod.ext
  · apply Subtype.ext
    change ‖b6a z‖⁻¹ • b6a z = (z.1 : E)
    rw [ihd hz.1]
    simp [b6a, smul_smul, hp.ne']
  · change ‖b6a z‖ - 1 = z.2
    rw [ihd hz.1]
    ring
theorem vtv :
    Qj (𝓡 3) bvN ∞ etZ := by
  have hn : Qj (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (fun v : bhv => ‖(v : E)‖) := by
    intro v
    exact (contDiffAt_norm ℝ (norm_pos_iff.mp (jEl v))).contMDiffAt.comp v
      (contMDiff_subtype_val (I := 𝓡 3) (U := bhv) v)
  have hvec : Qj (𝓡 3) (𝓡 3) ∞
      (fun v : bhv => ‖(v : E)‖⁻¹ • (v : E)) :=
    (hn.inv₀ (fun v => (jEl v).ne')).smul
      (contMDiff_subtype_val (I := 𝓡 3) (U := bhv))
  have hq : Qj (𝓡 3) (𝓡 2) ∞
      (fun v : bhv => (⟨‖(v : E)‖⁻¹ • (v : E), lsK v⟩ :
        aZ)) := hvec.codRestrict_sphere lsK
  exact hq.prodMk (hn.sub contMDiff_const)
end PoincareMT.nF
namespace PoincareMT.ae2
open nF
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M]
  {U : TopologicalSpace.Opens M}
def btB (T : ae2 (U : Set M)) (x : U) :
    Qa ℝ (Fin 3) := b6a (T.inverse x)
theorem gzm (T : ae2 (U : Set M)) (x : U) :
    T.btB x ∈ bhv :=
  jEk (T.auh x x.property).2
def fPG (T : ae2 (U : Set M))
    (v : bhv) : M := T.coordinate (etZ v)
theorem jEj (T : ae2 (U : Set M))
    (v : bhv) : T.fPG v ∈ U :=
  T.ePQ (jEh v)
theorem jEi (T : ae2 (U : Set M))
    (x : U) :
    T.fPG ⟨T.btB x, T.gzm x⟩ = x := by
  change T.coordinate (etZ
    ⟨b6a (T.inverse x), _⟩) = x
  rw [vtu (T.auh x x.property).2]
  exact T.z7 x.property
theorem lsI (T : ae2 (U : Set M))
    (v : bhv) :
    T.btB ⟨T.fPG v, T.jEj v⟩ = v := by
  change b6a (T.inverse (T.coordinate (etZ v))) = v
  rw [T.tA ⟨mem_univ _, jEh v⟩]
  exact vtt v
theorem vtw (T : ae2 (U : Set M)) :
    Qj (𝓡 3) (𝓡 3) ∞ T.btB := by
  exact lsJ.comp
    (T.yF.comp_contMDiff
      (contMDiff_subtype_val (I := 𝓡 3) (U := U)) (fun x => x.property))
theorem oWH (T : ae2 (U : Set M)) :
    Qj (𝓡 3) (𝓡 3) ∞ T.fPG := by
  exact T.av5.comp_contMDiff vtv
    (fun v => ⟨mem_univ _, jEh v⟩)
def etY (T : ae2 (U : Set M)) : U ≃ₜ bhv where
  toFun x := ⟨T.btB x, T.gzm x⟩
  invFun v := ⟨T.fPG v, T.jEj v⟩
  left_inv x := Subtype.ext (T.jEi x)
  right_inv v := Subtype.ext (T.lsI v)
  continuous_toFun := T.vtw.continuous.subtype_mk _
  continuous_invFun := T.oWH.continuous.subtype_mk _
def cAW (T : ae2 (U : Set M))
    (v : Qa ℝ (Fin 3)) : M := by
  classical
  exact if hv : v ∈ bhv then T.fPG ⟨v, hv⟩
    else T.coordinate (⟨EuclideanSpace.basisFun (Fin 3) ℝ 0, by simp⟩, 0)
theorem et0 (T : ae2 (U : Set M))
    (v : bhv) : T.cAW v = T.fPG v := by
  simp only [cAW, dif_pos v.property]
theorem ihh (T : ae2 (U : Set M)) :
    Qc (𝓡 3) (𝓡 3) ∞ T.cAW
      (bhv : Set (Qa ℝ (Fin 3))) := by
  have h : Qj (𝓡 3) (𝓡 3) ∞
      (fun v : bhv => T.cAW v) := by
    convert T.oWH using 1
    funext v
    exact T.et0 v
  intro v hv
  exact (contMDiffAt_subtype_iff.mp (h ⟨v, hv⟩)).contMDiffWithinAt
end PoincareMT.ae2
end
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.ae2
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M] {U : Set M}
theorem aIl (T : ae2 U) (side : Bool) {a : ℝ}
    (ha : 0 < a) (ha' : a < 1) {x : M} :
    x ∈ T.tail side a ↔ x ∈ U ∧
      if side then a < (T.inverse x).2 else (T.inverse x).2 < a := by
  cases side
  · change x ∈ T.coordinate '' (univ ×ˢ Ioo (0 : ℝ) a) ↔
      x ∈ U ∧ (T.inverse x).2 < a
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' : z ∈ univ ×ˢ Ioo (0 : ℝ) 1 :=
        ⟨mem_univ _, hz.2.1, hz.2.2.trans ha'⟩
      exact ⟨T.ePQ hz'.2, by rw [T.tA hz']; exact hz.2.2⟩
    · rintro ⟨hx, hh⟩
      exact ⟨T.inverse x, ⟨mem_univ _, (T.auh x hx).2.1, hh⟩,
        T.z7 hx⟩
  · change x ∈ T.coordinate '' (univ ×ˢ Ioo a (1 : ℝ)) ↔
      x ∈ U ∧ a < (T.inverse x).2
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' : z ∈ univ ×ˢ Ioo (0 : ℝ) 1 :=
        ⟨mem_univ _, ha.trans hz.2.1, hz.2.2⟩
      exact ⟨T.ePQ hz'.2, by rw [T.tA hz']; exact hz.2.1⟩
    · rintro ⟨hx, hh⟩
      exact ⟨T.inverse x, ⟨mem_univ _, hh, (T.auh x hx).2.2⟩,
        T.z7 hx⟩
theorem c0Y (T : ae2 U) (side : Bool) {a : ℝ}
    (ha : 0 < a) (ha' : a < 1) : T.tail side a ⊆ U :=
  fun _ hx => ((T.aIl side ha ha').mp hx).1
theorem idB (T : ae2 U) (side : Bool) {a : ℝ}
    (ha : 0 < a) (ha' : a < 1) : IsPreconnected (T.tail side a) := by
  have hs : IsConnected (Metric.sphere (0 : Qa ℝ (Fin 3)) 1) :=
    isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) _ (by norm_num)
  let : Qn aZ := Subtype.connectedSpace hs
  cases side
  · apply (isPreconnected_univ.prod isPreconnected_Ioo).image
    apply T.av5.continuousOn.mono
    intro z hz
    exact ⟨mem_univ _, hz.2.1, hz.2.2.trans ha'⟩
  · apply (isPreconnected_univ.prod isPreconnected_Ioo).image
    apply T.av5.continuousOn.mono
    intro z hz
    exact ⟨mem_univ _, ha.trans hz.2.1, hz.2.2⟩
theorem c07 (T : ae2 U) (side : Bool) {a : ℝ}
    (ha : 0 < a) (ha' : a < 1) : (T.tail side a).Nonempty := by
  have hs : IsConnected (Metric.sphere (0 : Qa ℝ (Fin 3)) 1) :=
    isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) _ (by norm_num)
  obtain ⟨v, hv⟩ := hs.nonempty
  let q : aZ := ⟨v, hv⟩
  cases side
  · obtain ⟨t, ht, ht'⟩ := exists_between ha
    exact ⟨T.coordinate (q, t), ⟨(q, t), ⟨mem_univ _, ht, ht'⟩, rfl⟩⟩
  · obtain ⟨t, ht, ht'⟩ := exists_between ha'
    exact ⟨T.coordinate (q, t), ⟨(q, t), ⟨mem_univ _, ht, ht'⟩, rfl⟩⟩
theorem idC (T : ae2 U) :
    Qm T.asu := by
  apply (isCompact_univ.prod (isCompact_singleton (x := (1 / 2 : ℝ)))).image_of_continuousOn
  apply T.av5.continuousOn.mono
  rintro z ⟨_, hz⟩
  exact ⟨mem_univ _, by simpa only [mem_singleton_iff.mp hz] using
    (show                (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num)⟩
theorem oWL (T : ae2 U) : T.asu ⊆ U := by
  rintro x ⟨z, ⟨_, hz⟩, rfl⟩
  apply T.ePQ
  simpa only [mem_singleton_iff.mp hz] using
    (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num)
theorem ihc (T : ae2 U) {x : M} (hx : x ∈ U) :
    x ∈ T.asu ↔ (T.inverse x).2 = 1 / 2 := by
  constructor
  · rintro ⟨z, ⟨_, hz⟩, rfl⟩
    have hz' : z.2 ∈ Ioo (0 : ℝ) 1 := by
      simpa only [mem_singleton_iff.mp hz] using
        (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num)
    rw [T.tA ⟨mem_univ _, hz'⟩]
    exact mem_singleton_iff.mp hz
  · intro hh
    exact ⟨T.inverse x, ⟨mem_univ _, hh⟩, T.z7 hx⟩
end PoincareMT.ae2
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.ae2
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M] {U V : Set M}
theorem lsS
    (T : ae2 U) {J : Set ℝ} (hJ : J ⊆ Ioo (0 : ℝ) 1)
    (hV : ∀ x : M, x ∈ V ↔ x ∈ U ∧ (T.inverse x).2 ∈ J)
    (f g : ℝ → ℝ) (hf : Qi ℝ ∞ f (Ioo (0 : ℝ) 1))
    (hg : Qi ℝ ∞ g J) (hfJ : MapsTo f (Ioo (0 : ℝ) 1) J)
    (hgI : MapsTo g J (Ioo (0 : ℝ) 1))
    (hgf : LeftInvOn g f (Ioo (0 : ℝ) 1)) (hfg : LeftInvOn f g J) :
    ∃ T' : ae2 V,
      T'.coordinate = (fun z => T.coordinate (z.1, f z.2)) ∧
      T'.inverse = (fun x => ((T.inverse x).1, g (T.inverse x).2)) := by
  let F : e8 → e8 := fun z => (z.1, f z.2)
  have hFs : Qc ((𝓡 2).prod 𝓘(ℝ, ℝ))
      ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ F (univ ×ˢ Ioo (0 : ℝ) 1) :=
    contMDiff_fst.contMDiffOn.prodMk
      (hf.contMDiffOn.comp contMDiff_snd.contMDiffOn (fun _ hz => hz.2))
  have hFmem (z : e8) (hz : z ∈ univ ×ˢ Ioo (0 : ℝ) 1) :
      F z ∈ univ ×ˢ Ioo (0 : ℝ) 1 := ⟨mem_univ _, hJ (hfJ hz.2)⟩
  let c : e8 → M := fun z => T.coordinate (F z)
  let v : M → e8 := fun x => ((T.inverse x).1, g (T.inverse x).2)
  have dwT (z : e8) (hz : z ∈ univ ×ˢ Ioo (0 : ℝ) 1) :
      c z ∈ V := by
    apply (hV _).mpr
    refine ⟨T.ePQ (hFmem z hz).2, ?_⟩
    change (T.inverse (T.coordinate (F z))).2 ∈ J
    rw [T.tA (hFmem z hz)]
    exact hfJ hz.2
  have bE0 (x : M) (hx : x ∈ V) : v x ∈ univ ×ˢ Ioo (0 : ℝ) 1 :=
    ⟨mem_univ _, hgI ((hV x).mp hx).2⟩
  have hleft (z : e8) (hz : z ∈ univ ×ˢ Ioo (0 : ℝ) 1) :
      v (c z) = z := by
    dsimp only [v, c]
    rw [T.tA (hFmem z hz)]
    change (z.1, g (f z.2)) = z
    rw [hgf hz.2]
  have hright (x : M) (hx : x ∈ V) : c (v x) = x := by
    change T.coordinate ((T.inverse x).1, f (g (T.inverse x).2)) = x
    rw [hfg ((hV x).mp hx).2, Prod.mk.eta]
    exact T.z7 ((hV x).mp hx).1
  have hcs : Qc ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c
      (univ ×ˢ Ioo (0 : ℝ) 1) := T.av5.comp hFs hFmem
  have hTi := T.yF.mono (fun x hx => ((hV x).mp hx).1)
  have hvs : Qc (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ v V :=
    (contMDiff_fst.comp_contMDiffOn hTi).prodMk
      (hg.contMDiffOn.comp (contMDiff_snd.comp_contMDiffOn hTi)
        (fun x hx => ((hV x).mp hx).2))
  have hc : Qv (fun z : aZ × Ioo (0 : ℝ) 1 =>
      c (z.1, (z.2 : ℝ))) :=
    hcs.continuousOn.comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      (fun z => ⟨mem_univ _, z.2.property⟩)
  have hv : Qv (fun x : V => v x) :=
    hvs.continuousOn.comp_continuous continuous_subtype_val (fun x => x.property)
  let e : (aZ × Ioo (0 : ℝ) 1) ≃ₜ V := {
    toFun z := ⟨c (z.1, (z.2 : ℝ)), dwT _ ⟨mem_univ _, z.2.property⟩⟩
    invFun x := ((v x).1, ⟨(v x).2, (bE0 x x.property).2⟩)
    left_inv z := by
      have hh := hleft (z.1, (z.2 : ℝ)) ⟨mem_univ _, z.2.property⟩
      apply Prod.ext
      · change (v (c (z.1, (z.2 : ℝ)))).1 = z.1
        exact congrArg Prod.fst hh
      · apply Subtype.ext
        change (v (c (z.1, (z.2 : ℝ)))).2 = (z.2 : ℝ)
        exact congrArg Prod.snd hh
    right_inv x := Subtype.ext (hright x x.property)
    continuous_toFun := hc.subtype_mk _
    continuous_invFun := hv.fst.prodMk (hv.snd.subtype_mk _) }
  exact ⟨{
    homeomorph := e
    coordinate := c
    aLn := fun _ => rfl
    av5 := hcs
    inverse := v
    auh := bE0
    tA := hleft
    z7 := hright
    yF := hvs }, rfl, rfl⟩
end PoincareMT.ae2
end
section
open Set
open scoped Manifold ContDiff Bundle BigOperators Topology
namespace PoincareMT.Proofs.nF.aUz
theorem oWO
    (q : aZ) (s : ℝ) (a b d : Fin 3) :
    akc 0 (chartAt (Qa ℝ (Fin 2)) q)
      (0, s) a b d = 0 := by
  rw [ifk (by norm_num)]
  have hz (k : Fin 3) : d8i (0, s) k = 0 := by
    fin_cases k <;> rfl
  simp [d8j, hz]
theorem ePF
    (q : aZ) (s : ℝ) {r : ℕ}
    (T : n6 → (Fin r → Fin 3) → ℝ)
    (a : Fin r → Fin 3) (i : Fin 3) :
    awk 0
      (chartAt (Qa ℝ (Fin 2)) q) T (0, s) (Fin.cons i a) =
      fderiv ℝ (fun p => T p a) (0, s) (oK i) := by
  simp [awk, oWO]
theorem oSy
    (q : aZ) (s : ℝ) {r : ℕ}
    (T : n6 → (Fin r → Fin 3) → ℝ)
    (hT : ∀ a, Qo ℝ ∞ (fun p => T p a) (0, s))
    (a : Fin r → Fin 3) (i j : Fin 3) :
    fderiv ℝ (fun p => fderiv ℝ (fun y => T y a) p
        (oK i)) (0, s) (oK j) =
      awk 0
        (chartAt (Qa ℝ (Fin 2)) q)
        (awk 0
          (chartAt (Qa ℝ (Fin 2)) q) T)
        (0, s) (Fin.cons j (Fin.cons i a)) +
      ∑ b : Fin r, ∑ d : Fin 3,
        fderiv ℝ (fun p => akc 0
          (chartAt (Qa ℝ (Fin 2)) q) p d i (a b))
          (0, s) (oK j) * T (0, s) (Function.update a b d) := by
  classical
  let c := chartAt (Qa ℝ (Fin 2)) q
  let P := fun (b : Fin r) (d : Fin 3) (p : n6) =>
    akc 0 c p d i (a b) * T p (Function.update a b d)
  have hP (b : Fin r) (d : Fin 3) : Qw ℝ (P b d) (0, s) :=
    ((bqS (by norm_num) q d i (a b)).contDiffAt.mul
      (hT _)).differentiableAt (by simp)
  have hsum : Qw ℝ (fun p => ∑ b : Fin r, ∑ d : Fin 3, P b d p)
      (0, s) :=
    DifferentiableAt.fun_sum fun b _ => DifferentiableAt.fun_sum fun d _ => hP b d
  have hlead : Qw ℝ
      (fun p => fderiv ℝ (fun y => T y a) p (oK i)) (0, s) :=
    (((hT a).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt
      (by simp)
  have hrec : (fun p => awk 0 c T p (Fin.cons i a)) =
      (fun p => fderiv ℝ (fun y => T y a) p (oK i) -
        ∑ b : Fin r, ∑ d : Fin 3, P b d p) := by
    funext p
    simp [awk, P]
  have ad7 (b : Fin r) (d : Fin 3) :
      fderiv ℝ (P b d) (0, s) (oK j) =
        fderiv ℝ (fun p => akc 0 c p d i (a b))
          (0, s) (oK j) * T (0, s) (Function.update a b d) := by
    dsimp only [P]
    have hG : Qw ℝ
        (fun p => akc 0 c p d i (a b)) (0, s) :=
      ((bqS (u := 0) (by norm_num)
        q d i (a b)).contDiffAt).differentiableAt (by simp)
    rw [fderiv_fun_mul
      hG ((hT _).differentiableAt (by simp))]
    simp [c, oWO, mul_comm]
  have vtM :
      fderiv ℝ (fun p => ∑ b : Fin r, ∑ d : Fin 3, P b d p) (0, s)
          (oK j) =
        ∑ b : Fin r, ∑ d : Fin 3,
          fderiv ℝ (P b d) (0, s) (oK j) := by
    rw [fderiv_fun_sum (fun b _ =>
      DifferentiableAt.fun_sum fun d _ => hP b d)]
    simp only [sum_apply]
    apply Finset.sum_congr rfl
    intro b _
    rw [fderiv_fun_sum (fun d _ => hP b d)]
    simp only [sum_apply]
  rw [ePF, hrec]
  rw [fderiv_fun_sub hlead hsum]
  simp only [sub_apply]
  rw [vtM]
  simp_rw [ad7]
  dsimp only [c]
  ring
end PoincareMT.Proofs.nF.aUz
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M] [T2Space M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M]
omit [T2Space M] in
private theorem oWo
    (g : RiemannianMetric 3 M) (p q : M) :
    adk g univ p q = g.edist p q := by
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply le_antisymm
  · apply le_of_forall_gt_imp_ge_of_dense
    intro l hl
    obtain ⟨eta, h0, h1, jh, uj⟩ :=
      Manifold.exists_lt_of_riemannianEDist_lt hl
    have hle := bIS g zero_le_one jh
      (U := univ) (fun _ _ => mem_univ _)
    simpa only [h0, h1] using hle.trans uj.le
  · rw [adk]
    apply le_sInf
    rintro l ⟨eta, jh, h0, h1, _hregion, rfl⟩
    exact Manifold.riemannianEDist_le_pathELength jh h0 h1 zero_le_one
theorem ln4
    (g : RiemannianMetric 3 M) (U : TopologicalSpace.Opens M)
    (hfinite : ∀ p q : U, adk g (U : Set M) (p : M) (q : M) ≠ ⊤) :
    letI := aD6 g U hfinite
    ∀ {L : ℝ} {eta : ℝ → U}, 0 < L →
      ContinuousOn eta (Icc 0 L) →
      (∀ s ∈ Icc (0 : ℝ) L, ∀ t ∈ Icc (0 : ℝ) L,
        dist (eta s) (eta t) = |s - t|) →
      ∃ zeta : ℝ → U,
        (ag0 g U).og zeta (Icc 0 L) ∧
        EqOn zeta eta (Icc 0 L) ∧
        ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ zeta (Icc 0 L) ∧
        ∀ t ∈ Icc 0 L,
          (ag0 g U).cV (zeta t)
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) zeta t 1) = 1 := by
  let := aD6 g U hfinite
  intro L eta hL jh hdist
  let gU := ag0 g U
  have a49 (p q : U) : gU.edist p q = ENNReal.ofReal (dist p q) := by
    rw [a2Z, ← fg9 g U hfinite,
      edist_dist]
  obtain ⟨zeta, axi, heq, oM⟩ :=
    oVq gU (⊤ : TopologicalSpace.Opens U)
      hL jh (fun _ _ => mem_univ _)
      (fun s hs t ht => by
        change adk gU univ (eta s) (eta t) = _
        rw [oWo, a49, hdist s hs t ht])
  refine ⟨zeta, axi, heq, ?_, oM⟩
  intro t ht
  exact (Conjugate.Realization.aVh axi ht).contMDiffWithinAt
theorem vsE
    (g : RiemannianMetric 3 M) (U : TopologicalSpace.Opens M)
    (hfinite : ∀ p q : U, adk g (U : Set M) (p : M) (q : M) ≠ ⊤) :
    letI := aD6 g U hfinite
    ∀ {L : ℝ} {mu : ℝ → U}, 0 ≤ L →
      ContinuousOn mu (Icc (0 : ℝ) 1) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        dist (mu s) (mu t) = |s - t| * L) →
      ∃ nu : ℝ → U,
        (ag0 g U).og nu (Icc 0 1) ∧
        EqOn nu mu (Icc 0 1) ∧
        ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ nu (Icc 0 1) := by
  let := aD6 g U hfinite
  intro L mu hL hmu hdist
  let gU := ag0 g U
  by_cases hL0 : L = 0
  · refine ⟨fun _ => mu 0, Conjugate.Realization.e9r gU (mu 0) _,
      ?_, contMDiff_const.contMDiffOn⟩
    intro t ht
    apply dist_eq_zero.mp
    simpa only [hL0, mul_zero] using hdist 0 (by norm_num) t ht
  · have alq : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
    let eta : ℝ → U := fun t => mu (t / L)
    have apA (t : ℝ) (ht : t ∈ Icc (0 : ℝ) L) :
        t / L ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht.1 hL, (div_le_one alq).mpr ht.2⟩
    have jh : ContinuousOn eta (Icc (0 : ℝ) L) :=
      hmu.comp (continuous_id.div_const L).continuousOn
        (fun t ht => apA t ht)
    have d7 : ∀ s ∈ Icc (0 : ℝ) L, ∀ t ∈ Icc (0 : ℝ) L,
        dist (eta s) (eta t) = |s - t| := by
      intro s hs t ht
      change dist (mu (s / L)) (mu (t / L)) = _
      rw [hdist (s / L) (apA s hs) (t / L) (apA t ht),
        ← sub_div, abs_div, abs_of_pos alq, div_mul_cancel₀ _ hL0]
    obtain ⟨zeta, axi, heq, _hsmooth, _hspeed⟩ :=
      ln4 g U hfinite alq jh d7
    let nu : ℝ → U := fun s => zeta (L * s)
    have abK (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        L * s ∈ Icc (0 : ℝ) L :=
      ⟨mul_nonneg hL hs.1, by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hs.2 hL⟩
    have hnu : gU.og nu (Icc 0 1) :=
      fun s hs => axi.comp_mul L s (abK s hs)
    refine ⟨nu, hnu, ?_, ?_⟩
    · intro s hs
      exact (heq (abK s hs)).trans (by
        change mu (L * s / L) = mu s
        rw [mul_div_cancel_left₀ s hL0])
    · intro s hs
      exact (Conjugate.Realization.aVh hnu hs).contMDiffWithinAt
theorem vsF
    (g : RiemannianMetric 3 M) (U : TopologicalSpace.Opens M)
    (hfinite : ∀ p q : U, adk g (U : Set M) (p : M) (q : M) ≠ ⊤) :
    letI := aD6 g U hfinite
    ∀ {a : ℝ} {gamma : ℝ → U},
      (∀ s ∈ Ico (0 : ℝ) a, ∀ t ∈ Ico (0 : ℝ) a,
        dist (gamma s) (gamma t) = |s - t|) →
      ∀ {L : ℝ}, 0 < L → L < a →
        ∃ zeta : ℝ → U,
          (ag0 g U).og zeta (Icc 0 L) ∧
          EqOn zeta gamma (Icc 0 L) ∧
          ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ zeta (Icc 0 L) ∧
          ∀ t ∈ Icc 0 L,
            (ag0 g U).cV (zeta t)
              (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) zeta t 1) = 1 := by
  let := aD6 g U hfinite
  intro a gamma hdist L hL hLa
  let gU := ag0 g U
  have fPr : Isometry (fun t : Ico (0 : ℝ) a => gamma t.1) := by
    apply Isometry.of_dist_eq
    intro s t
    change dist (gamma s.1) (gamma t.1) = dist s.1 t.1
    simpa only [Real.dist_eq] using hdist s.1 s.2 t.1 t.2
  have afe : ContinuousOn gamma (Ico (0 : ℝ) a) :=
    continuousOn_iff_continuous_domRestrict.mpr fPr.continuous
  have hsub : Icc (0 : ℝ) L ⊆ Ico (0 : ℝ) a :=
    fun _ ht => ⟨ht.1, ht.2.trans_lt hLa⟩
  have a49 (p q : U) : gU.edist p q = ENNReal.ofReal (dist p q) := by
    rw [a2Z, ← fg9 g U hfinite,
      edist_dist]
  obtain ⟨zeta, axi, heq, oM⟩ :=
    oVq gU (⊤ : TopologicalSpace.Opens U)
      hL (afe.mono hsub) (fun _ _ => mem_univ _)
      (fun s hs t ht => by
        change adk gU univ (gamma s) (gamma t) = _
        rw [oWo, a49,
          hdist s (hsub hs) t (hsub ht)])
  refine ⟨zeta, axi, heq, ?_, oM⟩
  intro t ht
  exact (Conjugate.Realization.aVh axi ht).contMDiffWithinAt
theorem jD6
    (g : RiemannianMetric 3 M) (U : TopologicalSpace.Opens M)
    (hfinite : ∀ p q : U, adk g (U : Set M) (p : M) (q : M) ≠ ⊤) :
    letI := aD6 g U hfinite
    ∀ {a : ℝ} {gamma : ℝ → U},
      (∀ s ∈ Ico (0 : ℝ) a, ∀ t ∈ Ico (0 : ℝ) a,
        dist (gamma s) (gamma t) = |s - t|) →
      (ag0 g U).og gamma (Ioo 0 a) ∧
      ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ gamma (Ioo 0 a) ∧
      ∀ t ∈ Ioo 0 a,
        (ag0 g U).cV (gamma t)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) gamma t 1) = 1 := by
  let := aD6 g U hfinite
  intro a gamma hdist
  let gU := ag0 g U
  have dB5 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) a) :
      gU.og gamma {t} ∧
        gU.cV (gamma t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) gamma t 1) = 1 := by
    let L := (t + a) / 2
    have hL : 0 < L := by dsimp [L]; linarith [ht.1, ht.2]
    have hLa : L < a := by dsimp [L]; linarith [ht.2]
    have htL : t < L := by dsimp [L]; linarith [ht.2]
    obtain ⟨zeta, axi, heq, _hsmooth, oM⟩ :=
      vsF g U hfinite hdist hL hLa
    have iJ : gamma =ᶠ[𝓝 t] zeta := by
      filter_upwards [Ioo_mem_nhds ht.1 htL] with s hs
      exact (heq ⟨hs.1.le, hs.2.le⟩).symm
    refine ⟨?_, ?_⟩
    · intro u hu
      have hut : u = t := mem_singleton_iff.mp hu
      subst u
      obtain ⟨p, q, w, hlocal⟩ := axi t ⟨ht.1.le, htL.le⟩
      refine ⟨p, q, w, ?_⟩
      filter_upwards [iJ, hlocal] with s hs oWp
      exact ⟨hs.trans oWp.1, oWp.2⟩
    · rw [iJ.mfderiv_eq, iJ.self_of_nhds]
      exact oM t ⟨ht.1.le, htL.le⟩
  have beR : gU.og gamma (Ioo 0 a) :=
    fun t ht => (dB5 t ht).1 t (mem_singleton t)
  refine ⟨beR, ?_, fun t ht => (dB5 t ht).2⟩
  intro t ht
  exact (Conjugate.Realization.aVh
    beR ht).contMDiffWithinAt
end PoincareMT.nF
end
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.d9
variable {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem vr3 (A B : d9 g)
    (f : aZ → ℝ) (hf : Qv f)
    (hdom : ∀ q, f q ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹)
    {s : ℝ} (hs : s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹)
    (r7 : range (fun q : aZ => B.cO (q, s)) =
      range (fun q => A.cO (q, f q)))
    (kH : ∀ x ∈ A.carrier ∩ B.carrier,
      s < (B.dD x).2 ↔
        f (A.dD x).1 < (A.dD x).2)
    (K : Set M) (r : ℝ) (hr : 0 < r)
    (ad6 : ∀ x ∈ A.carrier,
      f (A.dD x).1 - r < (A.dD x).2 →
      (A.dD x).2 ≤ f (A.dD x).1 → x ∈ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ B.carrier,
      s - δ < (B.dD x).2 →
      (B.dD x).2 ≤ s → x ∈ K := by
  let V := A.aOA (fun q => f q - r)
  have hV : IsOpen V := A.igw _ (hf.sub continuous_const)
  have hc (q : aZ) : B.cO (q, s) ∈ V := by
    have hx : B.cO (q, s) ∈ range
        (fun q => A.cO (q, f q)) := r7 ▸ mem_range_self q
    have hx' := (A.dBX f hdom).mp hx
    exact ⟨hx'.1, by rw [hx'.2]; exact sub_lt_self _ hr⟩
  obtain ⟨δ, hδ, hδV⟩ := B.jEa hs V hV hc
  refine ⟨δ, hδ, ?_⟩
  intro x hx nW apz
  have habs : |(B.dD x).2 - s| < δ := abs_lt.mpr (by
    constructor <;> linarith)
  have hxV : x ∈ V := by
    have h := (hδV (B.dD x).1
      ((B.dD x).2 - s) habs).2
    have heq : s + ((B.dD x).2 - s) = (B.dD x).2 := by ring
    rw [heq, Prod.mk.eta, B.aif hx] at h
    exact h
  apply ad6 x hxV.1 hxV.2
  exact le_of_not_gt (fun h => apz.not_gt ((kH x ⟨hxV.1, hx⟩).mpr h))
end PoincareMT.d9
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.d9
variable {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [T2Space M] {g : RiemannianMetric 3 M}
theorem vr8 (A B : d9 g)
    (f : aZ → ℝ)
    {s : ℝ} (hs : s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹)
    (hsq : s < -B.epsilon⁻¹ / 2)
    (hneg : B.region (-B.epsilon⁻¹) (-B.epsilon⁻¹ / 2) ⊆ A.carrier)
    (kH : ∀ x ∈ A.carrier ∩ B.carrier,
      s < (B.dD x).2 ↔
        f (A.dD x).1 < (A.dD x).2)
    (K S : Set M) (hK : Qm K)
    (cW : frontier K ⊆ S ∪ range (fun q : aZ => B.cO (q, s)))
    (kO : Disjoint B.carrier S)
    (j4 : Disjoint (A.aOA f) K) :
    Disjoint K (B.region s B.epsilon⁻¹) := by
  let X := B.region s B.epsilon⁻¹
  have hX : IsConnected X := B.aXh hs.1.le le_rfl hs.2
  have lsm : Disjoint X
      (S ∪ range (fun q : aZ => B.cO (q, s))) := by
    apply disjoint_left.mpr
    rintro x hx (hxS | ⟨q, rfl⟩)
    · exact disjoint_left.mp kO hx.1 hxS
    · have heq := congrArg Prod.snd
        (B.aib (z := (q, s)) ⟨mem_univ _, hs⟩)
      exact (ne_of_gt hx.2.1) heq
  have nZ : (X ∩ Kᶜ).Nonempty := by
    obtain ⟨x, hx⟩ := (B.aXh (a := s) (b := -B.epsilon⁻¹ / 2)
      hs.1.le (by linarith [inv_pos.mpr B.epsilon_pos]) hsq).1
    have hxA := hneg ⟨hx.1, hs.1.trans hx.2.1, hx.2.2⟩
    refine ⟨x, ⟨hx.1, hx.2.1, (B.aa3 x hx.1).2.2⟩, ?_⟩
    exact fun hxK => disjoint_left.mp j4
      ⟨hxA, (kH x ⟨hxA, hx.1⟩).mp hx.2.1⟩ hxK
  have hsub : X ⊆ Kᶜ := by
    apply hX.2.subset_of_closure_inter_subset hK.isClosed.isOpen_compl nZ
    rintro x ⟨hc, hx⟩
    by_contra hn
    have hb : x ∈ frontier Kᶜ :=
      ⟨hc, by rwa [hK.isClosed.isOpen_compl.interior_eq]⟩
    rw [frontier_compl] at hb
    exact disjoint_left.mp lsm hx (cW hb)
  exact disjoint_left.mpr (fun x hxK hxX => hsub hxX hxK)
end PoincareMT.d9
end
section
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qk M] [Qq M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
private theorem vvs (N : d9 g) {x : M}
    (hx : x ∈ N.carrier) :
    g.edist N.center x ≤ ENNReal.ofReal
      ((Real.sqrt (1 + N.epsilon) * N.epsilon⁻¹ +
        4 * aJe) * N.scale) := by
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let z := N.dD x
  have hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    (N.aa3 x hx).2
  have hzero : (0 : ℝ) ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    ⟨neg_neg_of_pos (inv_pos.mpr N.epsilon_pos), inv_pos.mpr N.epsilon_pos⟩
  have agO : N.cO (z.1, 0) ∈ N.lK := by
    rw [N.amF]
    exact ⟨(z.1, 0), ⟨mem_univ _, rfl⟩, rfl⟩
  obtain ⟨γ, h0, h1, hγ, _, uj, _, _⟩ :=
    fht N N.aay agO
  have aaW := (Manifold.riemannianEDist_le_pathELength hγ.contMDiffOn
    h0 h1 zero_le_one).trans uj.le
  have mJ := N.dCf z.1 hzero hz
  have jU : N.cO (z.1, z.2) = x :=
    N.aif hx
  rw [jU, sub_zero] at mJ
  have ju : |z.2| ≤ N.epsilon⁻¹ := (abs_lt.mpr hz).le
  have aEv : g.edist (N.cO (z.1, 0)) x ≤
      ENNReal.ofReal (N.scale * Real.sqrt (1 + N.epsilon) * N.epsilon⁻¹) :=
    mJ.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ju
      (mul_nonneg N.iO.le (Real.sqrt_nonneg _))))
  have hsum := (Manifold.riemannianEDist_triangle
    (x := N.center) (y := N.cO (z.1, 0)) (z := x)).trans
      (add_le_add aaW aEv)
  have heq : ENNReal.ofReal ((4 * aJe) * N.scale) +
      ENNReal.ofReal (N.scale * Real.sqrt (1 + N.epsilon) * N.epsilon⁻¹) =
        ENNReal.ofReal ((Real.sqrt (1 + N.epsilon) * N.epsilon⁻¹ +
          4 * aJe) * N.scale) := by
    rw [← ENNReal.ofReal_add
      (mul_nonneg (mul_nonneg (by norm_num) cgh.le)
        N.iO.le)
      (mul_nonneg (mul_nonneg N.iO.le (Real.sqrt_nonneg _))
        (inv_nonneg.mpr N.epsilon_pos.le))]
    congr 1
    ring
  exact hsum.trans_eq heq
private theorem vvt (N : d9 g) {x : M}
    (hx : x ∈ closure N.carrier) :
    g.edist N.center x ≤ ENNReal.ofReal
      ((Real.sqrt (1 + N.epsilon) * N.epsilon⁻¹ +
        4 * aJe) * N.scale) := by
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qu (Qa ℝ (Fin 3))
      (Qd (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  have hclosed : IsClosed {y : M | g.edist N.center y ≤ ENNReal.ofReal
      ((Real.sqrt (1 + N.epsilon) * N.epsilon⁻¹ +
        4 * aJe) * N.scale)} :=
    isClosed_le (continuous_const.edist continuous_id) continuous_const
  exact (closure_minimal (fun _ hy => vvs N hy) hclosed) hx
theorem vmQ :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ (M : Type u) [Qb M]
        [Qe (Qa ℝ (Fin 3)) M]
        [Qf (𝓡 3) ∞ M] [Qk M] [Qq M]
        [T2Space M] [T3Space M]
        (g : RiemannianMetric 3 M) (N : d9 g),
        N.epsilon ≤ l8 → ∀ x ∈ frontier N.carrier,
          ENNReal.ofReal ((0.99 : ℝ) * N.scale * N.epsilon⁻¹) ≤
            g.edist N.center x ∧
          g.edist N.center x ≤
            ENNReal.ofReal ((1.01 : ℝ) * N.scale * N.epsilon⁻¹) := by
  have hLs := cgh
  refine ⟨min (1 / 1000) (1 / (4000 * aJe + 1)),
    lt_min (by norm_num) (by positivity), (min_le_left _ _).trans (by norm_num), ?_⟩
  intro M _ _ _ _ _ _ _ g N cQ x hx
  have hepsilon : N.epsilon ≤ 1 / 1000 := cQ.trans (min_le_left _ _)
  have hA : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have ifP : (999 / 1000 : ℝ) ≤ Real.sqrt (1 - N.epsilon) := by
    have hsq := Real.sq_sqrt (show 0 ≤ 1 - N.epsilon by linarith)
    nlinarith [Real.sqrt_nonneg (1 - N.epsilon)]
  have ePU : Real.sqrt (1 + N.epsilon) ≤ (1001 / 1000 : ℝ) := by
    have hsq := Real.sq_sqrt (show 0 ≤ 1 + N.epsilon by linarith [N.epsilon_pos])
    nlinarith [Real.sqrt_nonneg (1 + N.epsilon)]
  have hout : x ∉ N.carrier := (N.rO.frontier_eq ▸ hx).2
  have jG := N.gyG
    (r := (999 / 1000 : ℝ) * N.epsilon⁻¹) (by positivity) (by linarith)
    N.aay (fun h => hout h.1)
  have hcoef : (0.99 : ℝ) ≤ Real.sqrt (1 - N.epsilon) * (999 / 1000) := by
    nlinarith only [ifP]
  have vvu : (0.99 : ℝ) * N.scale * N.epsilon⁻¹ ≤
      (N.scale * Real.sqrt (1 - N.epsilon)) * ((999 / 1000) * N.epsilon⁻¹) := by
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcoef N.iO.le) hA.le
    nlinarith only [h]
  have bOQ : 4000 * aJe + 1 ≤ N.epsilon⁻¹ := by
    have h := one_div_le_one_div_of_le N.epsilon_pos
      (cQ.trans (min_le_right _ _))
    simpa only [one_div, inv_inv] using h
  have vvw : Real.sqrt (1 + N.epsilon) * N.epsilon⁻¹ +
      4 * aJe ≤ (1.01 : ℝ) * N.epsilon⁻¹ := by
    have h := mul_le_mul_of_nonneg_right ePU hA.le
    linarith
  have vvx := mul_le_mul_of_nonneg_right vvw N.iO.le
  refine ⟨(ENNReal.ofReal_le_ofReal vvu).trans jG, ?_⟩
  apply (vvt N (frontier_subset_closure hx)).trans
  apply ENNReal.ofReal_le_ofReal
  nlinarith only [vvx]
end PoincareMT.nF
end
section
open Set
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [T2Space M] {g : RiemannianMetric 3 M}
theorem vtj (N : d9 g)
    (hepsilon : N.epsilon ≤ bqP)
    {U : Set M} (hNU : N.lK ⊆ U)
    {γ : ℝ → M} {a b c d t : ℝ}
    (hac : a ≤ c) (hct : c ≤ t) (htd : t ≤ d) (hdb : d ≤ b)
    (hγ : Qc 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc a b))
    (hγU : MapsTo γ (Icc a b) U)
    (hc : γ c ∈ N.lK) (hd : γ d ∈ N.lK)
    (vu7 : γ t ∉ N.region (-(N.epsilon⁻¹ / 2)) (N.epsilon⁻¹ / 2)) :
    ∃ σ : ℝ → M, σ 0 = γ a ∧ σ 1 = γ b ∧
      Qc 𝓘(ℝ, ℝ) (𝓡 3) 1 σ (Icc (0 : ℝ) 1) ∧
      MapsTo σ (Icc (0 : ℝ) 1) U ∧
      g.pathELength σ 0 1 + ENNReal.ofReal (N.scale * N.epsilon⁻¹ / 8) ≤
        g.pathELength γ a b := by
  obtain ⟨w, hcw, hwt, hprefix, ju⟩ := N.oXb hct
    (hγ.continuousOn.mono (Icc_subset_Icc hac (htd.trans hdb))) hc vu7
  exact oV4 N hepsilon hNU hac le_rfl hcw.le
    (hwt.trans htd) hdb hγ hγU hc hd hprefix ju.ge
end PoincareMT.nF
end
section
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qb M] [T2Space M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
theorem fOC (N : d9 g) {p : M}
    (hp : p ∈ N.lK) :
    g.ball p (N.scale * N.epsilon⁻¹ / 8) ⊆
      N.region (-(N.epsilon⁻¹ / 2)) (N.epsilon⁻¹ / 2) := by
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro x hx
  obtain ⟨γ, h0, h1, hγ, uj⟩ :=
    Manifold.exists_lt_of_riemannianEDist_lt hx
  by_contra atQ
  obtain ⟨c, hc0, hc1, hprefix, ju⟩ := N.oXb
    zero_le_one hγ.continuousOn (by simpa only [h0] using hp)
      (by simpa only [h1] using atQ)
  have aUe := nF.fhi N hc0.le
    (hγ.mono (Icc_subset_Icc le_rfl hc1)) hprefix
  rw [ju] at aUe
  have ajC : ENNReal.ofReal ((N.scale / 2) * (N.epsilon⁻¹ / 2)) ≤
      g.pathELength γ 0 1 :=
    aUe.trans (Manifold.pathELength_mono le_rfl hc1)
  have aed : ENNReal.ofReal (N.scale * N.epsilon⁻¹ / 8) ≤
      ENNReal.ofReal ((N.scale / 2) * (N.epsilon⁻¹ / 2)) := by
    apply ENNReal.ofReal_le_ofReal
    have hprod : 0 ≤ N.scale * N.epsilon⁻¹ :=
      mul_nonneg N.iO.le (inv_nonneg.mpr N.epsilon_pos.le)
    nlinarith
  exact (not_lt_of_ge (aed.trans ajC)) uj
theorem gyr (N : d9 g) {p : M}
    (hp : p ∈ N.lK) :
    Qm (closure (g.ball p (N.scale * N.epsilon⁻¹ / 8))) ∧
      closure (g.ball p (N.scale * N.epsilon⁻¹ / 8)) ⊆ N.carrier := by
  have hA : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have hlo : -N.epsilon⁻¹ < -(N.epsilon⁻¹ / 2) := by linarith
  have hhi : N.epsilon⁻¹ / 2 < N.epsilon⁻¹ := by linarith
  let K : Set M := N.cO ''
    (univ ×ˢ Icc (-(N.epsilon⁻¹ / 2)) (N.epsilon⁻¹ / 2))
  have hK : Qm K := N.cIn hlo hhi
  have bSx : g.ball p (N.scale * N.epsilon⁻¹ / 8) ⊆ K := by
    intro x hx
    have agG := N.fOC hp hx
    exact ⟨N.dD x, ⟨mem_univ _, agG.2.1.le, agG.2.2.le⟩,
      N.aif agG.1⟩
  have hclosure : closure (g.ball p (N.scale * N.epsilon⁻¹ / 8)) ⊆ K :=
    closure_minimal bSx hK.isClosed
  exact ⟨hK.of_isClosed_subset isClosed_closure hclosure,
    hclosure.trans (N.ctQ hlo hhi)⟩
end PoincareMT.d9
end
section
open Set
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.nF
open Proofs.nF.fPI
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
set_option backward.isDefEq.respectTransparency false in
theorem oWD (N : d9 g)
    {a b : ℝ} (ha : a < 0) (hb : 0 < b) {p : M}
    (hp : p ∈ N.region a b) :
    ∃ γ : ℝ → M, γ 0 = p ∧ γ 1 = N.center ∧
      Qc 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc (0 : ℝ) 1) ∧
      MapsTo γ (Icc (0 : ℝ) 1) (N.region a b) ∧
      g.pathELength γ 0 1 < ENNReal.ofReal
        ((2 * N.epsilon⁻¹ + 4 * aJe) * N.scale) := by
  have jg : 0 < N.scale := N.iO
  have hinv : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have hL : 0 < aJe := cgh
  let q : aZ := (N.dD p).1
  let s : ℝ := (N.dD p).2
  have hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    (N.aa3 p hp.1).2
  have dCh : |s| < N.epsilon⁻¹ := abs_lt.mpr hs
  let η : ℝ → e8 := fun t => (q, (1 - t) * s)
  let α : ℝ → M := N.cO ∘ η
  have hscalar : Qj 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1
      (fun t : ℝ => (1 - t) * s) := by
    rw [contMDiff_iff_contDiff]
    fun_prop
  have hη : Qj 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) 1 η :=
    contMDiff_const.prodMk hscalar
  have hηN : MapsTo η (Icc (0 : ℝ) 1)
      (univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) := by
    intro t ht
    refine ⟨mem_univ _, abs_lt.mp ((show |(1 - t) * s| ≤ |s| from ?_).trans_lt dCh)⟩
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    nlinarith [abs_nonneg s, ht.1]
  have hα : Qc 𝓘(ℝ, ℝ) (𝓡 3) 1 α (Icc (0 : ℝ) 1) :=
    (N.acz.of_le (by simp)).comp hη.contMDiffOn hηN
  have hηR (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (1 - t) * s ∈ Ioo a b := by
    have acW : s + t • (0 - s) ∈ Ioo a b := by
      apply (convex_Ioo (𝕜 := ℝ) a b).segment_subset hp.2 ⟨ha, hb⟩
      rw [segment_eq_image' (𝕜 := ℝ) s 0]
      exact ⟨t, ht, rfl⟩
    have heq : (1 - t) * s = s + t • (0 - s) := by
      simp only [smul_eq_mul]
      ring
    rwa [heq]
  have hαN : MapsTo α (Icc (0 : ℝ) 1) (N.region a b) := by
    intro t ht
    refine ⟨N.btu (η t) (hηN ht).2, ?_⟩
    change a < (N.dD (N.cO (η t))).2 ∧
      (N.dD (N.cO (η t))).2 < b
    rw [N.aib (hηN ht)]
    exact hηR t ht
  have hα0 : α 0 = p := by
    simpa [α, η, q, s] using N.aif hp.1
  have hα1 : α 1 = N.cO (q, 0) := by simp [α, η]
  have fhZ (t : ℝ) :
      mfderiv 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) η t 1 = (0, -s) := by
    have hd : Qx (fun t : ℝ => (1 - t) * s) (-s) t := by
      simpa only [zero_sub, neg_mul, one_mul] using!
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const s
    change mfderiv 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (fun t => (q, (1 - t) * s)) t 1 = _
    rw [mfderiv_prodMk mdifferentiableAt_const
      (hscalar.contMDiffAt.mdifferentiableAt one_ne_zero), mfderiv_const]
    apply Prod.ext
    · rfl
    · change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => (1 - t) * s) t 1 = -s
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ (fun u : ℝ => (1 - u) * s) t (1 : ℝ) = -s
      exact hd.deriv
  have ls5 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      jV α t =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (η t) (0, -s) := by
    have jU : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
        N.cO (η t) :=
      ((N.acz (η t) (hηN ht)).contMDiffAt
        ((isOpen_univ.prod isOpen_Ioo).mem_nhds (hηN ht))).mdifferentiableAt (by simp)
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (N.cO ∘ η) t 1 = _
    rw [mfderiv_comp t jU (hη.contMDiffAt.mdifferentiableAt one_ne_zero)]
    change mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (η t)
      (mfderiv 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) η t 1) = _
    rw [fhZ]
  have oM (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      g.cV (α t) (jV α t) ≤ 2 * N.scale * |s| := by
    rw [ls5 t ht]
    change g.cV (N.cO (η t))
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (η t) (0, -s)) ≤ _
    have hh := (N.fOE (η t) (hηN ht).2 (0, -s)).2
    simpa only [eQr, norm_zero, zero_pow (by decide : 2 ≠ 0),
      mul_zero, zero_add, neg_sq, Real.sqrt_sq_eq_abs] using hh
  have dbw : g.pathELength α 0 1 < ENNReal.ofReal (2 * N.scale * N.epsilon⁻¹) := by
    have hb := Proofs.M09.jAX g α 0 1
      (2 * N.scale * |s|) (by positivity) oM
    have hstrict : 2 * N.scale * |s| < 2 * N.scale * N.epsilon⁻¹ :=
      mul_lt_mul_of_pos_left dCh (mul_pos (by norm_num) N.iO)
    have hb' : g.pathELength α 0 1 ≤ ENNReal.ofReal (2 * N.scale * |s|) := by
      simpa using hb
    exact hb'.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (by positivity : 0 < 2 * N.scale * N.epsilon⁻¹)).mpr hstrict)
  have hx : N.cO (q, 0) ∈ N.lK := by
    rw [N.amF]
    exact ⟨(q, 0), ⟨mem_univ _, rfl⟩, rfl⟩
  obtain ⟨β, hβ0, hβ1, hβ, ls6, dQS, _, _⟩ :=
    fht N hx N.aay
  have hβN : MapsTo β (Icc (0 : ℝ) 1) (N.region a b) :=
    fun t _ => N.etg ha hb (ls6 (mem_univ t))
  obtain ⟨γ, hγ0, hγ1, hγ, hγN, caR⟩ :=
    fhD g hα hβ.contMDiffOn hαN hβN (hα1.trans hβ0.symm)
  refine ⟨γ, hγ0.trans hα0, hγ1.trans hβ1, hγ, hγN, ?_⟩
  rw [caR]
  have hsum := ENNReal.add_lt_add dbw dQS
  convert hsum using 1
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring
end PoincareMT.nF
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nJ
open nF
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {M : Type u} [Qb M] [T3Space M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qk M] [Qq M]
  [SecondCountableTopology M] {g : RiemannianMetric 3 M}
def restrictOpen (N : nJ g) (V : TopologicalSpace.Opens M)
    (hNV : N.carrier ⊆ (V : Set M))
    (DV : aO (ag0 g V)) :
    nJ (ag0 g V) := by
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qu (Qa ℝ (Fin 3))
      (Qd (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  let i : V → M := Subtype.val
  have hopen : IsOpenMap i := V.isOpen.isOpenEmbedding_subtypeVal.isOpenMap
  have hcont : Qv i := continuous_subtype_val
  have oWu : N.vQ ⊆ N.carrier := by
    rw [N.al8]
    exact sdiff_subset
  have cIz : N.core ⊆ N.carrier := by
    rw [N.ar6]
    exact interior_subset.trans oWu
  have bXd (y : V) (hy : (y : M) ∈ N.core) :
      g.ball (y : M) (N.ajj y) ⊆ (V : Set M) :=
    subset_closure.trans ((N.aZP y hy).trans hNV)
  have z9 (S : Set M) (hS : IsOpen S) (hSV : S ⊆ (V : Set M)) :
      m7 (ag0 g V) (i ⁻¹' S) =
        m7 g S := by
    rw [oTh g V (hS.preimage hcont).measurableSet]
    congr 1
    apply image_preimage_eq_of_subset
    intro x hx
    exact ⟨⟨x, hSV hx⟩, rfl⟩
  have fHv (y : M) (r : ℝ) : IsOpen (g.ball y r) :=
    isOpen_lt (continuous_const.edist continuous_id) continuous_const
  exact {
    epsilon := N.epsilon
    epsilon_pos := N.epsilon_pos
    aBZ := N.aBZ
    aan := N.aan
    axN := N.axN
    carrier := i ⁻¹' N.carrier
    rO := N.rO.preimage hcont
    vQ := i ⁻¹' N.vQ
    aCB :=
      Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
        N.aCB (by
          intro x hx
          exact ⟨⟨x, hNV (oWu hx)⟩, rfl⟩)
    core := i ⁻¹' N.core
    aA1 := by
      obtain ⟨x, hx⟩ := N.aA1
      exact ⟨⟨x, hNV (cIz hx)⟩, hx⟩
    ar6 := by
      rw [N.ar6]
      exact hopen.preimage_interior_eq_interior_preimage hcont _
    puncture := N.puncture
    aqJ := N.aqJ
    aIN := N.aIN.restrictOpen V hNV
    connection := DV
    j9 := N.j9.restrictOpen V (N.aoh.trans hNV) DV
    afa := N.afa
    aoh := preimage_mono N.aoh
    baK := rfl
    al8 := by
      change i ⁻¹' N.vQ = (i ⁻¹' N.carrier) \ (i ⁻¹' N.j9.carrier)
      rw [N.al8, preimage_sdiff]
    aa4 := i ⁻¹' N.aa4
    tZ := N.tZ.restrictOpen V (N.aEz.trans hNV) DV
    aA0 := N.aA0
    aEz := preimage_mono N.aEz
    bq1 := rfl
    ar5 := congrArg (i ⁻¹' ·) N.ar5
    a87 := by
      change i ⁻¹' N.aa4 = (i ⁻¹' N.carrier) ∩
        frontier (i ⁻¹' N.j9.carrier)
      rw [← hopen.preimage_frontier_eq_frontier_preimage hcont,
        ← preimage_inter, N.a87]
    aUy := by
      change i ⁻¹' N.aa4 ⊆
        closure (i ⁻¹' N.j9.region (-N.epsilon⁻¹) (-N.epsilon⁻¹ / 2))
      rw [← hopen.preimage_closure_eq_closure_preimage hcont]
      exact preimage_mono N.aUy
    aoY := preimage_mono N.aoY
    aFw := by
      rw [← hopen.preimage_frontier_eq_frontier_preimage hcont,
        N.aFw]
    bdR := by
      intro x hx
      obtain ⟨W, f, hW, hxW, hWN, lP, hfx, hf, d, hd, hdf⟩ :=
        N.bdR (x : M) hx
      refine ⟨i ⁻¹' W, f ∘ i, hW.preimage hcont, hxW,
        (fun _ hy => hWN hy), (fun y hy => lP y hy), hfx,
        hf.comp (contMDiff_subtype_val (I := 𝓡 3) (U := V)).contMDiffOn
          (fun _ hy => hy), ?_⟩
      let L : Qd (𝓡 3) x ≃L[ℝ] Qd (𝓡 3) (x : M) :=
        (c0U V).mfderivToContinuousLinearEquiv (by simp) x
      refine ⟨L.symm d, ?_, ?_⟩
      · intro heq
        exact hd (by simpa only [L.apply_symm_apply, map_zero] using congrArg L heq)
      · have jky := (hf.contMDiffAt (hW.mem_nhds hxW)).mdifferentiableAt (by simp)
        rw [mvfderiv_comp x jky
          ((c0U V).contMDiff.mdifferentiable (by simp) x)]
        change mvfderiv (𝓡 3) f (x : M) (L (L.symm d)) ≠ 0
        simpa only [L.apply_symm_apply] using hdf
    ahx := by
      intro x hx
      rw [c1a g V DV N.connection]
      exact N.ahx x hx
    aPT := by
      rw [vsS g V hNV,
        lsw g V DV N.connection hNV]
      exact N.aPT
    aKj := by
      obtain ⟨b, hb, hratio⟩ := N.aKj
      refine ⟨b, hb, ?_⟩
      intro x hx y hy
      rw [c1a g V DV N.connection,
        c1a g V DV N.connection]
      exact hratio x hx y hy
    aUB := by
      rw [z9 N.carrier N.rO hNV,
        lsw g V DV N.connection hNV]
      exact N.aUB
    ajj := N.ajj ∘ i
    aOC := fun y hy => N.aOC y hy
    a28 := by
      intro y hy
      change aem (ag0 g V) DV
        ((ag0 g V).ball y (N.ajj (y : M))) =
          (N.ajj (y : M))⁻¹ ^ 2
      rw [fgC g V y (bXd y hy),
        lsw g V DV N.connection (bXd y hy)]
      exact N.a28 y hy
    aZP := by
      intro y hy
      exact (nF.nJ.oWt N V hNV y hy).2.2.2
    boL := by
      intro y hy
      exact (nF.nJ.oWt N V hNV y hy).2.2.1
    bkV := by
      obtain ⟨b, hb, hvol⟩ := N.bkV
      refine ⟨b, hb, ?_⟩
      intro y hy
      change ENNReal.ofReal (b * N.ajj (y : M) ^ 3) ≤
        m7 (ag0 g V)
          ((ag0 g V).ball y (N.ajj (y : M)))
      rw [fgC g V y (bXd y hy),
        z9 _ (fHv _ _) (bXd y hy)]
      exact hvol y hy
    aND := by
      obtain ⟨b, hb, oR⟩ := N.aND
      refine ⟨b, hb, ?_⟩
      intro x hx
      rw [vsT g V DV N.connection,
        c1a g V DV N.connection]
      exact oR x hx
    aUC := by
      obtain ⟨b, hb, ab7⟩ := N.aUC
      refine ⟨b, hb, ?_⟩
      intro x hx
      rw [vsU g V DV N.connection,
        vsV g V DV N.connection,
        c1a g V DV N.connection]
      exact ab7 x hx }
@[simp] theorem vsN (N : nJ g)
    (V : TopologicalSpace.Opens M) (hNV : N.carrier ⊆ (V : Set M))
    (DV : aO (ag0 g V)) :
    (N.restrictOpen V hNV DV).epsilon = N.epsilon := rfl
@[simp] theorem ae3A (N : nJ g)
    (V : TopologicalSpace.Opens M) (hNV : N.carrier ⊆ (V : Set M))
    (DV : aO (ag0 g V)) :
    (N.restrictOpen V hNV DV).aan = N.aan := rfl
@[simp] theorem vsO (N : nJ g)
    (V : TopologicalSpace.Opens M) (hNV : N.carrier ⊆ (V : Set M))
    (DV : aO (ag0 g V)) :
    (N.restrictOpen V hNV DV).connection = DV := rfl
@[simp] theorem vsP (N : nJ g)
    (V : TopologicalSpace.Opens M) (hNV : N.carrier ⊆ (V : Set M))
    (DV : aO (ag0 g V)) :
    (N.restrictOpen V hNV DV).carrier = (Subtype.val : V → M) ⁻¹' N.carrier := rfl
@[simp] theorem ae3B (N : nJ g)
    (V : TopologicalSpace.Opens M) (hNV : N.carrier ⊆ (V : Set M))
    (DV : aO (ag0 g V)) :
    (N.restrictOpen V hNV DV).core = (Subtype.val : V → M) ⁻¹' N.core := rfl
@[simp] theorem ae3C (N : nJ g)
    (V : TopologicalSpace.Opens M) (hNV : N.carrier ⊆ (V : Set M))
    (DV : aO (ag0 g V)) :
    (N.restrictOpen V hNV DV).vQ =
      (Subtype.val : V → M) ⁻¹' N.vQ := rfl
@[simp] theorem ae3D (N : nJ g)
    (V : TopologicalSpace.Opens M) (hNV : N.carrier ⊆ (V : Set M))
    (DV : aO (ag0 g V)) (y : V) :
    (N.restrictOpen V hNV DV).ajj y = N.ajj (y : M) := rfl
end PoincareMT.nJ
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set Filter Metric
open scoped Manifold ContDiff Bundle BigOperators Topology
universe u
namespace PoincareMT.nF.iG
open PoincareMT.aaI
open PoincareMT.abq
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M]
abbrev ModelE := Qa ℝ (Fin 3)
abbrev dBW := PoincareMT.aei ModelE 2
noncomputable def fhm (L : ModelE →L[ℝ] ModelE) :
    dBW →L[ℝ] dBW :=
  PoincareMT.aei.kVT L
noncomputable def jC1
    (Γ : ModelE →L[ℝ] ModelE →L[ℝ] ModelE) :
    ModelE →L[ℝ] dBW →L[ℝ] dBW :=
  (show ModelE →ₗ[ℝ] dBW →L[ℝ] dBW from
      { toFun := fun u => fhm (Γ u)
        map_add' := by
          intro u v
          apply ContinuousLinearMap.ext
          intro T
          apply PoincareMT.aei.ext
          intro a
          simp [fhm,
            PoincareMT.aei.eKZ]
          ring
        map_smul' := by
          intro c u
          apply ContinuousLinearMap.ext
          intro T
          apply PoincareMT.aei.ext
          intro a
          simp [fhm,
            PoincareMT.aei.eKZ]
          ring }).toContinuousLinearMap
noncomputable def cl9 :
    (ModelE →L[ℝ] ModelE →L[ℝ] ModelE) →L[ℝ]
      (ModelE →L[ℝ] dBW →L[ℝ] dBW) :=
  (show (ModelE →L[ℝ] ModelE →L[ℝ] ModelE) →ₗ[ℝ]
      (ModelE →L[ℝ] dBW →L[ℝ] dBW) from
    { toFun := jC1
      map_add' := by
        intro Γ Δ
        apply ContinuousLinearMap.ext
        intro u
        apply ContinuousLinearMap.ext
        intro T
        apply PoincareMT.aei.ext
        intro a
        simp [jC1, fhm,
          PoincareMT.aei.eKZ]
        ring
      map_smul' := by
        intro c Γ
        apply ContinuousLinearMap.ext
        intro u
        apply ContinuousLinearMap.ext
        intro T
        apply PoincareMT.aei.ext
        intro a
        simp [jC1, fhm,
          PoincareMT.aei.eKZ]
        ring }).toContinuousLinearMap
noncomputable def fhl
    (B : ModelE → ModelE →L[ℝ] ModelE →L[ℝ] ℝ) :
    ModelE → ModelE →L[ℝ] dBW →L[ℝ] dBW :=
  fun x => jC1 (aaZ B x)
@[simp] theorem oTG
    (B : ModelE → ModelE →L[ℝ] ModelE →L[ℝ] ℝ)
    (x u : ModelE) (T : dBW) :
    fhl B x u T =
      fhm (aaZ B x u) T := by
  rfl
theorem viL
    {B : ModelE → ModelE →L[ℝ] ModelE →L[ℝ] ℝ} {x : ModelE}
    (hB : Qo ℝ ∞ B x) (aVs : (B x).IsInvertible) :
    Qo ℝ ∞ (fhl B) x := by
  have hΓ := aOg hB aVs
  change ContDiffAt ℝ ∞
    (fun y => cl9 (aaZ B y)) x
  exact cl9.contDiff.contDiffAt.comp x hΓ
theorem vja
    {B : ModelE → ModelE →L[ℝ] ModelE →L[ℝ] ℝ} {C : ℝ}
    (hB : Qo ℝ ∞ B 0) (aVs : (B 0).IsInvertible)
    (_hC : 0 ≤ C)
    (hΓ : ∀ u : ModelE,
      ‖fderiv ℝ (aaZ B) 0 u‖ ≤ C * ‖u‖) (u : ModelE) :
    ‖fderiv ℝ (fhl B) 0 u‖ ≤
      ‖cl9‖ * C * ‖u‖ := by
  have hΓd : Qw ℝ (aaZ B) 0 :=
    (aOg hB aVs).differentiableAt (by simp)
  have hcomp := (cl9.hasFDerivAt.comp 0
    hΓd.hasFDerivAt).fderiv
  have heq : fderiv ℝ (fhl B) 0 u =
      cl9
        ((fderiv ℝ (aaZ B) 0) u) := by
    have hcomp' : fderiv ℝ (fun y =>
        cl9 (aaZ B y)) 0 =
        cl9.comp
          (fderiv ℝ (aaZ B) 0) := hcomp
    rw [show fhl B = fun y =>
      cl9 (aaZ B y) by rfl, hcomp']
    rfl
  rw [heq]
  calc
    ‖cl9
        ((fderiv ℝ (aaZ B) 0) u)‖ ≤
        ‖cl9‖ *
          ‖(fderiv ℝ (aaZ B) 0) u‖ := by
      exact ContinuousLinearMap.le_opNorm cl9
        ((fderiv ℝ (aaZ B) 0) u)
    _ ≤ ‖cl9‖ * (C * ‖u‖) := by
      exact mul_le_mul_of_nonneg_left (hΓ u)
        (norm_nonneg cl9)
    _ = ‖cl9‖ * C * ‖u‖ := by ring
end PoincareMT.nF.iG
end
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.Generalized.asS
theorem u6k
    (jo : kD.{u}) :
    ∃ l0 : ℝ, 0 < l0 ∧
      ∀ (M : Type u) [Qb M]
        [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
        [T3Space M] [Qk M] [Qq M]
        [CompactSpace M] [Qn M]
        (T : ℝ) (_hT : 0 < T) (F : bY 3 M (Icc 0 T)),
        (∀ q, (F.connection 0).iQ q ≤ 1) →
        ∀ (t0 : ℝ), t0 ≤ T → 1 / (32 * (3 : ℝ) ^ 6) ≤ t0 →
        ∀ (p : M) (_hL : an6 F t0 t0)
          (_hV : dRc F t0 t0),
        ∃ q0 : M, ∀ q ∈ (F.metric 0).ball q0 1,
          aat F t0 p q (t0 - 1 / (32 * (3 : ℝ) ^ 6) / 4) ≤ l0 := by
  let delta : ℝ := 1 / (32 * (3 : ℝ) ^ 6)
  let C : ℝ := Real.exp (6 * delta)
  have hdelta : 0 < delta := by norm_num [delta]
  have hC : 0 < C := Real.exp_pos _
  refine ⟨3 / 2 + (18 + (C / (delta / 4)) ^ 2) * (delta / 4) / 2, by positivity, ?_⟩
  intro M _ _ _ _ _ _ _ _ T hT F oC t0 ht0 aIB p hL hV
  change delta ≤ t0 at aIB
  let c := t0 - delta / 2
  let b := t0 - delta / 4
  have u6l : 0 < t0 := hdelta.trans_le aIB
  have hc : 0 < c := sub_pos.mpr ((half_lt_self hdelta).trans_le aIB)
  have hcb : c < b := by dsimp only [c, b]; linarith
  have hb : b < t0 := by dsimp only [b]; linarith
  have ko : Icc (t0 - t0) t0 ⊆ Icc 0 T := by
    intro s hs
    exact ⟨by simpa only [sub_self] using hs.1, hs.2.trans ht0⟩
  have a5u (t : ℝ) (ht : t ∈ Icc c b) : t0 - t ∈ Icc 0 (min T delta) := by
    dsimp only [c, b] at ht
    have hlo : delta / 4 ≤ t0 - t := by linarith only [ht.2]
    have hhi : t0 - t ≤ delta / 2 := by linarith only [ht.1]
    exact ⟨(div_nonneg hdelta.le (by norm_num)).trans hlo,
      le_min (hhi.trans ((half_le_self hdelta.le).trans (aIB.trans ht0)))
        (hhi.trans (half_le_self hdelta.le))⟩
  have kq (s : ℝ) (hs : s ∈ Icc 0 (min T delta)) (x : M) :
      (F.connection s).iQ x ≤ 2 :=
    gxv (by decide) hT F oC s hs x
  have hnorm (t : ℝ) (ht : t ∈ Icc c b) (x : M) (v : Qd (𝓡 3) x) :
      (F.metric (t0 - t)).cV x v ≤ C * (F.metric 0).cV x v := by
    have hs := a5u t ht
    have hn := aaH.tangentNorm_comparison_at_of_curvature_bound F
      (show 0 ∈ Icc 0 T from ⟨le_rfl, hT.le⟩)
      (show t0 - t ∈ Icc 0 T from ⟨hs.1, hs.2.trans (min_le_left _ _)⟩)
      hs.1 (by norm_num : (0 : ℝ) ≤ 2) x
      (fun s hst => kq s ⟨hst.1, hst.2.trans hs.2⟩ x) v
    apply hn.2.trans
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply Real.exp_le_exp.mpr
    change (3 : ℝ) * 2 * (t0 - t - 0) ≤ 6 * delta
    linarith [hs.2.trans (min_le_right T delta)]
  have hscalar (t : ℝ) (ht : t ∈ Icc c b) (x : M) :
      (F.connection (t0 - t)).aF x ≤ 18 := by
    calc
      _ ≤ |(F.connection (t0 - t)).aF x| := le_abs_self _
      _ ≤ (3 : ℝ) ^ 2 * (F.connection (t0 - t)).iQ x :=
        bkD _ _
      _ ≤ (3 : ℝ) ^ 2 * 2 :=
        mul_le_mul_of_nonneg_left (kq _ (a5u t ht) x) (sq_nonneg _)
      _ = 18 := by norm_num
  obtain ⟨q0, hq0⟩ := u6m F jo t0 t0 u6l ko
    hL hV hc hcb hb (F.metric 0) p (by norm_num : (0 : ℝ) < 1) hC.le
      (by norm_num : (0 : ℝ) ≤ 18) hnorm hscalar
  refine ⟨q0, ?_⟩
  intro q hq
  have hbc : b - c = delta / 4 := by dsimp only [b, c]; ring
  simpa only [hbc, mul_one, Nat.cast_ofNat] using hq0 q hq
end PoincareMT.Generalized.asS
end
section
open Set Filter MeasureTheory
open scoped Topology intervalIntegral
namespace PoincareMT.k6
open Proofs.M09
variable {E : Type*} [Qh E] [Ql ℝ E] [CompleteSpace E]
theorem oZ9 {f g : ℝ → E} {b d K : ℝ}
    (hd : 0 < d) (hK : 0 ≤ K)
    (hKb : ∀ r ∈ Icc (-1 : ℝ) 1, ‖deriv bvQ r‖ ≤ K)
    (hf : Qp f (Icc (b - 2 * d) b))
    (hg : Qp g (Icc (b - 2 * d) b))
    (hdf : DifferentiableOn ℝ f (Ioo (b - 2 * d) b))
    (hdg : DifferentiableOn ℝ g (Ioo (b - 2 * d) b))
    (hEf : MemLp (deriv f) 2 (volume.restrict (Icc (b - 2 * d) b)))
    (hEg : MemLp (deriv g) 2 (volume.restrict (Icc (b - 2 * d) b)))
    (heq : f b = g b) :
    Qt
        (fun s => ‖deriv (bAF f g (b - 3 * d / 2) (d / 2)) s‖ ^ 2)
        volume (b - 2 * d) (b - d) ∧
      (∫ s in (b - 2 * d)..(b - d),
        ‖deriv (bAF f g (b - 3 * d / 2) (d / 2)) s‖ ^ 2) ≤
        (12 + 48 * K ^ 2) *
          ((∫ s in (b - 2 * d)..b, ‖deriv f s‖ ^ 2) +
            ∫ s in (b - 2 * d)..b, ‖deriv g s‖ ^ 2) := by
  let e := (∫ s in (b - 2 * d)..b, ‖deriv f s‖ ^ 2) +
    ∫ s in (b - 2 * d)..b, ‖deriv g s‖ ^ 2
  let H := fun s => 12 * (‖deriv f s‖ ^ 2 + ‖deriv g s‖ ^ 2) + (48 * K ^ 2 / d) * e
  let B := fun s => ‖deriv (bAF f g (b - 3 * d / 2) (d / 2)) s‖ ^ 2
  have hab : b - 2 * d ≤ b := by linarith
  have hlr : b - 2 * d ≤ b - d := by linarith
  have hright : b - d ≤ b := by linarith
  have hIf : Qt (fun s => ‖deriv f s‖ ^ 2) volume (b - 2 * d) b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      ((memLp_two_iff_integrable_sq_norm hEf.aestronglyMeasurable).mp hEf)
  have hIg : Qt (fun s => ‖deriv g s‖ ^ 2) volume (b - 2 * d) b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      ((memLp_two_iff_integrable_sq_norm hEg.aestronglyMeasurable).mp hEg)
  have hsub : uIcc (b - 2 * d) (b - d) ⊆ uIcc (b - 2 * d) b := by
    rw [uIcc_of_le hlr, uIcc_of_le hab]
    exact Icc_subset_Icc_right hright
  have hif := hIf.mono_set hsub
  have hig := hIg.mono_set hsub
  have hH : Qt H volume (b - 2 * d) (b - d) :=
    ((hif.add hig).const_mul 12).add intervalIntegrable_const
  have hpoint (s : ℝ) (hs : s ∈ Ioo (b - 2 * d) (b - d)) : B s ≤ H s :=
    vD9 hd hK hKb hf hg hdf hdg hEf hEg heq hs
  have hB : Qt B volume (b - 2 * d) (b - d) := by
    apply hH.mono_fun' ((aestronglyMeasurable_deriv _ _).norm.pow 2)
    rw [uIoc_of_le hlr, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    change |B s| ≤ H s
    rw [abs_of_nonneg (sq_nonneg _)]
    exact hpoint s hs
  have hbound := intervalIntegral.integral_mono_on_of_le_Ioo hlr hB hH hpoint
  have oA : (∫ s in (b - 2 * d)..(b - d), H s) =
      12 * ((∫ s in (b - 2 * d)..(b - d), ‖deriv f s‖ ^ 2) +
        ∫ s in (b - 2 * d)..(b - d), ‖deriv g s‖ ^ 2) + 48 * K ^ 2 * e := by
    dsimp only [H]
    rw [intervalIntegral.integral_add ((hif.add hig).const_mul 12) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add hif hig,
      intervalIntegral.integral_const, smul_eq_mul]
    congr 1
    field_simp [hd.ne']
    ring
  have hfle := intervalIntegral.integral_mono_interval le_rfl hlr hright
    (ae_of_all _ (fun s => sq_nonneg ‖deriv f s‖)) hIf
  have hgle := intervalIntegral.integral_mono_interval le_rfl hlr hright
    (ae_of_all _ (fun s => sq_nonneg ‖deriv g s‖)) hIg
  refine ⟨hB, hbound.trans ?_⟩
  rw [oA]
  change _ ≤ (12 + 48 * K ^ 2) * e
  dsimp only [e]
  nlinarith
end PoincareMT.k6
end
section
open Set
open scoped Topology intervalIntegral
namespace PoincareMT.k6
variable {E : Type*} [Qh E] [Ql ℝ E] [CompleteSpace E]
  {a b : ℝ}
theorem o0f (t₀ : Icc a b) (f : ℝ × E → E)
    (hf : Qp f (Icc a b ×ˢ univ)) (φ : C(Icc a b, E))
    (azn : ∀ r : Icc a b, HasDerivWithinAt
      (fun s => φ (projIcc a b (t₀.property.1.trans t₀.property.2) s))
      (f (r.val, φ r)) (Icc a b) r.val) :
    φ = ContinuousMap.const _ (φ t₀) + clc t₀ (b9R f hf φ) := by
  let π : C(ℝ, Icc a b) := ⟨projIcc a b (t₀.property.1.trans t₀.property.2), continuous_projIcc⟩
  let γ : C(ℝ, E) := φ.comp π
  let g : C(ℝ, E) := (b9R f hf φ).comp π
  ext r
  have hderiv (s : ℝ) (hs : s ∈ Ioo (min t₀.val r.val) (max t₀.val r.val)) :
      HasDerivWithinAt γ (g s) (Ioi s) s := by
    have hsab : s ∈ Ioo a b :=
      ⟨(le_min t₀.property.1 r.property.1).trans_lt hs.1,
        hs.2.trans_le (max_le t₀.property.2 r.property.2)⟩
    have hπ : π s = ⟨s, Ioo_subset_Icc_self hsab⟩ :=
      projIcc_of_mem (t₀.property.1.trans t₀.property.2) (Ioo_subset_Icc_self hsab)
    have hg : g s = f (s, φ ⟨s, Ioo_subset_Icc_self hsab⟩) := by
      change f ((π s).val, φ (π s)) = _
      rw [hπ]
    rw [hg]
    exact ((azn ⟨s, Ioo_subset_Icc_self hsab⟩).hasDerivAt
      (Icc_mem_nhds hsab.1 hsab.2)).hasDerivWithinAt
  have avp := intervalIntegral.integral_eq_sub_of_hasDeriv_right γ.continuous.continuousOn
    hderiv (g.continuous.intervalIntegrable t₀.val r.val)
  have hπr : π r.val = r := projIcc_of_mem (t₀.property.1.trans t₀.property.2) r.property
  have hπ₀ : π t₀.val = t₀ := projIcc_of_mem (t₀.property.1.trans t₀.property.2) t₀.property
  change (∫ s in t₀.val..r.val, g s) = φ (π r.val) - φ (π t₀.val) at avp
  rw [hπr, hπ₀] at avp
  change φ r = φ t₀ + clc t₀ (b9R f hf φ) r
  rw [jqQ]
  change φ r = φ t₀ + ∫ s in t₀.val..r.val, g s
  rw [avp, add_sub_cancel]
end PoincareMT.k6
end
section
open Set
open scoped ContDiff
namespace PoincareMT.k6
variable {E : Type*} [Qh E] [Ql ℝ E] [CompleteSpace E]
  {a b : ℝ}
noncomputable def jFZ (t₀ : Icc a b) (f : ℝ × E → E)
    (hf : Qp f (Icc a b ×ˢ univ)) (z : E × C(Icc a b, E)) : C(Icc a b, E) :=
  z.2 - ContinuousMap.const _ z.1 - clc t₀ (b9R f hf z.2)
omit [CompleteSpace E] in
theorem vEQ [FiniteDimensional ℝ E] (hab : a < b)
    (t₀ : Icc a b) (f : ℝ × E → E) (hf : Qi ℝ ∞ f (Icc a b ×ˢ univ)) :
    ContDiff ℝ ∞ (jFZ t₀ f hf.continuousOn) := by
  have hconst : ContDiff ℝ ∞ (fun z : E × C(Icc a b, E) => ContinuousMap.const (Icc a b) z.1) :=
    (ContinuousLinearMap.const (R := ℝ) (M := E) (Icc a b)).contDiff.comp contDiff_fst
  exact (contDiff_snd.sub hconst).sub ((clc t₀).contDiff.comp
    ((jqK (uniqueDiffOn_Icc hab) f hf).comp contDiff_snd))
theorem vEE [FiniteDimensional ℝ E] (hab : a < b)
    (t₀ : Icc a b) (f : ℝ × E → E) (hf : Qi ℝ ∞ f (Icc a b ×ˢ univ))
    (x₀ : E) (φ₀ : C(Icc a b, E))
    (heq : φ₀ = ContinuousMap.const _ x₀ +
      clc t₀ (b9R f hf.continuousOn φ₀))
    (cQ : (b - a) * ‖b9R (M08.auF (Icc a b) univ f)
      (M08.btF (uniqueDiffOn_Icc hab) isOpen_univ f hf).continuousOn
        φ₀‖ < 1) :
    ∃ (σ : E → C(Icc a b, E)) (U : Set E) (W : Set (E × C(Icc a b, E))),
      IsOpen U ∧ x₀ ∈ U ∧ IsOpen W ∧ (x₀, φ₀) ∈ W ∧
      σ x₀ = φ₀ ∧ Qi ℝ ∞ σ U ∧
      (∀ x ∈ U, (x, σ x) ∈ W ∧ σ x = ContinuousMap.const _ x +
        clc t₀ (b9R f hf.continuousOn (σ x))) ∧
      ∀ z ∈ W, (z.2 = ContinuousMap.const _ z.1 +
        clc t₀ (b9R f hf.continuousOn z.2)) ↔ σ z.1 = z.2 := by
  let H := jFZ t₀ f hf.continuousOn
  let L := clc (E := E) t₀
  let A := b9R (M08.auF (Icc a b) univ f)
    (M08.btF (uniqueDiffOn_Icc hab) isOpen_univ f hf).continuousOn φ₀
  let D := Proofs.M09.dSf A
  have hS : HasFDerivAt (b9R f hf.continuousOn) D φ₀ :=
    o0j (uniqueDiffOn_Icc hab) f hf φ₀
  have hH : ContDiff ℝ ∞ H := vEQ hab t₀ f hf
  have hpartial : (fderiv ℝ H (x₀, φ₀)).comp (ContinuousLinearMap.inr ℝ E C(Icc a b, E)) =
      ContinuousLinearMap.id ℝ C(Icc a b, E) - L.comp D := by
    have kL := (hH.differentiable (by simp) (x₀, φ₀)).hasFDerivAt
    have hr : HasFDerivAt (fun φ => H (x₀, φ))
        (ContinuousLinearMap.id ℝ C(Icc a b, E) - L.comp D) φ₀ :=
      ((hasFDerivAt_id φ₀).sub_const (ContinuousMap.const _ x₀)).sub (L.hasFDerivAt.comp φ₀ hS)
    exact (kL.comp φ₀ (hasFDerivAt_prodMk_right x₀ φ₀)).unique hr
  have hnorm : ‖L.comp D‖ < 1 :=
    (L.opNorm_comp_le D).trans_lt
      ((mul_le_mul (vER t₀) (Proofs.M09.lwg A)
        (norm_nonneg D) (sub_nonneg.mpr hab.le)).trans_lt cQ)
  have hinv : ((fderiv ℝ H (x₀, φ₀)).comp
      (ContinuousLinearMap.inr ℝ E C(Icc a b, E))).IsInvertible := by
    rw [hpartial]
    obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one (x := L.comp D) hnorm
    exact ⟨ContinuousLinearEquiv.ofUnit u, hu⟩
  have hzero : H (x₀, φ₀) = 0 := by
    change φ₀ - ContinuousMap.const _ x₀ - L (b9R f hf.continuousOn φ₀) = 0
    rw [sub_sub, sub_eq_zero]
    exact heq
  obtain ⟨σ, U, W, hU, hxU, hW, hxW, hi, hσ, adR, huniq⟩ :=
    Proofs.M09.lwh H hH (x₀, φ₀) hinv
  refine ⟨σ, U, W, hU, hxU, hW, hxW, hi, hσ, ?_, ?_⟩
  · intro x hx
    refine ⟨(adR x hx).1, ?_⟩
    have h := (adR x hx).2
    rw [hzero] at h
    simpa only [H, jFZ, sub_sub, sub_eq_zero] using h
  · intro z hz
    have h := huniq z hz
    rw [hzero] at h
    simpa only [H, jFZ, sub_sub, sub_eq_zero] using h
end PoincareMT.k6
end
section
open Set Filter Metric
open scoped ContDiff Topology
universe u
namespace PoincareMT.k6
variable {E F : Type u} [Qh E] [Ql ℝ E]
  [FiniteDimensional ℝ E] [Qh F] [Ql ℝ F]
  {C : Set ℝ} [CompactSpace C] {U : Set E}
theorem vE6 (hC : UniqueDiffOn ℝ C) (hU : IsOpen U)
    (f : ℝ × E → F) (hf : Qi ℝ ∞ f (C ×ˢ U))
    (Φ : E → C(C, F)) (hΦ : ∀ x ∈ U, ∀ t : C, Φ x t = f (t.val, x)) :
    Qi ℝ ∞ Φ U := by
  intro x hx
  obtain ⟨r, hr, g, _, hg, hgf⟩ := lv9 hU f hf hx
  let L : E →L[ℝ] C(C, E) := ContinuousLinearMap.const ℝ C
  let Ψ : E → C(C, F) := fun y => b9R g hg.continuousOn (L y)
  have hΨ : ContDiff ℝ ∞ Ψ :=
    (jqK hC g hg).comp L.contDiff
  have heq : Φ =ᶠ[𝓝 x] Ψ := by
    filter_upwards [ball_mem_nhds x hr, hU.mem_nhds hx] with y hy hyU
    apply ContinuousMap.ext
    intro t
    exact (hΦ y hyU t).trans (hgf ⟨t.property, ball_subset_closedBall hy⟩).symm
  exact (hΨ.contDiffAt.congr_of_eventuallyEq heq).contDiffWithinAt
theorem vEL (hC : UniqueDiffOn ℝ C) (hU : IsOpen U)
    (f : ℝ × E → F) (hf : Qi ℝ ∞ f (C ×ˢ U)) :
    ∃ Φ : E → C(C, F), Qi ℝ ∞ Φ U ∧
      ∀ x ∈ U, ∀ t : C, Φ x t = f (t.val, x) := by
  have hc : Qp (fun z : E × C => f (z.2.val, z.1)) (U ×ˢ univ) :=
    hf.continuousOn.comp
      ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst).continuousOn
      (fun z hz => ⟨z.2.property, hz.1⟩)
  obtain ⟨Φ, _, hΦ⟩ := o0m
    (fun z : E × C => f (z.2.val, z.1)) hc (0 : C(C, F))
  exact ⟨Φ, vE6 hC hU f hf Φ hΦ, hΦ⟩
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem o0V (E : acB G T x)
    {Z : G.Horizontal x} {s : ℝ} (hz : (Z, s) ∈ aFx G E) :
    let metric := G.e9.q8.toRiemannianMetric
    letI : NormedAddCommGroup (G.Horizontal x) :=
      (metric.toCore x).toNormedAddCommGroupOfTopology
        (metric.continuousAt x) (metric.isVonNBounded x)
    letI : InnerProductSpace ℝ (G.Horizontal x) :=
      .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
    ∃ O : Set G.Point, IsOpen O ∧ E.gamma Z s ∈ O ∧
      ∃ inv : G.Point → G.Horizontal x × ℝ,
        ContMDiffOn (gI n) (𝓘(ℝ, G.Horizontal x × ℝ)) ∞ inv O ∧
        (∀ q ∈ O, inv q ∈ aFx G E) ∧
        ∀ q ∈ O, E.gamma (inv q).1 (inv q).2 = q := by
  let metric := G.e9.q8.toRiemannianMetric
  let : NormedAddCommGroup (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  let : FiniteDimensional ℝ (G.Horizontal x) :=
    VectorBundle.finiteDimensional ℝ (EuclideanSpace ℝ (Fin n)) G.Horizontal x
  have akt := dRZ E hz
  have hpos := fP2 E hz
  have hbij : Function.Bijective (E.differential Z s akt) := by
    obtain ⟨τ, H, _, hZH, hs⟩ := hz.1
    have aBd := (H.bAB Z).mp hZH
    obtain ⟨hτ, hbij, _⟩ := aBd
    change s = Real.sqrt τ at hs
    subst s
    exact hbij
  obtain ⟨b, N, lift, hN, hpN, hlift, hrec, htime, U, hU, hUc, hZU,
    a, c, ha, has, hsc, ajU, fPR, iJ⟩ := vGN E hz
  let C := Icc a c
  let β := fun z : G.Horizontal x × ℝ => lift (E.gamma z.1 z.2)
  have hsC : s ∈ C := ⟨has.le, hsc⟩
  have hβ : ContMDiffOn ((𝓘(ℝ, G.Horizontal x)).prod (𝓘(ℝ, ℝ)))
      (gI n) ∞ β (U ×ˢ C) :=
    hlift.comp (E.dCi.mono (ajU.trans (dRZ E))) fPR
  have eQA (z : G.Horizontal x × ℝ) (hz : z ∈ U ×ˢ C) :
      (G.jN.cylinder b).tol9 (β z) = E.gamma z.1 z.2 :=
    hrec _ (fPR z hz)
  have hqb := oXO E b hU β eQA hZU hsC akt hbij hβ
  have hv : ContMDiff (𝓡 n) (𝓡 n) ∞
      (Subtype.val : G.jN.wA b → EuclideanSpace ℝ (Fin n)) :=
    contMDiff_subtype_val
  have hq : ContDiffOn ℝ ∞ (fun z => (β z).2.val) (U ×ˢ C) := by
    have h := hv.comp_contMDiffOn (fun z hz => (hβ z hz).snd)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h.contDiffOn
  obtain ⟨P, hP, hzP, g, hgf, hgt, hgs⟩ := oXP
    hU hUc (convex_Icc a c) (uniqueDiffOn_Icc (has.trans_le hsc)) hq hZU hsC hqb
  have ih7 : C ∈ 𝓝[{r | 0 ≤ r ∧ T - r ^ 2 ∈ I.domain}] s := by
    have hp : Continuous (fun r : ℝ => (Z, r)) := continuous_const.prodMk continuous_id
    have hpa := (hp.continuousWithinAt (x := s)).tendsto_nhdsWithin
      (show MapsTo (fun r : ℝ => (Z, r)) {r | 0 ≤ r ∧ T - r ^ 2 ∈ I.domain}
        (b1B G T x) from fun _ hr => hr)
    exact mem_of_superset (hpa iJ) (fun _ hr => hr.2)
  obtain ⟨Q, hQ, hpQ, fPS⟩ := oXQ G T E akt hpos ih7
  let χ : G.Point → EuclideanSpace ℝ (Fin n) × ℝ :=
    fun q => ((lift q).2.val, ct8 G T q)
  have hχ : ContMDiffOn (gI n) (𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ)) ∞ χ
      (N ∩ Q) := by
    have h : ContMDiffOn (gI n) ((𝓡 n).prod (𝓘(ℝ, ℝ))) ∞ χ (N ∩ Q) :=
      ((hv.comp_contMDiffOn (fun q hq => (hlift q hq).snd)).mono inter_subset_left).prodMk
        ((oXR G T).mono (fun q hq => (fPS q hq.2).1))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h
  let V := P ∩ (U ×ˢ (univ : Set ℝ))
  have hV : IsOpen V := hP.inter (hU.prod isOpen_univ)
  let O := (N ∩ Q) ∩ χ ⁻¹' (g '' V)
  have hO : IsOpen O := hχ.continuousOn.isOpen_inter_preimage (hN.inter hQ) (g.isOpenMap V hV)
  have fPT : χ (E.gamma Z s) = g (Z, s) := by
    rw [← hgf ⟨hzP, hZU, hsC⟩]
    exact Prod.ext rfl (jEP G T E akt)
  have hpO : E.gamma Z s ∈ O := by
    refine ⟨⟨hpN, hpQ⟩, ?_⟩
    change χ (E.gamma Z s) ∈ g '' V
    rw [fPT]
    exact ⟨(Z, s), ⟨hzP, hZU, mem_univ _⟩, rfl⟩
  let inv := fun q => g.symm (χ q)
  have hinv (q : G.Point) (hq : q ∈ O) : inv q ∈ P ∩ (U ×ˢ C) := by
    obtain ⟨z, hzV, hzχ⟩ := hq.2
    have hze : inv q = z := by dsimp only [inv]; rw [← hzχ, g.symm_apply_apply]
    have ht : z.2 = ct8 G T q := by
      have he := congrArg Prod.snd hzχ
      simpa only [hgt z, χ] using he
    rw [hze]
    exact ⟨hzV.1, hzV.2.1, ht ▸ (fPS q hq.1.2).2⟩
  have himage (q : G.Point) (hq : q ∈ O) : χ q ∈ g '' (P ∩ (U ×ˢ C)) :=
    ⟨inv q, hinv q hq, g.apply_symm_apply _⟩
  refine ⟨O, hO, hpO, inv,
    hgs.contMDiffOn.comp (hχ.mono inter_subset_left) himage,
    fun q hq => ajU (hinv q hq).2, ?_⟩
  intro q hq
  have heq : ((β (inv q)).2.val, (inv q).2) = χ q :=
    (hgf (hinv q hq)).trans (g.apply_symm_apply _)
  have hs : (inv q).2 = ct8 G T q := congrArg Prod.snd heq
  have hβq : β (inv q) = lift q := by
    apply Prod.ext
    · apply Subtype.ext
      have cbh := htime _ (fPR _ (hinv q hq).2)
      have he : G.e9.rW (E.gamma (inv q).1 (inv q).2) =
          G.e9.rW q :=
        (E.clock (inv q).1 (inv q).2 (dRZ E (ajU (hinv q hq).2))).trans
          ((congrArg (fun r : ℝ => T - r ^ 2) hs).trans
            (jEQ G T (fPS q hq.1.2).1.le).2.1)
      exact cbh.trans (he.trans (htime q hq.1.1).symm)
    · exact Subtype.ext (congrArg Prod.fst heq)
  exact (eQA _ (hinv q hq).2).symm.trans
    ((congrArg (G.jN.cylinder b).tol9 hβq).trans (hrec q hq.1.1))
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem vKU (jo : kD.{u})
    (q : G.Point) (b : Module.Basis (Fin n) ℝ (G.Horizontal q))
    (hb : ∀ i j, G.e9.q8.inner q (b i) (b j) =
      if i = j then 1 else 0) :
    (∑ i, arB G.wC q (b i) (b i)) =
      afA G.wC q := by
  let S := G.slices (G.e9.rW q)
  let : Qe (Qa ℝ (Fin n)) S.Point := S.chartedSpace
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : S.Point → Type _) :=
    ⟨S.abN.toRiemannianMetric⟩
  let qs := aOx G.slices q
  let j := S.aoE qs
  let bs := b.map j.symm.toLinearEquiv
  have hbs : Orthonormal ℝ bs := by
    apply orthonormal_iff_ite.mpr
    intro i k
    change S.abN.inner qs (bs i) (bs k) = _
    rw [S.ahN]
    simpa only [bs, j, S, qs, aOx, Module.Basis.map_apply,
      ContinuousLinearEquiv.coe_toLinearEquiv,
      ContinuousLinearEquiv.apply_symm_apply] using hb i k
  have h := Proofs.M09.jFi jo
    (G.wC.at1 (G.e9.rW q)) qs (bs.toOrthonormalBasis hbs)
  simpa only [Module.Basis.coe_toOrthonormalBasis, bs, j, S, qs, aOx,
    Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
    arB, afA] using h
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {C : Type u} [Qb C]
  [Qe (Qa ℝ (Fin n)) C] [Qf (𝓡 n) ∞ C]
  [T3Space C] [Qn C] [SecondCountableTopology C]
  [Qk C] [Qq C] {K : mO}
  {e : auf G.e9 (G.oZ.interval K) C}
  {g : aPa e} {F : bY n C K.domain} {iE : ℝ}
  (t₀ : (G.oZ.interval K).Point) (c₀ : C)
  (D : ctB G C K e g F t₀.val iE)
private theorem vJS {T a b : ℝ} {x y : G.Point}
    {Z : G.Horizontal x} (h : a = b) (P : aIj G T a x y Z) :
    (h ▸ P : aIj G T b x y Z).path.curve = P.path.curve := by
  cases h
  rfl
theorem vJT
    {τ : ℝ} {y : G.Point} (A : apa F t₀.val iE c₀)
    (W : Qd (𝓡 n) c₀)
    (p : zH G t₀.val 0 τ (e.tol9 (t₀, c₀)) y)
    (R : agU G p) (hmax : τ < iE)
    (hc : ∀ s ∈ Icc 0 τ, p.curve s ∈ range e.tol9)
    (aak : EqOn (D.bqN 0 τ _ y p hc).curve (A.gamma W) (Icc 0 τ)) :
    ∃ h : R.curve 0 = e.tol9 (t₀, c₀),
      h ▸ R.zP 0 = (2 : ℝ) • g.abS t₀ c₀ W := by
  let q := D.bqN 0 τ _ y p hc
  let θ : ℝ → (G.oZ.interval K).Point := fun s =>
    jGw (G.oZ.interval K) t₀ t₀.val (s ^ 2)
  have hsq {s : ℝ} (hs : s ∈ nU 0 τ) : s ^ 2 ∈ Icc 0 τ := by
    have hs0 : 0 ≤ s := by simpa only [nU, Real.sqrt_zero] using hs.1
    refine ⟨sq_nonneg s, ?_⟩
    have hle : s ≤ Real.sqrt τ := hs.2
    nlinarith [Real.sq_sqrt p.ad4.le, Real.sqrt_nonneg τ]
  have ijT {s : ℝ} (hs : s ∈ nU 0 τ) :
      (θ s).val = t₀.val - s ^ 2 :=
    o19 (G.oZ.interval K) t₀ t₀.val (q.agF _ (hsq hs))
  have djv : Qc (𝓘(ℝ, ℝ)) (𝓡∂ 1) ∞ θ (nU 0 τ) := by
    apply eQR
    exact (contMDiff_const.sub (contMDiff_id.pow 2)).contMDiffOn.congr
      (fun _ hs => ijT hs)
  have hzero : (0 : ℝ) ∈ nU 0 τ := by
    simp only [nU, Real.sqrt_zero, mem_Icc, le_refl, true_and]
    exact Real.sqrt_nonneg τ
  apply vJU e g t₀ c₀ A W p R hmax θ
    (by simpa only [θ, zero_pow (by decide : 2 ≠ 0)] using
      vJV                            (G.oZ.interval K) t₀)
    ((djv 0 hzero).mdifferentiableWithinAt (by simp))
  intro s hs
  have hs0 : 0 ≤ s := by simpa only [nU, Real.sqrt_zero] using hs.1
  have lB : (⟨t₀.val - s ^ 2, q.agF _ (hsq hs)⟩ :
      (G.oZ.interval K).Point) = θ s := Subtype.ext (ijT hs).symm
  have aJh : s < Real.sqrt iE := hs.2.trans_lt (Real.sqrt_lt_sqrt p.ad4.le hmax)
  calc
    R.curve s = p.curve (s ^ 2) := R.agrees s hs
    _ = e.tol9 (⟨t₀.val - s ^ 2, q.agF _ (hsq hs)⟩, q.curve (s ^ 2)) :=
      (D.gxr 0 τ _ y p hc _ (hsq hs)).symm
    _ = e.tol9 (θ s, A.wJ W s) := by
      rw [lB, aak (hsq hs), A.azL W s ⟨hs0, aJh⟩]
theorem o2a
    (bPC : d8V G)
    (E : acB G t₀.val (e.tol9 (t₀, c₀)))
    {τ : ℝ} {y : G.Point} (A : apa F t₀.val iE c₀)
    (W : Qd (𝓡 n) c₀)
    (p : zH G t₀.val 0 τ (e.tol9 (t₀, c₀)) y)
    (hp : ajV p) (hmax : τ < iE)
    (hc : ∀ s ∈ Icc 0 τ, p.curve s ∈ range e.tol9)
    (aak : EqOn (D.bqN 0 τ _ y p hc).curve (A.gamma W) (Icc 0 τ)) :
    (g.abS t₀ c₀ W, Real.sqrt τ) ∈ E.domain ∧
      EqOn p.curve (fun s => E.gamma (g.abS t₀ c₀ W) (Real.sqrt s))
        (Icc 0 τ) := by
  obtain ⟨E₀, atM⟩ := bPC.idl _ _ _ _ _ p hp
  obtain ⟨R, S, aek⟩ := bPC.idm _ _ _ _ _ p E₀ atM
  let P : aIj G t₀.val τ (e.tol9 (t₀, c₀)) y
      (g.abS t₀ c₀ W) :=
    { path := p
      adZ := R
      extension := S
      euler := aek
      bSZ := vJT t₀ c₀ D A W p R hmax hc aak }
  have hsq : (Real.sqrt τ) ^ 2 = τ := Real.sq_sqrt p.ad4.le
  let P' : aIj G t₀.val ((Real.sqrt τ) ^ 2)
      (e.tol9 (t₀, c₀)) y (g.abS t₀ c₀ W) := hsq.symm ▸ P
  have hpos : 0 < Real.sqrt τ := Real.sqrt_pos.mpr p.ad4
  refine ⟨(E.dnr _ _ hpos).mpr ⟨y, ⟨P'⟩⟩, ?_⟩
  have h := E.gzA _ _ hpos y P'
  rw [show P'.path.curve = p.curve from vJS hsq.symm P, hsq] at h
  exact h
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  (b : G.jN.index)
  (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b)
  (α β : ℝ → G.Point)
theorem vIw {U : Set G.Point} (hU : IsOpen U)
    (hlift : Qc (gI n) (gI n) ∞ lift U)
    {k : ℕ∞ω} (hk : k ≤ ∞) {A B c r d : ℝ} (hd : 0 < d) (hdr : 2 * d < r)
    (hα : Qc (𝓘(ℝ, ℝ)) (gI n) k α (Ioo A c))
    (hβ : Qc (𝓘(ℝ, ℝ)) (gI n) k β (Ioo (c - r) B))
    (hαU : ∀ s ∈ Icc (c - r) c, α s ∈ U)
    (hβU : ∀ s ∈ Icc (c - r) c, β s ∈ U)
    (vIG : ∀ s ∈ Icc (c - r) c,
      (G.jN.cylinder b).tol9 (lift (α s)) = α s)
    (eQA : ∀ s ∈ Icc (c - r) c,
      (G.jN.cylinder b).tol9 (lift (β s)) = β s)
    (htime : ∀ s ∈ Icc (c - r) c, (lift (α s)).1 = (lift (β s)).1)
    (hmem : ∀ s ∈ Ioo (c - r) c,
      Proofs.M09.bAF (fun t => (lift (α t)).2.val)
        (fun t => (lift (β t)).2.val) (c - 3 * d / 2) (d / 2) s ∈ G.jN.wA b) :
    Qc (𝓘(ℝ, ℝ)) (gI n) k
      (cmF b lift α β c r d) (Ioo A B) := by
  intro s hs
  by_cases hl : s < c - 2 * d
  · have hsc : s < c := by linarith
    have hreg := (hα s ⟨hs.1, hsc⟩).contMDiffAt (isOpen_Ioo.mem_nhds ⟨hs.1, hsc⟩)
    have heq : cmF b lift α β c r d =ᶠ[𝓝 s] α := by
      filter_upwards [gt_mem_nhds hl] with t ht
      exact lxB b lift α β hd vIG htime ht.le
    exact (hreg.congr_of_eventuallyEq heq).contMDiffWithinAt
  by_cases hr : c - d < s
  · have hcs : c - r < s := by linarith
    have hreg := (hβ s ⟨hcs, hs.2⟩).contMDiffAt (isOpen_Ioo.mem_nhds ⟨hcs, hs.2⟩)
    have heq : cmF b lift α β c r d =ᶠ[𝓝 s] β := by
      filter_upwards [lt_mem_nhds hr] with t ht
      exact lxC b lift α β hd hdr eQA ht.le
    exact (hreg.congr_of_eventuallyEq heq).contMDiffWithinAt
  have hsJ : s ∈ Ioo (c - r) c :=
    ⟨by linarith [not_lt.mp hl], by linarith [not_lt.mp hr]⟩
  have heq : cmF b lift α β c r d =ᶠ[𝓝 s]
      cbl b lift α β (c - 3 * d / 2) (d / 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hsJ] with t ht
    exact ijP b lift α β ⟨ht.1.le, ht.2⟩
  have hreg := vIH b lift α β hU hlift hk
    ((hα s ⟨hs.1, hsJ.2⟩).contMDiffAt (isOpen_Ioo.mem_nhds ⟨hs.1, hsJ.2⟩))
    ((hβ s ⟨hsJ.1, hs.2⟩).contMDiffAt (isOpen_Ioo.mem_nhds ⟨hsJ.1, hs.2⟩))
    (hαU s (Ioo_subset_Icc_self hsJ)) (hβU s (Ioo_subset_Icc_self hsJ)) (hmem s hsJ)
  exact (hreg.congr_of_eventuallyEq heq).contMDiffWithinAt
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6.cIR
open Proofs.M09
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ c : ℝ} {x y : G.Point}
  {q : zH G T τ₁ τ₂ x y}
  {p : zH G T τ₁ c x (q.curve c)} (D : cIR q p)
private noncomputable local instance cIM :
    Qh (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance cA5 :
    Ql ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private noncomputable local instance c1t :
    Qh
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance cA6 :
    Ql ℝ
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem vIC (j5 : aaM.{u} n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a d : ℝ, ∀ s ∈ Ioo (c - D.radius) c,
      ‖aD5 G (cbl D.index D.lift p.curve q.curve a d)
        (aEb G (cbl D.index D.lift p.curve q.curve a d)) s‖ ≤
      C * (1 + ‖deriv (bAF (fun t => (D.lift (p.curve t)).2.val)
        (fun t => (D.lift (q.curve t)).2.val) a d) s‖ ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := D.vID j5
  refine ⟨C, hC, ?_⟩
  intro a d s hs
  have hp : s ∈ Ioo τ₁ c := ⟨D.c1x.trans hs.1, hs.2⟩
  have hq : s ∈ Ioo τ₁ τ₂ :=
    ⟨hp.1, by linarith [hs.2, D.radius_pos, D.eQ4]⟩
  have aMf : s ∈ Icc (c - D.radius) (c + D.radius) :=
    ⟨hs.1.le, by linarith [hs.2, D.radius_pos]⟩
  have lB := (D.ijN _ (D.d9j s aMf)).trans
    (q.ay6 s (Ioo_subset_Icc_self hq))
  have hmem := D.o1A a d (Ioo_subset_Icc_self hs)
  rw [vIu D.index D.lift p.curve q.curve
    (D.lift (q.curve c)).2 D.lxA D.et9
    ((p.a2Y s hp).contMDiffAt (isOpen_Ioo.mem_nhds hp))
    ((q.a2Y s hq).contMDiffAt (isOpen_Ioo.mem_nhds hq))
    (D.fiG s (Ioo_subset_Icc_self hs))
    (D.d9j s aMf) (D.dnt hmem) lB]
  let v := bAF (fun t => (D.lift (p.curve t)).2.val)
    (fun t => (D.lift (q.curve t)).2.val) a d
  let B := bTo (G.jN.wA D.index)
    (G.jN.metric D.index).metric T (D.lift (q.curve c)).2 (s, v s)
  let V := cgH D.index (fun t => (D.lift (q.curve t)).1)
    (D.lift (q.curve c)).2 (s, v s)
  obtain ⟨hB, hV⟩ := hbound s aMf (v s) hmem
  change ‖B (deriv v s) (deriv v s) / 2 + V‖ ≤ C * (1 + ‖deriv v s‖ ^ 2)
  have aOh := B.le_of_opNorm₂_le_of_le hB (le_refl ‖deriv v s‖) (le_refl ‖deriv v s‖)
  have hsum := norm_add_le (B (deriv v s) (deriv v s) / 2) V
  norm_num only [norm_div, Real.norm_ofNat] at hsum
  nlinarith [mul_nonneg hC (sq_nonneg ‖deriv v s‖)]
end PoincareMT.k6.cIR
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
private theorem vyG (q : G.Point) {t : ℝ}
    (ht : G.e9.rW q = t) :
    -(G.wC.at1 (G.e9.rW q)).laplacian
        (G.wC.at1 (G.e9.rW q)).aF
        (aOx G.slices q) -
      2 * (G.wC.at1 (G.e9.rW q)).z6
        (aOx G.slices q) =
    -(G.wC.at1 t).laplacian
        (G.wC.at1 t).aF ⟨q, ht⟩ -
      2 * (G.wC.at1 t).z6 ⟨q, ht⟩ := by
  subst t
  rfl
theorem vyH (b : G.jN.index)
    (v8 : aR5.{u, 0} G.wC G.oZ)
    (jo : kD.{0})
    (hscalar : Qj (gI n) 𝓘(ℝ) ∞
      (afA G.wC))
    (W : aZN G.wC
      (G.jN.cylinder b) (G.jN.metric b))
    (t : (G.oZ.interval (G.jN.interval b)).Point)
    (x : G.jN.wA b) :
    aQB G (afA G.wC)
        ((G.jN.cylinder b).tol9 (t, x)) =
      -(G.wC.at1 t.val).laplacian
          (G.wC.at1 t.val).aF
          (aFR (G.jN.cylinder b).toaFv
            G.slices t x) -
        2 * (G.wC.at1 t.val).z6
          (aFR (G.jN.cylinder b).toaFv
            G.slices t x) := by
  let K := G.jN.interval b
  let T := G.oZ.interval K
  let e := (G.jN.cylinder b).toaFv
  have H := dop b v8 W
  have hd := lkE e t x
    (hscalar.mdifferentiableAt (by simp))
  have heq (s : ℝ) (hs : s ∈ K.domain) :
      (W.flow.connection s).aF x =
        afA G.wC (e.tol9 (T.aD4 s, x)) := by
    have h := H.scalar_eq (T.aD4 s) x
    rwa [T.cgb hs] at h
  have hd' := hd.congr heq (heq t.val t.property)
  have ho := jo.ay4 n (G.jN.wA b) K.domain
    W.flow t.val t.property x
  have hderiv := (gxf K t).eq_deriv K.domain hd' ho
  have aev : clX e t x =
      G.e9.ajt ((G.jN.cylinder b).tol9 (t, x)) := by
    unfold clX
    rw [mfderiv_prod_eq_add_apply (e.smooth.mdifferentiableAt (by simp)),
      map_zero, add_zero]
    exact (G.jN.cylinder b).bqJ t x
  rw [aev] at hderiv
  calc
    _ = -((W.flow.connection t.val).laplacian (W.flow.connection t.val).aF x +
        2 * (W.flow.connection t.val).z6 x) :=
      congrArg (fun r : ℝ => -r) hderiv
    _ = _ := by
      rw [vyI H hscalar t x, vyJ H t x]
      ring
theorem vyK (jo : kD.{0})
    (j5 : aaM.{u} n) (q : G.Point) :
    let D := G.wC.at1 (G.e9.rW q)
    let qs := aOx G.slices q
    aQB G (afA G.wC) q =
      -D.laplacian D.aF qs - 2 * D.z6 qs := by
  have v8 := j5.bjb X time I G.e9 G.slices
    G.oZ G.jN G.wC
  have hscalar := ((j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC).bdO
  obtain ⟨b, ⟨t, x⟩, rfl⟩ := G.jN.covers q
  obtain ⟨W⟩ := cmy b v8
  dsimp only
  rw [vyG _ ((G.jN.cylinder b).asE (t, x))]
  exact vyH b v8 jo hscalar W t x
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T a b : ℝ} {x y : G.Point} {p : zH G T a b x y}
  (R : agU G p)
theorem vxh (s : ℝ)
    (Y W : G.Horizontal (R.curve s)) :
    let q := aOx G.slices (R.curve s)
    let D := G.wC.at1 (G.e9.rW (R.curve s))
    let j := (G.slices (G.e9.rW (R.curve s))).aoE q
    cRS R s Y Y W W =
      gzD D q s (j.symm (R.zP s)) (j.symm Y) (j.symm W) := by
  let q := aOx G.slices (R.curve s)
  let S := G.slices (G.e9.rW (R.curve s))
  let D := G.wC.at1 (G.e9.rW (R.curve s))
  let j := S.aoE q
  have hm := S.ahN q (j.symm W) (j.symm W)
  dsimp only [j, S, q, aOx] at hm
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hm
  have hR := D.ayW q (j.symm Y) (j.symm (R.zP s))
    (j.symm Y) (j.symm (R.zP s))
  unfold cRS gzD
  simp only [dRX, add_sub_cancel_right]
  change G.e9.q8.inner (R.curve s) W W -
      D.jW q (j.symm Y) (j.symm (R.zP s))
        (j.symm Y) (j.symm (R.zP s)) +
      2 * s * aOD D q (j.symm (R.zP s)) (j.symm Y)
        (j.symm Y) + 2 * s ^ 2 * D.k8 D.aF q (j.symm Y) (j.symm Y) -
      4 * s * aOD D q (j.symm Y) (j.symm (R.zP s))
        (j.symm Y) = _
  rw [hR]
  change _ = S.abN.inner q (j.symm W) (j.symm W) + _ + _ - _ + _
  dsimp only [D, j, S, q, aOx]
  rw [hm]
  ring
theorem vxi
    (jo : kD.{u}) (s : ℝ)
    (e : Module.Basis (Fin n) ℝ (G.Horizontal (R.curve s)))
    (he : ∀ i j, G.e9.q8.inner (R.curve s) (e i) (e j) =
      if i = j then 1 else 0) (f fp : ℝ)
    (W : Fin n → G.Horizontal (R.curve s))
    (hW : ∀ i v, G.e9.q8.inner (R.curve s) (W i) v =
      fp * G.e9.q8.inner (R.curve s) (e i) v -
        2 * s * f * arB G.wC (R.curve s) (e i) v) :
    let q := aOx G.slices (R.curve s)
    let D := G.wC.at1 (G.e9.rW (R.curve s))
    (∑ i, cRS R s (f • e i) (f • e i) (W i) (W i)) =
      (n : ℝ) * fp ^ 2 - 4 * s * f * fp * afA G.wC (R.curve s) +
        f ^ 2 * (4 * s ^ 2 * D.z6 q +
          2 * s ^ 2 * D.laplacian D.aF q -
            arB G.wC (R.curve s) (R.zP s)
              (R.zP s)) := by
  let S := G.slices (G.e9.rW (R.curve s))
  let : ChartedSpace (EuclideanSpace ℝ (Fin n)) S.Point := S.chartedSpace
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : S.Point → Type _) :=
    ⟨S.abN.toRiemannianMetric⟩
  let q := aOx G.slices (R.curve s)
  let D := G.wC.at1 (G.e9.rW (R.curve s))
  let j := S.aoE q
  let es := e.map j.symm.toLinearEquiv
  have hes : Orthonormal ℝ es := by
    apply orthonormal_iff_ite.mpr
    intro i k
    change S.abN.inner q (es i) (es k) = _
    rw [S.ahN]
    simpa only [es, j, S, q, aOx, Module.Basis.map_apply,
      ContinuousLinearEquiv.coe_toLinearEquiv,
      ContinuousLinearEquiv.apply_symm_apply] using he i k
  have hWs (i : Fin n) (v : TangentSpace (𝓡 n) q) :
      S.abN.inner q (j.symm (W i)) v =
        fp * S.abN.inner q (es i) v - 2 * s * f * D.e4 q (es i) v := by
    rw [S.ahN, S.ahN]
    simpa only [es, j, S, q, D, aOx, Module.Basis.map_apply,
      ContinuousLinearEquiv.coe_toLinearEquiv,
      ContinuousLinearEquiv.apply_symm_apply, arB,
      ContinuousLinearEquiv.symm_apply_apply] using hW i (j v)
  have ht := vxj jo D q s
    (j.symm (R.zP s)) f fp (es.toOrthonormalBasis hes)
    (fun i => j.symm (W i)) (by simpa only [Module.Basis.coe_toOrthonormalBasis] using hWs)
  simp_rw [vxh R]
  dsimp only [Module.Basis.coe_toOrthonormalBasis, es, j, S, q, D, aOx,
    Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
    afA, arB] at ht ⊢
  simp only [Module.Basis.coe_toOrthonormalBasis, Module.Basis.map_apply,
    ContinuousLinearEquiv.coe_toLinearEquiv] at ht
  refine Eq.trans ?_ ht
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun v => gzD D q s (j.symm (R.zP s)) v
    (j.symm (W i))) (j.symm.map_smul f (e i))
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T a b : ℝ} {x y x' y' : G.Point}
  {p : zH G T a b x y} {R : agU G p}
  {q : zH G T a b x' y'}
private theorem fPZ {x y : G.Point} (h : x = y)
    {v : G.Horizontal x} {w : G.Horizontal y} (hv : HEq v w) :
    G.e9.q8.inner x v v = G.e9.q8.inner y w w := by
  cases h
  cases hv
  rfl
theorem oZL (V : aoo G p R)
    (S : agU G q) {u : ℝ} (hu : u ∈ V.afZ)
    (heq : EqOn (fun r => V.wJ r u) S.curve (nU a b)) :
    a5G V u = ag5 G q := by
  rw [jE3 V hu, ← fPU S]
  apply intervalIntegral.integral_congr_Ioo_of_le (Real.sqrt_le_sqrt p.ad4.le)
  intro r hr
  have hrC : r ∈ nU a b := Ioo_subset_Icc_self hr
  have hv := d9d (G := G) heq hrC
  rw [fQr S Subset.rfl hrC
    (uniqueDiffOn_Icc (Real.sqrt_lt_sqrt q.akW q.ad4) r hrC)] at hv
  have hi := fPZ (heq hrC) hv
  have hpoint : V.wJ r u = S.curve r := heq hrC
  change aME V (r, u) = bI0 S r
  unfold aME bI0
  change 2 * r ^ 2 * afA G.wC (V.wJ r u) +
      (1 / 2 : ℝ) * G.e9.q8.inner (V.wJ r u)
        (bcs G (fun t => V.wJ t u)
          (nU a b) r)
        (bcs G (fun t => V.wJ t u)
          (nU a b) r) = _
  rw [hi, hpoint]
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
private theorem luP
    (F : ∀ q, G.Horizontal q → G.Horizontal q → G.Horizontal q → ℝ)
    {q r : G.Point} (h : q = r)
    {P DP W : G.Horizontal q} {P' DP' W' : G.Horizontal r}
    (hP : HEq P P') (hDP : HEq DP DP') (hW : HEq W W') :
    F q P DP W = F r P' DP' W' := by
  cases h
  cases hP
  cases hDP
  cases hW
  rfl
variable {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  (R : agU G p) (b : G.jN.index)
theorem vAn
    (v8 : aR5.{u, 0} G.wC G.oZ)
    (W : aZN G.wC (G.jN.cylinder b) (G.jN.metric b))
    (jo : kD.{0}) (x₀ : G.jN.wA b)
    {a c t₀ : ℝ} (hac : a < c) (hsub : Icc a c ⊆ nU τ₁ τ₂)
    {β : ℝ → (G.oZ.interval (G.jN.interval b)).Point ×
      G.jN.wA b}
    (hβ : Qc (𝓘(ℝ, ℝ)) (gI n) ∞ β (Icc a c))
    (hrec : ∀ s ∈ Icc a c, (G.jN.cylinder b).tol9 (β s) = R.curve s)
    (lB : ∀ s ∈ Icc a c, (β s).1.val = T - s ^ 2)
    (ht₀ : t₀ ∈ Icc a c) (P₀ : G.Horizontal (R.curve t₀)) :
    ∃ P : ∀ s, G.Horizontal (R.curve s),
      bFV R a c P ∧ P t₀ = P₀ := by
  let C := Icc a c
  let q := fun s => (β s).2.val
  have hq := dou b hβ
  have hmem : MapsTo q C (extChartAt (𝓡 n) x₀).target := by
    intro s hs
    have hsrc : (β s).2 ∈ (extChartAt (𝓡 n) x₀).source := by
      rw [extChartAt_source, (G.jN.wA b).bAE]
      exact mem_univ _
    have he : extChartAt (𝓡 n) x₀ (β s).2 = (β s).2.val := by
      rw [extChartAt_coe]
      rfl
    simpa only [he] using (extChartAt (𝓡 n) x₀).map_source hsrc
  have htime (s : ℝ) (hs : s ∈ C) : T - s ^ 2 ∈ (G.jN.interval b).domain := by
    rw [← lB s hs]
    exact (β s).1.property
  obtain ⟨v₀, hv₀⟩ := fQd b (hrec t₀ ht₀) P₀
  obtain ⟨v, hv₀', hv, hvd⟩ := vAt W.flow T x₀
    hac htime hq hmem ht₀ v₀
  let P := eQL b hrec v
  have hP := jFd b hβ hrec hv
  obtain ⟨E⟩ := dok hac hP
  have d4Z := fun s hs => fig b hrec v (s := s) hs
  have eQM (s : ℝ) (hs : s ∈ C) (Z : G.Horizontal (R.curve s)) :
      G.e9.q8.inner (R.curve s)
        (as7 G R.curve C P E s) Z =
          -(2 * s) * arB G.wC (R.curve s) (P s) Z := by
    obtain ⟨w, hw⟩ := fQd b (hrec s hs) Z
    have hDP := dR7 b v8 W T x₀ hβ hrec
      lB E v d4Z hs (uniqueDiffOn_Icc hac s hs)
    let d := derivWithin v C s + M08.aEa W.flow T x₀ C (s, q s)
      (derivWithin q C s) (v s)
    let φ := fun (z : G.Point) (P DP Z : G.Horizontal z) =>
      G.e9.q8.inner z DP Z + 2 * s * arB G.wC z P Z
    have ad5 := luP φ (hrec s hs).symm (d4Z s hs) hDP hw
    have d7 := eua b W T x₀ (β s).2 s (β s).1
      (lB s hs).symm d w
    have vAu := luQ b v8 W jo T hac
      htime x₀ (β s).2 hs (β s).1 (lB s hs).symm (v s) w
    have hd : derivWithin v C s =
        -M08.aEa W.flow T x₀ C (s, q s) (derivWithin q C s) (v s) -
          (1 / 2 : ℝ) • M08.dow W.flow T x₀ (s, q s)
            (M08.aYK C (extChartAt (𝓡 n) x₀).target
              (M08.ac9 W.flow T x₀) (s, q s) (v s)) := by
      exact (hvd s hs).derivWithin (uniqueDiffOn_Icc hac s hs)
    have jU : M08.ac9 W.flow T x₀ (s, q s) d w +
        (1 / 2 : ℝ) * M08.aYK C (extChartAt (𝓡 n) x₀).target
          (M08.ac9 W.flow T x₀) (s, q s) (v s) w = 0 := by
      dsimp only [d]
      rw [hd]
      simp only [map_add, map_sub, map_neg, map_smul, add_apply, sub_apply, neg_apply,
        smul_apply, smul_eq_mul]
      rw [M08.jFe W.flow T x₀ (z := (s, q s)) (hmem hs)]
      ring
    change G.e9.q8.inner (R.curve s)
        (as7 G R.curve C P E s) Z +
        2 * s * arB G.wC (R.curve s) (P s) Z = _ at ad5
    dsimp only [φ] at ad5
    change _ = G.e9.q8.inner _ _ _ at d7
    change M08.ac9 W.flow T x₀ (s, q s) d w = _ at d7
    change M08.aYK C (extChartAt (𝓡 n) x₀).target
      (M08.ac9 W.flow T x₀) (s, q s) (v s) w = _ at vAu
    linarith
  refine ⟨P, ⟨hac, hsub, hP, E, eQM⟩, ?_⟩
  have hP₀ := d4Z t₀ ht₀
  rw [hv₀'] at hP₀
  exact eq_of_heq (hP₀.trans hv₀.symm)
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T a b : ℝ} {x y : G.Point} {p : zH G T a b x y}
  {R : agU G p}
private theorem fP9 {q r : G.Point} (h : q = r)
    {v : G.Horizontal q} {w : G.Horizontal r} (hv : HEq v w) : v.val = w.val := by
  cases h
  exact congrArg Subtype.val (eq_of_heq hv)
theorem vAf (D : luI R)
    (Y : ∀ s, G.Horizontal (R.curve s))
    (hY : Qc (𝓘(ℝ, ℝ))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun s => Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (R.curve s) (Y s))
        (nU a b))
    (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hsupport : tsupport ρ ⊆ D.dR6) :
    ∃ η : ℝ → Qa ℝ (Fin n),
      Qi ℝ ∞ η (nU a b) ∧
      tsupport η ⊆ D.dR6 ∧
      (∀ s ∈ nU a b,
        ((G.jN.metric D.gauge).abS
          (D.lift (R.curve s)).1 (D.lift (R.curve s)).2 (η s)).val =
            ρ s • (Y s).val) ∧
      ∀ s ∈ nU a b, Y s = 0 → η s = 0 := by
  have hβ : Qc (𝓘(ℝ, ℝ)) (gI n) ∞
      (fun s => D.lift (R.curve s)) (nU a b ∩ D.dR6) :=
    D.et9.comp (R.smooth.mono (inter_subset_left.trans R.adn)) D.luK
  have hrec (s : ℝ) (hs : s ∈ nU a b ∩ D.dR6) :
      (G.jN.cylinder D.gauge).tol9 (D.lift (R.curve s)) = R.curve s :=
    D.z7 _ (D.luK s hs)
  obtain ⟨f, hf, aaL⟩ := dR8 D.gauge hβ hrec Y
    (hY.mono inter_subset_left)
  let η := fun s => ρ s • f s
  have hη : Qi ℝ ∞ η (nU a b) :=
    vAG D.luJ hρ hf hsupport
  have dN1 : tsupport η ⊆ D.dR6 :=
    (tsupport_smul_subset_left ρ f).trans hsupport
  have hvalue (s : ℝ) (hs : s ∈ nU a b) :
      ((G.jN.metric D.gauge).abS
        (D.lift (R.curve s)).1 (D.lift (R.curve s)).2 (η s)).val = ρ s • (Y s).val := by
    by_cases hz : ρ s = 0
    · simp only [η, hz, zero_smul, map_zero, Submodule.coe_zero]
    · have hs' := hsupport (subset_tsupport ρ (Function.mem_support.mpr hz))
      have hv := fP9 (hrec s ⟨hs, hs'⟩).symm (aaL s ⟨hs, hs'⟩)
      simp only [η, map_smul, Submodule.coe_smul, ← hv]
  refine ⟨η, hη, dN1, hvalue, ?_⟩
  intro s hs hz
  have hv := hvalue s hs
  rw [hz, Submodule.coe_zero, smul_zero] at hv
  apply ((G.jN.metric D.gauge).abS
    (D.lift (R.curve s)).1 (D.lift (R.curve s)).2).injective
  rw [map_zero]
  exact Subtype.ext hv
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} (p : zH G T τ₁ τ₂ x y)
  (b : G.jN.index)
  (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b) (x₀ : G.jN.wA b)
private noncomputable local instance cIM :
    Qh (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance cA5 :
    Ql ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private noncomputable local instance c1t :
    Qh
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance cA6 :
    Ql ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private noncomputable local instance d9a :
    Qh (Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance euf :
    Ql ℝ (Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem vA4
    (v8 : ao8.{0} n) (j5 : aaM.{u} n)
    (E : ahK G p.curve (Ioo τ₁ τ₂) p.zP)
    (atM : ∀ t ∈ Ioo τ₁ τ₂, ∀ W : G.Horizontal (p.curve t),
      cRR G p E t W = 0)
    {U : Set G.Point} (hU : IsOpen U)
    (hlift : ContMDiffOn (gI n) (gI n) ∞ lift U)
    (hright : ∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q)
    {J : Set ℝ} (hJ : IsOpen J) (hJsub : J ⊆ Ioo τ₁ τ₂)
    (hsrc : ∀ t ∈ J, p.curve t ∈ U) :
    let u := fun t => (lift (p.curve t)).2.val
    let B := bTo (G.jN.wA b) (G.jN.metric b).metric T x₀
    let V := cgH b (fun t => (lift (p.curve t)).1) x₀
    ContDiffOn ℝ ∞ u J ∧ ∀ t ∈ J,
      HasDerivAt (fun s => M08.aPc (B (s, u s)) (deriv u s))
        (M08.aQC (M08.aAB B (t, u t))
          (M08.aAB V (t, u t)) (deriv u t)) t := by
  let u := fun t => (lift (p.curve t)).2.val
  let B := bTo (G.jN.wA b) (G.jN.metric b).metric T x₀
  let V := cgH b (fun t => (lift (p.curve t)).1) x₀
  let P := fun t => M08.aPc (B (t, u t)) (deriv u t)
  have hL := hlift.comp ((oY1 p E).mono hJsub) hsrc
  have hval : ContMDiff (𝓡 n) (𝓡 n) ∞
      (Subtype.val : G.jN.wA b → EuclideanSpace ℝ (Fin n)) := contMDiff_subtype_val
  have oD : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓡 n) ∞
      (fun t => (lift (p.curve t)).2) J := fun t ht => (hL t ht).snd
  have hu : ContDiffOn ℝ ∞ u J := (hval.comp_contMDiffOn oD).contDiffOn
  have hq : ContDiffOn ℝ ∞ (deriv u) J := hu.deriv_of_isOpen hJ (by simp)
  let Ω := J ×ˢ (G.jN.wA b : Set (EuclideanSpace ℝ (Fin n)))
  have hpos : ∀ t ∈ J, 0 < t := fun _ ht => p.akW.trans_lt (hJsub ht).1
  have htime : ∀ t ∈ J, T - t ∈ (G.jN.interval b).domain := by
    intro t ht
    rw [← c1u p b lift hright (Ioo_subset_Icc_self (hJsub ht)) (hsrc t ht)]
    exact (lift (p.curve t)).1.property
  have hB : ContDiffOn ℝ ∞ B Ω := gzY
    (G.jN.wA b) (G.jN.metric b).metric (G.jN.metric b).smooth
      T x₀ hpos htime
  have hP : ContDiffOn ℝ ∞ P J :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearEquiv.contDiff
      |>.comp_contDiffOn ((hB.comp (contDiffOn_id.prodMk hu)
        (fun t ht => ⟨ht, (lift (p.curve t)).2.property⟩)).clm_apply hq)
  refine ⟨hu, ?_⟩
  intro s hs
  have hPd := ((hP s hs).contDiffAt (hJ.mem_nhds hs)).differentiableAt (by simp) |>.hasDerivAt
  suffices ayH : deriv P s = M08.aQC (M08.aAB B (s, u s))
      (M08.aAB V (s, u s)) (deriv u s) by
    simpa only [ayH] using hPd
  apply ext_inner_left ℝ
  intro w
  obtain ⟨ζ, hζs, _, hζ, _, hζone⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (hJ.mem_nhds hs)
  let η := fun t => ζ t • w
  have hη : ContDiff ℝ ∞ η := hζ.smul contDiff_const
  have hηs : η s = w := by simp only [η, hζone, one_smul]
  have hsupp : tsupport η ⊆ J := (tsupport_smul_subset_left ζ (fun _ => w)).trans hζs
  have hdensity := vA5 p b lift η x₀
    j5 hU hlift hright hJ hJsub hsrc hs hη
  have hpair := vA6 p b lift η x₀ v8 j5
    E hU hlift hright hη (hsupp.trans hJsub) (fun t ht => hsrc t (hsupp ht))
      (hJsub hs) (hsrc s hs) (atM s (hJsub hs)) hdensity
  have oY2 := ((hη.differentiable (by simp) s).hasDerivAt).inner ℝ hPd
  simp only [P, M08.dbM] at oY2
  have heq := oY2.unique hpair
  rw [hηs] at heq
  rw [M08.dbN]
  linarith
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  (R : agU G p) (b : G.jN.index)
  (v8 : aR5.{u, 0} G.wC G.oZ)
  (hscalar : Qj (gI n) (𝓘(ℝ, ℝ)) ∞
    (afA G.wC))
  (W : aZN G.wC (G.jN.cylinder b) (G.jN.metric b))
  (jo : kD.{0}) (x₀ : G.jN.wA b)
  {a c : ℝ} (hac : a < c) (hsub : Icc a c ⊆ nU τ₁ τ₂)
  {β : ℝ → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b}
  (hβ : Qc (𝓘(ℝ, ℝ)) (gI n) ∞ β (Icc a c))
  (hrec : ∀ s ∈ Icc a c, (G.jN.cylinder b).tol9 (β s) = R.curve s)
  (lB : ∀ s ∈ Icc a c, (β s).1.val = T - s ^ 2)
  (E : ahK G R.curve (nU τ₁ τ₂)
    R.zP)
  (atM : ∀ s ∈ Icc a c, ∀ Z : G.Horizontal (R.curve s),
    aCy G R E s Z = 0)
private theorem oYM (s : ℝ) :
    (β s).2.val ∈ (extChartAt (𝓡 n) x₀).target := by
  have hval : extChartAt (𝓡 n) x₀ (β s).2 = (β s).2.val := by
    rw [extChartAt_coe]
    rfl
  rw [← hval]
  apply (extChartAt (𝓡 n) x₀).map_source
  rw [extChartAt_source, (G.jN.wA b).bAE]
  exact mem_univ _
include v8 hscalar jo hac hsub hβ hrec lB atM
theorem vAH :
    let q := fun r => (β r).2.val
    let v := derivWithin q (Icc a c)
    let B := M08.ac9 W.flow T x₀
    ∀ s ∈ Icc a c,
      HasDerivWithinAt (fun r => M08.aPc (B (r, q r)) (v r))
        (M08.aQC
          (M08.auF (Icc a c) (extChartAt (𝓡 n) x₀).target B (s, q s))
          (M08.auF (Icc a c) (extChartAt (𝓡 n) x₀).target
            (M08.ay9 W.flow T x₀) (s, q s)) (v s)) (Icc a c) s := by
  dsimp only
  intro s hs
  let q := fun r => (β r).2.val
  let v := derivWithin q (Icc a c)
  let B := M08.ac9 W.flow T x₀
  let P := fun r => M08.aPc (B (r, q r)) (v r)
  let F := M08.aQC
    (M08.auF (Icc a c) (extChartAt (𝓡 n) x₀).target B (s, q s))
    (M08.auF (Icc a c) (extChartAt (𝓡 n) x₀).target
      (M08.ay9 W.flow T x₀) (s, q s)) (v s)
  have hC := uniqueDiffOn_Icc hac
  have hq := dou b hβ
  have hmap : MapsTo q (Icc a c) (extChartAt (𝓡 n) x₀).target :=
    fun r _ => oYM b x₀ r
  have htime (r : ℝ) (hr : r ∈ Icc a c) : T - r ^ 2 ∈ (G.jN.interval b).domain := by
    rw [← lB r hr]
    exact (β r).1.property
  have hPd := ((oYN W.flow T x₀ hC htime hq hmap) s hs)
    |>.differentiableWithinAt (by simp) |>.hasDerivWithinAt
  have ayH : derivWithin P (Icc a c) s = F := by
    apply ext_inner_left ℝ
    intro w
    let Z := eQL b hrec (fun _ => w) s
    have ad5 := lu0 R b v8 hscalar W jo x₀ hac hsub
      hβ hrec lB E hs w (fig b hrec (fun _ => w) hs)
    have hp := oYO W.flow T x₀ hC htime hq hmap hs w
    have hz : inner ℝ w (derivWithin P (Icc a c) s - F) = 0 :=
      hp.trans (ad5.symm.trans (atM s hs Z))
    simpa only [inner_sub_right, sub_eq_zero] using hz
  change HasDerivWithinAt P F (Icc a c) s
  rw [← ayH]
  exact hPd
theorem jFm :
    let q := fun r => (β r).2.val
    let P := fun r => M08.aPc (M08.ac9 W.flow T x₀ (r, q r))
      (derivWithin q (Icc a c) r)
    ∀ s ∈ Icc a c, HasDerivWithinAt (fun r => (q r, P r))
      (M08.aSd W.flow T x₀ (Icc a c) s (q s, P s)) (Icc a c) s := by
  dsimp only
  intro s hs
  let q := fun r => (β r).2.val
  let v := derivWithin q (Icc a c)
  let P := fun r => M08.aPc (M08.ac9 W.flow T x₀ (r, q r)) (v r)
  have hq := dou b hβ
  have hqd := ((hq s hs).differentiableWithinAt (by simp)).hasDerivWithinAt
  have hPd := vAH R b v8 hscalar W jo x₀ hac hsub
    hβ hrec lB E atM s hs
  have hinv : Ring.inverse (M08.aGl W.flow T x₀ (s, q s)) (P s) = v s :=
    M08.cyC _ (M08.dbL W.flow T x₀
      (oYM b x₀ s)) (v s)
  change HasDerivWithinAt (fun r => (q r, P r))
    (M08.aSd W.flow T x₀ (Icc a c) s (q s, P s)) (Icc a c) s
  dsimp only [M08.aSd]
  rw [hinv]
  exact hqd.prodMk hPd
end PoincareMT.k6
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} (F : bY n M J) (T : ℝ) (x : M)
theorem vBb
    (jo : kD.{u}) {C : Set ℝ}
    (htime : ∀ r ∈ C, T - r ^ 2 ∈ J) {s : ℝ} (hs : s ∈ C) (iJ : C ∈ 𝓝 s)
    {q : Qa ℝ (Fin n)} (hq : q ∈ (extChartAt (𝓡 n) x).target)
    (v a : Qa ℝ (Fin n))
    (atM : ∀ W : Qa ℝ (Fin n),
      M08.ac9 F T x (s, q)
          (a + M08.aEa F T x C (s, q) v v) W -
        M08.auF C (extChartAt (𝓡 n) x).target
          (M08.ay9 F T x) (s, q) W +
        M08.aYK C (extChartAt (𝓡 n) x).target
          (M08.ac9 F T x) (s, q) v W = 0) :
    a = (Proofs.M09.aWu
      (M08.ac9 F T x) (cA4 F T x) (s, (q, v))).2 := by
  let B := M08.ac9 F T x
  let R := cA4 F T x
  let alpha := (Proofs.M09.aWu B R (s, (q, v))).2
  have ht : M08.aYK C (extChartAt (𝓡 n) x).target B (s, q) =
      fderiv ℝ B (s, q) (1, 0) := by
    unfold M08.aYK
    rw [fderivWithin_of_mem_nhds
      (prod_mem_nhds iJ ((isOpen_extChartAt_target (I := 𝓡 n) x).mem_nhds hq))]
  have hp : B (s, q) a = B (s, q) alpha := by
    ext W
    have he := atM W
    rw [iiE F T x iJ hq,
      lu6 F T x jo htime hs iJ hq, ht] at he
    have ho := Proofs.M09.jFv B R s q v W
      (jFs F T x hq)
    simp only [M08.aAB, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, smul_apply, smul_eq_mul, map_add, add_apply] at he ho
    change B (s, q) a W = B (s, q) alpha W
    dsimp only [B, R, alpha] at ho ⊢
    linarith
  calc
    a = M08.dow F T x (s, q) (B (s, q) a) :=
      (M08.fQh F T x hq a).symm
    _ = alpha := by rw [hp, M08.fQh F T x hq]
theorem vBc
    (jo : kD.{u}) {C : Set ℝ}
    (htime : ∀ r ∈ C, T - r ^ 2 ∈ J) {s : ℝ} (hs : s ∈ C) (iJ : C ∈ 𝓝 s)
    (q : ℝ → Qa ℝ (Fin n)) (hq : q s ∈ (extChartAt (𝓡 n) x).target)
    (atM : ∀ W : Qa ℝ (Fin n),
      M08.ac9 F T x (s, q s)
          (derivWithin (derivWithin q C) C s +
            M08.aEa F T x C (s, q s) (derivWithin q C s) (derivWithin q C s)) W -
        M08.auF C (extChartAt (𝓡 n) x).target
          (M08.ay9 F T x) (s, q s) W +
        M08.aYK C (extChartAt (𝓡 n) x).target
          (M08.ac9 F T x) (s, q s) (derivWithin q C s) W = 0) :
    deriv (deriv q) s = (Proofs.M09.aWu
      (M08.ac9 F T x) (cA4 F T x) (s, (q s, deriv q s))).2 := by
  have hv : derivWithin q C =ᶠ[𝓝 s] deriv q := by
    filter_upwards [isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr iJ)] with r hr
    exact derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hr)
  have ha : derivWithin (derivWithin q C) C s = deriv (deriv q) s := by
    rw [derivWithin_of_mem_nhds iJ]
    exact hv.deriv_eq
  have h := vBb F T x jo htime hs iJ hq
    (derivWithin q C s) (derivWithin (derivWithin q C) C s) atM
  rwa [ha, derivWithin_of_mem_nhds iJ] at h
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem vAK
    {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
    (R : agU G p) (b : G.jN.index)
    (v8 : aR5.{u, 0} G.wC G.oZ)
    (hscalar : Qj (gI n) (𝓘(ℝ, ℝ)) ∞
      (afA G.wC))
    (W : aZN G.wC (G.jN.cylinder b) (G.jN.metric b))
    (jo : kD.{0}) (x₀ : G.jN.wA b)
    {a c : ℝ} (hac : a < c) (hsub : Icc a c ⊆ nU τ₁ τ₂)
    {β : ℝ → (G.oZ.interval (G.jN.interval b)).Point ×
      G.jN.wA b}
    (hβ : Qc (𝓘(ℝ, ℝ)) (gI n) ∞ β (Icc a c))
    (hrec : ∀ s ∈ Icc a c, (G.jN.cylinder b).tol9 (β s) = R.curve s)
    (lB : ∀ s ∈ Icc a c, (β s).1.val = T - s ^ 2)
    (E : ahK G R.curve (nU τ₁ τ₂)
      R.zP)
    {P : ℝ → Qa ℝ (Fin n)}
    (zW : ∀ s ∈ Icc a c, HasDerivWithinAt (fun r => ((β r).2.val, P r))
      (M08.aSd W.flow T x₀ (Icc a c) s ((β s).2.val, P s)) (Icc a c) s) :
    ∀ s ∈ Icc a c, ∀ Z : G.Horizontal (R.curve s),
      aCy G R E s Z = 0 := by
  let q := fun r => (β r).2.val
  have hC := uniqueDiffOn_Icc hac
  have hq := dou b hβ
  have hmap : MapsTo q (Icc a c) (extChartAt (𝓡 n) x₀).target := by
    intro s _
    have hval : extChartAt (𝓡 n) x₀ (β s).2 = q s := by rw [extChartAt_coe]; rfl
    rw [← hval]
    apply (extChartAt (𝓡 n) x₀).map_source
    rw [extChartAt_source, (G.jN.wA b).bAE]
    exact mem_univ _
  have htime (s : ℝ) (hs : s ∈ Icc a c) : T - s ^ 2 ∈ (G.jN.interval b).domain := by
    rw [← lB s hs]
    exact (β s).1.property
  intro s hs Z
  obtain ⟨w, hw⟩ := fQd b (hrec s hs) Z
  have ad5 := lu0 R b v8 hscalar W jo x₀ hac hsub
    hβ hrec lB E hs w hw
  have hpair := oYO W.flow T x₀ hC htime hq hmap hs w
  have hPd := (vAP W.flow T x₀ hC hmap zW s hs).derivWithin
    (hC s hs)
  calc
    _ = _ := ad5.trans hpair.symm
    _ = 0 := by rw [hPd, sub_self, inner_zero_right]
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  (R : agU G p) (b : G.jN.index)
  (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b) (η : ℝ → Qa ℝ (Fin n))
theorem luF (s : ℝ) :
    mfderiv (𝓘(ℝ, ℝ)) (gI n)
      (fun v => c1p R b lift η (s, v)) 0 (1 : ℝ) =
      ((G.jN.metric b).abS
        (lift (R.curve s)).1 (lift (R.curve s)).2 (η s)).val := by
  let c := (lift (R.curve s)).2
  let t := (lift (R.curve s)).1
  let f := fun q : G.jN.wA b => (G.jN.cylinder b).tol9 (t, q)
  have hf : Qj (𝓘(ℝ, Qa ℝ (Fin n))) (gI n) ∞ f :=
    (G.jN.cylinder b).smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hshift := (G.jN.wA b).luG c (η s)
  have hd := mfderiv_comp_apply_of_eq (x := (0 : ℝ))
    (hf.mdifferentiable (by simp) c) (hshift.mdifferentiableAt (by simp))
    (show (G.jN.wA b).bCZ c ((0 : ℝ) • η s) = c by
      rw [zero_smul, TopologicalSpace.Opens.cIL]) (1 : ℝ)
  rw [TopologicalSpace.Opens.oYz] at hd
  simpa only [f, c, t, Function.comp_def, c1p, zero_smul,
    TopologicalSpace.Opens.cIL,
    (G.jN.metric b).abS_eq] using hd
theorem vzV
    (hright : ∀ s ∈ tsupport η,
      (G.jN.cylinder b).tol9 (lift (R.curve s)) = R.curve s) (s : ℝ) :
    mfderiv (𝓘(ℝ, ℝ)) (gI n)
      (fun v => bI1 R b lift η (s, v)) 0 (1 : ℝ) =
      ((G.jN.metric b).abS
        (lift (R.curve s)).1 (lift (R.curve s)).2 (η s)).val := by
  by_cases hs : s ∈ tsupport η
  · have heq : (fun v => bI1 R b lift η (s, v)) =
        (fun v => c1p R b lift η (s, v)) :=
      funext (fun _ => eQI R b lift η (hright s hs))
    rw [heq]
    exact luF R b lift η s
  · have heq : (fun v => bI1 R b lift η (s, v)) =
        (fun _ : ℝ => R.curve s) :=
      funext (fun _ => d83 R b lift η hs)
    rw [heq, image_eq_zero_of_notMem_tsupport hs, map_zero]
    simp only [mfderiv_const, zero_apply, Submodule.coe_zero]
private theorem cIK {q r : G.Point} (h : q = r)
    (v : G.Horizontal q) : (h.symm ▸ v : G.Horizontal r).val = v.val := by
  cases h
  rfl
theorem fQa (V : aoo G p R)
    (hV : ∀ s v, V.wJ s v = bI1 R b lift η (s, v))
    (hright : ∀ s ∈ tsupport η,
      (G.jN.cylinder b).tol9 (lift (R.curve s)) = R.curve s)
    {s : ℝ} (hs : s ∈ nU τ₁ τ₂) :
    (axO V s).val =
      ((G.jN.metric b).abS
        (lift (R.curve s)).1 (lift (R.curve s)).2 (η s)).val := by
  have hzero : (0 : ℝ) ∈ V.afZ := by
    rw [V.afZ_eq]
    exact ⟨neg_lt_zero.mpr V.radius_pos, V.radius_pos⟩
  have aeF : (axO V s).val = (cmw V s 0).val :=
    cIK (V.a0M s) _
  rw [aeF, fh5 V hs hzero]
  have heq : (fun v => V.wJ s v) =
      (fun v => bI1 R b lift η (s, v)) := funext (hV s)
  rw [heq]
  exact vzV R b lift η hright s
omit b lift η in
theorem oYA {s : ℝ}
    (hs : s ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) (W : G.Horizontal (R.curve s)) :
    ∃ b : G.jN.index, ∃ U : Set G.Point,
      ∃ lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
        G.jN.wA b,
      IsOpen U ∧ Qc (gI n) (gI n) ∞ lift U ∧
      (∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q) ∧
      ∃ η : ℝ → Qa ℝ (Fin n), ContDiff ℝ ∞ η ∧
        tsupport η ⊆ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂) ∧
        (∀ r ∈ tsupport η, R.curve r ∈ U) ∧
        ((G.jN.metric b).abS
          (lift (R.curve s)).1 (lift (R.curve s)).2 (η s)).val = W.val := by
  obtain ⟨b, U, lift, hU, hsU, hlift, hright, _⟩ := cbj G (R.curve s)
  let J := Ioo (Real.sqrt τ₁) (Real.sqrt τ₂) ∩ R.curve ⁻¹' U
  have hR : Qp R.curve (Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) :=
    R.smooth.continuousOn.mono (Ioo_subset_Icc_self.trans R.adn)
  have hJ : IsOpen J := hR.isOpen_inter_preimage isOpen_Ioo hU
  obtain ⟨ζ, hζs, _, hζ, _, hζone⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (hJ.mem_nhds ⟨hs, hsU⟩)
  have hW : ∃ v : G.Horizontal ((G.jN.cylinder b).tol9 (lift (R.curve s))),
      v.val = W.val := by
    rw [hright _ hsU]
    exact ⟨W, rfl⟩
  obtain ⟨v, hv⟩ := hW
  obtain ⟨w, hw⟩ := ((G.jN.metric b).abS
    (lift (R.curve s)).1 (lift (R.curve s)).2).surjective v
  refine ⟨b, U, lift, hU, hlift, hright, fun r => ζ r • w,
    hζ.smul contDiff_const, ?_, ?_, ?_⟩
  · intro r hr
    exact (hζs (tsupport_smul_subset_left ζ (fun _ => w) hr)).1
  · intro r hr
    exact (hζs (tsupport_smul_subset_left ζ (fun _ => w) hr)).2
  · have hvalue : (G.jN.metric b).abS
        (lift (R.curve s)).1 (lift (R.curve s)).2 (ζ s • w) = v := by
      rw [hζone, one_smul, hw]
    exact (congrArg Subtype.val hvalue).trans hv
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  {R : agU G p} (V : aoo G p R) (b : G.jN.index)
  (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b) (η : ℝ → Qa ℝ (Fin n)) (c : ℝ)
noncomputable def dR5 (z : ℝ × ℝ) : G.Point :=
  (G.jN.cylinder b).tol9 ((lift (V.wJ z.1 z.2)).1,
    (G.jN.wA b).bCZ (lift (V.wJ z.1 z.2)).2
      ((c * z.2) • η z.1))
noncomputable def bPy (z : ℝ × ℝ) : G.Point := by
  classical
  exact if z.1 ∈ tsupport η then dR5 V b lift η c z else V.wJ z.1 z.2
theorem dR3 {z : ℝ × ℝ}
    (hz : z.1 ∉ tsupport η) :
    bPy V b lift η c z = V.wJ z.1 z.2 := by
  simp only [bPy, if_neg hz]
theorem fQc {z : ℝ × ℝ}
    (hz : (G.jN.cylinder b).tol9 (lift (V.wJ z.1 z.2)) =
      V.wJ z.1 z.2) :
    bPy V b lift η c z = dR5 V b lift η c z := by
  by_cases hs : z.1 ∈ tsupport η
  · simp only [bPy, if_pos hs]
  · rw [dR3 V b lift η c hs]
    simp only [dR5, image_eq_zero_of_notMem_tsupport hs, smul_zero,
      TopologicalSpace.Opens.cIL, Prod.mk.eta]
    exact hz.symm
theorem vzZ
    (hsrc : ∀ s ∈ tsupport η,
      (G.jN.cylinder b).tol9 (lift (R.curve s)) = R.curve s) (s : ℝ) :
    bPy V b lift η c (s, 0) = R.curve s := by
  by_cases hs : s ∈ tsupport η
  · have hrec : (G.jN.cylinder b).tol9 (lift (V.wJ s 0)) =
        V.wJ s 0 := by rw [V.a0M]; exact hsrc s hs
    rw [fQc V b lift η c hrec]
    simp only [dR5, mul_zero, zero_smul, TopologicalSpace.Opens.cIL,
      Prod.mk.eta, V.a0M, hsrc s hs]
  · rw [dR3 V b lift η c hs, V.a0M]
private theorem oYB {z : ℝ × ℝ}
    (hs : z.1 ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) (hu : z.2 ∈ V.afZ) :
    ContMDiffAt ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞
      (fun w : ℝ × ℝ => V.wJ w.1 w.2) z := by
  have hP : IsOpen V.afZ := V.afZ_eq ▸ isOpen_Ioo
  have hV := V.azM.mono
    (show Ioo (Real.sqrt τ₁) (Real.sqrt τ₂) ×ˢ V.afZ ⊆ V.awH from
      fun _ hw => V.aA2 ⟨Ioo_subset_Icc_self hw.1, hw.2⟩)
  exact hV.contMDiffAt ((isOpen_Ioo.prod hP).mem_nhds ⟨hs, hu⟩)
theorem vAa {U : Set G.Point} (hU : IsOpen U)
    (hlift : Qc (gI n) (gI n) ∞ lift U)
    (hη : ContDiff ℝ ∞ η) {z : ℝ × ℝ}
    (hs : z.1 ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) (hu : z.2 ∈ V.afZ)
    (hz : V.wJ z.1 z.2 ∈ U)
    (hshift : (lift (V.wJ z.1 z.2)).2.val + (c * z.2) • η z.1 ∈
      G.jN.wA b) :
    ContMDiffAt ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞
      (dR5 V b lift η c) z := by
  have hV := oYB V hs hu
  have hL := ((hlift _ hz).contMDiffAt (hU.mem_nhds hz)).comp z hV
  have hv : ContMDiffAt ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ)))
      (𝓘(ℝ, Qa ℝ (Fin n))) ∞ (fun w : ℝ × ℝ => (c * w.2) • η w.1) z :=
    (contMDiffAt_const.mul contMDiffAt_snd).smul
      (hη.contMDiff.contMDiffAt.comp z contMDiffAt_fst)
  have hS := (((G.jN.wA b).dCp _ hshift).contMDiffAt
    ((G.jN.wA b).d84.mem_nhds hshift)).comp z
      (hL.snd.prodMk hv)
  exact (G.jN.cylinder b).smooth.contMDiffAt.comp z (hL.fst.prodMk hS)
theorem vzX {U : Set G.Point} (hU : IsOpen U)
    (hlift : Qc (gI n) (gI n) ∞ lift U)
    (hright : ∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q)
    (hη : ContDiff ℝ ∞ η)
    (hsupport : tsupport η ⊆ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂))
    {P : Set ℝ} (hP : P ⊆ V.afZ)
    (hsrc : ∀ s ∈ tsupport η, ∀ v ∈ P, V.wJ s v ∈ U)
    (hshift : ∀ s ∈ tsupport η, ∀ v ∈ P,
      (lift (V.wJ s v)).2.val + (c * v) • η s ∈ G.jN.wA b) :
    Qc ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞
      (bPy V b lift η c) (nU τ₁ τ₂ ×ˢ P) := by
  have hbase := V.azM.mono
    (show nU τ₁ τ₂ ×ˢ P ⊆ V.awH from
      fun _ hz => V.aA2 ⟨hz.1, hP hz.2⟩)
  intro z hz
  by_cases d85 : z.1 ∈ tsupport η
  · have hs := hsupport d85
    have hV := oYB V hs (hP hz.2)
    have heq : bPy V b lift η c =ᶠ[𝓝 z]
        dR5 V b lift η c := by
      filter_upwards [hV.continuousAt.preimage_mem_nhds (hU.mem_nhds
        (hsrc _ d85 _ hz.2))] with w hw
      exact fQc V b lift η c (hright _ hw)
    have hlocal := vAa V b lift η c hU hlift hη hs (hP hz.2)
      (hsrc _ d85 _ hz.2) (hshift _ d85 _ hz.2)
    exact (hlocal.congr_of_eventuallyEq heq).contMDiffWithinAt
  · have heq : bPy V b lift η c =ᶠ[𝓝 z]
        fun w => V.wJ w.1 w.2 := by
      filter_upwards [((isClosed_tsupport η).isOpen_compl.preimage continuous_fst).mem_nhds
        d85] with w hw
      exact dR3 V b lift η c hw
    exact (hbase z hz).congr_of_eventuallyEq
      (heq.filter_mono nhdsWithin_le_nhds) heq.eq_of_nhds
theorem vzY {P : Set ℝ} (hP : P ⊆ V.afZ)
    (hrec : ∀ s ∈ tsupport η, ∀ v ∈ P,
      (G.jN.cylinder b).tol9 (lift (V.wJ s v)) = V.wJ s v)
    {s v : ℝ} (hs : s ∈ nU τ₁ τ₂) (hv : v ∈ P) :
    G.e9.rW (bPy V b lift η c (s, v)) = T - s ^ 2 := by
  by_cases hsupport : s ∈ tsupport η
  · rw [fQc V b lift η c (hrec s hsupport v hv)]
    have lB := ((G.jN.cylinder b).asE (lift (V.wJ s v))).symm.trans
      (congrArg G.e9.rW (hrec s hsupport v hv))
    simp only [dR5, (G.jN.cylinder b).asE, lB,
      eQF V hs (hP hv)]
  · rw [dR3 V b lift η c hsupport,
      eQF V hs (hP hv)]
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem vBr (b : G.jN.index)
    (v8 : aR5.{u, 0} G.wC G.oZ)
    (W : aZN G.wC (G.jN.cylinder b) (G.jN.metric b))
    (T : ℝ) (x₀ : G.jN.wA b) {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    {β : ℝ → (G.oZ.interval (G.jN.interval b)).Point ×
      G.jN.wA b} {γ : ℝ → G.Point}
    (hβ : Qc (𝓘(ℝ, ℝ)) (gI n) ∞ β J)
    (hrec : ∀ s ∈ J, (G.jN.cylinder b).tol9 (β s) = γ s)
    (lB : ∀ s ∈ J, (β s).1.val = T - s ^ 2)
    {Y : ∀ s, G.Horizontal (γ s)} (E : ahK G γ J Y) :
    Qc (𝓘(ℝ, ℝ))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun s => Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (γ s)
        (as7 G γ J Y E s)) J := by
  have hγ : Qc (𝓘(ℝ, ℝ)) (gI n) ∞ γ J :=
    ((G.jN.cylinder b).smooth.comp_contMDiffOn hβ).congr
      (fun s hs => (hrec s hs).symm)
  obtain ⟨f, hf, hY⟩ := dR8 b hβ hrec Y
    (dR1 E hγ)
  let q := fun s => (β s).2.val
  have hq : Qi ℝ ∞ q J := dou b hβ
  have htime (s : ℝ) (hs : s ∈ J) : T - s ^ 2 ∈ (G.jN.interval b).domain := by
    rw [← lB s hs]
    exact (β s).1.property
  have hmap : MapsTo (fun s => (s, q s)) J (J ×ˢ (extChartAt (𝓡 n) x₀).target) := by
    intro s hs
    refine ⟨hs, ?_⟩
    have hsrc : (β s).2 ∈ (extChartAt (𝓡 n) x₀).source := by
      rw [extChartAt_source, (G.jN.wA b).bAE]
      exact mem_univ _
    have he : extChartAt (𝓡 n) x₀ (β s).2 = (β s).2.val := by
      rw [extChartAt_coe]
      rfl
    simpa only [he] using (extChartAt (𝓡 n) x₀).map_source hsrc
  let d := fun s => derivWithin f J s +
    M08.aEa W.flow T x₀ J (s, q s) (derivWithin q J s) (f s)
  have hd : Qi ℝ ∞ d J :=
    (hf.derivWithin hJ (m := ∞) (by simp)).add
      ((((M08.d88 W.flow T x₀ hJ htime).comp
        (contDiffOn_id.prodMk hq) hmap).clm_apply
          (hq.derivWithin hJ (m := ∞) (by simp))).clm_apply hf)
  apply (jFd b hβ hrec hd).congr
  intro s hs
  exact Bundle.TotalSpace.ext rfl
    ((dR7 b v8 W T x₀
      hβ hrec lB E f hY hs (hJ s hs)).trans
        (fig b hrec d hs).symm)
variable {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  (R : agU G p)
theorem oZe
    (v8 : aR5.{u, 0} G.wC G.oZ)
    {Y : ∀ s, G.Horizontal (R.curve s)}
    (E : ahK G R.curve (nU τ₁ τ₂) Y) :
    Qc (𝓘(ℝ, ℝ))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun s => Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (R.curve s)
        (as7 G R.curve
          (nU τ₁ τ₂) Y E s)) (nU τ₁ τ₂) := by
  intro s hs
  obtain ⟨b, N, β, hN, hsN, hβ, hrec, lB⟩ := gz3 R hs
  have hab := Real.sqrt_lt_sqrt p.akW p.ad4
  obtain ⟨l, r, hal, hlr, hrb, hls, hsr, cZx, iJ⟩ :=
    M08.eue hab hs.1 le_rfl hs.2 hN
      (by simpa only [Icc_self, singleton_subset_iff] using hsN)
  have hsub : Icc l r ⊆ nU τ₁ τ₂ := Icc_subset_Icc hal hrb
  have hsub' : Icc l r ⊆ nU τ₁ τ₂ ∩ N :=
    fun _ hv => ⟨hsub hv, cZx hv⟩
  obtain ⟨W⟩ := cmy b v8
  have hlocal := vBr b v8 W T (β s).2
    (uniqueDiffOn_Icc hlr) (hβ.mono hsub') (fun v hv => hrec v (hsub' hv))
    (fun v hv => lB v (hsub' hv)) (bXg E hsub)
  have ahv : Qc (𝓘(ℝ, ℝ))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun v => Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (R.curve v)
        (as7 G R.curve
          (nU τ₁ τ₂) Y E v)) (Icc l r) := by
    apply hlocal.congr
    intro v hv
    congr 1
    exact cRV E hsub (uniqueDiffOn_Icc hlr v hv)
      ((R.smooth.mono R.adn v (hsub hv)).mdifferentiableWithinAt (by simp))
  exact (ahv s ⟨hls, hsr⟩).mono_of_mem_nhdsWithin (iJ s ⟨le_rfl, le_rfl⟩)
theorem vBs
    (v8 : aR5.{u, 0} G.wC G.oZ)
    {Y : ∀ s, G.Horizontal (R.curve s)}
    (E : ahK G R.curve (nU τ₁ τ₂) Y) :
    Nonempty (ahK G R.curve (nU τ₁ τ₂)
      (fun s => as7 G R.curve
        (nU τ₁ τ₂) Y E s)) :=
  dok (Real.sqrt_lt_sqrt p.akW p.ad4)
    (oZe R v8 E)
end PoincareMT.k6
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} (F : bY n M J) (T : ℝ) (x : M)
theorem vDz
    (jo : kD.{u}) {C : Set ℝ} (hC : UniqueDiffOn ℝ C)
    (htime : ∀ r ∈ C, T - r ^ 2 ∈ J)
    (q Y : ℝ → EuclideanSpace ℝ (Fin n)) (hq : ContDiffOn ℝ ∞ q C)
    (hY : ContDiffOn ℝ ∞ Y C) (hmap : MapsTo q C (extChartAt (𝓡 n) x).target)
    {s : ℝ} (hs : s ∈ C) (iJ : C ∈ 𝓝 s)
    (zW : deriv (deriv q) s = (Proofs.M09.aWu
      (M08.ac9 F T x) (cA4 F T x) (s, (q s, deriv q s))).2)
    (aj7 : deriv (deriv Y) s =
      (fderiv ℝ (Proofs.M09.aWu
        (M08.ac9 F T x) (cA4 F T x))
        (s, (q s, deriv q s)) (0, (Y s, deriv Y s))).2)
    (W : EuclideanSpace ℝ (Fin n)) :
    let A := derivWithin q C
    let d := fun r => derivWithin Y C r +
      M08.aEa F T x C (r, q r) (A r) (Y r)
    M08.ac9 F T x (s, q s)
        (derivWithin d C s + M08.aEa F T x C (s, q s) (A s) (d s)) W -
      M08.cgI F T x C (s, q s) (A s) (Y s) W +
      M08.aYK C (extChartAt (𝓡 n) x).target
        (M08.ac9 F T x) (s, q s) (d s) W = 0 := by
  let B := M08.ac9 F T x
  let R := cA4 F T x
  let Γ := Proofs.M09.a36 B
  let Ω := interior C ×ˢ (extChartAt (𝓡 n) x).target
  have hU := isOpen_extChartAt_target (I := 𝓡 n) x
  have hΩ : IsOpen Ω := isOpen_interior.prod hU
  have hsub : Ω ⊆ C ×ˢ (extChartAt (𝓡 n) x).target := prod_mono interior_subset Subset.rfl
  have hB : ContDiffOn ℝ ∞ B Ω :=
    (M08.btE F T x htime).mono hsub
  have hR : ContDiffOn ℝ ∞ R Ω := (jFp F T x jo htime).mono hsub
  have hsi : s ∈ interior C := mem_interior_iff_mem_nhds.mpr iJ
  have cXU := hq.contDiffAt iJ
  have vDD := hY.contDiffAt iJ
  have vDE := ((hq.mono interior_subset).deriv_of_isOpen isOpen_interior
    (m := ∞) (by simp)).contDiffAt (isOpen_interior.mem_nhds hsi)
  have vDF := ((hY.mono interior_subset).deriv_of_isOpen isOpen_interior
    (m := ∞) (by simp)).contDiffAt (isOpen_interior.mem_nhds hsi)
  have hj := vDG B R Ω hΩ hB hR
    (fun _ hz => jFs F T x hz.2)
    (fun _ hz => vA7 F T x hz.2) q Y s ⟨hsi, hmap hs⟩
    (cXU.differentiableAt (by simp)) (vDE.differentiableAt (by simp))
    (vDD.differentiableAt (by simp)) (vDF.differentiableAt (by simp)) zW aj7 W
  let d := fun r => deriv Y r + Γ (r, q r) (deriv q r) (Y r)
  let f := fun r => derivWithin Y C r +
    M08.aEa F T x C (r, q r) (derivWithin q C r) (Y r)
  have hfd : f =ᶠ[𝓝 s] d := by
    filter_upwards [isOpen_interior.mem_nhds hsi,
      cXU.continuousAt.preimage_mem_nhds (hU.mem_nhds (hmap hs))] with r hr hqr
    have hrC : C ∈ 𝓝 r := mem_interior_iff_mem_nhds.mp hr
    dsimp only [f, d, Γ, B]
    rw [derivWithin_of_mem_nhds hrC, derivWithin_of_mem_nhds hrC,
      iiE F T x hrC hqr]
  have hdf : derivWithin f C s = deriv d s := by
    rw [derivWithin_of_mem_nhds iJ]
    exact hfd.deriv_eq
  change B (s, q s)
      (derivWithin f C s + M08.aEa F T x C (s, q s)
        (derivWithin q C s) (f s)) W -
    M08.cgI F T x C (s, q s) (derivWithin q C s) (Y s) W +
    M08.aYK C (extChartAt (𝓡 n) x).target B (s, q s) (f s) W = 0
  rw [hdf, hfd.eq_of_nhds, derivWithin_of_mem_nhds iJ,
    iiE F T x iJ (hmap hs),
    vAU F T x jo hC htime hs iJ (hmap hs)]
  unfold M08.aYK
  rw [fderivWithin_of_mem_nhds (prod_mem_nhds iJ (hU.mem_nhds (hmap hs)))]
  exact hj
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  (R : agU G p) (b : G.jN.index)
theorem vDv
    (v8 : aR5.{u, 0} G.wC G.oZ)
    (hscalar : ContMDiff (gI n) (𝓘(ℝ, ℝ)) ∞
      (afA G.wC))
    (W : aZN G.wC (G.jN.cylinder b) (G.jN.metric b))
    (jo : kD.{0}) (x₀ : G.jN.wA b)
    {a c : ℝ} (hac : a < c) (hsub : Icc a c ⊆ nU τ₁ τ₂)
    {β : ℝ → (G.oZ.interval (G.jN.interval b)).Point ×
      G.jN.wA b}
    (hβ : ContMDiffOn (𝓘(ℝ, ℝ)) (gI n) ∞ β (Icc a c))
    (hrec : ∀ r ∈ Icc a c, (G.jN.cylinder b).tol9 (β r) = R.curve r)
    (lB : ∀ r ∈ Icc a c, (β r).1.val = T - r ^ 2)
    (Q : cbg G R.curve (nU τ₁ τ₂))
    (f : ℝ → EuclideanSpace ℝ (Fin n))
    (aaL : ∀ r ∈ Icc a c, HEq (Q.field r)
      ((G.jN.metric b).abS (β r).1 (β r).2 (f r)))
    {s : ℝ} (hs : s ∈ Icc a c) {Z : G.Horizontal (R.curve s)}
    (w : EuclideanSpace ℝ (Fin n))
    (hZ : HEq Z ((G.jN.metric b).abS (β s).1 (β s).2 w)) :
    let q := fun r => (β r).2.val
    let A := derivWithin q (Icc a c)
    let d := fun r => derivWithin f (Icc a c) r +
      M08.aEa W.flow T x₀ (Icc a c) (r, q r) (A r) (f r)
    bAC G R Q s Z =
      M08.ac9 W.flow T x₀ (s, q s)
          (derivWithin d (Icc a c) s +
            M08.aEa W.flow T x₀ (Icc a c) (s, q s) (A s) (d s)) w -
        M08.cgI W.flow T x₀ (Icc a c) (s, q s) (A s) (f s) w +
        M08.aYK (Icc a c) (extChartAt (𝓡 n) x₀).target
          (M08.ac9 W.flow T x₀) (s, q s) (d s) w := by
  let q := fun r => (β r).2.val
  let A := derivWithin q (Icc a c)
  let d := fun r => derivWithin f (Icc a c) r +
    M08.aEa W.flow T x₀ (Icc a c) (r, q r) (A r) (f r)
  have hC := uniqueDiffOn_Icc hac
  have hR := R.smooth.mono R.adn
  have hd (r : ℝ) (hr : r ∈ Icc a c) : HEq (bjg Q r)
      ((G.jN.metric b).abS (β r).1 (β r).2 (d r)) := by
    have hres := cRV Q.extension hsub (hC r hr)
      ((hR r (hsub hr)).mdifferentiableWithinAt (by simp))
    exact (heq_of_eq hres).trans
      (dR7 b v8 W T x₀ hβ hrec lB
        (bXg Q.extension hsub) f aaL hr (hC r hr))
  have hdd : HEq (gzy Q s)
      ((G.jN.metric b).abS (β s).1 (β s).2
        (derivWithin d (Icc a c) s +
          M08.aEa W.flow T x₀ (Icc a c) (s, q s) (A s) (d s))) := by
    have hres := cRV Q.bCX hsub
      (hC s hs) ((hR s (hsub hs)).mdifferentiableWithinAt (by simp))
    exact (heq_of_eq hres).trans
      (dR7 b v8 W T x₀ hβ hrec lB
        (bXg Q.bCX hsub) d hd hs (hC s hs))
  exact jFy R b v8 hscalar W jo x₀ hac hsub
    hβ hrec lB hs (f s) (d s)
    (derivWithin d (Icc a c) s +
      M08.aEa W.flow T x₀ (Icc a c) (s, q s) (A s) (d s)) w
    (aaL s hs) (hd s hs) hdd hZ
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  (R : agU G p) (b : G.jN.index)
theorem vDs
    (v8 : aR5.{u, 0} G.wC G.oZ)
    (hscalar : Qj (gI n) (𝓘(ℝ, ℝ)) ∞
      (afA G.wC))
    (W : aZN G.wC (G.jN.cylinder b) (G.jN.metric b))
    (jo : kD.{0}) (x₀ : G.jN.wA b)
    {a c t₀ : ℝ} (hac : a < c) (hsub : Icc a c ⊆ nU τ₁ τ₂)
    {β : ℝ → (G.oZ.interval (G.jN.interval b)).Point ×
      G.jN.wA b}
    (hβ : Qc (𝓘(ℝ, ℝ)) (gI n) ∞ β (Icc a c))
    (hrec : ∀ s ∈ Icc a c, (G.jN.cylinder b).tol9 (β s) = R.curve s)
    (lB : ∀ s ∈ Icc a c, (β s).1.val = T - s ^ 2)
    (ht₀ : t₀ ∈ Icc a c) (z₀ : G.Horizontal (R.curve t₀) × G.Horizontal (R.curve t₀)) :
    ∃ z : ∀ s, G.Horizontal (R.curve s) × G.Horizontal (R.curve s),
      bC1 R a c z ∧ z t₀ = z₀ := by
  let C := Icc a c
  let q := fun s => (β s).2.val
  have hq := dou b hβ
  have hmem : MapsTo q C (extChartAt (𝓡 n) x₀).target := by
    intro s hs
    have hsrc : (β s).2 ∈ (extChartAt (𝓡 n) x₀).source := by
      rw [extChartAt_source, (G.jN.wA b).bAE]
      exact mem_univ _
    have he : extChartAt (𝓡 n) x₀ (β s).2 = (β s).2.val := by
      rw [extChartAt_coe]
      rfl
    simpa only [he] using (extChartAt (𝓡 n) x₀).map_source hsrc
  have htime (s : ℝ) (hs : s ∈ C) : T - s ^ 2 ∈ (G.jN.interval b).domain := by
    rw [← lB s hs]
    exact (β s).1.property
  obtain ⟨v₀, hv₀⟩ := fQd b (hrec t₀ ht₀) z₀.1
  obtain ⟨p₀, hp₀⟩ := fQd b (hrec t₀ ht₀) z₀.2
  obtain ⟨v, hv₀', hv, hvd⟩ := vDI W.flow T x₀ jo
    hac htime hq hmem ht₀ (v₀, p₀)
  let Y := eQL b hrec (fun s => (v s).1)
  let P := eQL b hrec (fun s => (v s).2)
  have hY := jFd b hβ hrec hv.fst
  have hP := jFd b hβ hrec hv.snd
  obtain ⟨EY⟩ := dok hac hY
  obtain ⟨EP⟩ := dok hac hP
  have fHk := fun s hs => fig b hrec (fun r => (v r).1) (s := s) hs
  have d4Z := fun s hs => fig b hrec (fun r => (v r).2) (s := s) hs
  have fO (s : ℝ) (hs : s ∈ C) :
      as7 G R.curve C Y EY s = P s := by
    have hd : derivWithin (fun r => (v r).1) C s =
        (v s).2 - M08.aEa W.flow T x₀ C (s, q s)
          (derivWithin q C s) (v s).1 :=
      ((ContinuousLinearMap.fst ℝ (Qa ℝ (Fin n))
        (Qa ℝ (Fin n))).hasFDerivAt.comp_hasDerivWithinAt s (hvd s hs)).derivWithin
          (uniqueDiffOn_Icc hac s hs)
    have hDY := dR7 b v8 W T x₀ hβ hrec
      lB EY (fun r => (v r).1) fHk hs (uniqueDiffOn_Icc hac s hs)
    rw [hd, sub_add_cancel] at hDY
    exact eq_of_heq (hDY.trans (d4Z s hs).symm)
  have kJ (s : ℝ) (hs : s ∈ C) (Z : G.Horizontal (R.curve s)) :
      dCq R s (Y s) (P s)
        (as7 G R.curve C P EP s) Z = 0 := by
    obtain ⟨w, hw⟩ := fQd b (hrec s hs) Z
    have hDP := dR7 b v8 W T x₀ hβ hrec
      lB EP (fun r => (v r).2) d4Z hs (uniqueDiffOn_Icc hac s hs)
    rw [jFy R b v8 hscalar W jo x₀ hac hsub hβ
      hrec lB hs (v s).1 (v s).2 _ w (fHk s hs) (d4Z s hs) hDP hw]
    have hd : derivWithin (fun r => (v r).2) C s =
        M08.dow W.flow T x₀ (s, q s)
          (M08.cgI W.flow T x₀ C (s, q s) (derivWithin q C s) (v s).1 -
            M08.aYK C (extChartAt (𝓡 n) x₀).target
              (M08.ac9 W.flow T x₀) (s, q s) (v s).2) -
        M08.aEa W.flow T x₀ C (s, q s) (derivWithin q C s) (v s).2 :=
      ((ContinuousLinearMap.snd ℝ (Qa ℝ (Fin n))
        (Qa ℝ (Fin n))).hasFDerivAt.comp_hasDerivWithinAt s (hvd s hs)).derivWithin
          (uniqueDiffOn_Icc hac s hs)
    rw [hd, sub_add_cancel, M08.jFe W.flow T x₀ (hmem hs)]
    simp only [sub_apply]
    ring
  refine ⟨fun s => (Y s, P s), ⟨hac, hsub, hY, hP, EY, EP, fO, kJ⟩, ?_⟩
  have hY₀ := fHk t₀ ht₀
  have hP₀ := d4Z t₀ ht₀
  simp only [hv₀'] at hY₀ hP₀
  exact Prod.ext (eq_of_heq (hY₀.trans hv₀.symm)) (eq_of_heq (hP₀.trans hp₀.symm))
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  {R : agU G p} (V : aoo G p R)
theorem luz {s : ℝ}
    (hs : s ∈ nU τ₁ τ₂) :
    ∃ (b : G.jN.index) (N P : Set ℝ)
      (β : ℝ × ℝ → (G.oZ.interval (G.jN.interval b)).Point ×
        G.jN.wA b),
      IsOpen N ∧ s ∈ N ∧ IsOpen P ∧ (0 : ℝ) ∈ P ∧ P ⊆ V.afZ ∧
      Qc ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞ β
        ((nU τ₁ τ₂ ∩ N) ×ˢ P) ∧
      (∀ r ∈ nU τ₁ τ₂ ∩ N, ∀ u ∈ P,
        (G.jN.cylinder b).tol9 (β (r, u)) = V.wJ r u) ∧
      (∀ r ∈ nU τ₁ τ₂ ∩ N, ∀ u ∈ P,
        (β (r, u)).1.val = T - r ^ 2) := by
  have hP : IsOpen V.afZ := V.afZ_eq ▸ isOpen_Ioo
  have hzero : (0 : ℝ) ∈ V.afZ := by
    rw [V.afZ_eq]
    exact ⟨neg_neg_of_pos V.radius_pos, V.radius_pos⟩
  obtain ⟨b, O, lift, hO, hbase, hlift, hright, lB⟩ :=
    cbj G (V.wJ s 0)
  let α : ℝ × ℝ → G.Point := fun z => V.wJ z.1 z.2
  have hα := V.azM.mono V.aA2
  have hpre : α ⁻¹' O ∈ 𝓝[nU τ₁ τ₂ ×ˢ V.afZ] (s, 0) :=
    (hα.continuousOn (s, 0) ⟨hs, hzero⟩).preimage_mem_nhdsWithin (hO.mem_nhds hbase)
  obtain ⟨A, hA, bj6⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hpre
  obtain ⟨N, Q, hN, hsN, hQ, bPz, hprod⟩ := mem_nhds_prod_iff'.mp hA
  let P := Q ∩ V.afZ
  have hmap : MapsTo α ((nU τ₁ τ₂ ∩ N) ×ˢ P) O := by
    intro z hz
    exact bj6 ⟨hprod ⟨hz.1.2, hz.2.1⟩, ⟨hz.1.1, hz.2.2⟩⟩
  have hsub : ((nU τ₁ τ₂ ∩ N) ×ˢ P) ⊆
      nU τ₁ τ₂ ×ˢ V.afZ :=
    fun _ hz => ⟨hz.1.1, hz.2.2⟩
  refine ⟨b, N, P, fun z => lift (α z), hN, hsN, hQ.inter hP,
    ⟨bPz, hzero⟩, inter_subset_right, hlift.comp (hα.mono hsub) hmap, ?_, ?_⟩
  · intro r hr u hu
    exact hright _ (hmap ⟨hr, hu⟩)
  · intro r hr u hu
    exact (lB _ (hmap ⟨hr, hu⟩)).trans (eQF V hr.1 hu.2)
variable (b : G.jN.index)
  {β : ℝ × ℝ → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b}
theorem gzT {S P : Set ℝ}
    (hβ : Qc ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞ β (S ×ˢ P)) :
    Qi ℝ ∞ (fun z => (β z).2.val) (S ×ˢ P) := by
  have hval : Qj (𝓡 n) (𝓡 n) ∞
      (Subtype.val : G.jN.wA b → Qa ℝ (Fin n)) :=
    contMDiff_subtype_val
  have hsp : Qc ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (𝓡 n) ∞
      (fun z => (β z).2) (S ×ˢ P) := fun z hz => (hβ z hz).snd
  have h := hval.comp_contMDiffOn hsp
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h.contDiffOn
theorem oZI {S P : Set ℝ} (hP : IsOpen P)
    (hβ : Qc ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞ β (S ×ˢ P))
    (hrec : ∀ r ∈ S, ∀ u ∈ P,
      (G.jN.cylinder b).tol9 (β (r, u)) = V.wJ r u)
    {s u : ℝ} (hs : s ∈ S) (hu : u ∈ P) :
    HEq (cmw V s u)
      ((G.jN.metric b).abS (β (s, u)).1 (β (s, u)).2
        (deriv (fun r => (β (s, r)).2.val) u)) := by
  have aak := hβ.comp ((contMDiff_const (c := s)).prodMk contMDiff_id).contMDiffOn
    (fun _ hr => ⟨hs, hr⟩)
  have r8 := jFD b
    ((aak u hu).mdifferentiableWithinAt (by simp)) (hP.uniqueDiffOn u hu)
  have hcongr := d9d
    (G := G) (J := P) (fun r hr => (hrec s hs r hr).symm) hu
  have h := hcongr.trans (heq_of_eq r8)
  dsimp only [Function.comp_def, id_eq] at h
  have hd := congrArg (fun v : Qa ℝ (Fin n) =>
    (G.jN.metric b).abS (β (s, u)).1 (β (s, u)).2 v)
    (derivWithin_of_mem_nhds (f := fun r => (β (s, r)).2.val) (hP.mem_nhds hu))
  simpa only [bcs, cmw,
    mfderivWithin_of_mem_nhds (hP.mem_nhds hu)] using h.trans (heq_of_eq hd)
theorem oYI {N P : Set ℝ} (hN : IsOpen N)
    (hβ : Qc ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞ β
      ((nU τ₁ τ₂ ∩ N) ×ˢ P))
    (hrec : ∀ r ∈ nU τ₁ τ₂ ∩ N, ∀ u ∈ P,
      (G.jN.cylinder b).tol9 (β (r, u)) = V.wJ r u)
    {s u : ℝ} (hs : s ∈ nU τ₁ τ₂ ∩ N) (hu : u ∈ P) :
    HEq (b6d V s u)
      ((G.jN.metric b).abS (β (s, u)).1 (β (s, u)).2
        (derivWithin (fun r => (β (r, u)).2.val)
          (nU τ₁ τ₂ ∩ N) s)) := by
  have aak := hβ.comp (contMDiff_id.prodMk (contMDiff_const (c := u))).contMDiffOn
    (fun _ hr => ⟨hr, hu⟩)
  have hJ := (uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.akW p.ad4)).inter hN
  have r8 := jFD b
    ((aak s hs).mdifferentiableWithinAt (by simp)) (hJ s hs)
  have hcongr := d9d (G := G)
    (J := nU τ₁ τ₂ ∩ N) (fun r hr => (hrec r hr u hu).symm) hs
  have h := hcongr.trans (heq_of_eq r8)
  dsimp only [Function.comp_def, id_eq] at h
  simpa only [bcs, b6d,
    mfderivWithin_inter (hN.mem_nhds hs.2)] using h
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  {R : agU G p}
theorem vCy (V : aoo G p R)
    {s : ℝ} (hs : s ∈ nU τ₁ τ₂) :
    Nonempty (ahK G (fun u => V.wJ s u) V.afZ
      (b6d V s)) := by
  have hP : IsOpen V.afZ := by rw [V.afZ_eq]; exact isOpen_Ioo
  apply gzN hP
  exact (oYt V).comp
    ((contMDiff_const (c := s)).prodMk contMDiff_id).contMDiffOn (fun _ hu => ⟨hs, hu⟩)
theorem vCz (V : aoo G p R)
    {s : ℝ} (hs : s ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) (u : ℝ) :
    b6d V s u =
      bfR (fun z => V.wJ z.1 z.2) s u := by
  unfold b6d bfR
  erw [mfderivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
private theorem gAa {q r : G.Point} (h : q = r)
    (v : G.Horizontal q) : HEq (h.symm ▸ v : G.Horizontal r) v := by
  cases h
  rfl
set_option maxHeartbeats 1000000 in
theorem vCA
    (v8 : ao8.{0} n)
    (V : aoo G p R) (D : a0L V)
    {s : ℝ} (hs : s ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂))
    (E : ahK G (fun u => V.wJ s u) V.afZ
      (b6d V s)) :
    HEq (as7 G R.curve (nU τ₁ τ₂)
      (axO V) D.aD9 s)
      (as7 G (fun u => V.wJ s u) V.afZ
        (b6d V s) E 0) := by
  let α : ℝ × ℝ → G.Point := fun z => V.wJ z.1 z.2
  have hP : IsOpen V.afZ := by rw [V.afZ_eq]; exact isOpen_Ioo
  have hzero : (0 : ℝ) ∈ V.afZ := by
    rw [V.afZ_eq]
    exact ⟨neg_neg_of_pos V.radius_pos, V.radius_pos⟩
  have hbase : R.curve = fun r => α (r, 0) := (funext V.a0M).symm
  have aaL : ∀ r ∈ nU τ₁ τ₂,
      HEq (axO V r) (bq3 α r 0) := by
    intro r _
    exact gAa (V.a0M r) _
  have aev : ∀ v ∈ V.afZ,
      HEq (b6d V s v) (bfR α s v) := by
    intro v _
    exact heq_of_eq (vCz V hs v)
  let ES := eQN D.aD9 hbase aaL
  let EU := eQN E rfl aev
  have hα : Qc ((𝓘(ℝ)).prod 𝓘(ℝ)) (gI n) ∞ α
      (Ioo (Real.sqrt τ₁) (Real.sqrt τ₂) ×ˢ V.afZ) :=
    V.azM.mono (fun z hz => V.aA2 ⟨Ioo_subset_Icc_self hz.1, hz.2⟩)
  have hc := lu2 v8
    (isOpen_Ioo.prod hP) hα ⟨hs, hzero⟩ (Icc_mem_nhds hs.1 hs.2) (hP.mem_nhds hzero) ES EU
  exact (iiL D.aD9 hbase aaL s).trans
    ((heq_of_eq hc).trans (iiL E rfl aev 0).symm)
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.bY
open PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
  {J : Set ℝ}
structure bd4 (F : bY n M J) (O : M) where
  toFun : M → ℝ
  smooth : Qj (𝓡 n) (𝓘(ℝ, ℝ)) ∞ toFun
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  fGT : ∀ t ∈ J, ∀ x,
    ENNReal.toReal ((F.metric t).edist O x) + 1 ≤ toFun x
  hG8 : ∀ t ∈ J, ∀ x,
    toFun x ≤ bound * (ENNReal.toReal ((F.metric t).edist O x) + 1)
  aND : ∀ t ∈ J, ∀ x v,
    |mvfderiv (𝓡 n) toFun x v| ≤ bound * (F.metric t).cV x v
  k8_bound : ∀ t ∈ J, ∀ x v,
    (F.connection t).k8 toFun x v v ≤ bound * (F.metric t).inner x v v
noncomputable def phJ
    (F : bY n M J) (O : M) (t₀ : ℝ) (ht₀ : t₀ ∈ J)
    (S : RiemannianMetric.dOa
      (F.metric t₀) (F.connection t₀) O)
    (K A T : ℝ) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hT : ∀ t ∈ J, |t - t₀| ≤ T)
    (m5 : ∀ t ∈ J, ∀ x (v : Qd (𝓡 n) x),
      |(F.connection t).e4 x v v| ≤ K * (F.metric t).inner x v v)
    (cg7 : ∀ t ∈ J, ∀ x (u v w : Qd (𝓡 n) x),
      |(F.connection t).j7 (F.connection t).v9
        x ![u, v, w]| ≤ A * (F.metric t).cV x u *
          (F.metric t).cV x v * (F.metric t).cV x w) :
    bd4 F O := by
  let E := Real.exp (K * T)
  let B := S.bound * (1 + 3 * A * E ^ 3 * T) * E ^ 2
  let C := 1 + S.bound * E ^ 2 + E * B
  have hS := S.bound_nonneg
  have hT₀ : 0 ≤ T := by simpa using hT t₀ ht₀
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hdist : S.bound * E ^ 2 ≤ C := by
    dsimp only [C]
    linarith [mul_nonneg hE hB]
  have agQ : E * B ≤ C := by
    dsimp only [C]
    linarith [mul_nonneg hS (sq_nonneg E)]
  refine ⟨fun x => E * S.toFun x, contMDiff_const.mul S.smooth,
    C, hC, ?_, ?_, ?_, ?_⟩
  · intro t ht x
    exact (F.phK F.interval.convex (fun _ h => h)
      ht₀ ht O S K T hK (hT t ht) m5 x).1
  · intro t ht x
    exact (F.phK F.interval.convex (fun _ h => h)
      ht₀ ht O S K T hK (hT t ht) m5 x).2.trans
        (mul_le_mul_of_nonneg_right hdist (by positivity))
  · intro t ht x v
    rw [bsq, abs_mul, abs_of_nonneg hE]
    have hg := F.wm1 F.interval.convex (fun _ h => h)
      ht₀ ht O S K m5 x v
    have he : Real.exp (K * |t - t₀|) ≤ E :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hT t ht) hK)
    have hg' := hg.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he hS) (Real.sqrt_nonneg _))
    calc
      E * |mvfderiv (𝓡 n) S.toFun x v| ≤
          E * (S.bound * E * (F.metric t).cV x v) :=
        mul_le_mul_of_nonneg_left hg' hE
      _ = (S.bound * E ^ 2) * (F.metric t).cV x v := by ring
      _ ≤ C * (F.metric t).cV x v :=
        mul_le_mul_of_nonneg_right hdist (Real.sqrt_nonneg _)
  · intro t ht x v
    rw [aO.ceg]
    have h := F.wm2 F.interval.convex (fun _ h => h)
      ht₀ ht O S K A T hK hA hT m5 cg7 x v
    have hq : 0 ≤ (F.metric t).inner x v v := by
      let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
        ⟨(F.metric t).toRiemannianMetric⟩
      change 0 ≤ inner ℝ v v
      exact real_inner_self_nonneg
    exact (mul_le_mul_of_nonneg_left h hE).trans
      (by simpa only [B, E, mul_assoc] using mul_le_mul_of_nonneg_right agQ hq)
lemma bd4.one_le {F : bY n M J} {O : M}
    (S : bd4 F O) (x : M) : 1 ≤ S.toFun x := by
  obtain ⟨t, ht⟩ := F.nontrivial.nonempty
  exact (le_add_of_nonneg_left (ENNReal.toReal_nonneg)).trans
    (S.fGT t ht x)
lemma bd4.wmM {F : bY n M J} {O : M}
    (S : bd4 F O) {t : ℝ} (ht : t ∈ J) (x : M) :
    (F.connection t).laplacian S.toFun x ≤ (n : ℝ) * S.bound := by
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let b := (F.metric t).orthonormalBasis x
  have hdim : Module.finrank ℝ (Qd (𝓡 n) x) = n := finrank_euclideanSpace_fin
  have hinner (i) : (F.metric t).inner x (b i) (b i) = 1 := by
    change inner ℝ (b i) (b i) = 1
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
  calc
    (F.connection t).laplacian S.toFun x ≤ ∑ i, S.bound :=
      Finset.sum_le_sum fun i _ => by simpa only [hinner i, mul_one] using S.k8_bound t ht x (b i)
    _ = (n : ℝ) * S.bound := by simp [hdim]
noncomputable def iox [T2Space M]
    (F : bY n M J) (O : M) (t₀ : ℝ) (ht₀ : t₀ ∈ J)
    (S : RiemannianMetric.dOa (F.metric t₀) (F.connection t₀) O)
    (k₀ A T : ℝ) (hk₀ : 0 ≤ k₀) (hA : 0 ≤ A)
    (hT : ∀ t ∈ J, |t - t₀| ≤ T)
    (hRm : ∀ t ∈ J, ∀ x, (F.connection t).iQ x ≤ k₀)
    (cg7 : ∀ t ∈ J, ∀ x (u v w : Qd (𝓡 n) x),
      |(F.connection t).j7 (F.connection t).v9
        x ![u, v, w]| ≤ A * (F.metric t).cV x u *
          (F.metric t).cV x v * (F.metric t).cV x w) :
    bd4 F O := by
  apply F.phJ O t₀ ht₀ S ((n : ℝ) ^ 3 * k₀) A T
    (by positivity) hA hT ?_ cg7
  intro t ht x v
  have hQ : 0 ≤ (F.metric t).inner x v v := by
    by_cases hv : v = 0
    · subst v; simp
    · exact ((F.metric t).pos x v hv).le
  have hnorm := (F.connection t).bxt x v
  have hdim : Module.finrank ℝ (Qd (𝓡 n) x) = n := finrank_euclideanSpace_fin
  simp only [Fintype.card_fin, hdim] at hnorm
  exact hnorm.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hRm t ht x) (by positivity)) hQ)
theorem wm3
    [T3Space M] [PreconnectedSpace M] [NoncompactSpace M]
    (F : bY n M J) (t₀ T k₀ : ℝ) (ht₀ : t₀ ∈ J)
    (hT : ∀ t ∈ J, |t - t₀| ≤ T)
    (hcomplete : ∀ t ∈ J, mC (F.metric t))
    (hk₀ : 0 ≤ k₀)
    (hRm : ∀ t ∈ J, ∀ x, (F.connection t).iQ x ≤ k₀)
    (cg7 : ∀ t ∈ J, ∀ x (u v w : Qd (𝓡 n) x),
      |(F.connection t).j7 (F.connection t).v9
        x ![u, v, w]| ≤ k₀ * (F.metric t).cV x u *
          (F.metric t).cV x v * (F.metric t).cV x w) :
    ∃ C : ℝ, 0 < C ∧ ∀ O : M, ∃ S : bd4 F O, S.bound = C := by
  obtain ⟨C₀, hC₀, z5⟩ :=
    RiemannianMetric.kTG n hk₀
  let K : ℝ := (n : ℝ) ^ 3 * k₀
  let E : ℝ := Real.exp (K * T)
  let C : ℝ := 1 + C₀ * E ^ 2 +
    E * (C₀ * (1 + 3 * k₀ * E ^ 3 * T) * E ^ 2)
  have hT₀ : 0 ≤ T := by simpa using hT t₀ ht₀
  have hC : 0 < C := by
    dsimp only [C]
    have hE : 0 ≤ E := Real.exp_nonneg _
    have hB : 0 ≤ C₀ * (1 + 3 * k₀ * E ^ 3 * T) * E ^ 2 := by
      positivity
    positivity
  refine ⟨C, hC, ?_⟩
  intro O
  obtain ⟨S, hS⟩ := z5 (F.metric t₀) (F.connection t₀)
    (hcomplete t₀ ht₀) (hRm t₀ ht₀) O
  let H := F.iox O t₀ ht₀ S
    k₀ k₀ T hk₀ hk₀ hT hRm cg7
  refine ⟨H, ?_⟩
  dsimp only [H, iox,
    phJ, C, E, K]
  simp only [hS]
end PoincareMT.bY
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M] [Qn M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
local notation "Q" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem y6x
    (jo : kD.{u}) (hL : an6 F T iE)
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (A : apa F T iE p) (Z W : Qd (𝓡 n) p)
    (c b : ℝ) (hc : 0 < c) (hcb : c < b) (hmax : b < iE)
    (hmin : aEx F T 0 b (A.path Z b (hc.trans hcb) hmax))
    (afT : A.action W c = A.action Z c)
    (f g : ℝ × ℝ → M) (U : Set (ℝ × ℝ)) (hU : IsOpen U)
    (hf : Qc ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (𝓡 n) ∞ f U)
    (hg : Qc ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (𝓡 n) ∞ g U)
    (ρ : ℝ) (hρ : 0 < ρ) (hI : Set.Icc 0 (Real.sqrt b) ×ˢ Set.Ioo (-ρ) ρ ⊆ U)
    (ewJ : ∀ s ∈ Set.Icc 0 (Real.sqrt b), f (s, 0) = A.wJ W s)
    (f12 : ∀ s ∈ Set.Icc 0 (Real.sqrt b), g (s, 0) = A.wJ Z s)
    (fmA : ∀ u ∈ Set.Ioo (-ρ) ρ, f (0, u) = p)
    (gMM : ∀ u ∈ Set.Ioo (-ρ) ρ, g (0, u) = p)
    (j27 : ∀ u ∈ Set.Ioo (-ρ) ρ, g (Real.sqrt b, u) = A.gamma Z b)
    (hjoin : ∀ u ∈ Set.Ioo (-ρ) ρ, f (Real.sqrt c, u) = g (Real.sqrt c, u)) :
    (F.metric (T - c)).inner (A.wJ W (Real.sqrt c))
        (jV (n := n) (A.wJ W) (Real.sqrt c))
        (jV (n := n) (fun u ↦ f (Real.sqrt c, u)) 0) =
      (F.metric (T - c)).inner (A.wJ Z (Real.sqrt c))
        (jV (n := n) (A.wJ Z) (Real.sqrt c))
        (jV (n := n) (fun u ↦ g (Real.sqrt c, u)) 0) := by
  have hb : 0 < b := hc.trans hcb
  have aNQ : c < iE := hcb.trans hmax
  have hroot : Real.sqrt c ≤ Real.sqrt b := Real.sqrt_le_sqrt hcb.le
  have hIc : Set.Icc 0 (Real.sqrt c) ×ˢ Set.Ioo (-ρ) ρ ⊆ U := by
    intro z hz
    exact hI ⟨⟨hz.1.1, hz.1.2.trans hroot⟩, hz.2⟩
  have hfc : ∀ s ∈ Set.Icc 0 (Real.sqrt c), f (s, 0) = A.wJ W s :=
    fun s hs ↦ ewJ s ⟨hs.1, hs.2.trans hroot⟩
  have hgc : ∀ s ∈ Set.Icc 0 (Real.sqrt c), g (s, 0) = A.wJ Z s :=
    fun s hs ↦ f12 s ⟨hs.1, hs.2.trans hroot⟩
  let H : ℝ → ℝ := fun u ↦ ag4 F T 0 c (fun t ↦ f (Real.sqrt t, u)) +
    ag4 F T 0 b (fun t ↦ g (Real.sqrt t, u)) -
      ag4 F T 0 c (fun t ↦ g (Real.sqrt t, u))
  have hH0 : H 0 = A.action Z b := by
    dsimp only [H]
    rw [gFN A W c hc aNQ
        (fun s ↦ f (s, 0)) (fun s hs ↦ hfc s hs),
      gFN A Z b hb hmax
        (fun s ↦ g (s, 0)) (fun s hs ↦ f12 s hs),
      gFN A Z c hc aNQ
        (fun s ↦ g (s, 0)) (fun s hs ↦ hgc s hs), afT]
    ring
  have hzero : (0 : ℝ) ∈ Set.Ioo (-ρ) ρ := ⟨neg_lt_zero.mpr hρ, hρ⟩
  have y8d : IsLocalMin H 0 := by
    change ∀ᶠ u in 𝓝 (0 : ℝ), H 0 ≤ H u
    filter_upwards [isOpen_Ioo.mem_nhds hzero] with u hu
    rw [hH0]
    let D := (fun s : ℝ ↦ (s, u)) ⁻¹' U
    have hD : IsOpen D := hU.preimage (continuous_id.prodMk continuous_const)
    have hDI : Set.Icc 0 (Real.sqrt b) ⊆ D := fun s hs ↦ hI ⟨hs, hu⟩
    have hfD : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ (fun s ↦ f (s, u)) D :=
      hf.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn (fun _ hs ↦ hs)
    have hgD : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ (fun s ↦ g (s, u)) D :=
      hg.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn (fun _ hs ↦ hs)
    have hl : f (0, u) = (A.path Z b hb hmax).curve 0 := by
      simpa only [A.aFA, A.bfQ] using fmA u hu
    have hr : g (Real.sqrt b, u) = (A.path Z b hb hmax).curve b := by
      simpa only [A.aFA] using j27 u hu
    have hcomp := qf1 F jo T iE aaJ ko
      c b hc hcb hmax (A.path Z b hb hmax) hmin (fun s ↦ f (s, u)) (fun s ↦ g (s, u))
      D hD hDI hfD hgD (hjoin u hu) hl hr
    rw [A.aFA] at hcomp
    exact hcomp
  have nT (k : ℝ → M) (q : M) (hk : ∀ u ∈ Set.Ioo (-ρ) ρ, k u = q) :
      (jV (n := n) k 0 : Q) = 0 := by
    have heq : k =ᶠ[𝓝 (0 : ℝ)] (fun _ ↦ q) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hzero) (fun u hu ↦ hk u hu)
    unfold jV
    rw [heq.mfderiv_eq, mfderiv_const]
    rfl
  have hf0 := nT (fun u ↦ f (0, u)) p fmA
  have hg0 := nT (fun u ↦ g (0, u)) p gMM
  have hgb := nT (fun u ↦ g (Real.sqrt b, u)) (A.gamma Z b) j27
  have hdf := j2Y jo hL aaJ ko A W
    c hc aNQ f U hU hf ρ hρ hIc hfc
  have qf2 := j2Y jo hL aaJ ko A Z
    b hb hmax g U hU hg ρ hρ hI f12
  have qf3 := j2Y jo hL aaJ ko A Z
    c hc aNQ g U hU hg ρ hρ hIc hgc
  simp only [hf0, map_zero, sub_zero] at hdf
  simp only [hg0, hgb, map_zero, sub_self] at qf2
  simp only [hg0, map_zero, sub_zero] at qf3
  have hderiv := (hdf.add qf2).sub qf3
  have a8G := y8d.hasDerivAt_eq_zero hderiv
  exact sub_eq_zero.mp (by simpa only [add_zero] using a8G)
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
  {A : apa F T iE p} {Z W : Qd (𝓡 n) p} {c b : ℝ}
local notation "Q" => EuclideanSpace ℝ (Fin n)
namespace cKG
noncomputable def cue (D : cKG A Z W c b) (z : ℝ × Q) : ℝ :=
  ag4 F T 0 c (fun t ↦ D.family (z, Real.sqrt t))
noncomputable def cmC (D : cKG A Z W c b) (y : Q) : ℝ :=
  ag4 F T 0 b (fun t ↦ D.family ((0, y), Real.sqrt t)) - D.cue (0, y)
noncomputable def cost (D : cKG A Z W c b) (z : ℝ × Q) : ℝ :=
  D.cue (z.1, cct A Z W c z.1 + z.2) +
    D.cmC (cct A Z W c z.1 + z.2)
theorem qf6 (D : cKG A Z W c b)
    (jo : kD.{u}) (aaJ : 0 < iE)
    (ko : Set.Icc (T - iE) T ⊆ J) (hmax : b < iE)
    (d : ℝ) (hd : 0 < d) (hdb : d ≤ b) (z : ℝ × Q) (hz : z ∈ D.parameters) :
    Qo ℝ ∞ (fun w ↦ ag4 F T 0 d
      (fun t ↦ D.family (w, Real.sqrt t))) z := by
  have h := f1Y F jo T iE aaJ ko
    D.family D.domain D.aHN D.smooth (z, d) ⟨hd, hdb.trans_lt hmax⟩ (fun r hr ↦
      D.iFG ⟨hz, mul_nonneg (Real.sqrt_nonneg d) hr.1,
        (mul_le_of_le_one_right (Real.sqrt_nonneg d) hr.2).trans (Real.sqrt_le_sqrt hdb)⟩)
  exact h.comp z (contDiffAt_id.prodMk contDiffAt_const)
theorem fQx (D : cKG A Z W c b)
    (jo : kD.{u}) (aaJ : 0 < iE)
    (ko : Set.Icc (T - iE) T ⊆ J) (hc : 0 < c) (hcb : c < b) (hmax : b < iE)
    (z : ℝ × Q) (hz : z ∈ D.parameters) : Qo ℝ ∞ D.cue z :=
  D.qf6 jo aaJ ko hmax c hc hcb.le z hz
theorem fQy (D : cKG A Z W c b)
    (jo : kD.{u}) (aaJ : 0 < iE)
    (ko : Set.Icc (T - iE) T ⊆ J) (hc : 0 < c) (hcb : c < b) (hmax : b < iE)
    (y : Q) (hy : (0, y) ∈ D.parameters) : Qo ℝ ∞ D.cmC y := by
  exact ((D.qf6 jo aaJ ko hmax b (hc.trans hcb) le_rfl (0, y) hy).comp y
    (contDiffAt_const.prodMk contDiffAt_id)).sub
      ((D.fQx jo aaJ ko hc hcb hmax (0, y) hy).comp y
        (contDiffAt_const.prodMk contDiffAt_id))
theorem lww (D : cKG A Z W c b)
    (jo : kD.{u}) (aaJ : 0 < iE)
    (ko : Set.Icc (T - iE) T ⊆ J) (hc : 0 < c) (hcb : c < b) (hmax : b < iE) :
    Qo ℝ ∞ D.cost (0, 0) := by
  let a := cct A Z W c
  have ha : Qo ℝ ∞ (fun z : ℝ × Q ↦ a z.1 + z.2) (0, 0) :=
    (D.av5.comp (0, 0) contDiffAt_fst).add contDiffAt_snd
  have hL : Qo ℝ ∞ D.cue (0, a 0 + 0) := by
    simpa only [add_zero] using
      D.fQx jo aaJ ko hc hcb hmax (0, a 0) D.aCc
  have hS : Qo ℝ ∞ D.cmC (a 0 + 0) := by
    simpa only [add_zero] using
      D.fQy jo aaJ ko hc hcb hmax (a 0) D.aCc
  exact (hL.comp (0, 0) (contDiffAt_fst.prodMk ha)).add (hS.comp (0, 0) ha)
theorem y8i (D : cKG A Z W c b)
    (hc : 0 < c) (hcb : c < b) (hmax : b < iE) : D.cost (0, 0) = A.action Z b := by
  have hrec : Set.EqOn (fun s ↦ D.family ((0, cct A Z W c 0), s))
      (A.wJ Z) (Set.Icc 0 (Real.sqrt b)) := by
    intro s hs
    simpa only [zero_smul, add_zero] using D.recovery _ D.aCc s hs
  have hb := gFN A Z b (hc.trans hcb) hmax _ hrec
  simpa only [cost, cmC, add_zero, ← add_sub_assoc, add_sub_cancel_left] using hb
theorem lwx (D : cKG A Z W c b)
    (jo : kD.{u}) (aaJ : 0 < iE)
    (ko : Set.Icc (T - iE) T ⊆ J) (hc : 0 < c) (hcb : c < b) (hmax : b < iE)
    (hmin : aEx F T 0 b (A.path Z b (hc.trans hcb) hmax)) :
    IsLocalMin D.cost (0, 0) := by
  let a := cct A Z W c
  let k : ℝ × Q → ℝ × Q := fun z ↦ (z.1, a z.1 + z.2)
  let l : ℝ × Q → ℝ × Q := fun z ↦ (0, a z.1 + z.2)
  have ha : Qr (fun z : ℝ × Q ↦ a z.1 + z.2) (0, 0) :=
    ((D.av5.comp (0, 0) contDiffAt_fst).continuousAt).add continuousAt_snd
  have hk : Qr k (0, 0) := continuousAt_fst.prodMk ha
  have hl : Qr l (0, 0) := continuousAt_const.prodMk ha
  have hkN : ∀ᶠ z in 𝓝 ((0, 0) : ℝ × Q), k z ∈ D.parameters := by
    apply hk.preimage_mem_nhds
    simpa only [k, add_zero] using D.cgK.mem_nhds D.aCc
  have hlN : ∀ᶠ z in 𝓝 ((0, 0) : ℝ × Q), l z ∈ D.parameters := by
    apply hl.preimage_mem_nhds
    simpa only [l, add_zero] using D.cgK.mem_nhds D.aCc
  change ∀ᶠ z in 𝓝 ((0, 0) : ℝ × Q), D.cost (0, 0) ≤ D.cost z
  rw [D.y8i hc hcb hmax]
  filter_upwards [hkN, hlN] with z hz hz'
  let α : ℝ → M := fun s ↦ D.family (k z, s)
  let β : ℝ → M := fun s ↦ D.family (l z, s)
  let U : Set ℝ := (fun s ↦ (k z, s)) ⁻¹' D.domain ∩
    (fun s ↦ (l z, s)) ⁻¹' D.domain
  have hU : IsOpen U :=
    (D.aHN.preimage (continuous_const.prodMk continuous_id)).inter
      (D.aHN.preimage (continuous_const.prodMk continuous_id))
  have hI : Set.Icc 0 (Real.sqrt b) ⊆ U := fun s hs ↦
    ⟨D.iFG ⟨hz, hs⟩, D.iFG ⟨hz', hs⟩⟩
  have hα : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U :=
    D.smooth.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn (fun _ hs ↦ hs.1)
  have hβ : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ β U :=
    D.smooth.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn (fun _ hs ↦ hs.2)
  have nZ : α (Real.sqrt c) = β (Real.sqrt c) :=
    (D.marked z.1 (a z.1 + z.2)).trans (D.marked 0 (a z.1 + z.2)).symm
  have hleft : α 0 = (A.path Z b (hc.trans hcb) hmax).curve 0 := by
    rw [A.aFA]
    exact (D.left z.1 (a z.1 + z.2)).trans (A.bfQ Z).symm
  have hright : β (Real.sqrt b) = (A.path Z b (hc.trans hcb) hmax).curve b := by
    rw [A.aFA]
    have h := D.right 0 (a z.1 + z.2)
    simp only [zero_smul, add_zero] at h
    apply h.trans
    simpa only [Real.sq_sqrt (hc.trans hcb).le] using A.azL Z (Real.sqrt b)
      ⟨Real.sqrt_nonneg b, Real.sqrt_lt_sqrt (hc.trans hcb).le hmax⟩
  have hcomp := qf1 F jo T iE aaJ ko
    c b hc hcb hmax (A.path Z b (hc.trans hcb) hmax) hmin α β U hU hI hα hβ nZ hleft hright
  rw [A.aFA] at hcomp
  change A.action Z b ≤ _ at hcomp
  simpa only [cost, cue, cmC, α, β, k, l, a, add_sub_assoc] using hcomp
end cKG
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology intervalIntegral
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem qeJ (jo : kD.{u})
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (A : apa F T iE p) (Z : Qd (𝓡 n) p)
    (b : ℝ) (hb : 0 < b) (hmax : b < iE)
    (P : ∀ s, Qd (𝓡 n) (A.wJ Z s))
    (U : Set ℝ) (hU : IsOpen U) (hKU : Set.Icc 0 (Real.sqrt b) ⊆ U)
    (htime : U ⊆ Set.Ioo (-Real.sqrt iE) (Real.sqrt iE))
    (hα : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ (A.wJ Z) U)
    (hP : aL5 F T (A.wJ Z) P U) (B C : ℝ → ℝ)
    (hcoeff : ∀ s ∈ Set.Icc 0 (Real.sqrt b), ∀ f fp : ℝ,
      b7d F T (A.wJ Z s) s
        (jV (A.wJ Z) s) (f • P s)
        (fp • P s - (2 * s * f) •
          cmz jo (F.connection (T - s ^ 2)) (A.wJ Z s) (P s)) =
          fp ^ 2 + B s * f * fp + C s * f ^ 2)
    (f : ℝ → ℝ) (hf : Qi ℝ ∞ f U)
    (V : aqx F T 0 b (A.path Z b hb hmax))
    (hbase : V.ac1 = A.wJ Z)
    (aaL : ∀ s ∈ Set.Icc 0 (Real.sqrt b), (atq V s : E) = f s • P s)
    (D : aHY V) :
    by1 V D = dGn B C (Real.sqrt b) f := by
  let K := abF 0 b
  have b1U : K ⊆ U := by simpa only [K, abF, Real.sqrt_zero] using hKU
  have hKd : UniqueDiffOn ℝ K := uniqueDiffOn_Icc (Real.sqrt_lt_sqrt (le_refl 0) hb)
  let Y : ∀ s, Qd (𝓡 n) (A.wJ Z s) := fun s ↦ f s • P s
  have hY := f1U (A.wJ Z) P f U hU hα hf hP.smooth
  obtain ⟨HP⟩ := eem (A.wJ Z) P U K
    hU b1U isCompact_Icc hα hP.smooth
  obtain ⟨HY⟩ := eem (A.wJ Z) Y U K
    hU b1U isCompact_Icc hα hY
  have f1V : ∀ s ∈ K, (atq V s : E) = Y s := by
    simpa only [K, abF, Real.sqrt_zero, Y] using aaL
  change (∫ s in Real.sqrt 0..Real.sqrt b, bDB V D s) = _
  rw [Real.sqrt_zero]
  unfold dGn
  apply intervalIntegral.integral_congr
  intro s hs
  have hs' : s ∈ Set.Icc 0 (Real.sqrt b) := by
    simpa only [Set.uIcc_of_le (Real.sqrt_nonneg b)] using hs
  have hsK : s ∈ K := by simpa only [K, abF, Real.sqrt_zero] using hs'
  rw [qeF A Z b hb hmax Y HY V hbase f1V D s hsK,
    aL5.qeG F jo T iE aaJ ko (A.wJ Z)
      P f K U hU hα hf hP HP HY s hsK (hKU hs') (hKd s hsK) (htime (hKU hs'))]
  exact hcoeff s hs' (f s) (deriv f s)
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem y47 [Qn M]
    (jo : kD.{u}) (hL : an6 F T iE)
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (A : apa F T iE p) (Z : Qd (𝓡 n) p)
    (b : ℝ) (hb : 0 < b) (hmax : b < iE)
    (hmin : aEx F T 0 b (A.path Z b hb hmax))
    (ψ : M → ℝ) (O : Set M) (hO : IsOpen O) (hqO : A.gamma Z b ∈ O)
    (hψ : Qc (𝓡 n) (𝓘(ℝ, ℝ)) ∞ ψ O)
    (hvalue : ψ (A.gamma Z b) = A.action Z b / (2 * Real.sqrt b))
    (jG : ∀ᶠ q in 𝓝 (A.gamma Z b), ψ q ≤ aat F T p q b)
    (P : ∀ s, Qd (𝓡 n) (A.wJ Z s))
    (U : Set ℝ) (hU : IsOpen U) (hKU : Set.Icc 0 (Real.sqrt b) ⊆ U)
    (htime : U ⊆ Set.Ioo (-Real.sqrt iE) (Real.sqrt iE))
    (hα : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ (A.wJ Z) U)
    (hP : aL5 F T (A.wJ Z) P U) (B C : ℝ → ℝ)
    (hcoeff : ∀ s ∈ Set.Icc 0 (Real.sqrt b), ∀ f fp : ℝ,
      b7d F T (A.wJ Z s) s
        (jV (A.wJ Z) s) (f • P s)
        (fp • P s - (2 * s * f) •
          cmz jo (F.connection (T - s ^ 2)) (A.wJ Z s) (P s)) =
          fp ^ 2 + B s * f * fp + C s * f ^ 2) :
    ∀ f : ℝ → ℝ, Qi ℝ ∞ f U → f 0 = 0 →
      (2 * Real.sqrt b * (F.connection (T - b)).k8 ψ (A.gamma Z b)
        (P (Real.sqrt b)) (P (Real.sqrt b))) * f (Real.sqrt b) ^ 2 ≤
          dGn B C (Real.sqrt b) f := by
  intro f hf hf0
  let c := Real.sqrt b
  have hc : 0 < c := Real.sqrt_pos.mpr hb
  have hcK : c ∈ Set.Icc 0 c := ⟨hc.le, le_rfl⟩
  have hc2 : c ^ 2 = b := Real.sq_sqrt hb.le
  have hY := f1U (A.wJ Z) P f U hU hα hf hP.smooth
  obtain ⟨V, hbase, aaL⟩ := gME jo
    aaJ ko A Z b hb hmax (fun s ↦ f s • P s) U hU hKU hα hY (by simp [hf0])
  obtain ⟨D, acM⟩ := mkf jo hL aaJ ko
    A Z b hb hmax hmin ψ O hO hqO hψ hvalue jG V hbase
  rw [qeJ jo aaJ ko A Z b hb hmax P U hU hKU htime
    hα hP B C hcoeff f hf V.toaqx hbase aaL D, aaL c hcK] at acM
  obtain ⟨H, hH⟩ := mly F T iE aaJ ko
    (A.gamma Z b) c (htime (hKU hcK)) ψ O hO hqO hψ
  rw [hc2] at hH
  have jg : (F.connection (T - b)).k8 ψ (A.gamma Z b) (f c • P c) (f c • P c) =
      f c ^ 2 * (F.connection (T - b)).k8 ψ (A.gamma Z b) (P c) (P c) := by
    rw [hH, hH]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  rw [jg] at acM
  have h := (le_div_iff₀ (by positivity : 0 < 2 * c)).mp acM
  nlinarith
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M] [Qn M] [T3Space M] [SecondCountableTopology M]
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "Q" => ℝ × (V × V)
set_option backward.isDefEq.respectTransparency false in
theorem y9z {J : Set ℝ}
    (F : bY n M J) (jo : kD.{u})
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (acn : azg F (Set.Icc (T - b) T)) (p0 : M) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨(F.metric T).toRiemannianMetric⟩
    Set.univ ×ˢ Set.Ico 0 (Real.sqrt b) ⊆ eza (n := n)
      (fun z ↦ cUc F T b p0 z.1 z.2) := by
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  rintro ⟨Z0, S⟩ ⟨_, hS⟩
  let f : TangentSpace (𝓡 n) p0 × ℝ → M :=
    fun z ↦ cUc F T b p0 z.1 z.2
  let B := {s : ℝ | (Z0, s) ∈ eza (n := n) f}
  have hB : IsOpen B := (qgr (n := n) f).preimage
    (continuous_const.prodMk continuous_id)
  have h0 : (0 : ℝ) ∈ B :=
    y9A F jo T b hb ko p0 Z0
  have hclosed : closure B ∩ Set.Icc 0 S ⊆ B := by
    rintro t ⟨htcl, htS⟩
    rcases eq_or_lt_of_le htS.1 with heq | htpos
    · simpa only [← heq] using h0
    have htb : t < Real.sqrt b := htS.2.trans_lt hS.2
    let q0 : TangentBundle (𝓡 n) M := ⟨p0, (2 : ℝ) • Z0⟩
    let γ := cUc F T b p0 Z0
    let D := dGo F T b 0 q0
    have hD : IsOpen D := mlp F T b 0 q0
    have hγ : cC1 F T γ D :=
      mlr F jo T b hb ko 0 q0
    have htD : t ∈ D :=
      mlx F jo T b hb ko acn q0 ⟨htS.1, htb⟩
    let p := γ t
    let phase := aQr (n := n) γ
    let psi : ℝ → Q := fun r ↦ (r, bGz p (phase r))
    have htime : t ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b) :=
      ⟨(neg_lt_zero.mpr (Real.sqrt_pos.mpr hb)).trans htpos, htb⟩
    obtain ⟨A⟩ := mlv F jo T b hb ko p (psi t)
      ⟨htime, (chartAt V p).map_source (mem_chart_source V p)⟩
    let C := D ∩ γ ⁻¹' (chartAt V p).source
    have hC : IsOpen C :=
      hγ.smooth.continuousOn.isOpen_inter_preimage hD (chartAt V p).open_source
    have htC : t ∈ C := ⟨htD, mem_chart_source V p⟩
    have zW : ContMDiffOn (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞ phase C :=
      (f16 γ D hD hγ.smooth).mono Set.inter_subset_left
    have jU : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, V × V)) ∞
        (fun r ↦ bGz p (phase r)) C :=
      (cP9 p).comp zW (fun r hr ↦ hr.2)
    have aad : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Q)) ∞ psi C :=
      (contMDiffOn_prod_module_iff psi).mpr ⟨contMDiffOn_id, jU⟩
    let N := (C ∩ psi ⁻¹' A.neighborhood) ∩
      (Set.Ioo (t - A.radius) (t + A.radius) ∩ Set.Ioo 0 (Real.sqrt b))
    have hN : IsOpen N :=
      (aad.continuousOn.isOpen_inter_preimage hC A.a5x).inter
        (isOpen_Ioo.inter isOpen_Ioo)
    have htN : t ∈ N := ⟨⟨htC, A.aCc⟩,
      ⟨by linarith [A.radius_pos], by linarith [A.radius_pos]⟩, htpos, htb⟩
    obtain ⟨r, hrN, hrB⟩ := mem_closure_iff.mp htcl N hN htN
    have hrt : t ∈ Set.Ioo (r - A.radius) (r + A.radius) := by
      constructor <;> linarith [hrN.2.1.1, hrN.2.1.2]
    exact y9B F jo T b hb ko
      acn p0 p (psi t) A Z0 r t ⟨hrN.2.2.1.le, hrN.2.2.2⟩ htpos hrt
      hrN.1.1.2 hrN.1.2 hrB
  have hsub : Set.Icc 0 S ⊆ B :=
    isPreconnected_Icc.subset_of_closure_inter_subset hB ⟨0, ⟨le_rfl, hS.1⟩, h0⟩ hclosed
  exact hsub ⟨hS.1, le_rfl⟩
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M] [Qn M] [T3Space M] [SecondCountableTopology M]
theorem qfg {J : Set ℝ}
    (F : bY n M J) (jo : kD.{u})
    (T iE : ℝ) (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (acn : azg F (Set.Icc (T - iE) T))
    (hL : an6 F T iE) (p : M) (A : apa F T iE p)
    (Q : Set (M × ℝ)) (hQ : Qm Q) (hQt : Q ⊆ Set.univ ×ˢ Set.Ioo 0 iE) :
    Qm {z : Qd (𝓡 n) p × ℝ |
      ∃ (ht : 0 < z.2) (hmax : z.2 < iE), (A.gamma z.1 z.2, z.2) ∈ Q ∧
        aEx F T 0 z.2 (A.path z.1 z.2 ht hmax)} := by
  letI : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  letI : FiniteDimensional ℝ (Qd (𝓡 n) p) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qd (𝓡 n) : M → Type _) p
  rcases Q.eq_empty_or_nonempty with hzero | hnonempty
  · simpa only [hzero, Set.mem_empty_iff_false, false_and, exists_false,
      Set.ofPred_false] using (isCompact_empty : IsCompact (∅ : Set (TangentSpace (𝓡 n) p × ℝ)))
  obtain ⟨za, hza, hmin⟩ := hQ.exists_isMinOn hnonempty continuous_snd.continuousOn
  obtain ⟨zb, hzb, hmax⟩ := hQ.exists_isMaxOn hnonempty continuous_snd.continuousOn
  obtain ⟨R, _, hR⟩ := mkS F jo T iE aaJ
    ko acn hL p A Q hQ hQt
  let K := Metric.closedBall (0 : Qd (𝓡 n) p) R ×ˢ Set.Icc za.2 zb.2
  have hK : Qm K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hKt : K ⊆ Set.univ ×ˢ Set.Ioo 0 iE := by
    intro z hz
    exact ⟨Set.mem_univ _, (hQt hza).2.1.trans_le hz.2.1,
      hz.2.2.trans_lt (hQt hzb).2.2⟩
  let S := {z : Qd (𝓡 n) p × ℝ | z ∈ K ∧
    ∃ (ht : 0 < z.2) (hm : z.2 < iE),
      aEx F T 0 z.2 (A.path z.1 z.2 ht hm)}
  have hS : Qm S := y6r F jo T iE
    aaJ ko hL p A K hK hKt
  let Φ : Qd (𝓡 n) p × ℝ → M × ℝ := fun z ↦ (A.gamma z.1 z.2, z.2)
  have hΦ : Qp Φ S :=
    (A.bwt.continuousOn.mono (fun z hz ↦ hKt hz.1)).prodMk continuous_snd.continuousOn
  have hSQ : Qm (S ∩ Φ ⁻¹' Q) :=
    hS.of_isClosed_subset (hΦ.preimage_isClosed_of_isClosed hS.isClosed hQ.isClosed)
      Set.inter_subset_left
  have heq : S ∩ Φ ⁻¹' Q = {z : Qd (𝓡 n) p × ℝ |
      ∃ (ht : 0 < z.2) (hm : z.2 < iE), (A.gamma z.1 z.2, z.2) ∈ Q ∧
        aEx F T 0 z.2 (A.path z.1 z.2 ht hm)} := by
    ext z
    constructor
    · rintro ⟨⟨_, ht, hm, abf⟩, hzQ⟩
      exact ⟨ht, hm, hzQ, abf⟩
    · rintro ⟨ht, hm, hzQ, abf⟩
      have hnorm : ‖z.1‖ ≤ R := by
        rw [norm_eq_sqrt_real_inner]
        exact hR z.1 z.2 ht hm hzQ abf
      refine ⟨⟨?_, ht, hm, abf⟩, hzQ⟩
      exact ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hnorm,
        hmin hzQ, hmax hzQ⟩
  exact heq ▸ hSQ
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral BigOperators
namespace PoincareMT.oz
open aaE.Variation aaE.Variation.Geometry
open aaE.Variation.Frame
variable {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin 2)) M] [Qf (𝓡 2) ∞ M]
  [Qk M] [Qq M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qn M]
theorem zap (K : oz 2 M)
    {τ m : ℝ} (hτ : 0 < τ) (q : adA K.flow 0 0 τ)
    (S : a1F q)
    (E : agB (Icc 0 (Real.sqrt τ)) S.curve
      (acy (n := 2) S.curve (Icc 0 (Real.sqrt τ))))
    (hmin : ∀ r : adA K.flow 0 0 τ, r.curve 0 = q.curve 0 →
      ag4 K.flow 0 0 τ q.curve ≤ ag4 K.flow 0 0 τ r.curve)
    (atM : ∀ s ∈ Ioo 0 (Real.sqrt τ),
      aTN K.flow 0 S.curve (Icc 0 (Real.sqrt τ)) E s)
    (yP : acy (n := 2) S.curve (Icc 0 (Real.sqrt τ)) (Real.sqrt τ) = 0)
    (afT : ag4 K.flow 0 0 τ q.curve = 2 * Real.sqrt τ * m)
    (U : Set ℝ) (hU : IsOpen U) (hCU : Icc 0 (Real.sqrt τ) ⊆ U)
    (hα : Qc (𝓘(ℝ, ℝ)) (𝓡 2) ∞ S.curve U)
    (P : Fin 2 → ∀ s, Qd (𝓡 2) (S.curve s))
    (hP : ∀ i, aL5 K.flow 0 S.curve (P i) U)
    (horth : ∀ s ∈ Icc 0 (Real.sqrt τ), ∀ i j,
      (K.flow.metric (0 - s ^ 2)).inner (S.curve s) (P i s) (P j s) =
        if i = j then 1 else 0) :
    τ * (K.flow.connection (-τ)).aF (S.curve (Real.sqrt τ)) + m ≤ 2 := by
  classical
  let c := Real.sqrt τ
  let C := Icc (0 : ℝ) c
  have hc : 0 < c := Real.sqrt_pos.mpr hτ
  let EP (i : Fin 2) : agB U S.curve (P i) :=
    Classical.choice (gMf hU S.curve hα (P i) (hP i).smooth)
  let Y (i : Fin 2) : ∀ s, Qd (𝓡 2) (S.curve s) := fun s ↦ (s / c) • P i s
  let HY (i : Fin 2) : agB U S.curve (Y i) :=
    ml5 (EP i) (fun s ↦ s / c) (contDiff_id.div_const c)
  let H (i : Fin 2) : agB C S.curve (Y i) :=
    deE hCU (HY i)
  let d (i : Fin 2) := eXL K.flow 0 S.curve C (Y i) (H i)
  let D := fun s ↦ ∑ i : Fin 2, d i s
  have hindex (i : Fin 2) : Qt (d i) volume 0 c ∧
      0 ≤ ∫ s in (0 : ℝ)..c, d i s := by
    exact K.zaF S E hmin atM yP
      (Y i) U hU hCU (zaI (HY i) hα)
      (by simp only [Y, zero_div, zero_smul]) (H i)
  have hD : Qt D volume 0 c :=
    IntervalIntegrable.sum Finset.univ (fun i _ ↦ (hindex i).1)
  have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..c, D s := by
    rw [show D = fun s ↦ ∑ i : Fin 2, d i s from rfl,
      intervalIntegral.integral_finsetSum (fun i _ ↦ (hindex i).1)]
    exact Finset.sum_nonneg (fun i _ ↦ (hindex i).2)
  apply K.zaJ hτ q S E atM yP
    afT D hD ?_ hnonneg
  intro s hs
  have hsC : s ∈ C := Ioo_subset_Icc_self hs
  have hCs : UniqueDiffWithinAt ℝ C s := uniqueDiffOn_Icc hc s hsC
  let A := acy (n := 2) S.curve C s
  let L := K.flow.connection (0 - s ^ 2)
  have hDY (i : Fin 2) :
      ajM K.flow (fun r ↦ 0 - r ^ 2) S.curve (Y i) C (H i) s =
        (1 / c - s * (s / c) * L.aF (S.curve s)) • P i s := by
    exact zaK K.flow 0 S.curve (P i)
      (deE hCU (EP i)) c (H i) hU hα (hP i)
      hsC (hCU hsC) hCs (ml6 s)
  obtain ⟨e, he⟩ := zaL (K.flow.metric (0 - s ^ 2))
    (S.curve s) (fun i ↦ P i s) (horth s hsC)
  have htrace := zaM L (S.curve s) A s (ne_of_gt hc) e
  simp only [he] at htrace
  have hsum : c ^ 2 * D s =
      2 - 4 * s ^ 2 * L.aF (S.curve s) +
        2 * s ^ 4 * (L.laplacian L.aF (S.curve s) +
          L.aF (S.curve s) ^ 2) - s ^ 2 * L.e4 (S.curve s) A A := by
    convert htrace using 1
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [d, eXL]
    rw [hDY i]
  exact hsum.trans (congrArg (fun t : ℝ ↦
    2 - 4 * s ^ 2 * (K.flow.connection t).aF (S.curve s) +
      2 * s ^ 4 * ((K.flow.connection t).laplacian
        (K.flow.connection t).aF (S.curve s) +
        (K.flow.connection t).aF (S.curve s) ^ 2) -
      s ^ 2 * (K.flow.connection t).e4 (S.curve s) A A) (zero_sub (s ^ 2)))
end PoincareMT.oz
end
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M] [Qn M] [T2Space M]
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem y6B {J : Set ℝ} {F : bY n M J}
    (jo : kD.{u}) {T iE : ℝ}
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (hL : an6 F T iE) {p q : M} {b : ℝ}
    (A : apa F T iE p) (r : aZQ F T iE p q b) :
    deriv (fun s ↦ r.representative (q, s)) b =
        (F.connection (T - b)).aF q - r.representative (q, b) / b +
          bwq F T r.path.curve r.bI3 b /
            (2 * b * Real.sqrt b) ∧
      aTL F T r.representative b q =
        r.representative (q, b) / b -
          bwq F T r.path.curve r.bI3 b /
            (b * Real.sqrt b) - (F.connection (T - b)).aF q := by
  obtain ⟨Z, abf, _⟩ := gMK jo hL aaJ ko
    A b r.ai5 r.ad4 r.path r.fiH r.minimizing
  have j6 : A.gamma Z b = q := (abf ⟨r.ai5.le, le_rfl⟩).symm.trans r.fiI
  have hvalue := mkZ r A Z abf
  have hB : ContMDiffAt ((𝓡 n).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ)) ∞
      r.representative (A.gamma Z b, b) := by
    rw [j6]
    exact r.eQ7
  have eXF : r.representative (A.gamma Z b, b) = A.action Z b / (2 * Real.sqrt b) := by
    rw [j6]
    exact hvalue
  have nW : ∀ᶠ w in 𝓝 (A.gamma Z b, b),
      r.representative w ≤ aat F T p w.1 w.2 := by
    rw [j6]
    filter_upwards [r.a5x.mem_nhds r.aCc] with w hw
    exact (r.cbo w hw).le
  obtain ⟨_, oR, htime⟩ := y6D
    jo aaJ ko hL A Z b r.ai5 r.ad4 r.representative hB eXF nW
  have hK := (mk5 jo ko r A Z abf).trans
    (qfm jo aaJ ko A Z b r.ai5 r.ad4)
  rw [j6] at oR htime hK
  constructor
  · rw [htime, hK, hvalue]
    field_simp [r.ai5.ne', (Real.sqrt_pos.mpr r.ai5).ne']
    ring
  · rw [oR, hK, hvalue]
    field_simp [r.ai5.ne', (Real.sqrt_pos.mpr r.ai5).ne']
    ring
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology RealInnerProductSpace
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
theorem qfa {J : Set ℝ} [T2Space M] (F : bY n M J)
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (γ : ℝ → M) (U : Set ℝ) (hU : IsOpen U) (eaO : IsPreconnected U)
    (htime : U ⊆ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (hγ : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ U)
    (a c s0 : ℝ) (hKU : Set.Icc a c ⊆ U) (hs0 : s0 ∈ Set.Icc a c)
    (e : Fin n → Qd (𝓡 n) (γ s0))
    (he : ∀ i j, (F.metric (T - s0 ^ 2)).inner (γ s0) (e i) (e j) =
      if i = j then 1 else 0) :
    ∃ (D : Set ℝ) (P : Fin n → ∀ t, Qd (𝓡 n) (γ t)),
      IsOpen D ∧ IsPreconnected D ∧ Set.Icc a c ⊆ D ∧ D ⊆ U ∧
        (∀ i, P i s0 = e i) ∧ (∀ i, aL5 F T γ (P i) D) ∧
        ∀ t ∈ D, ∀ i j, (F.metric (T - t ^ 2)).inner (γ t) (P i t) (P j t) =
          if i = j then 1 else 0 := by
  classical
  choose D P hD hconn hKD hDU hP0 hP using fun i : Fin n ↦
    mkC F T b hb ko γ U hU htime hγ a c s0 hKU hs0 (e i)
  let W := U ∩ ⋂ i, D i
  have hW : IsOpen W := hU.inter (isOpen_iInter_of_finite hD)
  have eOP : IsPreconnected W :=
    (eaO.ordConnected.inter (Set.ordConnected_iInter fun i ↦ (hconn i).ordConnected)).isPreconnected
  have hKW : Set.Icc a c ⊆ W := fun t ht ↦
    ⟨hKU ht, Set.mem_iInter.mpr (fun i ↦ hKD i ht)⟩
  have hWi (i : Fin n) : W ⊆ D i := fun _ ht ↦ Set.mem_iInter.mp ht.2 i
  have hPW (i : Fin n) := (hP i).mono (hWi i)
  refine ⟨W, P, hW, eOP, hKW, Set.inter_subset_left, hP0, hPW, ?_⟩
  intro t ht i j
  have hp := aL5.mkE F T b hb ko γ (P i) (P j) W
    hW eOP (fun _ h ↦ htime h.1) (hγ.mono Set.inter_subset_left)
    (hPW i) (hPW j) t s0 ht (hKW hs0)
  rw [hp, hP0 i, hP0 j]
  exact he i j
set_option backward.isDefEq.respectTransparency false in
theorem iFf (g : RiemannianMetric n M) (p : M)
    (v : Fin n → TangentSpace (𝓡 n) p)
    (hv : ∀ i j, g.inner p (v i) (v j) = if i = j then 1 else 0) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∃ e : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) p), ∀ i, e i = v i := by
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : FiniteDimensional ℝ (TangentSpace (𝓡 n) p) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  have hon : Orthonormal ℝ v := orthonormal_iff_ite.mpr hv
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 n) p) = n := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n
    simp
  have hsp := hon.linearIndependent.span_eq_top_of_card_eq_finrank'
    (by simpa only [Fintype.card_fin] using hdim.symm)
  refine ⟨OrthonormalBasis.mk hon hsp.ge, ?_⟩
  intro i
  exact congrFun (OrthonormalBasis.coe_mk hon hsp.ge) i
set_option backward.isDefEq.respectTransparency false in
theorem y53 (g : RiemannianMetric n M) (p : M) :
    ∃ e : Fin n → Qd (𝓡 n) p,
      ∀ i j, g.inner p (e i) (e j) = if i = j then 1 else 0 := by
  letI : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hdim : Module.finrank ℝ (Qd (𝓡 n) p) = n := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n
    simp
  let e := (g.orthonormalBasis p).reindex (finCongr hdim)
  exact ⟨e, orthonormal_iff_ite.mp e.orthonormal⟩
end PoincareMT.xT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
private theorem ytc (M : l5.{u})
    {g h : ℝ → RiemannianMetric 3 M.carrier}
    (D : ∀ t, aO (g t)) (E : ∀ t, aO (h t))
    (hg : g = h) (hD : HEq D E) :
    (fun t x => (D t).aF x) = fun t x => (E t).aF x := by
  cases hg
  cases hD
  rfl
namespace edA
variable {F : kW.{u}} {T : ℝ}
  {L : aRq F T} {R : apc L.cvl}
  (D : edA L R)
theorem scalar_eq (t : ℝ) (x : (F.slice L.start).carrier) :
    (D.reference.flow.connection t).aF x =
      (L.flow.connection t).aF x :=
  congrFun (congrFun (ytc (F.slice L.start)
    D.reference.flow.connection L.flow.connection D.ahN D.a9U) t) x
noncomputable def identify (t : Ico D.reference.kQ T) :
    Diffeomorph (𝓡 3) (𝓡 3) (F.slice t.1).carrier (F.slice L.start).carrier ∞ :=
  (L.identify ⟨t.1, D.edB.le.trans t.2.1, t.2.2⟩).symm
theorem p1z (t : Ico D.reference.kQ T) (x : (F.slice L.start).carrier) :
    D.identify t (L.identify ⟨t.1, D.edB.le.trans t.2.1, t.2.2⟩ x) = x :=
  (L.identify _).symm_apply_apply x
theorem ys8 (t : Ico D.reference.kQ T) (x : (F.slice L.start).carrier) :
    R.history.forward t.1 (D.reference.bwm t.2)
      (D.reference.forward t.1 t.2 x) = (D.identify t).symm x :=
  D.maS t.1 t.2 x
theorem amg (t : Ico D.reference.kQ T)
    (x : (F.slice L.start).carrier) (v w : TangentSpace (𝓡 3) x) :
    let s : Ico L.start T := ⟨t.1, D.edB.le.trans t.2.1, t.2.2⟩
    (D.reference.flow.metric t.1).inner (D.identify t (L.identify s x))
      (mfderiv (𝓡 3) (𝓡 3) (D.identify t) (L.identify s x)
        (mfderiv (𝓡 3) (𝓡 3) (L.identify s) x v))
      (mfderiv (𝓡 3) (𝓡 3) (D.identify t) (L.identify s x)
        (mfderiv (𝓡 3) (𝓡 3) (L.identify s) x w)) =
      (L.flow.metric t.1).inner x v w := by
  let e := L.identify ⟨t.1, D.edB.le.trans t.2.1, t.2.2⟩
  have hcomp : e.symm ∘ e = id := by funext y; exact e.symm_apply_apply y
  have hd : (mfderiv (𝓡 3) (𝓡 3) e.symm (e x)).comp
      (mfderiv (𝓡 3) (𝓡 3) e x) = ContinuousLinearMap.id ℝ _ := by
    rw [← mfderiv_comp x (e.symm.contMDiff.mdifferentiable (by simp) _)
      (e.contMDiff.mdifferentiable (by simp) _), hcomp, mfderiv_id]
  have hv (z : TangentSpace (𝓡 3) x) :
      mfderiv (𝓡 3) (𝓡 3) e.symm (e x) (mfderiv (𝓡 3) (𝓡 3) e x z) = z :=
    congrArg (fun f => f z) hd
  change (D.reference.flow.metric t.1).inner (e.symm (e x))
    (mfderiv (𝓡 3) (𝓡 3) e.symm (e x) (mfderiv (𝓡 3) (𝓡 3) e x v))
    (mfderiv (𝓡 3) (𝓡 3) e.symm (e x) (mfderiv (𝓡 3) (𝓡 3) e x w)) = _
  rw [hv, hv, e.symm_apply_apply, congrFun D.ahN t.1]
theorem aBH (t : Ico D.reference.kQ T) (x : (F.slice L.start).carrier) :
    let s : Ico L.start T := ⟨t.1, D.edB.le.trans t.2.1, t.2.2⟩
    (D.reference.flow.connection t.1).aF (D.identify t (L.identify s x)) =
      (L.flow.connection t.1).aF x := by
  dsimp only
  rw [D.p1z]
  exact D.scalar_eq _ _
theorem ea3 (a b : ℝ) (hab : a < b)
    (hJ : Icc a b ⊆ F.vO) (habs : Disjoint F.lG (Ioc a b))
    (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hs' : s ∈ Ico D.reference.kQ T) (ht' : t ∈ Ico D.reference.kQ T)
    (x : (F.slice s).carrier) :
    D.identify ⟨t, ht'⟩
        ((F.am3 a b hab hJ habs).transport ⟨s, hs⟩ ⟨t, ht⟩ x) =
      D.identify ⟨s, hs'⟩ x := by
  let s' : Ico L.start T := ⟨s, D.edB.le.trans hs'.1, hs'.2⟩
  let t' : Ico L.start T := ⟨t, D.edB.le.trans ht'.1, ht'.2⟩
  have h := L.ea3 a b hab hJ habs s t hs ht s'.2 t'.2
    ((L.identify s').symm x)
  simpa only [s', t', identify, Diffeomorph.apply_symm_apply,
    Diffeomorph.symm_apply_apply] using
    congrArg (L.identify t').symm h
end edA
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Function
open scoped Manifold ContDiff Topology intervalIntegral
universe u
namespace PoincareMT.Proofs.M12
end PoincareMT.Proofs.M12
open PoincareMT.aDq.l9
namespace PoincareMT.Proofs.wI
open PoincareMT.Proofs.M12
theorem yjf
    {F : uO.{u}} (G : boH F)
    (j5 : aaM.{u} 3)
    {C : l5.{u}} [CompactSpace C.carrier]
    {origin scale : ℝ} {J : mO}
    {U : TopologicalSpace.Opens C.carrier}
    (e : abI F C origin scale J.domain U)
    (hI : (ap5 origin scale e.iO J).domain ⊆ F.interval)
    (aMI : RiemannianMetric 3 C.carrier) {mu A h c ell theta : ℝ}
    (aar : (ap5 origin scale e.iO J).domain =
      Ioo origin (origin + theta * h ^ 2))
    (hmu : 0 < mu) (hA : 0 < A) (hh : 0 < h) (hc : 0 < c)
    (lX : theta < 1)
    (kH : ell < mu * A ^ 2 / 4)
    (htop : ell < -(c / 2) * (Real.log (1 - theta) + Real.log 2))
    (hbound : ∀ (s : ℝ) (hs : s ∈ J.domain) (z : U)
      (v : Qd (𝓡 3) z.val),
      scale * (mu * aMI.inner z.val v v) ≤ e.abL s hs z.val v v)
    (hscalar : ∀ w : (G.realization.oZ.interval
        (ap5 origin scale e.iO J)).Point × U,
      c / (2 * (1 - (w.1.val - origin) / h ^ 2) * h ^ 2) ≤
        afA G.toacL.wC (ato G.realization e w))
    (center : C.carrier) (hsource : (U : Set C.carrier) = aMI.ball center (A * h))
    {T tau a b : ℝ} {x y : G.toacL.Point}
    (p : zH G.toacL T 0 tau x y)
    (ha : 0 < a) (hab : a < b) (a8a : b ≤ tau)
    (hout : p.curve a ∉ range (ato G.realization e))
    (z : (G.realization.oZ.interval
      (ap5 origin scale e.iO J)).Point × U)
    (j6 : p.curve b = ato G.realization e z)
    (hinner : z.2.val ∈ aMI.ball center (A * h / 2))
    (fnE : (z.1.val - origin) / h ^ 2 ≤ 1 / 2) :
    ∃ r ∈ Ico a b, ell < ∫ t in r..b, bwk p t := by
  have oT : origin + theta * h ^ 2 - origin ≤ h ^ 2 := by
    nlinarith [sq_nonneg h]
  obtain ⟨r, hr, _, lU, _, hcase⟩ :=
    pYL G j5 e hI aar aMI hmu hA hh oT
      hbound center hsource p ha hab a8a hout z j6 hinner
  refine ⟨r, hr, ?_⟩
  rcases hcase with l9g | jYu
  · exact kH.trans_le l9g
  have jpC := p.ay6 r ⟨ha.le.trans hr.1, hr.2.le.trans a8a⟩
  have foQ := p.ay6 b ⟨ha.le.trans hab.le, a8a⟩
  have l9h : G.toacL.e9.rW (p.curve b) = z.1.val := by
    rw [j6]
    exact ecJ G.realization e z
  have yjg : (T - origin - r) / h ^ 2 = theta := by
    change G.toacL.e9.rW (p.curve r) =
      origin + theta * h ^ 2 at jYu
    apply (div_eq_iff (sq_pos_of_pos hh).ne').mpr
    linarith
  have yjh : (T - origin - b) / h ^ 2 ≤ 1 / 2 := by
    have hnum : T - origin - b = z.1.val - origin := by linarith
    rwa [hnum]
  apply yji j5 p hc lX htop hh (ha.trans_le hr.1)
    hr.2.le a8a yjg yjh
  intro t ht
  obtain ⟨w, hw⟩ := lU ⟨ht.1, ht.2.le⟩
  have yjj := p.ay6 t
    ⟨(ha.le.trans hr.1).trans ht.1.le, ht.2.le.trans a8a⟩
  have lB : w.1.val = T - t := by
    rw [← ecJ G.realization e w, hw]
    exact yjj
  have h := hscalar w
  rw [hw, lB] at h
  convert h using 1
  congr 2
  ring
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.Proofs.wI
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem l9Y
    (j5 : aaM.{u} n)
    (E : acB G T x)
    {F0 : Set G.Point} {delta H D CR bjh : ℝ}
    (hdelta : 0 < delta) (hD : 0 ≤ D) (hCR : 0 ≤ CR) (ckB : 0 ≤ bjh)
    (m5 : ∀ q ∈ F0, ∀ v w : G.Horizontal q, |arB G.wC q v w| ≤
      CR * Real.sqrt (G.e9.q8.inner q v v) *
        Real.sqrt (G.e9.q8.inner q w w))
    (oR : ∀ q ∈ F0, ∀ v : G.Horizontal q,
      |aKR G q v.val| ≤
        bjh * Real.sqrt (G.e9.q8.inner q v v)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Z : G.Horizontal x, ∀ s : ℝ,
      ∀ jG : delta ≤ s, s ≤ H → ∀ hs : (Z, s) ∈ E.domain,
      E.action Z s ≤ D → (∀ r ∈ Icc 0 s, E.gamma Z r ∈ F0) →
      ∀ r ∈ Icc 0 s,
        G.e9.q8.inner
          ((E.adZ Z s hs (hdelta.trans_le jG)).curve r)
          ((E.adZ Z s hs (hdelta.trans_le jG)).zP r)
          ((E.adZ Z s hs (hdelta.trans_le jG)).zP r) ≤ C := by
  let A := 2 * H ^ 2 * bjh + 4 * H * CR
  let B := Real.exp (A * H) * (2 * D + 4 * ((n : ℝ) * CR) * H ^ 3 + H)
  let C := (Real.sqrt (B / delta + 4 * H ^ 2)) ^ 2
  refine ⟨C, sq_nonneg _, ?_⟩
  intro Z s jG j4 hs afT abP r hr
  have hpos : 0 < s := hdelta.trans_le jG
  let R := E.adZ Z s hs hpos
  have ahM : nU 0 (s ^ 2) = Icc 0 s := by
    rw [nU, Real.sqrt_zero, Real.sqrt_sq hpos.le]
  have fKI (a : ℝ) (ha : a ∈ nU 0 (s ^ 2)) : R.curve a ∈ F0 := by
    rw [k6.cmx E Z hs hpos ha]
    exact abP a (ahM ▸ ha)
  have zQ := k6.oXT j5 R (E.c0O Z s hs hpos)
    (E.da5 Z s hs hpos) hdelta
    (by simpa only [Real.sqrt_sq hpos.le] using jG)
    (by simpa only [Real.sqrt_sq hpos.le] using j4) hCR ckB hD
    (by simpa only [← E.bPp Z s hs hpos] using afT)
    (fun a ha => m5 _ (fKI a ha))
    (fun a ha => oR _ (fKI a ha)) (ahM.symm ▸ hr)
  change G.e9.q8.inner (R.curve r)
    (R.zP r) (R.zP r) + 4 * r ^ 2 ≤ C at zQ
  nlinarith [sq_nonneg r]
end PoincareMT.Proofs.wI
end
section
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.M32
variable {M N : Type u}
  [Qb M] [Qe (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [T3Space M] [Qk M] [Qq M]
  [Qb N] [Qe (Qa ℝ (Fin 3)) N]
  [Qf (𝓡 3) ∞ N] [T3Space N] [Qk N] [Qq N]
  {g : RiemannianMetric 3 M} {h : RiemannianMetric 3 N}
  {e : Diffeomorph (𝓡 3) (𝓡 3) M N ∞}
noncomputable def xXM {D' : aO h} {C : ℝ}
    (K : aBD h D' C) (he : ame g h e 1)
    (a9k : aI5 g h e 1) (D : aO g) :
    aBD g D C := by
  have hpair (x : M) (v w : Qd (𝓡 3) x)
      (hv : aO.afl g x v w) :
      aO.afl h (e x)
        (mfderiv (𝓡 3) (𝓡 3) e x v) (mfderiv (𝓡 3) (𝓡 3) e x w) := by
    simpa only [aO.afl, he x v v, he x w w,
      he x v w, one_mul] using hv
  exact {
    an2 := K.an2
    basepoint := e.symm K.basepoint
    carrier := e ⁻¹' K.carrier
    arX := by
      rw [K.arX]
      exact l3Z e.toHomeomorph K.basepoint
    compact := e.toHomeomorph.isCompact_preimage.mpr K.compact
    topology := by
      rcases K.topology with hQ | hQ
      · obtain ⟨Q⟩ := hQ
        exact Or.inl ⟨pRh e Q⟩
      · obtain ⟨Q⟩ := hQ
        exact Or.inr ⟨pRh e Q⟩
    bPk := by
      intro x hx v w hv
      have hbound := K.bPk (e x) hx _ _ (hpair x v w hv)
      simpa only [a9k.fbi D D', div_one] using hbound
    a6h := by
      intro x hx v w hv
      rw [jV8 a9k D D']
      have hbound := K.a6h (e x) hx _ _ (hpair x v w hv)
      simpa only [a9k.fbi D D', div_one] using hbound
    bIJ := by
      rw [l30 a9k,
        l31 a9k D D' K.carrier (fun r => r ^ (-1 / 2 : ℝ))]
      exact K.bIJ
    bvH := by
      rw [l30 a9k,
        l31 a9k D D' K.carrier (fun r => r ^ (-1 / 2 : ℝ))]
      exact K.bvH }
omit [T3Space M] [Qk M] [Qq M]
  [T3Space N] [Qk N] [Qq N] in
theorem xXN (he : ame g h e 1)
    {X : Type u} [Qb X]
    [Qe (Qa ℝ (Fin 3)) X] [Qf (𝓡 3) ∞ X]
    (i : X → N) (hi : Qj (𝓡 3) (𝓡 3) ∞ i) :
    bax g (e.symm ∘ i) = bax h i := by
  let j := e.symm ∘ i
  have hj := e.symm.contMDiff.comp hi
  have hcomp : e ∘ j = i := by
    funext x
    exact e.apply_symm_apply _
  funext x v
  have hd : (mfderiv (𝓡 3) (𝓡 3) e (j x)).comp (mfderiv (𝓡 3) (𝓡 3) j x) =
      mfderiv (𝓡 3) (𝓡 3) i x := by
    rw [← mfderiv_comp x (e.contMDiff.mdifferentiable (by simp) _)
      (hj.mdifferentiable (by simp) _), hcomp]
  have hv (w : Qd (𝓡 3) x) :
      mfderiv (𝓡 3) (𝓡 3) e (j x) (mfderiv (𝓡 3) (𝓡 3) j x w) =
        mfderiv (𝓡 3) (𝓡 3) i x w := congrArg (fun A => A w) hd
  have hm := he (j x) (mfderiv (𝓡 3) (𝓡 3) j x (v 0))
    (mfderiv (𝓡 3) (𝓡 3) j x (v 1))
  rw [hv, hv, one_mul] at hm
  dsimp only [j, Function.comp_apply] at hm
  rw [e.apply_symm_apply] at hm
  exact hm.symm
noncomputable def xXO {epsilon : ℝ}
    (K : amn h epsilon) (he : ame g h e 1) :
    amn g epsilon where
  epsilon_pos := K.epsilon_pos
  basepoint := e.symm K.basepoint
  carrier := e ⁻¹' K.carrier
  arX := by
    rw [K.arX]
    exact l3Z e.toHomeomorph K.basepoint
  compact := e.toHomeomorph.isCompact_preimage.mpr K.compact
  model := K.model
  bSX := K.bSX
  ctt := K.ctt
  afY := K.afY
  aCP := K.aCP
  bPl := K.bPl
  forward := e.symm ∘ K.forward
  inverse := K.inverse ∘ e
  bPm := by
    rw [Set.range_comp, K.bPm]
    exact e.toHomeomorph.symm.image_eq_preimage_symm _
  az5 := e.symm.toHomeomorph.isOpenEmbedding.comp K.az5
  aa6 := e.symm.contMDiff.comp K.aa6
  yF := K.yF.comp e.contMDiff.contMDiffOn (fun _ hx => hx)
  tA := fun x => by
    dsimp only [Function.comp_apply]
    rw [e.apply_symm_apply]
    exact K.tA x
  z7 := fun x hx => by
    dsimp only [Function.comp_apply]
    rw [K.z7 hx, e.symm_apply_apply]
  scale := K.scale
  iO := K.iO
  aj0 := by
    rw [xXN he K.forward K.aa6]
    exact K.aj0
end PoincareMT.M32
end
section
open Set
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.M32
variable {M : Type u} {N : Type v}
  [Qb M] [Qe (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [T3Space M] [Qk M] [Qq M]
  [Qb N] [Qe (Qa ℝ (Fin 3)) N]
  [Qf (𝓡 3) ∞ N] [T3Space N] [Qk N] [Qq N]
  {g : RiemannianMetric 3 M} {h : RiemannianMetric 3 N}
  {e : Diffeomorph (𝓡 3) (𝓡 3) M N ∞}
noncomputable def l37 (K : d9 h)
    (he : ame g h e 1) (a9k : aI5 g h e 1)
    (D : aO g) : d9 g := by
  let coordinate := e.symm ∘ K.cO
  let eU : (e ⁻¹' K.carrier) ≃ₜ K.carrier := e.toHomeomorph.sets rfl
  have apV : Qc ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ coordinate
      (univ ×ˢ Ioo (-K.epsilon⁻¹) K.epsilon⁻¹) :=
    e.symm.contMDiff.comp_contMDiffOn K.acz
  have hscalar : D.aF (e.symm K.center) = K.connection.aF K.center := by
    simpa using eVJ a9k D K.connection (e.symm K.center)
  have mK : es0 g K.epsilon K.scale coordinate := by
    constructor
    apply fYT (B := fun z v w =>
      K.scale⁻¹ ^ 2 * oP h K.cO z v w) ?_
      K.aj0.close
    intro z hz v w
    have hdiff := (apV.contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hz⟩)).mdifferentiableAt (by simp)
    have hcomp : e ∘ coordinate = K.cO := by
      funext y
      exact e.apply_symm_apply _
    have hd : (mfderiv (𝓡 3) (𝓡 3) e (coordinate z)).comp
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) coordinate z) =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) K.cO z := by
      rw [← mfderiv_comp z (e.contMDiff.mdifferentiable (by simp) _) hdiff, hcomp]
    have hv (v : aiK z) :
        mfderiv (𝓡 3) (𝓡 3) e (coordinate z)
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) coordinate z v) =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) K.cO z v :=
      congrArg (fun A => A v) hd
    have hm := he (coordinate z)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) coordinate z v)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) coordinate z w)
    rw [hv v, hv w, one_mul] at hm
    dsimp only [coordinate, Function.comp_apply] at hm
    rw [e.apply_symm_apply] at hm
    exact congrArg (fun r : ℝ => K.scale⁻¹ ^ 2 * r) hm
  exact {
    epsilon := K.epsilon
    epsilon_pos := K.epsilon_pos
    aiJ := K.aiJ
    scale := K.scale
    iO := K.iO
    center := e.symm K.center
    connection := D
    aiy := hscalar.symm ▸ K.aiy
    aye := by rw [hscalar]; exact K.aye
    carrier := e ⁻¹' K.carrier
    rO := K.rO.preimage e.continuous
    coordinate := K.coordinate.trans eU.symm
    cO := coordinate
    cO_eq := by
      intro z
      change e.symm (K.coordinate z) = e.symm (K.cO (z.1, z.2))
      rw [K.cO_eq]
    acz := apV
    dD := K.dD ∘ e
    aa3 := fun x hx => K.aa3 (e x) hx
    dD_left := by
      intro z
      change K.dD (e (e.symm (K.coordinate z))) = _
      rw [e.apply_symm_apply]
      exact K.dD_left z
    dD_right := by
      intro x hx
      apply Subtype.ext
      have hi := congrArg Subtype.val (K.dD_right (e x) hx)
      change e.symm ((K.coordinate _) : N) = x
      dsimp only [Function.comp_apply]
      rw [hi, e.symm_apply_apply]
    afX := K.afX.comp
      e.contMDiff.contMDiffOn (fun _ hx => hx)
    lK := e ⁻¹' K.lK
    amF := by
      ext x
      change (e x ∈ K.lK) ↔ x ∈ coordinate '' (univ ×ˢ {0})
      rw [K.amF]
      constructor
      · rintro ⟨z, hz, hzx⟩
        refine ⟨z, hz, ?_⟩
        dsimp only [coordinate, Function.comp_apply]
        rw [hzx, e.symm_apply_apply]
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, hz, (e.apply_symm_apply _).symm⟩
    aay := by
      change e (e.symm K.center) ∈ K.lK
      rw [e.apply_symm_apply]
      exact K.aay
    abQ := fun _ hx => K.abQ hx
    aj0 := mK }
theorem xXZ (K : d9 h)
    (he : ame g h e 1) (a9k : aI5 g h e 1)
    (D : aO g) (a b : ℝ) :
    (l37 K he a9k D).region a b = e ⁻¹' K.region a b := rfl
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.nD
open aDt
theorem pvg
    {g : RiemannianMetric 3 cZ} (e : ahQ g) (j : ℕ) :
    Qc ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (amH e j ∘ e.coordinate) (univ ×ˢ Ioi (0 : ℝ)) := by
  intro z hz
  have hs := flZ e (j : ℝ) hz.2
    (add_pos_of_pos_of_nonneg hz.2 (Nat.cast_nonneg j))
  exact (hs.comp z (dp6 e hz.2)).contMDiffWithinAt
theorem wU4
    (P : kD.{0}) {g0 : k5}
    (E0 : aHV g0) (F : ao0 g0)
    (e : ahQ g0.metric)
    {dH dA dS : ℕ} (qH : FH 3 ≃L[ℝ] Qa ℝ (Fin dH))
    (qA : FA 3 ≃L[ℝ] Qa ℝ (Fin dA))
    (qS : FS 3 ≃L[ℝ] Qa ℝ (Fin dS)) (p₀ : aoG e)
    {T : ℝ} (hT : T ∈ Ico 0 F.lifetime ∩ Ico 0 1) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ t ∈ Icc 0 T, ∀ q : aZ,
      ∀ r ∈ Icc (17 / 5 : ℝ) (23 / 5),
        ah1 t
          (oP (F.flow.metric t)
            (amH e (k + 1 : ℕ) ∘ e.coordinate)) m (q, r) < ε ^ 2 := by
  classical
  obtain ⟨C, hC, hb⟩ := wVL
    hT.2.2 (J := Icc (17 / 5 : ℝ) (23 / 5)) isCompact_Icc m
  let δ : ℝ := ε / (C + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  choose N hN using fun j : Fin (m + 1) =>
    pve
      P E0 F e qH qA qS p₀ hT j hδ
  refine ⟨Finset.univ.sup N, ?_⟩
  intro k hk t ht q r hr
  have hbound := hb t ht (F.flow.metric t) (isOpen_univ.prod isOpen_Ioi)
    (pvg e (k + 1)) (q, r)
    ⟨mem_univ _, by change 0 < r; linarith [hr.1]⟩ hr δ hδ.le (fun j hj => ?_)
  · apply hbound.trans_lt
    calc
      C * δ ^ 2 < (C + 1) ^ 2 * δ ^ 2 :=
        mul_lt_mul_of_pos_right (by nlinarith [sq_nonneg C]) (sq_pos_of_pos hδ)
      _ = ((C + 1) * δ) ^ 2 := (mul_pow _ _ _).symm
      _ = ε ^ 2 := by
        congr 1
        dsimp [δ]
        field_simp
  · let i : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    exact (hN i k ((Finset.le_sup (f := N) (Finset.mem_univ i)).trans hk) t ht q r hr).le
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set
open scoped Manifold ContDiff InnerProductSpace
namespace PoincareMT.nD
open aDt
theorem wV2
    {g0 : k5} (F : ao0 g0)
    (e : ahQ g0.metric) (j : ℕ) (q : aZ)
    {p : n6} (hp : 2 < p.2) :
    ewt e F.flow j 0 q p = 0 := by
  have hp0 : 0 < p.2 := lt_trans (by norm_num : (0 : ℝ) < 2) hp
  have hj : 0 < p.2 + (j : ℝ) := add_pos_of_pos_of_nonneg hp0 (Nat.cast_nonneg j)
  have hz : cBU e F.flow j 0
      (btS e q p) = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    have he := jP1 e (j : ℝ)
      (z := ((chartAt (Qa ℝ (Fin 2)) q).symm p.1, p.2)) hp0 hj v w
    simp only [cBU, Pi.sub_apply, sub_apply,
      fl0, F.aPW, sub_zero, one_mul, zero_mul,
      add_zero, zero_apply]
    change _ - _ = 0
    exact sub_eq_zero.mpr he.symm
  rw [pvc e F.flow j 0 q hp, hz]
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  rfl
theorem wU3
    (P : kD.{0}) {g0 : k5}
    (E0 : aHV g0) (F : ao0 g0)
    (e : ahQ g0.metric)
    {dH dA dS : ℕ} (qH : FH 3 ≃L[ℝ] Qa ℝ (Fin dH))
    (qA : FA 3 ≃L[ℝ] Qa ℝ (Fin dA))
    (qS : FS 3 ≃L[ℝ] Qa ℝ (Fin dS)) (p₀ : aoG e) :
    F.lifetime ≤ 1 := by
  by_contra! atN
  obtain ⟨K, hK, hKb⟩ := F.bf1 1 zero_le_one atN
  let ell : ℝ := Real.exp (-6 * K)
  have hell : 0 < ell := Real.exp_pos _
  have dQh : ell ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  let T : ℝ := 1 - ell / 2
  have hT0 : 0 ≤ T := by dsimp [T]; linarith
  have hT1 : T < 1 := by dsimp [T]; linarith
  have hT : T ∈ Ico 0 F.lifetime ∩ Ico 0 1 :=
    ⟨⟨hT0, hT1.trans atN⟩, ⟨hT0, hT1⟩⟩
  obtain ⟨N, hN⟩ := pve
    P E0 F e qH qA qS p₀ hT 0 (half_pos hell)
  let q : aZ := ⟨EuclideanSpace.single 0 1, by simp⟩
  let v : n6 := (EuclideanSpace.single 0 1, 0)
  have hv : ‖v‖ = 1 := by simp [v, Prod.norm_def]
  have oq (t : ℝ) : ewu t (0, 4) v v =
      2 * (1 - t) := by
    norm_num [lPd, v]
  let f := amH e (N + 1 : ℕ) ∘ btS e q
  have oC : g0.metric.aiY f (0, 4) v v = 2 := by
    have hi := congrArg (fun B => B v v)
      (wV2 F e (N + 1) q
        (p := (0, 4)) (by norm_num))
    simp only [ewt, sub_apply, F.aPW,
      zero_apply, oq] at hi
    change g0.metric.aiY f (0, 4) v v - 2 * (1 - 0) = 0 at hi
    linarith
  have mK := (iss F P hT.1 hK
    (fun s hs x => (le_abs_self _).trans (hKb s ⟨hs.1, hs.2.trans hT1.le⟩ x))
    (f (0, 4)) (mfderiv 𝓘(ℝ, n6) (𝓡 3) f (0, 4) v)).1
  change Real.exp (-6 * K * T) * g0.metric.aiY f (0, 4) v v ≤
    (F.flow.metric T).aiY f (0, 4) v v at mK
  rw [oC] at mK
  have hexp : ell ≤ Real.exp (-6 * K * T) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have jG : 2 * ell ≤ (F.flow.metric T).aiY f (0, 4) v v := by
    nlinarith
  have yJ := hN N le_rfl T ⟨hT0, le_rfl⟩ q 4 (by norm_num)
  simp only [norm_iteratedFDeriv_zero] at yJ
  have heval := (ewt e F.flow (N + 1) T q (0, 4)).le_opNorm₂ v v
  rw [hv, mul_one, mul_one] at heval
  have cQ := heval.trans_lt yJ
  simp only [ewt, sub_apply, oq, Real.norm_eq_abs] at cQ
  have habs := (le_abs_self _).trans_lt cQ
  change (F.flow.metric T).aiY f (0, 4) v v - 2 * (1 - T) < ell / 2
    at habs
  dsimp [T] at habs
  linarith
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
theorem wNP
    (P : kD.{0}) {g0 : k5}
    (E0 : aHV g0) (F : ao0 g0)
    (hL : F.lifetime < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T ∈ Ioo 0 F.lifetime,
      ∃ X : Set cZ, Qm X ∧
        ∀ x ∉ X, |(F.flow.connection T).aF x| ≤ 9 * K := by
  let e := g0.s9
  obtain ⟨a, H, ha, nQ⟩ :=
    wNX P E0 F e hL
  obtain ⟨K, hK, acn⟩ :=
    prY 3 0 ha H
  refine ⟨K, hK, ?_⟩
  intro T hT
  obtain ⟨N, hN⟩ := nQ T hT
  let R : ℝ := 1 + (N : ℝ) + 9 / 2
  refine ⟨{x | ax0 e x ≤ R}, dT2 e R, ?_⟩
  intro x hx
  have abo : R < ax0 e x := lt_of_not_ge hx
  have hN0 := Nat.cast_nonneg (α := ℝ) N
  obtain ⟨z, _hz, jU, jD⟩ := fU4 e
    (by dsimp [R] at abo; linarith : 3 < ax0 e x)
  have hs : (N : ℝ) + 9 / 2 < z.2 := by dsimp [R] at abo; linarith
  let k : ℕ := ⌊z.2 - 9 / 2⌋₊
  have hs0 : 0 ≤ z.2 - 9 / 2 := by linarith
  have hk : N ≤ k := (Nat.le_floor_iff hs0).mpr (by linarith)
  have hr : z.2 - (k + 1 : ℕ) ∈ Icc (17 / 5 : ℝ) (23 / 5) := by
    have hlo := Nat.floor_le hs0
    have hhi := Nat.lt_floor_add_one (z.2 - 9 / 2)
    change (17 / 5 : ℝ) ≤ z.2 - (k + 1 : ℕ) ∧
      z.2 - (k + 1 : ℕ) ≤ 23 / 5
    simp only [Nat.cast_add, Nat.cast_one]
    dsimp [k]
    constructor <;> linarith
  let y := e.coordinate (z.1, z.2 - (k + 1 : ℕ))
  have hy : y ∈ bo5 e (17 / 5) (23 / 5) :=
    ⟨(z.1, z.2 - (k + 1 : ℕ)), ⟨mem_univ _, hr⟩, rfl⟩
  have hyU : y ∈ aoG e :=
    fU5 e (by norm_num) (by norm_num) hy
  have bWy : amH e (k + 1 : ℕ) y = x := by
    rw [show y = e.coordinate (z.1, z.2 - (k + 1 : ℕ)) from rfl,
      bPY e (k + 1 : ℕ) (by linarith [hr.1])]
    simpa only [sub_add_cancel, Prod.mk.eta] using jU
  have hkpos : -3 < ((k + 1 : ℕ) : ℝ) := by
    have := Nat.cast_nonneg (α := ℝ) (k + 1)
    linarith
  have hj := hN k hk T ⟨hT.1.le, le_rfl⟩ y hy
  have hc : (F.flow.connection T).aah 0 x ≤ K := by
    rw [← bWy]
    exact acn (F.flow.connection T) (aj6 e)
      (dcW e hkpos)
      (fun w hw => fU6 e hkpos hw)
      hyU hj.1 hj.2
  rw [aO.aXU] at hc
  calc
    |(F.flow.connection T).aF x| ≤
        (3 : ℝ) ^ 2 * (F.flow.connection T).iQ x :=
      M10.cS3 (F.flow.metric T) (F.flow.connection T) x
    _ ≤ 9 * K := by nlinarith
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
open aaI
local notation "E" => cZ
noncomputable local instance afbp :
    Qh (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afbq :
    Ql ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
noncomputable local instance afbr :
    Qh (afh 3) := Prod.normedAddCommGroup
noncomputable local instance afbs :
    Ql ℝ (afh 3) := Prod.normedSpace
theorem lLZ (P : aqZ.{u})
    (g0 : k5) (C0 : ℝ) (x u v : E)
    {model : Set (afh 3)} (oq : Qm model)
    (aby : model ⊆ bk6 C0 u v)
    {R0 M cni H : ℝ} (hR0 : 2 < R0)
    (hx : x ∈ g0.metric.ball 0 (R0 - 2)) (hM : 0 < M) (hH : 0 < H) :
    ∃ delta tau : ℝ, 0 < delta ∧ 0 < tau ∧
      ∀ (F : kW.{u}) (birth : ℝ) (ahL : birth ∈ F.lG)
        [Nonempty (F.slice birth).carrier] (i : Fin (F.event birth ahL).w6),
      ∀ D : aSi g0 F birth ahL i,
      R0 ≤ D.radius → D.eta ≤ delta → IsOpen D.region →
      F.parameters.h birth ^ 2 ≤ 1 →
      ∀ q : ℝ, F.parameters.h birth ^ 2 * q ≤ M →
      (∀ s (_hs : s ∈ Ico (0 : ℝ) D.lifetime),
        ∀ y : (F.slice (birth + s / ((F.parameters.h birth)⁻¹ ^ 2))).carrier,
        q ≤ (F.connection (birth + s / ((F.parameters.h birth)⁻¹ ^ 2))).aF y →
        ajR F (birth + s / ((F.parameters.h birth)⁻¹ ^ 2)) y
          F.parameters.epsilon C0) → ai7 F →
      ∀ a T : ℝ, 0 ≤ a → a < T → T < D.lifetime → T ≤ H → T - a ≤ tau →
      (∀ y, (D.ordinary.flow.connection a).aF y ≤ M) →
      (∀ s ∈ Icc (0 : ℝ) a, ∀ y,
        (D.ordinary.flow.connection s).iQ y ≤ cni) →
      ∀ J ∈ model, ‖aax (fun y => D.coefficients (a, y)) x - J‖ ≤ delta →
      (∀ s ∈ Icc a T,
        aax (fun y => D.coefficients (s, y)) x ∈ bk6 C0 u v) ∧
      (∀ s ∈ Icc a T, ∀ y,
        (D.ordinary.flow.connection s).aF y ≤ 2 * M ∧
        (D.ordinary.flow.connection s).iQ y ≤
          13 * max (2 * M) (Real.exp 4)) := by
  obtain ⟨d0, alpha, Z, K0, hd0, aal, hZ, hK0, adr⟩ :=
    wKi.{u} g0 hR0 2
  obtain ⟨d1, tau, hd1, kB, bql⟩ :=
    wJV P C0 u v oq aby hM
      (zero_lt_one.trans_le hK0) (cni := cni) hH (r := 1) zero_lt_one
      aal (zero_le_one.trans hZ) hZ
  refine ⟨min d0 d1, tau, lt_min hd0 hd1, kB, ?_⟩
  intro F birth ahL _ i D hR jh hU cQ q hq ae8 ab5
    a T ha haT hTB hTH tO hscalar aya J hJ iJ
  obtain ⟨buffer⟩ := adr F birth ahL i D hR (jh.trans (min_le_left _ _))
  let V := g0.metric.ball 0 (R0 - 2)
  have hV : IsOpen V := by
    dsimp [V]
    rw [M36.bf2 g0 (by linarith : 0 < R0 - 2)]
    exact Metric.isOpen_ball
  have hsub : V ⊆ buffer.chart.source := by
    rw [buffer.source_eq]
    exact fun _ hy => hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  have hconnected : IsPreconnected D.chart.target := by
    have hpre : IsPreconnected D.chart.source :=
      D.source_eq.symm ▸ g0.metric.isPreconnected_ball 0 D.radius
    have h := hpre.image D.chart D.chart.contMDiffOn.continuousOn
    rwa [D.chart.toPartialEquiv.image_source_eq_target] at h
  have wKl : (((F.parameters.h birth)⁻¹ ^ 2) : ℝ)⁻¹ ≤ 1 := by
    simpa only [inv_pow, inv_inv] using cQ
  have dEg (s : ℝ) (_hs : s ∈ Ico a T)
      (y : (⟨D.chart.target, D.chart.open_target⟩ : Opens (F.slice birth).carrier))
      (tW : F.parameters.h birth ^ 2 * q ≤
        (D.ordinary.flow.connection s).aF y)
      (hsI : s ∈ Ico 0 D.lifetime) :
      ajR F (birth + s / ((F.parameters.h birth)⁻¹ ^ 2))
        (a4x D.cylinder D.chart s hsI y) F.parameters.epsilon C0 := by
    apply ae8 s hsI (a4x D.cylinder D.chart s hsI y)
    rw [D.ordinary.scalar_eq hU D.cC9_subset s hsI y] at tW
    apply (div_le_div_iff_of_pos_right D.cylinder.iO).mp
    simpa only [div_eq_mul_inv, inv_pow, inv_inv, mul_comm] using tW
  have bpW : ‖aax ((D.ordinary.flow.metric a).c7 buffer.chart)
      x - J‖ ≤ d1 := by
    simpa only [buffer.map_eq, aSi.coefficients] using
      iJ.trans (min_le_right _ _)
  have h := bql F (F.slice birth) D.cylinder hU wKl D.chart
    D.cC9_subset hconnected D.ordinary ha haT hTB hTH tO hq dEg
    hscalar aya ab5 buffer.chart
    (fun j hj y hy => buffer.wKh y hy j hj) hV hsub
    (fun y hy => (buffer.buffer y hy).1) (fun y hy => (buffer.buffer y hy).2)
    (fun y hy => (buffer.lMn y (hsub hy)).1)
    (fun y hy => (buffer.lMn y (hsub hy)).2.1)
    (fun y hy j hj => (buffer.lMn y (hsub hy)).2.2 j (by omega))
    x hx J hJ bpW
  simpa only [buffer.map_eq, aSi.coefficients] using h
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
open aaI
local notation "E" => cZ
noncomputable local instance afaj :
    Qh (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afak :
    Ql ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
variable {g0 : k5} {F : ℕ → kW.{u}}
  {a : ℕ → ℝ} {ha : ∀ k, a k ∈ (F k).lG}
  [∀ k, Nonempty ((F k).slice (a k)).carrier]
  {i : ∀ k, Fin ((F k).event (a k) (ha k)).w6}
theorem wI9
    (P : aqZ.{u})
    (standard : agj g0)
    (D : ∀ k, aSi g0 (F k) (a k) (ha k) (i k))
    (hR : Tendsto (fun k => (D k).radius) atTop atTop)
    (jh : Tendsto (fun k => (D k).eta) atTop (𝓝 0))
    {H c K : ℝ} (hH : 0 < H) (hH1 : H < 1) (hc : 0 ≤ c) (hcH : c ≤ H)
    (bcr : ∀ k, (D k).lifetime ≤ H)
    (hlim : Tendsto (fun k => (D k).lifetime) atTop (𝓝 c)) (hK : 0 < K)
    (kq : ∀ᶠ k in atTop, ∀ t ∈ Ico (0 : ℝ) (D k).lifetime, ∀ y,
      ((D k).ordinary.flow.connection t).iQ y ≤ K)
    (m : ℕ) {C : Set E} (hC : Qm C)
    (hinterior : ∀ b : ℝ, 0 ≤ b → b < c → TendstoUniformlyOn
      (fun k p => iteratedFDeriv ℝ m (fun y => (D k).coefficients (p.1, y)) p.2)
      (fun p => iteratedFDeriv ℝ m (standard.flow.metric p.1).jd p.2)
      atTop (Icc (0 : ℝ) b ×ˢ C)) :
    ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ k in atTop,
      ∀ t ∈ Ico (0 : ℝ) (D k).lifetime, ∀ x ∈ C,
        ‖iteratedFDeriv ℝ m (fun y => (D k).coefficients (t, y)) x -
          iteratedFDeriv ℝ m (standard.flow.metric t).jd x‖ < epsilon := by
  obtain ⟨L, hL, hmod⟩ := wJa P D hR jh hH hK
    bcr kq m hC
  have hid (g : RiemannianMetric 3 E) : g.c7 id = g.jd := by
    ext y v w
    simp only [RiemannianMetric.c7, mfderiv_id,
      RiemannianMetric.jd]
    rfl
  have hsmooth : Qi ℝ ∞ (fun p : ℝ × E =>
      (standard.flow.metric p.1).jd p.2)
      (Ico 0 standard.flow.base.lifetime ×ˢ univ) := by
    simpa only [hid, anL.metric] using
      bdY standard.flow.base.flow
      isOpen_univ (contMDiff_id.contMDiffOn (s := univ))
  have hsub : Icc (0 : ℝ) H ⊆ Ico (0 : ℝ) standard.flow.base.lifetime := by
    rw [standard.aNY]
    exact fun _ ht => ⟨ht.1, ht.2.trans_lt hH1⟩
  have hcont : Qp (fun p : ℝ × E =>
      iteratedFDeriv ℝ m (standard.flow.metric p.1).jd p.2)
      (Icc (0 : ℝ) H ×ˢ C) :=
    (cSA hsmooth (uniqueDiffOn_Ico 0 standard.flow.base.lifetime)
      isOpen_univ m).continuousOn.mono (prod_mono hsub (subset_univ C))
  have ahL : TendstoUniformlyOn
      (fun k x => iteratedFDeriv ℝ m (fun y => (D k).coefficients (0, y)) x)
      (fun x => iteratedFDeriv ℝ m (standard.flow.metric 0).jd x)
      atTop C := by
    simpa only [anL.metric, standard.flow.base.aPW] using
      lL5 D hR jh m hC
  have wJb : ∀ᶠ k in atTop, ∀ s ∈ Ico (0 : ℝ) (D k).lifetime,
      ∀ t ∈ Ico (0 : ℝ) (D k).lifetime, ∀ x ∈ C,
      dist (iteratedFDeriv ℝ m (fun y => (D k).coefficients (t, y)) x)
        (iteratedFDeriv ℝ m (fun y => (D k).coefficients (s, y)) x) ≤ L * |t - s| := by
    simpa only [dist_eq_norm] using hmod
  simpa only [dist_eq_norm] using Poincare.wGS
    hC hc hcH hL hlim bcr hcont ahL hinterior wJb
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.rH
open aaI
local notation "E" => cZ
noncomputable local instance ae8H :
    Qh (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance ae8I :
    Ql ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
noncomputable local instance ae8J :
    Qh (afh 3) := Prod.normedAddCommGroup
noncomputable local instance ae8K :
    Ql ℝ (afh 3) := Prod.normedSpace
theorem wFf
    (P : aqZ.{u})
    {g0 : k5} (standard : agj g0)
    {A eta theta K : ℝ} (hA : 0 < A) (aWv : 0 ≤ theta)
    (lX : theta < 1) (hK : 0 < K) :
    ∃ R0 accuracy : ℝ, ∃ compact : Set E,
      A < R0 ∧ 0 < accuracy ∧ Qm compact ∧ compact ⊆ g0.metric.ball 0 R0 ∧
      ∀ R : ℝ, R0 ≤ R → ∃ adu aeY : ℝ, 0 < adu ∧ 0 < aeY ∧
      ∀ (F : kW.{u}) (O : adG F)
        {constants : agd} (setup : a76 constants)
        {start nO aKn : ℝ},
      cbR setup F O start nO aKn → aKn ≤ aeY →
      ∀ (birth : ℝ) (ahL : birth ∈ F.lG)
        [Nonempty (F.slice birth).carrier] (i : Fin (F.event birth ahL).w6),
      (∀ s ∈ Ico 0 (bXI birth O.H (F.parameters.h birth) theta),
        birth + s / ((F.parameters.h birth)⁻¹ ^ 2) ∈
          abg O ∩ Ici start) → ai7 F →
      ∀ D : c2w g0 F birth ahL i
        (bXI birth O.H (F.parameters.h birth) theta),
      D.radius = R → D.eta ≤ adu →
      ((F.event birth ahL).vP i).b9.epsilon ≤
        F.aj5.cBN D.eta →
      O.anT.base.lifetime = 1 →
      (∀ s ∈ Ico (0 : ℝ) D.lifetime, ∀ y,
        (D.ordinary.flow.connection s).iQ y ≤ K) →
      (∀ s ∈ Ico (0 : ℝ) D.lifetime, ∀ x ∈ compact,
        ‖aax (fun y => D.toaSi.coefficients (s, y)) x -
          aax (standard.flow.metric s).jd x‖ ≤ accuracy) →
      (∃ bound : ℝ, bound < eta ^ 2 ∧
        ∀ s (hs : s ∈ Ico (0 : ℝ) D.lifetime),
        ∀ x ∈ F.n5.metric.ball 0 A,
          aYV (O.anT.metric s) (O.anT.connection s)
            (fun y v => D.cylinder.abL s hs (D.chart y)
              (mfderiv (𝓡 3) (𝓡 3) D.chart y (v 0))
              (mfderiv (𝓡 3) (𝓡 3) D.chart y (v 1))) ⌊eta⁻¹⌋₊ x ≤ bound) →
      bJn F O birth ahL i A eta theta := by
  obtain ⟨length, center, N, dTU, iqw, aby⟩ :=
    jNQ standard aWv lX
  let compact := range (ah5.azv N)
  have hcompact : Qm compact :=
    isCompact_range (ah5.azv N).continuous
  obtain ⟨R0, _hR0, fUE, lU⟩ :=
    iqx g0 hcompact A
  refine ⟨R0, dTU / 2, compact, fUE, half_pos iqw,
    hcompact, lU, ?_⟩
  intro R hR
  have aja : 0 < R := (hA.trans fUE).trans_le hR
  have hAR : A ≤ R := fUE.le.trans hR
  let closedBall := {y : E | g0.metric.edist 0 y ≤ ENNReal.ofReal R}
  have hclosed : Qm closedBall := M36.byJ g0 aja.le
  obtain ⟨adu, alpha, Z, aqQ, _halpha, hZ, hcoeff⟩ :=
    jNR.{u} g0 hclosed 0
  have cSX : 0 < Z := zero_lt_one.trans_le hZ
  have hk : (0 : ℝ) < 1 / 4 := by norm_num
  refine ⟨adu, iqy.{u} g0 (H := theta) aja hK cSX hk,
    aqQ, lK8.{u} g0 (H := theta) aja hK cSX hk, ?_⟩
  intro F O constants setup start nO aKn aSb hdelta birth ahL _ i
    lB ab5 D hDR jh ace bcr kq iJ qO
  have hh := F.parameters.h_pos birth (F.ao7 (F.aiI ahL))
  have lK9 : D.lifetime ≤ theta := D.cSU.trans (lKP hh)
  have hsource : D.chart.source = g0.metric.ball 0 R := by
    rw [D.toaSi.source_eq, hDR]
  have bq6 : D.chart.source = F.n5.metric.ball 0 R := by
    rw [D.bxG, hDR]
  have aSS : R < D.eta⁻¹ := by simpa only [hDR] using D.bgR
  have wD : D.region =
      (F.metric birth).ball ((F.event birth ahL).caps i).tip (F.parameters.h birth * R) := by
    rw [D.iqr, hDR]
  let outer := gEO D.cylinder (le_of_eq wD.symm)
  have z5 : ∀ hs x,
      x ∈ (F.metric birth).ball ((F.event birth ahL).caps i).tip
        (F.parameters.h birth * R) → HEq (outer.forward 0 hs x) x :=
    fun hs x hx => D.cSV hs x (wD.symm ▸ hx)
  have hstop : D.lifetime = bXI birth O.H (F.parameters.h birth) theta ∨
      birth + D.lifetime / ((F.parameters.h birth)⁻¹ ^ 2) ∈ F.lG ∧
      dcM F outer
        (birth + D.lifetime / ((F.parameters.h birth)⁻¹ ^ 2)) := by
    by_cases heq : D.lifetime = bXI birth O.H (F.parameters.h birth) theta
    · exact Or.inl heq
    · have hcB := lt_of_le_of_ne D.cSU heq
      have lLa : ∀ y ∈ D.chart.source,
          ‖(D.ordinary.flow.metric 0).c7
            (atK D.chart D.bre) y‖ ≤ Z := by
        intro y hy
        have hyR : y ∈ g0.metric.ball 0 R := hsource ▸ hy
        have hyK : y ∈ closedBall := by
          change g0.metric.edist 0 y ≤ ENNReal.ofReal R
          exact le_of_lt hyR
        have hb := ((hcoeff _ _ _ _ _ D.toaSi.dEd
          jh).2 y hyK).2 0 le_rfl
        dsimp only [aSi.dEd] at hb
        rw [jNS D.alW D.comparison] at hb
        change ‖D.toaSi.coefficients (0, y)‖ ≤ Z
        rw [D.toaSi.iqz hy]
        simpa only [norm_iteratedFDeriv_zero] using hb
      have hball (z : aZ) :
          ah5.azv N z ∈ g0.metric.ball 0 R :=
        (lU (mem_range_self z)).trans_le (ENNReal.ofReal_le_ofReal hR)
      obtain ⟨s0, hs0, htail⟩ := poJ standard lX N
        iqw D.ayl lK9
        (fun s y => D.toaSi.coefficients (s, y))
        (fun s hs z => iJ s hs _ (mem_range_self z))
      have a3i := lLb P aja hK cSX hk ab5 O setup
        aSb hdelta hh D.cylinder D.ayl hcB lK9 lB D.cSV D.maximal
        D.chart hsource D.target_eq D.ordinary D.bre kq lLa N hball
        (fun z => aax (standard.flow.metric D.lifetime).jd
          (ah5.azv N z)) hs0
        (aby D.lifetime ⟨D.ayl.le, lK9⟩) htail
      exact Or.inr ⟨a3i.1, poK a3i.2 (le_of_eq wD.symm)⟩
  exact wFY F O birth ahL i hA hAR aSS lX
    D.ayl D.cSU outer z5 D.comparison ace D.image_ball
    D.chart bq6 D.chart_eq bcr qO hstop
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
attribute [instance] c2y.iqv
namespace c2y
variable {constants : agd} {setup : a76 constants}
  {start nO A eta theta cutoff : ℝ}
noncomputable def fld
    (X : c2y.{u} setup start nO A eta theta cutoff) : ℝ :=
  bXI X.time X.observation.H (X.flow.parameters.h X.time) theta
theorem wFP
    (X : c2y.{u} setup start nO A eta theta cutoff)
    (lX : 0 < theta) : 0 < X.fld :=
  lKO X.gEL.2
    (X.flow.parameters.h_pos X.time X.gEL.1) lX
theorem iqq
    (X : c2y.{u} setup start nO A eta theta cutoff) :
    X.fld ≤ theta :=
  lKP (X.flow.parameters.h_pos X.time X.gEL.1)
theorem gEI
    (X : c2y.{u} setup start nO A eta theta cutoff)
    {s : ℝ} (hs : s ∈ Ico 0 X.fld) :
    X.time + s / ((X.flow.parameters.h X.time)⁻¹ ^ 2) ∈
      abg X.observation ∩ Ici start := by
  have ht := poh
    (X.flow.parameters.h_pos X.time X.gEL.1) hs
  exact ⟨⟨X.gEL.1.trans ht.1, ht.2.trans_le (min_le_left _ _)⟩,
    X.wFQ.trans ht.1⟩
end c2y
structure dEc {constants : agd}
    (setup : a76 constants) (start nO A eta theta cutoff R : ℝ) where
  data : c2y.{u} setup start nO A eta theta cutoff
  sample : @c2w setup.n5 data.flow data.time data.cuL
    data.iqv data.cap data.fld
  chf : sample.radius = R
  wFn : ((@kW.event data.flow data.time data.cuL
    data.iqv).vP data.cap).b9.epsilon ≤
      data.flow.aj5.cBN sample.eta
theorem wFR
    (P : aqZ.{u})
    {constants : agd} (setup : a76 constants)
    (start nO A eta theta R : ℝ) (lX : 0 < theta) (hR : 0 < R)
    (hnot : ¬ ∃ cutoff : ℝ, 0 < cutoff ∧
      ∀ (F : kW.{u}) (O : adG F),
        HEq O.anT setup.anT →
        cbR setup F O start nO cutoff →
        ayj F → ai7 F →
        apl F (abg O) nO →
        ∀ (t : ℝ) (hT : t ∈ F.lG) [Nonempty (F.slice t).carrier],
          t ∈ abg O → start ≤ t → F.parameters.delta t ≤ cutoff →
          ∀ i : Fin (F.event t hT).w6,
            bJn F O t hT i A eta theta) :
    ∃ aA4 : ℕ → ℝ, (∀ n, 0 < aA4 n) ∧ Tendsto aA4 atTop (𝓝 0) ∧
      ∃ X : ∀ n, dEc.{u} setup start nO A eta theta (aA4 n) R,
        Tendsto (fun n => (X n).sample.eta) atTop (𝓝 0) := by
  classical
  let accuracy (n : ℕ) : ℝ := (R + (n : ℝ) + 2)⁻¹
  have aHs (n : ℕ) : 0 < accuracy n := by dsimp [accuracy]; positivity
  have aSS (n : ℕ) : R < (accuracy n)⁻¹ := by
    dsimp [accuracy]
    rw [inv_inv]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have wFS (n : ℕ) : accuracy n ≤ 1 / ((n : ℝ) + 1) := by
    dsimp only [accuracy]
    rw [inv_eq_one_div]
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  have wFT : Tendsto accuracy atTop (𝓝 0) :=
    squeeze_zero (fun n => (aHs n).le) wFS
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hchoose (n : ℕ) := lK7.{u}
    setup.n5 constants (aHs n)
  choose delta hdelta mK using hchoose
  let aA4 (n : ℕ) := min (delta n) (1 / ((n : ℝ) + 1))
  have cJy (n : ℕ) : 0 < aA4 n := lt_min (hdelta n) (by positivity)
  have wFU : Tendsto aA4 atTop (𝓝 0) :=
    squeeze_zero (fun n => (cJy n).le) (fun n => min_le_right (delta n) _)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨X⟩ := wFV setup start nO A eta theta
    hnot aA4 cJy
  have dTT (n : ℕ) : ∃ Y :
      dEc.{u} setup start nO A eta theta (aA4 n) R,
      Y.sample.eta = accuracy n := by
    obtain ⟨Q, ace, ahJ⟩ := mK n (X n).flow
      (X n).cBO.alW (X n).cBO.aZ0
      (X n).time (X n).cuL
      ((X n).jNN.trans (min_le_left _ _)) (X n).cap
    have htime (s : ℝ) (hs : s ∈ Ico 0 (X n).fld) :
        (X n).time + s / (((X n).flow.parameters.h (X n).time)⁻¹ ^ 2) ∈
          (X n).flow.vO :=
      (X n).observation.adn ((X n).gEI hs).1
    obtain ⟨D, hDR, iqu, _hDmap⟩ := pov P
      (X n).flow (X n).time (X n).cuL (X n).cap
      (X n).cBO.alW (X n).amQ
      ((X n).wFP lX) hR (aSS n) htime Q ahJ
    refine ⟨⟨X n, D, hDR, ?_⟩, iqu⟩
    simpa only [iqu] using ace
  choose Y hY using dTT
  refine ⟨aA4, cJy, wFU, Y, ?_⟩
  simpa only [hY] using wFT
theorem wFW
    {constants : agd} {setup : a76 constants}
    {start nO A eta theta R : ℝ} {aA4 : ℕ → ℝ}
    (X : ∀ n, dEc.{u} setup start nO A eta theta (aA4 n) R) :
    ∃ c ∈ Icc (0 : ℝ) theta, ∃ sigma : ℕ → ℕ, StrictMono sigma ∧
      Tendsto (fun n => (X (sigma n)).sample.lifetime) atTop (𝓝 c) := by
  simpa only [Function.comp_def] using
    (isCompact_Icc : Qm (Icc (0 : ℝ) theta)).tendsto_subseq
      (x := fun n => (X n).sample.lifetime) (fun n =>
        ⟨(X n).sample.ayl.le,
          (X n).sample.cSU.trans (X n).data.iqq⟩)
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
open aaI
local notation "E" => cZ
noncomputable local instance afcx :
    Qh (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afcy :
    Ql ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
variable {g0 : k5} {F : ℕ → kW.{u}}
  {a : ℕ → ℝ} {ha : ∀ k, a k ∈ (F k).lG}
  [∀ k, Nonempty ((F k).slice (a k)).carrier]
  {i : ∀ k, Fin ((F k).event (a k) (ha k)).w6}
theorem wNg
    (P : aqZ.{u})
    (D : ∀ k, aSi g0 (F k) (a k) (ha k) (i k))
    (hR : Tendsto (fun k => (D k).radius) atTop atTop)
    (jh : Tendsto (fun k => (D k).eta) atTop (𝓝 0))
    {T K : ℝ} (hT : 0 < T) (hK : 0 < K)
    (bcr : ∀ᶠ k in atTop, T < (D k).lifetime)
    (kq : ∀ᶠ k in atTop, ∀ t ∈ Icc (0 : ℝ) T, ∀ y,
      ((D k).ordinary.flow.connection t).iQ y ≤ K)
    {R : ℝ} (aja : 0 < R) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in atTop,
      ∀ p ∈ Ioo (0 : ℝ) T ×ˢ g0.metric.ball 0 R,
        ‖iteratedFDeriv ℝ m (D k).coefficients p‖ ≤ B := by
  let S (k : ℕ) : Set (ℝ × E) :=
    (Ioo (0 : ℝ) T ×ˢ g0.metric.ball 0 R) ∩
      (Ioo (0 : ℝ) (D k).lifetime ×ˢ (D k).chart.source)
  obtain ⟨alpha, _Z, _L, aal, _hZ, _hL, hell⟩ :=
    jOW P D hR jh hT hK bcr kq aja 0
  have aBS : ∀ᶠ k in atTop, ∀ p ∈ S k, ∀ v : E,
      alpha * ‖v‖ ^ 2 ≤ (D k).coefficients p v v := by
    filter_upwards [hell] with k hk p hp v
    exact (hk p.2 hp.1.2).1 p.1 ⟨hp.1.1.1.le, hp.1.1.2.le⟩ v
  have ag1 : ∀ r : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in atTop,
      ∀ p ∈ S k, ∀ j ≤ r,
        ‖iteratedFDeriv ℝ j (fun x => (D k).coefficients (p.1, x)) p.2‖ ≤ B := by
    intro r
    obtain ⟨_alpha, Z, _L, _ha, hZ, _hL, hbound⟩ :=
      jOW P D hR jh hT hK bcr kq aja r
    refine ⟨Z, zero_le_one.trans hZ, ?_⟩
    filter_upwards [hbound] with k hk p hp j hj
    exact ((hk p.2 hp.1.2).2 j hj).1 p.1 ⟨hp.1.1.1.le, hp.1.1.2.le⟩
  obtain ⟨B, hB, hbound⟩ := lMM atTop 3
    (fun k => (D k).coefficients) (fun k => Ioo 0 (D k).lifetime)
    (fun k => (D k).chart.source) S
    (fun k => (D k).dnu.mono
      (prod_mono Ioo_subset_Ico_self Subset.rfl))
    (fun _ => isOpen_Ioo) (fun k => (D k).chart.open_source)
    (fun _ => inter_subset_right)
    (fun k p hp => (D k).wM7 p.1 hp.2)
    (fun k _ ht _ hx => (D k).prC ht hx)
    aal aBS ag1 m
  refine ⟨B, hB, ?_⟩
  filter_upwards [hbound, bcr, jOV D hR R]
    with k hk fUS hsource
  intro p hp
  exact hk p ⟨hp, ⟨⟨hp.1.1, hp.1.2.trans fUS⟩, hsource hp.2⟩⟩
theorem wNh
    (P : aqZ.{u})
    (D : ∀ k, aSi g0 (F k) (a k) (ha k) (i k))
    (hR : Tendsto (fun k => (D k).radius) atTop atTop)
    (jh : Tendsto (fun k => (D k).eta) atTop (𝓝 0))
    {T K : ℝ} (hT : 0 < T) (hK : 0 < K)
    (bcr : ∀ᶠ k in atTop, T < (D k).lifetime)
    (kq : ∀ᶠ k in atTop, ∀ t ∈ Icc (0 : ℝ) T, ∀ y,
      ((D k).ordinary.flow.connection t).iQ y ≤ K)
    {p : ℝ × E} (hp : p ∈ Ioo (0 : ℝ) T ×ˢ univ) :
    ∃ alpha : ℝ, 0 < alpha ∧ ∀ᶠ k in atTop, ∀ v : E,
      alpha * ‖v‖ ^ 2 ≤ (D k).coefficients p v v := by
  obtain ⟨R, aja, hpoint⟩ :=
    lMK g0 (isCompact_singleton (x := p.2))
  obtain ⟨alpha, _Z, _L, aal, _hZ, _hL, hbound⟩ :=
    jOW P D hR jh hT hK bcr kq aja 0
  exact ⟨alpha, aal, hbound.mono fun _ hk =>
    (hk p.2 (hpoint (mem_singleton p.2))).1 p.1 ⟨hp.1.1.le, hp.1.2.le⟩⟩
theorem wNi
    (D : ∀ k, aSi g0 (F k) (a k) (ha k) (i k))
    (hR : Tendsto (fun k => (D k).radius) atTop atTop)
    {T : ℝ} (bcr : ∀ᶠ k in atTop, T < (D k).lifetime)
    {p : ℝ × E} (hp : p ∈ Ioo (0 : ℝ) T ×ˢ univ) :
    ∀ᶠ k in atTop, Qx (fun t => (D k).coefficients (t, p.2))
      (a5C 3 (aax (fun x => (D k).coefficients (p.1, x)) p.2)) p.1 := by
  filter_upwards [bcr,
    lK1 D hR (isCompact_singleton (x := p.2))]
    with k fUS hsource
  exact (D k).prC ⟨hp.1.1, hp.1.2.trans fUS⟩
    (hsource (mem_singleton p.2))
theorem wNj
    (D : ∀ k, aSi g0 (F k) (a k) (ha k) (i k))
    (hR : Tendsto (fun k => (D k).radius) atTop atTop)
    {T K : ℝ}
    (kq : ∀ᶠ k in atTop, ∀ t ∈ Icc (0 : ℝ) T, ∀ y,
      ((D k).ordinary.flow.connection t).iQ y ≤ K) (R : ℝ) :
    ∀ᶠ k in atTop, ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ g0.metric.ball 0 R,
      dT1
        (aax (fun y => (D k).coefficients (t, y)) x) ≤ K := by
  filter_upwards [kq, jOV D hR R]
    with k hk hsource
  intro t ht x hx
  change dT1 (aax
    (((D k).ordinary.flow.metric t).c7
      (atK (D k).chart (D k).bre)) x) ≤ K
  rw [wMz
    ((D k).ordinary.flow.metric t) ((D k).ordinary.flow.connection t)
    (D k).chart.open_source (ebk (D k).chart (D k).bre)
    (fun _ hy => (D k).jOu hy) (hsource hx)]
  exact hk t ht _
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.rH
variable {g0 : k5} {F : kW.{u}} {a : ℝ}
  {ha : a ∈ F.lG} [Nonempty (F.slice a).carrier]
  {i : Fin (F.event a ha).w6}
namespace aSi
noncomputable def wFb (D : aSi g0 F a ha i)
    {b : ℝ} (hb : 0 < b) (hbD : b ≤ D.lifetime) :
    aSi g0 F a ha i :=
  { D with
    lifetime := b
    ayl := hb
    cylinder := wIM D.cylinder
      (Ico_subset_Ico_right hbD) ordConnected_Ico
    cSV := fun _hs x hx => D.cSV _ x hx
    ordinary :=
      { flow := Poincare.Geometry.bY.ad8.asr D.ordinary.flow
          (Ico_subset_Ico_right hbD) ordConnected_Ico (Ico_infinite hb).nontrivial
        iqk := fun s hs y v w => D.ordinary.iqk s
          (Ico_subset_Ico_right hbD hs) y v w } }
end aSi
namespace c2w
theorem jNO {B1 B2 : ℝ}
    (D1 : c2w g0 F a ha i B1) (D2 : c2w g0 F a ha i B2)
    (hR : D1.radius ≤ D2.radius) : D1.region ⊆ D2.region := by
  rw [D1.iqr, D2.iqr]
  have hh := F.parameters.h_pos a (F.ao7 (F.aiI ha))
  exact fun _ hx => hx.trans_le
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hR hh.le))
theorem wFj {B : ℝ}
    (D1 D2 : c2w g0 F a ha i B) (hR : D1.radius ≤ D2.radius) :
    D2.lifetime ≤ D1.lifetime := by
  by_contra hnot
  have hlt := lt_of_not_ge hnot
  let e := gEO D2.cylinder (D1.jNO D2 hR)
  apply D1.maximal D2.lifetime hlt D2.cSU
  exact ⟨e, fun hs x hx => D2.cSV hs x
    (D1.jNO D2 hR hx)⟩
end c2w
end PoincareMT.rH
end
section
open Set MeasureTheory Filter
open scoped ContDiff Topology
noncomputable section
namespace PoincareMT.q6
open Poincare.Analysis.Sobolev.Weak
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
theorem sNA {E : Type*} [Qh E]
    {H : Fin 2 → Fin 2 → Plane → E} {S : Set Plane}
    (hH : ∀ i j, MemLp (H i j) 2 (volume.restrict S)) (i j : Fin 2) :
    (∫ x in S, ‖H i j x‖ ^ 2) ≤ aJ5 H S := by
  apply integral_mono ((hH i j).norm.integrable_sq)
    (integrable_finsetSum Finset.univ (fun k _ =>
      integrable_finsetSum Finset.univ (fun l _ => (hH k l).norm.integrable_sq)))
  intro x
  exact (Finset.single_le_sum (fun k _ => sq_nonneg ‖H i k x‖)
    (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun k _ =>
      Finset.sum_nonneg fun l _ => sq_nonneg ‖H k l x‖) (Finset.mem_univ i))
theorem nTf :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (m : ℕ)
      {u : Plane → Qa ℝ (Fin m)}
      {p : Fin 2 → Plane → Qa ℝ (Fin m)}
      {H : Fin 2 → Fin 2 → Plane → Qa ℝ (Fin m)}
      {f : Plane → Qa ℝ (Fin m)},
      MemLp u 2 (volume.restrict (Metric.ball 0 2)) →
      (∀ i, MemLp (p i) 2 (volume.restrict (Metric.ball 0 2))) →
      (∀ i b, aaK i (fun x => p i x b) (fun x => u x b)
        (Metric.ball 0 2)) →
      (∀ i j, MemLp (H i j) 2 (volume.restrict (Metric.ball 0 2))) →
      (∀ i j b, aaK j (fun x => H i j x b) (fun x => p i x b)
        (Metric.ball 0 2)) →
      MemLp f 4 (volume.restrict (Metric.ball 0 2)) →
      (∀ᵐ x ∂volume.restrict (Metric.ball 0 2),
        ‖(∑ i : Fin 2, H i i x) - f x‖ ≤
          δ * Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ‖H i j x‖ ^ 2)) →
      ∃ P : Fin 2 → Plane → Qa ℝ (Fin m),
        (∀ i, Qp (P i) (Metric.closedBall 0 (1 / 2))) ∧
        (∀ i, P i =ᵐ[volume.restrict (Metric.ball 0 (1 / 2))] p i) ∧
        ∀ i, ∀ x ∈ Metric.closedBall (0 : Plane) (1 / 2),
          ∀ y ∈ Metric.closedBall (0 : Plane) (1 / 2),
          dist (P i x) (P i y) ≤
            C * Real.sqrt (aJ5 H (Metric.ball 0 2) +
              Real.sqrt (∫ z in Metric.ball 0 2, ‖f z‖ ^ 4)) *
                Real.sqrt (Real.sqrt (dist x y)) := by
  obtain ⟨δ, A, hδ, hA, avF⟩ := sNB
  let C := 640 * Real.sqrt Real.pi * Real.sqrt A / Real.pi
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨δ, C, hδ, hC, ?_⟩
  intro m u p H f hu hp hw hH hwH hf hres
  let K := A * (aJ5 H (Metric.ball 0 2) +
    Real.sqrt (∫ z in Metric.ball 0 2, ‖f z‖ ^ 4))
  have hK : 0 ≤ K := by
    dsimp only [K, aJ5]
    exact mul_nonneg hA.le (add_nonneg
      (integral_nonneg fun x => Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => sq_nonneg ‖H i j x‖) (Real.sqrt_nonneg _))
  have hg (i : Fin 2) := sJu (hp i) (hH i)
    (hwH i) hK (fun j a ha r hr =>
      (sNA
        (fun k l => (hH k l).mono_measure (Measure.restrict_mono
          (show Metric.ball a r ⊆ Metric.ball (0 : Plane) 2 from by
            intro x hx
            have hx' := Metric.mem_ball.mp hx
            have ha' := Metric.mem_closedBall.mp ha
            have hd := dist_triangle x a (0 : Plane)
            exact Metric.mem_ball.mpr (by linarith [hr.2])) le_rfl)) i j).trans
        (avF m hu hp hw hH hwH hf hres a ha r hr))
  choose P hcont hae aru using hg
  refine ⟨P, hcont, hae, ?_⟩
  intro i x hx y hy
  have hconstant : 640 * Real.sqrt Real.pi * Real.sqrt K / Real.pi =
      C * Real.sqrt (aJ5 H (Metric.ball 0 2) +
        Real.sqrt (∫ z in Metric.ball 0 2, ‖f z‖ ^ 4)) := by
    dsimp only [K, C]
    rw [Real.sqrt_mul hA.le]
    ring
  simpa only [hconstant] using aru i x hx y hy
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface
theorem tfQ
    (c : Qs (Fin 3) ℝ Plane) (l : Plane →ᵃ[ℝ] ℝ) (hl : l (c 0) = 0) :
    l = l.linear (c 1 - c 0) • c.coord 1 + l.linear (c 2 - c 0) • c.coord 2 := by
  ext z
  have he := congrArg l.linear (dNX c (z - c 0))
  have jU (i : Fin 3) : (c.coord i).linear (z - c 0) = c.coord i z - c.coord i (c 0) :=
    (c.coord i).linearMap_vsub z (c 0)
  rw [map_add, map_smul, map_smul, jU, jU] at he
  have hz := l.linearMap_vsub z (c 0)
  change l.linear (z - c 0) = l z - l (c 0) at hz
  rw [hl, sub_zero] at hz
  rw [hz] at he
  change l z = l.linear (c 1 - c 0) * c.coord 1 z + l.linear (c 2 - c 0) * c.coord 2 z
  simpa only [AffineBasis.coord_apply, show (1 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 0 by decide, ite_false, sub_zero, smul_eq_mul,
    mul_comm] using he
theorem tfR (c : Qs (Fin 3) ℝ Plane)
    (α : ℝ) (z : Plane) :
    ((0 ≤ c.coord 1 z ∧ c.coord 2 z ≤ 0) ∨
      (c.coord 1 z ≤ 0 ∧ c.coord 2 z + α * c.coord 1 z ≤ 0)) ↔
      if 0 ≤ α then c.coord 2 z ≤ 0 ∨ c.coord 2 z + α * c.coord 1 z ≤ 0
      else c.coord 2 z ≤ 0 ∧ c.coord 2 z + α * c.coord 1 z ≤ 0 := by
  by_cases ha : 0 ≤ α
  · rw [if_pos ha]
    constructor
    · exact fun h => h.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)
    · intro h
      by_cases hz : 0 ≤ c.coord 1 z
      · exact Or.inl ⟨hz, h.elim id (fun h => by nlinarith [mul_nonneg ha hz])⟩
      · have hn := le_of_not_ge hz
        exact Or.inr ⟨hn, h.elim (fun h => by nlinarith [mul_nonpos_of_nonneg_of_nonpos ha hn]) id⟩
  · rw [if_neg ha]
    have han := le_of_lt (lt_of_not_ge ha)
    constructor
    · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact ⟨hy, by nlinarith [mul_nonpos_of_nonpos_of_nonneg han hx]⟩
      · exact ⟨by nlinarith [mul_nonneg_of_nonpos_of_nonpos han hx], hy⟩
    · intro h
      exact (le_total 0 (c.coord 1 z)).elim
        (fun hx => Or.inl ⟨hx, h.1⟩) (fun hx => Or.inr ⟨hx, h.2⟩)
theorem eoZ (c : Qs (Fin 3) ℝ Plane)
    (i j : Fin 3) : (c.coord i).linear (c j - c 0) =
      (if i = j then 1 else 0) - (if i = 0 then 1 else 0) := by
  have h := (c.coord i).linearMap_vsub (c j) (c 0)
  simpa only [vsub_eq_sub, AffineBasis.coord_apply] using h
theorem tfS
    (c : Qs (Fin 3) ℝ Plane) {α σ : ℝ} (hα : α ≠ 0) (hσ : σ ≠ 0) :
    LinearIndependent ℝ (![ (σ • c.coord 2).linear,
      (σ • (c.coord 2 + α • c.coord 1)).linear] : Fin 2 → Module.Dual ℝ Plane) := by
  have h11 : (c.coord 1).linear (c 1 - c 0) = 1 := by
    rw [eoZ]; norm_num
  have h12 : (c.coord 1).linear (c 2 - c 0) = 0 := by
    rw [eoZ]; norm_num [show (1 : Fin 3) ≠ 2 by decide]
  have h21 : (c.coord 2).linear (c 1 - c 0) = 0 := by
    rw [eoZ]
    norm_num [show (2 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 0 by decide]
  have h22 : (c.coord 2).linear (c 2 - c 0) = 1 := by
    rw [eoZ]; norm_num [show (2 : Fin 3) ≠ 0 by decide]
  rw [linearIndependent_fin2]
  constructor
  · intro h
    have he := congrArg (fun l : Plane →ₗ[ℝ] ℝ => l (c 2 - c 0)) h
    change σ * ((c.coord 2).linear (c 2 - c 0) + α * (c.coord 1).linear (c 2 - c 0)) = 0 at he
    simp only [h12, h22, mul_zero, add_zero, mul_one] at he
    exact hσ he
  · intro r h
    have he2 := congrArg (fun l : Plane →ₗ[ℝ] ℝ => l (c 2 - c 0)) h
    change r * (σ * ((c.coord 2).linear (c 2 - c 0) + α * (c.coord 1).linear (c 2 - c 0))) =
      σ * (c.coord 2).linear (c 2 - c 0) at he2
    simp only [h12, h22, mul_zero, add_zero, mul_one] at he2
    have hr : r = 1 := mul_right_cancel₀ hσ (he2.trans (one_mul σ).symm)
    have he1 := congrArg (fun l : Plane →ₗ[ℝ] ℝ => l (c 1 - c 0)) h
    change r * (σ * ((c.coord 2).linear (c 1 - c 0) + α * (c.coord 1).linear (c 1 - c 0))) =
      σ * (c.coord 2).linear (c 1 - c 0) at he1
    simp only [hr, h11, h21, mul_one, zero_add, one_mul, mul_zero] at he1
    exact hα ((mul_eq_zero.mp he1).resolve_left hσ)
theorem n3X
    (c : Qs (Fin 3) ℝ Plane) {α σ : ℝ} (hα : α ≠ 0) (hσ : σ ≠ 0) :
    ∃ d : Qs (Fin 3) ℝ Plane, d 0 = c 0 ∧
      d.coord 1 = σ • c.coord 2 ∧ d.coord 2 = σ • (c.coord 2 + α • c.coord 1) := by
  apply hoM _ _ (c 0)
  · change σ * c.coord 2 (c 0) = 0
    simp
  · change σ * (c.coord 2 (c 0) + α * c.coord 1 (c 0)) = 0
    simp
  · exact tfS c hα hσ
namespace afO.aGE.aPD
variable {M : Type*} [Qb M]
  [Qe Plane M] [Qf (𝓡 2) ∞ M]
  {D : afO (M := M)} {e : D.ajr} {R : D.regions}
  {C : Qg Plane M} {a b : ℝ}
  {S : D.aGE e R C a b}
  {aWZ aVw : Plane} (K : S.aPD aWZ aVw)
  {δ r : ℝ}
  (B : ∀ i : Fin S.count, (S.piece i).azF (K.atz i) δ r r)
theorem tfT
    (i j : Fin S.count) (hij : i.succ = j.castSucc) :
    0 < ((B j).aVv false).linear (K.direction i.succ) := by
  have hp := (B j).kR0
  change 0 < ((B j).aEr (B j).faces.agr).linear (K.direction i.succ)
  rw [(B j).eJ6, hij]
  exact hp
theorem s9w
    (i j : Fin S.count) (hij : i.succ = j.castSucc) :
    ∃ (c : Qs (Fin 3) ℝ Plane) (α β : ℝ), 0 < β ∧
      c 0 = C.symm ((D.edge e.1 e.2).map (S.cut i.succ)) + r • K.direction i.succ ∧
      c.coord 1 = -(B i).aLQ true ∧
      c.coord 2 = (B i).aVv true ∧
      (B j).aVv false = β • (c.coord 2 + α • c.coord 1) := by
  obtain ⟨c, hc0, hc1, hc2⟩ := (B i).n3B (S.aAR i).le
  have d4q : c 0 = C.symm ((D.edge e.1 e.2).map (S.cut i.succ)) + r • K.direction i.succ := by
    simpa only [Prod.eta, ContinuousLinearEquiv.symm_apply_apply] using hc0
  obtain ⟨u, v, _, hv, _, hd⟩ := (B i).kR1 c hc1 hc2
  have hd' : K.direction i.succ = v • (c 2 - c 0) := by
    simpa only [Prod.eta, ContinuousLinearEquiv.symm_apply_apply] using hd
  let l := (B j).aVv false
  let β := l.linear (c 2 - c 0)
  let γ := l.linear (c 1 - c 0)
  have hβ : 0 < β := by
    have hp := K.tfT B i j hij
    rw [hd', map_smul] at hp
    exact (mul_pos_iff_of_pos_left hv).mp hp
  have hl : l (c 0) = 0 := by
    rw [d4q, hij]
    have hz := ((B j).jlu (S.aAR j).le).2
    simpa only [l, Prod.eta, ContinuousLinearEquiv.symm_apply_apply] using hz
  refine ⟨c, γ / β, β, hβ, d4q, hc1, hc2, ?_⟩
  have he := tfQ c l hl
  change l = β • (c.coord 2 + (γ / β) • c.coord 1)
  rw [he]
  ext z
  change γ * c.coord 1 z + β * c.coord 2 z =
    β * (c.coord 2 z + (γ / β) * c.coord 1 z)
  field_simp
  ring
theorem s9z
    (i j : Fin S.count) (hij : i.succ = j.castSucc)
    (c : Qs (Fin 3) ℝ Plane) (α β : ℝ) (hβ : 0 < β)
    (hc0 : c 0 = C.symm ((D.edge e.1 e.2).map (S.cut i.succ)) + r • K.direction i.succ)
    (hc1 : c.coord 1 = -(B i).aLQ true)
    (hc2 : c.coord 2 = (B i).aVv true)
    (he : (B j).aVv false = β • (c.coord 2 + α • c.coord 1)) :
    C.symm '' ((B i).faces.carrier ∪ (B j).faces.carrier) =ᶠ[𝓝 (c 0)]
      {z | if 0 ≤ α then c.coord 2 z ≤ 0 ∨ c.coord 2 z + α * c.coord 1 z ≤ 0
        else c.coord 2 z ≤ 0 ∧ c.coord 2 z + α * c.coord 1 z ≤ 0} := by
  have hlocal := K.tfL B i j hij
  rw [← hc0] at hlocal
  filter_upwards [hlocal] with z hz
  apply propext
  change z ∈ C.symm '' _ ↔ _
  rw [hz, ← hc2, he]
  have hn : (B i).aLQ true z = -c.coord 1 z := by
    rw [hc1]
    simp
  rw [hn]
  change ((-c.coord 1 z ≤ 0 ∧ c.coord 2 z ≤ 0) ∨
    (0 ≤ -c.coord 1 z ∧ β * (c.coord 2 z + α * c.coord 1 z) ≤ 0)) ↔ _
  have hm (v : ℝ) : β * v ≤ 0 ↔ v ≤ 0 := by
    constructor
    · intro h
      by_contra hn
      exact (mul_pos hβ (lt_of_not_ge hn)).not_ge h
    · intro h
      exact mul_nonpos_of_nonneg_of_nonpos hβ.le h
  simp only [hm, neg_nonpos, neg_nonneg]
  exact tfR c α z
theorem s9y
    (i j : Fin S.count) (hij : i.succ = j.castSucc)
    (c : AffineBasis (Fin 3) ℝ Plane) (α β : ℝ) (hβ : 0 < β)
    (hc1 : c.coord 1 = -(B i).aLQ true)
    (hc2 : c.coord 2 = (B i).aVv true)
    (he : (B j).aVv false = β • (c.coord 2 + α • c.coord 1)) :
    let v := (B i).ajX (B i).faces.agp.castSucc -
      (B i).ajX (B i).faces.agp.succ
    let w := (B j).ajX (B j).faces.agr.succ - (B j).ajX 0
    (0 < (c.coord 1).linear v ∧ (c.coord 2).linear v = 0) ∧
      ((c.coord 1).linear w < 0 ∧ (c.coord 2 + α • c.coord 1).linear w = 0) ∧
      ((c.coord 1).linear (K.direction i.succ) = 0 ∧
        0 < (c.coord 2).linear (K.direction i.succ)) := by
  let v := (B i).ajX (B i).faces.agp.castSucc -
    (B i).ajX (B i).faces.agp.succ
  let w := (B j).ajX (B j).faces.agr.succ - (B j).ajX 0
  have h11 : (c.coord 1).linear (c 1 - c 0) = 1 := by
    rw [eoZ]; norm_num [Fin.ext_iff]
  have h12 : (c.coord 1).linear (c 2 - c 0) = 0 := by
    rw [eoZ]; norm_num [Fin.ext_iff]
  have h21 : (c.coord 2).linear (c 1 - c 0) = 0 := by
    rw [eoZ]; norm_num [Fin.ext_iff]
  have h22 : (c.coord 2).linear (c 2 - c 0) = 1 := by
    rw [eoZ]; norm_num [Fin.ext_iff]
  obtain ⟨u, s, hu, hs, hv, hd⟩ := (B i).kR1 c hc1 hc2
  change v = u • (c 1 - c 0) at hv
  have hd' : K.direction i.succ = s • (c 2 - c 0) := by
    simpa only [Prod.eta, ContinuousLinearEquiv.symm_apply_apply] using hd
  obtain ⟨d, _, hd1, hd2⟩ := (B j).n3A (S.aAR j).le
  obtain ⟨t, _, ht, _, hw, _⟩ := (B j).n6U d hd1 hd2
  change w = t • (d 1 - d 0) at hw
  have hw1 : 0 < (-(B j).aLQ false).linear w := by
    rw [← hd1, hw, map_smul, eoZ]
    simpa only [ite_true, show (1 : Fin 3) ≠ 0 by decide, ite_false,
      sub_zero, smul_eq_mul, mul_one] using ht
  have hw2 : ((B j).aVv false).linear w = 0 := by
    rw [← hd2, hw, map_smul, eoZ]
    norm_num [Fin.ext_iff]
  obtain ⟨k, hk, hop⟩ := K.n65 B i j hij
  have kSd : (B j).aLQ false = k • c.coord 1 := by
    ext z
    rw [hc1]
    change (B j).aLQ false z = k * (-(B i).aLQ true z)
    rw [hop z]
    ring
  have hkw : 0 < -(k * (c.coord 1).linear w) := by
    rw [kSd] at hw1
    exact hw1
  have hn : (c.coord 1).linear w < 0 := by
    by_contra h
    have hp := mul_nonneg hk.le (le_of_not_gt h)
    linarith
  have hz : (c.coord 2 + α • c.coord 1).linear w = 0 := by
    rw [he] at hw2
    exact (mul_eq_zero.mp hw2).resolve_left hβ.ne'
  refine ⟨⟨?_, ?_⟩, ⟨hn, hz⟩, ?_, ?_⟩
  · change 0 < (c.coord 1).linear v
    rw [hv, map_smul, h11]
    simpa only [smul_eq_mul, mul_one] using hu
  · change (c.coord 2).linear v = 0
    rw [hv, map_smul, h21, smul_zero]
  · rw [hd', map_smul, h12, smul_zero]
  · rw [hd', map_smul, h22]
    simpa only [smul_eq_mul, mul_one] using hs
end afO.aGE.aPD
end PoincareMT.Topology.Surface
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
namespace PoincareMT.Topology.Surface.aeO.aqm
variable {S : Type*} [Qb S]
  [Qe Plane S] [Qf (𝓡 2) ∞ S]
  {r : S → ℝ} {p : S} {P : aeO r p}
  {x : Bool × Bool → S} (B : aqm P x)
theorem s8H
    (i : Bool) (v : S) (lC : ∀ j, x (i, j) = v)
    (c : Qs (Fin 3) ℝ Plane)
    (hc0 : c 0 = chartAt Plane v (B.akN i))
    (hc1 : c 1 = chartAt Plane v (B.akO false))
    (hc2 : c 2 = chartAt Plane v (B.akO true))
    (hcap : (chartAt Plane v).symm ⁻¹' (⋃ s, (B.face s).carrier) =ᶠ[𝓝 (c 0)]
      {z | c.coord 1 z ≤ 0 ∨ c.coord 2 z ≤ 0}) :
    0 < (c.coord 1).linear (B.bOu i v) ∧
      0 < (c.coord 2).linear (B.bOu i v) := by
  have h := B.tbd i v lC c hc0 hc1 hc2 hcap
  have hn := B.n4Y i v lC c hc0 hc1 hc2
  exact ⟨lt_of_le_of_ne h.1 hn.1.symm, lt_of_le_of_ne h.2 hn.2.symm⟩
theorem s8L
    (i : Bool) (v : S) (lC : ∀ j, x (j, i) = v)
    (c : Qs (Fin 3) ℝ Plane)
    (hc0 : c 0 = chartAt Plane v (B.akO i))
    (hc1 : c 1 = chartAt Plane v (B.akN false))
    (hc2 : c 2 = chartAt Plane v (B.akN true))
    (hcap : (chartAt Plane v).symm ⁻¹' (⋃ s, (B.face s).carrier) =ᶠ[𝓝 (c 0)]
      {z | c.coord 1 z ≤ 0 ∨ c.coord 2 z ≤ 0}) :
    0 < (c.coord 1).linear (B.bOv i v) ∧
      0 < (c.coord 2).linear (B.bOv i v) := by
  have h := B.tbe i v lC c hc0 hc1 hc2 hcap
  have hn := B.n4Z i v lC c hc0 hc1 hc2
  exact ⟨lt_of_le_of_ne h.1 hn.1.symm, lt_of_le_of_ne h.2 hn.2.symm⟩
theorem s8I
    (i : Bool) (v : S) (lC : ∀ j, x (i, j) = v)
    (c : Qs (Fin 3) ℝ Plane)
    (hc0 : c 0 = chartAt Plane v (B.akN i))
    (hc1 : c 1 = chartAt Plane v (B.akO false))
    (hc2 : c 2 = chartAt Plane v (B.akO true))
    (hcap : (chartAt Plane v).symm ⁻¹' (⋃ s, (B.face s).carrier) =ᶠ[𝓝 (c 0)]
      {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z}) :
    (c.coord 1).linear (B.bOu i v) < 0 ∧
      (c.coord 2).linear (B.bOu i v) < 0 := by
  have h := B.tbf i v lC c hc0 hcap
  have hn := B.n4Y i v lC c hc0 hc1 hc2
  exact ⟨lt_of_le_of_ne h.1 hn.1, lt_of_le_of_ne h.2 hn.2⟩
theorem s8M
    (i : Bool) (v : S) (lC : ∀ j, x (j, i) = v)
    (c : Qs (Fin 3) ℝ Plane)
    (hc0 : c 0 = chartAt Plane v (B.akO i))
    (hc1 : c 1 = chartAt Plane v (B.akN false))
    (hc2 : c 2 = chartAt Plane v (B.akN true))
    (hcap : (chartAt Plane v).symm ⁻¹' (⋃ s, (B.face s).carrier) =ᶠ[𝓝 (c 0)]
      {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z}) :
    (c.coord 1).linear (B.bOv i v) < 0 ∧
      (c.coord 2).linear (B.bOv i v) < 0 := by
  have h := B.tbg i v lC c hc0 hcap
  have hn := B.n4Z i v lC c hc0 hc1 hc2
  exact ⟨lt_of_le_of_ne h.1 hn.1, lt_of_le_of_ne h.2 hn.2⟩
end PoincareMT.Topology.Surface.aeO.aqm
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf Poincare.Topology.Plane.Triangles
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface.awe
variable {S : Type*} [Qb S] [T2Space S]
  [Qe Plane S] [Qf (𝓡 2) ∞ S]
  (T : awe (M := S))
omit [T2Space S] in
theorem n39
    (p : T.decomposition.aoB) (i : Fin (T.graphs p).count)
    (v : T.decomposition.vertices) (s : Bool × Bool) {q : S}
    (wD : q ∈ connectedComponentIn
      (acU T.decomposition.centers T.decomposition.radius)ᶜ p.1.1)
    (ad6 : T.decomposition.aZu T.chart T.cut T.graphs T.chains
      T.bands T.caps T.region p.1.1 =ᶠ[𝓝 q]
        (((T.caps v).face s).carrier ∪ (T.bands p i).faces.carrier : Set S)) :
    (((T.caps v).face s).carrier ∪ (T.bands p i).faces.carrier) ∪
      (chartAt Plane (T.chart p.1.1 : S)).symm ''
        (T.refined.mesh p.1.1).tobzA.support ∈ 𝓝 q := by
  let : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace Plane S
  have hU : IsOpen (connectedComponentIn (acU T.decomposition.centers
    T.decomposition.radius)ᶜ p.1.1) := (d4p T.decomposition.centers
      T.decomposition.radius).isOpen_compl.connectedComponentIn
  filter_upwards [hU.mem_nhds wD, ad6] with z hz hzc
  have hc := T.refined.cover p.1.1 ▸ subset_closure hz
  rcases hc with h | h
  · exact Or.inl ((propext_iff.mp hzc).mp h)
  · exact Or.inr h
set_option maxHeartbeats 800000 in
theorem n4a
    (g : RiemannianMetric 2 S)
    (p : T.decomposition.aoB) (i : Fin (T.graphs p).count)
    (v : T.decomposition.vertices) (s : Bool × Bool) {q : S}
    (hq : q ∈ interior ((((T.caps v).face s).carrier ∪ (T.bands p i).faces.carrier) ∪
      (chartAt Plane (T.chart p.1.1 : S)).symm ''
        (T.refined.mesh p.1.1).tobzA.support)) :
    avo g T.refinement.coordinates T.refinement.basis q =
      afF g ((T.caps v).coordinates s)
        (T.refinement.mesh (.inl (v, s))) q +
      ((∑ a : Fin (T.bands p i).faces.interface.count × Bool,
        afF g ((T.bands p i).faces.adI a)
          (T.refinement.mesh (.inr (.inl ⟨⟨p, i⟩, a⟩))) q) +
        ∑ u : (T.refined.mesh p.1.1).Triangle,
          afF g (chartAt Plane (T.chart p.1.1 : S)).symm
            (T.refinement.mesh (.inr (.inr ⟨p.1.1, u⟩))) q) := by
  rw [T.cYO]
  let right : (Fin (T.bands p i).faces.interface.count × Bool) ⊕
      (T.refined.mesh p.1.1).Triangle → T.Parent :=
    Sum.elim (fun a => .inr (.inl ⟨⟨p, i⟩, a⟩)) (fun u => .inr (.inr ⟨p.1.1, u⟩))
  have hr : Function.Injective right := by
    intro a b h
    cases a <;> cases b
    · simpa only [right, Sum.elim_inl, Sum.elim_inr, Sum.inr.injEq,
        Sum.inl.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] using h
    · simp [right] at h
    · simp [right] at h
    · simpa only [right, Sum.elim_inl, Sum.elim_inr, Sum.inr.injEq,
        Sum.inl.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] using h
  have h := fFN g T.refinement.mesh
    T.a7z T.refinement.face (T.refinement.dyk T.dyl)
    T.refinement.aCZ T.refinement.bmb
    (fun _ : Unit => (.inl (v, s) : T.Parent)) right
    (fun _ _ _ => Subsingleton.elim _ _) hr
    (by intro a b h; cases b <;> cases h) (q := q) ?_
  · simp only [Fintype.sum_unique] at h
    conv_rhs at h => rw [Fintype.sum_sum_type]
    exact h
  · simp only [iUnion_const, iUnion_sum, right, Sum.elim_inl, Sum.elim_inr]
    have hcap : T.a7z (.inl (v, s)) ''
        (T.refinement.mesh (.inl (v, s))).tobzA.support =
          ((T.caps v).face s).carrier := by
      rw [(T.refinement.subdivision (.inl (v, s))).support]
      exact ((T.caps v).aCZ s).symm
    have hunion := congrArg₂ (fun A B : Set S => A ∪ B) hcap
      (congrArg₂ (fun A B : Set S => A ∪ B)
        (T.fbm p i) (T.go8 p.1.1))
    rw [hunion, ← union_assoc]
    exact hq
set_option maxHeartbeats 800000 in
theorem s91 (g : RiemannianMetric 2 S)
    (p : T.decomposition.aoB) (hr : T.length < 1) :
    let q := (chartAt Plane (T.chart p.1.1 : S)).symm
      (chartAt Plane (T.chart p.1.1 : S)
        (T.decomposition.ahk p.1.2 false (T.cut p.1.2 false)) +
          T.length • (T.aRS p).direction)
    (∑ a : Fin (T.bands p (T.graphs p).asn).faces.interface.count × Bool,
      afF g ((T.bands p (T.graphs p).asn).faces.adI a)
        (T.refinement.mesh (.inr (.inl ⟨⟨p, (T.graphs p).asn⟩, a⟩))) q) +
      (∑ u : (T.refined.mesh p.1.1).Triangle,
        afF g (chartAt Plane (T.chart p.1.1 : S)).symm
          (T.refinement.mesh (.inr (.inr ⟨p.1.1, u⟩))) q) = Real.pi := by
  let B := T.bands p (T.graphs p).asn
  obtain ⟨c, hc0, hc1, hc2, lP⟩ := T.s9d g p hr
  have agu := B.jlF ((T.graphs p).aAR (T.graphs p).asn).le
  simp only [Prod.eta, ContinuousLinearEquiv.symm_apply_apply,
    OpenPartialHomeomorph.symm_symm, (T.graphs p).ceY,
    (T.graphs p).aJ7, (T.chains p).first] at agu
  have d4q : c 0 = B.ajX 0 := hc0.trans agu.symm
  have ayv := B.s92 g
    (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞))
    (contMDiffOn_chart (I := 𝓡 2) (n := ∞))
    ((T.graphs p).aAR (T.graphs p).asn).le
    (fun a => T.refinement.mesh (.inr (.inl ⟨⟨p, (T.graphs p).asn⟩, a⟩)))
    (fun a => (T.refinement.subdivision
      (.inr (.inl ⟨⟨p, (T.graphs p).asn⟩, a⟩))).a9W)
    (fun a => (T.refinement.subdivision
      (.inr (.inl ⟨⟨p, (T.graphs p).asn⟩, a⟩))).bxF) c d4q hc1 hc2
  rw [← lP] at ayv
  simpa only [hc0] using ayv
set_option maxHeartbeats 800000 in
theorem s93 (g : RiemannianMetric 2 S)
    (p : T.decomposition.aoB) (hr : T.length < 1) :
    let q := (chartAt Plane (T.chart p.1.1 : S)).symm
      (chartAt Plane (T.chart p.1.1 : S)
        (T.decomposition.ahk p.1.2 true (T.cut p.1.2 true)) +
          T.length • (T.aRT p).direction)
    (∑ a : Fin (T.bands p (T.graphs p).asR).faces.interface.count × Bool,
      afF g ((T.bands p (T.graphs p).asR).faces.adI a)
        (T.refinement.mesh (.inr (.inl ⟨⟨p, (T.graphs p).asR⟩, a⟩))) q) +
      (∑ u : (T.refined.mesh p.1.1).Triangle,
        afF g (chartAt Plane (T.chart p.1.1 : S)).symm
          (T.refinement.mesh (.inr (.inr ⟨p.1.1, u⟩))) q) = Real.pi := by
  let B := T.bands p (T.graphs p).asR
  obtain ⟨c, hc0, hc1, hc2, lP⟩ := T.s9h g p hr
  have agu := B.n4b ((T.graphs p).aAR (T.graphs p).asR).le
  simp only [Prod.eta, ContinuousLinearEquiv.symm_apply_apply,
    OpenPartialHomeomorph.symm_symm, (T.graphs p).b9r,
    (T.graphs p).aId, (T.chains p).last] at agu
  have d4q : c 0 = B.ajX (Fin.last B.faces.interface.count) := hc0.trans agu.symm
  have ayv := B.s94 g
    (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞))
    (contMDiffOn_chart (I := 𝓡 2) (n := ∞))
    (fun a => T.refinement.mesh (.inr (.inl ⟨⟨p, (T.graphs p).asR⟩, a⟩)))
    (fun a => (T.refinement.subdivision
      (.inr (.inl ⟨⟨p, (T.graphs p).asR⟩, a⟩))).a9W)
    (fun a => (T.refinement.subdivision
      (.inr (.inl ⟨⟨p, (T.graphs p).asR⟩, a⟩))).bxF) c d4q hc1 hc2
  rw [← lP] at ayv
  simpa only [hc0] using ayv
set_option maxHeartbeats 800000 in
theorem s8b (g : RiemannianMetric 2 S)
    (p : T.decomposition.aoB) (hr : T.length < 1)
    (q : Euler.ali T.refinement.coordinates T.refinement.basis)
    (hq : (chartAt Plane (T.chart p.1.1 : S)).symm
      (chartAt Plane (T.chart p.1.1 : S)
        (T.decomposition.ahk p.1.2 false (T.cut p.1.2 false)) +
          T.length • (T.aRS p).direction) = q.1) :
    avo g T.refinement.coordinates T.refinement.basis q.1 =
      2 * Real.pi := by
  have hn := T.n39 p (T.graphs p).asn
    (T.decomposition.afi p.1.2 false) (T.aRS p).ab0
    (T.n3E p) (T.n4c p hr)
  rw [hq] at hn
  rw [T.n4a g p (T.graphs p).asn
    (T.decomposition.afi p.1.2 false) (T.aRS p).ab0
    (mem_interior_iff_mem_nhds.mpr hn)]
  have ht : (if (T.aRS p).aZt = 1 then 1 - T.length else T.length) ∈
      Ioo (0 : ℝ) 1 := by
    split_ifs <;> constructor <;> linarith [T.length_pos]
  have ahd : (((T.caps (T.decomposition.afi p.1.2 false)).face
      (T.aRS p).ab0).boundary 0).map
      (if (T.aRS p).aZt = 1 then 1 - T.length else T.length) = q.1 := by
    rw [← (T.aRS p).ckL]
    exact hq
  rw [T.jk2 g _ _ ht q ahd]
  have kF := T.s91 g p hr
  dsimp only at kF
  rw [hq] at kF
  rw [kF]
  ring
set_option maxHeartbeats 800000 in
theorem s8c (g : RiemannianMetric 2 S)
    (p : T.decomposition.aoB) (hr : T.length < 1)
    (q : Euler.ali T.refinement.coordinates T.refinement.basis)
    (hq : (chartAt Plane (T.chart p.1.1 : S)).symm
      (chartAt Plane (T.chart p.1.1 : S)
        (T.decomposition.ahk p.1.2 true (T.cut p.1.2 true)) +
          T.length • (T.aRT p).direction) = q.1) :
    avo g T.refinement.coordinates T.refinement.basis q.1 =
      2 * Real.pi := by
  have hn := T.n39 p (T.graphs p).asR
    (T.decomposition.afi p.1.2 true) (T.aRT p).ab0
    (T.n3G p) (T.n4d p hr)
  rw [hq] at hn
  rw [T.n4a g p (T.graphs p).asR
    (T.decomposition.afi p.1.2 true) (T.aRT p).ab0
    (mem_interior_iff_mem_nhds.mpr hn)]
  have ht : (if (T.aRT p).aZt = 1 then 1 - T.length else T.length) ∈
      Ioo (0 : ℝ) 1 := by
    split_ifs <;> constructor <;> linarith [T.length_pos]
  have ahd : (((T.caps (T.decomposition.afi p.1.2 true)).face
      (T.aRT p).ab0).boundary 0).map
      (if (T.aRT p).aZt = 1 then 1 - T.length else T.length) = q.1 := by
    rw [← (T.aRT p).ckL]
    exact hq
  rw [T.jk2 g _ _ ht q ahd]
  have kF := T.s93 g p hr
  dsimp only at kF
  rw [hq] at kF
  rw [kF]
  ring
end PoincareMT.Topology.Surface.awe
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface.awe
variable {S : Type*} [Qb S] [T2Space S]
  [Qe Plane S] [Qf (𝓡 2) ∞ S]
  (T : awe (M := S))
omit [T2Space S] in
theorem ta0
    (p : T.decomposition.aoB) (i j : Fin (T.graphs p).count)
    (hij : i.succ = j.castSucc) {q : S}
    (hq : q ∈ (T.bands p i).faces.ajW)
    (a : T.decomposition.aGD T.chart T.cut T.graphs)
    (hR : a.1.1.1 = p.1.1) (ha : q ∈ (T.bands a.1 a.2).faces.carrier) :
    a = ⟨p, i⟩ ∨ a = ⟨p, j⟩ := by
  have hqi := (T.bands p i).faces.ho5 hq
  have hl : q ∉ (T.bands p i).faces.akV := fun h =>
    (disjoint_left.mp (T.bands p i).faces.jlG) h hq
  by_cases he : a.1.1.2 = p.1.2
  · have hp : a.1 = p := Subtype.ext (Prod.ext hR he)
    rcases a with ⟨p', k⟩
    dsimp at hp
    subst p'
    by_cases hki : k = i
    · exact Or.inl (by subst k; rfl)
    by_cases hnext : i.succ = k.castSucc
    · have hkj : k = j := Fin.ext (congrArg (fun x : Fin ((T.graphs p).count + 1) => x.val)
        (hnext.symm.trans hij))
      exact Or.inr (by subst k; rfl)
    by_cases aeH : k.succ = i.castSucc
    · have j8 := T.rE_adjacent p k i aeH
      have hleft := (T.bands p i).ho7 ((T.graphs p).aAR i).le
      simp only [Prod.eta, ContinuousLinearEquiv.symm_apply_apply, ← aeH] at hleft
      exact False.elim (hl (hleft.symm ▸ j8 ▸ (show q ∈
        (T.bands p k).faces.carrier ∩ (T.bands p i).faces.carrier from ⟨ha, hqi⟩)))
    have o8 : i.val + 1 < k.val ∨ k.val + 1 < i.val := by
      have hne : k.val ≠ i.val := fun h => hki (Fin.ext h)
      have hn : i.val + 1 ≠ k.val := fun h => hnext (Fin.ext h)
      have hp : k.val + 1 ≠ i.val := fun h => aeH (Fin.ext h)
      omega
    exact False.elim ((disjoint_left.mp (T.gpm
      ⟨p, i⟩ ⟨p, k⟩ (Or.inr ⟨rfl, o8⟩))) hqi ha)
  · exact False.elim ((disjoint_left.mp (T.gpm
      a ⟨p, i⟩ (Or.inl he))) ha hqi)
omit [T2Space S] in
theorem ta3
    (p : T.decomposition.aoB) (i j : Fin (T.graphs p).count)
    (hij : i.succ = j.castSucc) {q : S}
    (hq : q ∈ (T.bands p i).faces.ajW) :
    q ∉ T.decomposition.aYG T.caps T.region p.1.1 := by
  have hlast : i ≠ (T.graphs p).asR := by
    intro h
    have hv := congrArg Fin.val hij
    rw [h, (T.graphs p).b9r] at hv
    simp only [Fin.val_last, Fin.val_castSucc] at hv
    omega
  intro hc
  have h := T.rE_caps p i ▸ (show q ∈ (T.bands p i).faces.carrier ∩
    T.decomposition.aYG T.caps T.region p.1.1 from
      ⟨(T.bands p i).faces.ho5 hq, hc⟩)
  rcases h with h | h
  · split_ifs at h with hi
    · subst i
      exact (disjoint_left.mp (T.bands p (T.graphs p).asn).faces.jlG)
        (T.goX p ▸ h) hq
    · exact h
  · simp only [if_neg hlast, mem_empty_iff_false] at h
theorem n4H
    (p : T.decomposition.aoB) (i j : Fin (T.graphs p).count)
    (hij : i.succ = j.castSucc) {q : S}
    (hq : q ∈ (T.bands p i).faces.ajW) :
    T.decomposition.aZu T.chart T.cut T.graphs T.chains T.bands
      T.caps T.region p.1.1 =ᶠ[𝓝 q]
        ((T.bands p i).faces.carrier ∪ (T.bands p j).faces.carrier : Set S) := by
  let I := {a : T.decomposition.aGD T.chart T.cut T.graphs //
    a.1.1.1 = p.1.1}
  have hb : ∀ᶠ z in 𝓝 q, ∀ a : I, a.1 ≠ ⟨p, i⟩ → a.1 ≠ ⟨p, j⟩ →
      z ∉ (T.bands a.1.1 a.1.2).faces.carrier := by
    apply Filter.eventually_all.mpr
    intro a
    by_cases hi : a.1 = ⟨p, i⟩
    · exact Filter.Eventually.of_forall (fun _ h => False.elim (h hi))
    by_cases hj : a.1 = ⟨p, j⟩
    · exact Filter.Eventually.of_forall (fun _ _ h => False.elim (h hj))
    have hn : q ∉ (T.bands a.1.1 a.1.2).faces.carrier := by
      intro h
      exact (T.ta0 p i j hij hq a.1 a.2 h).elim hi hj
    filter_upwards [(T.bands a.1.1 a.1.2).faces.aoL.isOpen_compl.mem_nhds hn]
      with z hz
    exact fun _ _ => hz
  have hc := (T.decomposition.jlM T.caps T.region p.1.1).isClosed.isOpen_compl.mem_nhds
    (T.ta3 p i j hij hq)
  filter_upwards [hb, hc] with z hz hzc
  apply propext
  change (z ∈ T.decomposition.aYG T.caps T.region p.1.1 ∪
    T.decomposition.eoO T.chart T.cut T.graphs T.chains T.bands p.1.1) ↔ _
  rw [mem_union, or_iff_right hzc]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := mem_iUnion.mp h
    by_cases hi : a.1 = ⟨p, i⟩
    · exact Or.inl (congrArg (fun b :
        T.decomposition.aGD T.chart T.cut T.graphs =>
          (T.bands b.1 b.2).faces.carrier) hi ▸ ha)
    have hj : a.1 = ⟨p, j⟩ := by_contra (fun hn => hz a hi hn ha)
    exact Or.inr (congrArg (fun b :
      T.decomposition.aGD T.chart T.cut T.graphs =>
        (T.bands b.1 b.2).faces.carrier) hj ▸ ha)
  · rintro (h | h)
    · exact mem_iUnion.mpr ⟨⟨⟨p, i⟩, rfl⟩, h⟩
    · exact mem_iUnion.mpr ⟨⟨⟨p, j⟩, rfl⟩, h⟩
def cYW (p : T.decomposition.aoB)
    (k : Fin ((T.graphs p).count + 1)) : Plane :=
  chartAt Plane (T.chart p.1.1 : S)
    ((T.decomposition.edge p.1.2.1 p.1.2.2).map ((T.graphs p).cut k)) +
      T.length • (T.chains p).direction k
omit [T2Space S] in
theorem n3W
    (p : T.decomposition.aoB) (i : Fin (T.graphs p).count) :
    T.cYW p i.succ =
      (T.bands p i).ajX (Fin.last (T.bands p i).faces.interface.count) := by
  let B := T.bands p i
  apply ((T.graphs p).piece i).frame.injective
  apply m8.symm.injective
  have h := B.hp5 ((T.graphs p).aAR i).le
  simpa only [cYW, Prod.eta, ContinuousLinearEquiv.symm_apply_apply,
    OpenPartialHomeomorph.symm_symm,
    afO.aE6.azF.ajX,
    ContinuousLinearEquiv.apply_symm_apply, ajc.cPi] using h
omit [T2Space S] in
theorem s9x
    (p : T.decomposition.aoB) (i : Fin (T.graphs p).count) :
    T.cYW p i.castSucc = (T.bands p i).ajX 0 := by
  let B := T.bands p i
  apply ((T.graphs p).piece i).frame.injective
  apply m8.symm.injective
  have h := B.ho9 ((T.graphs p).aAR i).le
  simpa only [cYW, Prod.eta, ContinuousLinearEquiv.symm_apply_apply,
    OpenPartialHomeomorph.symm_symm,
    afO.aE6.azF.ajX,
    ContinuousLinearEquiv.apply_symm_apply, ajc.cPi] using h
omit [T2Space S] in
theorem n4I
    (p : T.decomposition.aoB) (i : Fin (T.graphs p).count) :
    (T.bands p i).cGL 1 = T.cYW p i.succ := by
  let B := T.bands p i
  have hlast : B.faces.agp.succ = Fin.last B.faces.interface.count := by
    apply Fin.ext
    dsimp [ajc.agp]
    have hn := B.faces.interface.count_pos
    omega
  have h := T.hoL p i B.faces.agp
  rw [hlast, B.faces.aId] at h
  exact h.trans (T.n3W p i).symm
omit [T2Space S] in
theorem kQQ
    (p : T.decomposition.aoB) (i : Fin (T.graphs p).count) :
    T.cYW p i.succ ∈ (chartAt Plane (T.chart p.1.1 : S)).target := by
  rw [← T.n4I]
  exact (T.bands p i).ho4 (by simp)
omit [T2Space S] in
theorem n4J
    (p : T.decomposition.aoB) (i : Fin (T.graphs p).count) :
    (chartAt Plane (T.chart p.1.1 : S)).symm (T.cYW p i.succ) ∈
      (T.bands p i).faces.ajW := by
  rw [(T.chains p).jlA (T.bands p) i]
  exact ⟨T.length, ⟨T.length_pos.le, le_rfl⟩, rfl⟩
omit [T2Space S] in
theorem n4K
    (p : T.decomposition.aoB) (i : Fin (T.graphs p).count) :
    (chartAt Plane (T.chart p.1.1 : S)).symm (T.cYW p i.succ) ∈
      connectedComponentIn (acU T.decomposition.centers
        T.decomposition.radius)ᶜ p.1.1 := by
  rw [← T.n4I, (T.bands p i).eoK]
  exact T.gpg p i (by simp)
    ((T.bands p i).faces.height_pos (by simp)) le_rfl
theorem ta4
    (p : T.decomposition.aoB) (i j : Fin (T.graphs p).count)
    (hij : i.succ = j.castSucc) :
    (chartAt Plane (T.chart p.1.1 : S)).symm ⁻¹'
      T.decomposition.aZu T.chart T.cut T.graphs T.chains T.bands
        T.caps T.region p.1.1 =ᶠ[𝓝 (T.cYW p i.succ)]
      (chartAt Plane (T.chart p.1.1 : S)) ''
        ((T.bands p i).faces.carrier ∪ (T.bands p j).faces.carrier) := by
  let C := (chartAt Plane (T.chart p.1.1 : S)).symm
  have hs := T.kQQ p i
  have h := (T.n4H p i j hij
    (T.n4J p i)).comp_tendsto (C.continuousAt hs)
  apply h.trans
  filter_upwards [C.open_source.mem_nhds hs] with z hz
  apply propext
  change C z ∈ ((T.bands p i).faces.carrier ∪ (T.bands p j).faces.carrier) ↔
    z ∈ C.symm '' ((T.bands p i).faces.carrier ∪ (T.bands p j).faces.carrier)
  constructor
  · intro h
    exact ⟨C z, h, C.left_inv hz⟩
  · rintro ⟨y, hy, rfl⟩
    have hys : y ∈ C.target := T.bxG p.1.1 (hy.elim
      (fun h => T.rE_regions p i h) (fun h => T.rE_regions p j h))
    simpa only [C.right_inv hys] using hy
theorem s9v
    (p : T.decomposition.aoB) (i j : Fin (T.graphs p).count)
    (hij : i.succ = j.castSucc) :
    (T.refined.mesh p.1.1).tobzA.support =ᶠ[𝓝 (T.cYW p i.succ)]
      (interior ((chartAt Plane (T.chart p.1.1 : S)) ''
        ((T.bands p i).faces.carrier ∪ (T.bands p j).faces.carrier)))ᶜ := by
  have hc := T.fFV p.1.1 _
    (T.kQQ p i) (T.n4K p i)
  have hi := dNF (T.ta4 p i j hij)
  filter_upwards [hc, hi] with z hcz hiz
  change (T.refined.mesh p.1.1).tobzA.support z = ¬interior _ z
  change (T.refined.mesh p.1.1).tobzA.support z = ¬interior _ z at hcz
  rwa [hiz] at hcz
theorem ta5
    (p : T.decomposition.aoB) (i j : Fin (T.graphs p).count)
    (hij : i.succ = j.castSucc) :
    ((T.bands p i).faces.carrier ∪ (T.bands p j).faces.carrier) ∪
      ((chartAt Plane (T.chart p.1.1 : S)).symm ''
        (T.refined.mesh p.1.1).tobzA.support) ∈
      𝓝 ((chartAt Plane (T.chart p.1.1 : S)).symm (T.cYW p i.succ)) := by
  let : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace Plane S
  have hU : IsOpen (connectedComponentIn (acU T.decomposition.centers
    T.decomposition.radius)ᶜ p.1.1) := (d4p T.decomposition.centers
      T.decomposition.radius).isOpen_compl.connectedComponentIn
  have hc := T.n4H p i j hij (T.n4J p i)
  filter_upwards [hU.mem_nhds (T.n4K p i), hc] with y hy hcy
  have hcover := T.refined.cover p.1.1 ▸ subset_closure hy
  rcases hcover with h | h
  · exact Or.inl (propext_iff.mp hcy |>.mp h)
  · exact Or.inr h
set_option maxHeartbeats 1200000 in
theorem s9E
    (g : RiemannianMetric 2 S)
    (p : T.decomposition.aoB) (i j : Fin (T.graphs p).count)
    (hij : i.succ = j.castSucc) :
    let q := (chartAt Plane (T.chart p.1.1 : S)).symm (T.cYW p i.succ)
    avo g T.refinement.coordinates T.refinement.basis q =
      ((∑ a : Fin (T.bands p i).faces.interface.count × Bool,
        afF g ((T.bands p i).faces.adI a)
          (T.refinement.mesh (.inr (.inl ⟨⟨p, i⟩, a⟩))) q) +
       ∑ a : Fin (T.bands p j).faces.interface.count × Bool,
        afF g ((T.bands p j).faces.adI a)
          (T.refinement.mesh (.inr (.inl ⟨⟨p, j⟩, a⟩))) q) +
      ∑ u : (T.refined.mesh p.1.1).Triangle,
        afF g (chartAt Plane (T.chart p.1.1 : S)).symm
          (T.refinement.mesh (.inr (.inr ⟨p.1.1, u⟩))) q := by
  dsimp only
  let A := (Fin (T.bands p i).faces.interface.count × Bool) ⊕
    (Fin (T.bands p j).faces.interface.count × Bool)
  let left : A → T.Parent := Sum.elim
    (fun a => .inr (.inl ⟨⟨p, i⟩, a⟩)) (fun a => .inr (.inl ⟨⟨p, j⟩, a⟩))
  let right : (T.refined.mesh p.1.1).Triangle → T.Parent :=
    fun u => .inr (.inr ⟨p.1.1, u⟩)
  have hne : i ≠ j := by
    intro h
    have hv := congrArg Fin.val hij
    simp only [h, Fin.val_succ, Fin.val_castSucc] at hv
    omega
  have hl : Function.Injective left := by
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        apply congrArg Sum.inl
        simpa only [left, Sum.elim_inl, Sum.inr.injEq, Sum.inl.injEq,
          Sigma.mk.inj_iff, heq_eq_eq, true_and] using h
      | inr b =>
        have hk : i = j := by
          have he := congrArg Sigma.fst (Sum.inl.inj (Sum.inr.inj h))
          have hv := congrArg (fun x : T.decomposition.aGD
            T.chart T.cut T.graphs => x.2.val) he
          exact Fin.ext hv
        exact False.elim (hne hk)
    | inr a =>
      cases b with
      | inl b =>
        have hk : j = i := by
          have he := congrArg Sigma.fst (Sum.inl.inj (Sum.inr.inj h))
          have hv := congrArg (fun x : T.decomposition.aGD
            T.chart T.cut T.graphs => x.2.val) he
          exact Fin.ext hv
        exact False.elim (hne hk.symm)
      | inr b =>
        apply congrArg Sum.inr
        simpa only [left, Sum.elim_inr, Sum.inr.injEq, Sum.inl.injEq,
          Sigma.mk.inj_iff, heq_eq_eq, true_and] using h
  have hr : Function.Injective right := by
    intro a b h
    simpa only [right, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] using h
  have hdis : ∀ a b, left a ≠ right b := by
    intro a b h
    cases a <;> cases h
  have hleft : (⋃ a : A, T.a7z (left a) ''
      (T.refinement.mesh (left a)).tobzA.support) =
        (T.bands p i).faces.carrier ∪ (T.bands p j).faces.carrier := by
    rw [iUnion_sum]
    exact congrArg₂ (fun x y : Set S => x ∪ y)
      (T.fbm p i) (T.fbm p j)
  have hq := mem_interior_iff_mem_nhds.mpr
    (T.ta5 p i j hij)
  have he := fFN g T.refinement.mesh T.a7z
    T.refinement.face (T.refinement.dyk T.dyl) T.refinement.aCZ
    T.refinement.bmb left right hl hr hdis
    (by rwa [hleft, T.go8 p.1.1])
  rw [T.cYO]
  dsimp only [A] at he
  simpa only [Fintype.sum_sum_type, left, right, Sum.elim_inl, Sum.elim_inr,
    a7z, afO.dyt] using he
end PoincareMT.Topology.Surface.awe
end
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set
open scoped Topology Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf Poincare.Topology.Plane.Triangles
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface.awe
variable {S : Type*} [Qb S] [T2Space S]
  [Qe Plane S] [Qf (𝓡 2) ∞ S]
  (T : awe (M := S))
theorem s7s
    (g : RiemannianMetric 2 S) (p : T.decomposition.vertices) (s : Bool × Bool)
    (a : T.decomposition.aoB) (i : Fin (T.graphs a).count)
    {q : S} (hq : q ∈ interior (((T.caps p).face s).carrier ∪ (T.bands a i).faces.carrier)) :
    avo g T.refinement.coordinates T.refinement.basis q =
      afF g ((T.caps p).coordinates s)
        (T.refinement.mesh (.inl (p, s))) q +
      ∑ j : Fin (T.bands a i).faces.interface.count × Bool,
        afF g ((T.bands a i).faces.adI j)
          (T.refinement.mesh (.inr (.inl ⟨⟨a, i⟩, j⟩))) q := by
  rw [T.cYO]
  have h := fFN g T.refinement.mesh
    T.a7z T.refinement.face (T.refinement.dyk T.dyl)
    T.refinement.aCZ T.refinement.bmb
    (fun _ : Unit => (.inl (p, s) : T.Parent))
    (fun j : Fin (T.bands a i).faces.interface.count × Bool =>
      (.inr (.inl ⟨⟨a, i⟩, j⟩) : T.Parent))
    (fun _ _ _ => Subsingleton.elim _ _) (by intro j k h; simpa using h)
    (by intro j k h; cases h) (q := q) ?_
  · simp only [Fintype.sum_unique] at h
    change (∑ j, afF g (T.a7z j)
      (T.refinement.mesh j) q) =
      afF g ((T.caps p).coordinates s)
        (T.refinement.mesh (.inl (p, s))) q +
      ∑ j : Fin (T.bands a i).faces.interface.count × Bool,
        afF g ((T.bands a i).faces.adI j)
          (T.refinement.mesh (.inr (.inl ⟨⟨a, i⟩, j⟩))) q at h
    exact h
  · rw [T.fbm]
    rw [iUnion_const, (T.refinement.subdivision (.inl (p, s))).support]
    change q ∈ interior (((T.caps p).coordinates s ''
      convexHull ℝ (range (afS (T.caps p).iO))) ∪ _)
    rwa [← (T.caps p).aCZ s]
theorem n2I
    (g : RiemannianMetric 2 S) (p : T.decomposition.vertices) (s : Bool × Bool)
    (a : T.decomposition.aoB) (i : Fin (T.graphs a).count)
    (right : Bool) {t u : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1)
    (q : Euler.ali T.refinement.coordinates T.refinement.basis)
    (hcap : (((T.caps p).face s).boundary 0).map t = q.1)
    (sW : ((T.bands a i).faces.ajE right).map u = q.1)
    (aLO : ((T.bands a i).faces.ajE right).map '' Icc (0 : ℝ) 1 ⊆
      (((T.caps p).face s).boundary 0).map '' Icc (0 : ℝ) 1) :
    avo g T.refinement.coordinates T.refinement.basis q.1 =
      2 * Real.pi := by
  have hint := (T.caps p).kQs (T.bands a i).faces s right ht hu
    (hcap.trans sW.symm) aLO ((T.kQt p s a i).mono_left interior_subset)
  rw [hcap] at hint
  rw [T.s7s g p s a i hint,
    T.jk2 g p s ht q hcap,
    T.kQu g a i q right hu sW]
  ring
omit [T2Space S] in
theorem s7t (a : T.decomposition.aoB) :
    (T.aRS a).ckK T.length ⊆
      ((T.bands a (T.graphs a).asn).faces.ajE false).map '' Ioo (0 : ℝ) 1 := by
  simpa only [Prod.eta, ContinuousLinearEquiv.symm_apply_apply,
    OpenPartialHomeomorph.symm_symm, (T.graphs a).ceY,
    (T.graphs a).aJ7, (T.chains a).first,
    afO.aNz.ckK,
    afO.ahk, Bool.false_eq_true, ite_false] using
    (T.bands a (T.graphs a).asn).jk3
      ((T.graphs a).aAR (T.graphs a).asn).le
omit [T2Space S] in
theorem s7u (a : T.decomposition.aoB) :
    (T.aRT a).ckK T.length ⊆
      ((T.bands a (T.graphs a).asR).faces.ajE true).map '' Ioo (0 : ℝ) 1 := by
  simpa only [Prod.eta, ContinuousLinearEquiv.symm_apply_apply,
    OpenPartialHomeomorph.symm_symm, (T.graphs a).b9r,
    (T.graphs a).aId, (T.chains a).last,
    afO.aNz.ckK,
    afO.ahk, ite_true] using
    (T.bands a (T.graphs a).asR).jk4
      ((T.graphs a).aAR (T.graphs a).asR).le
theorem s7v
    (g : RiemannianMetric 2 S) (a : T.decomposition.aoB)
    (q : Euler.ali T.refinement.coordinates T.refinement.basis)
    (hq : q.1 ∈ (T.aRS a).ckK T.length) :
    avo g T.refinement.coordinates T.refinement.basis q.1 =
      2 * Real.pi := by
  obtain ⟨t, ht, htq⟩ := (T.aRS a).fbn T.d4m hq
  obtain ⟨u, hu, huq⟩ := T.s7t a hq
  apply T.n2I g
    (T.decomposition.afi a.1.2 false) (T.aRS a).ab0
    a (T.graphs a).asn false ht hu q htq huq
  rw [(T.bands a (T.graphs a).asn).faces.aVu]
  simpa only [Bool.false_eq_true, ite_false, T.goX] using
    (T.aRS a).goY T.d4m
theorem s7w
    (g : RiemannianMetric 2 S) (a : T.decomposition.aoB)
    (q : Euler.ali T.refinement.coordinates T.refinement.basis)
    (hq : q.1 ∈ (T.aRT a).ckK T.length) :
    avo g T.refinement.coordinates T.refinement.basis q.1 =
      2 * Real.pi := by
  obtain ⟨t, ht, htq⟩ := (T.aRT a).fbn T.d4m hq
  obtain ⟨u, hu, huq⟩ := T.s7u a hq
  apply T.n2I g
    (T.decomposition.afi a.1.2 true) (T.aRT a).ab0
    a (T.graphs a).asR true ht hu q htq huq
  rw [(T.bands a (T.graphs a).asR).faces.aVu]
  simpa only [ite_true, T.hog] using
    (T.aRT a).goY T.d4m
end PoincareMT.Topology.Surface.awe
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface.awe
variable {S : Type*} [Qb S] [T2Space S]
  [Qe Plane S] [Qf (𝓡 2) ∞ S]
  (T : awe (M := S))
omit [T2Space S] in
theorem s8X
    (g : RiemannianMetric 2 S) (p : T.decomposition.aoB)
    (i : Fin (T.graphs p).count) (j : Fin (T.bands p i).faces.interface.count)
    {t : ℝ} (ht : t ∈ Ioo ((T.bands p i).faces.cut j.castSucc) ((T.bands p i).faces.cut j.succ))
    (q : Euler.ali T.refinement.coordinates T.refinement.basis)
    (hq : q.1 = ((T.graphs p).piece i).strip ((T.chains p).atz i)
      (t, (T.bands p i).faces.height t)) :
    (∑ a : Fin (T.bands p i).faces.interface.count × Bool,
      afF g ((T.bands p i).faces.adI a)
        (T.refinement.mesh (.inr (.inl ⟨⟨p, i⟩, a⟩))) q.1) = Real.pi := by
  let B := T.bands p i
  have hts : t ∈ Icc (0 : ℝ) 1 := by
    rw [← B.faces.dkT]
    exact mem_iUnion.mpr ⟨j, ht.1.le, ht.2.le⟩
  have hpoint : B.faces.coordinates (m8.symm (t, B.faces.height t)) = q.1 :=
    (B.bLe _).trans hq.symm
  have sW : q.1 ∈ B.faces.carrier := by
    rw [hq, B.c8o]
    exact mem_image_of_mem _ ⟨hts, (B.faces.height_pos hts).le, le_rfl⟩
  have n8 : ∃ a : Fin B.faces.interface.count × Bool, q.1 ∈ (B.faces.face a).carrier :=
    mem_iUnion.mp sW
  obtain ⟨a, ha⟩ := n8
  have aTk : ∃ (u : (T.refinement.mesh (.inr (.inl ⟨⟨p, i⟩, a⟩))).Triangle)
      (v : (T.refinement.mesh (.inr (.inl ⟨⟨p, i⟩, a⟩))).Vertex),
      v ∈ u.1 ∧ B.faces.adI a
        ((T.refinement.mesh (.inr (.inl ⟨⟨p, i⟩, a⟩))).position v) = q.1 :=
    T.fFO q (.inr (.inl ⟨⟨p, i⟩, a⟩)) (by
    change q.1 ∈ B.faces.adI a ''
      (T.refinement.mesh (.inr (.inl ⟨⟨p, i⟩, a⟩))).tobzA.support
    rw [(T.refinement.subdivision (.inr (.inl ⟨⟨p, i⟩, a⟩))).support]
    exact B.faces.aLP a ▸ ha)
  have heq (a : Fin B.faces.interface.count × Bool) :
      T.refinement.mesh (.inr (.inl ⟨⟨p, i⟩, a⟩)) =
        (vE.single (B.faces.aa5 a) (B.faces.aa5 a).ind).ac7
          (T.refinement.subdivision (.inr (.inl ⟨⟨p, i⟩, a⟩))).a9W :=
    (T.refinement.subdivision (.inr (.inl ⟨⟨p, i⟩, a⟩))).bxF
  have hc := bH0
    (chartAt Plane (T.chart p.1.1 : S)).symm ((T.graphs p).piece i).frame
    (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞))
    (contMDiffOn_chart (I := 𝓡 2) (n := ∞))
  exact B.faces.s8Y g hc.1 hc.2
    (fun a => T.refinement.mesh (.inr (.inl ⟨⟨p, i⟩, a⟩)))
    (fun a => (T.refinement.subdivision (.inr (.inl ⟨⟨p, i⟩, a⟩))).a9W)
    heq j hts ht q.1 hpoint ⟨a, aTk⟩
theorem s8Z
    (g : RiemannianMetric 2 S) (p : T.decomposition.aoB)
    (i : Fin (T.graphs p).count) (j : Fin (T.bands p i).faces.interface.count)
    {t : ℝ} (ht : t ∈ Ioo ((T.bands p i).faces.cut j.castSucc) ((T.bands p i).faces.cut j.succ))
    (q : Euler.ali T.refinement.coordinates T.refinement.basis)
    (hq : q.1 = ((T.graphs p).piece i).strip ((T.chains p).atz i)
      (t, (T.bands p i).faces.height t)) :
    (∑ u : (T.refined.mesh p.1.1).Triangle,
      afF g (chartAt Plane (T.chart p.1.1 : S)).symm
        (T.refinement.mesh (.inr (.inr ⟨p.1.1, u⟩))) q.1) = Real.pi := by
  let B := T.bands p i
  have hlocal := T.s80 p i j ht
  have hzero := B.s81 j ⟨ht.1.le, ht.2.le⟩
  have hmem : B.cGL t ∈ (T.refined.mesh p.1.1).tobzA.support := by
    apply (propext_iff.mp hlocal.eq_of_nhds).mpr
    change 0 ≤ B.aEr j (B.cGL t)
    rw [hzero]
  apply T.goW g p.1.1 q
    ((B.eoK t).trans hq.symm) hmem (B.aEr j)
    (B.gpb j) _ hzero hlocal
  obtain ⟨r, hr, he⟩ := B.hoJ j
  refine ⟨B.cyW j, ?_, r, hr, he⟩
  apply T.decomposition.gpc
    T.chart T.cut T.graphs T.chains T.bands T.caps T.region p i
  change B.cyW j ∈ B.cyX
  simp [afO.aE6.azF.cyX,
    List.mem_ofFn]
theorem s82
    (g : RiemannianMetric 2 S) (p : T.decomposition.aoB)
    (i : Fin (T.graphs p).count) (j : Fin (T.bands p i).faces.interface.count)
    {t : ℝ} (ht : t ∈ Ioo ((T.bands p i).faces.cut j.castSucc) ((T.bands p i).faces.cut j.succ))
    (q : Euler.ali T.refinement.coordinates T.refinement.basis)
    (hq : q.1 = ((T.graphs p).piece i).strip ((T.chains p).atz i)
      (t, (T.bands p i).faces.height t)) :
    avo g T.refinement.coordinates T.refinement.basis q.1 =
      2 * Real.pi := by
  let B := T.bands p i
  have hti : t ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · have h := B.faces.aof.monotone (Fin.zero_le j.castSucc)
      rw [B.faces.aJ7] at h
      exact h.trans_lt ht.1
    · have h := B.faces.aof.monotone (Fin.le_last j.succ)
      rw [B.faces.aId] at h
      exact ht.2.trans_le h
  have hint := mem_interior_iff_mem_nhds.mpr (T.n3y p i hti
    (B.faces.height_pos ⟨hti.1.le, hti.2.le⟩) le_rfl)
  rw [← hq] at hint
  rw [T.jlr g p i hint,
    T.s8X g p i j ht q hq,
    T.s8Z g p i j ht q hq]
  ring
set_option maxHeartbeats 800000 in
theorem s83
    (g : RiemannianMetric 2 S) (p : T.decomposition.aoB)
    (i : Fin (T.graphs p).count) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (q : Euler.ali T.refinement.coordinates T.refinement.basis)
    (hq : q.1 = ((T.graphs p).piece i).strip ((T.chains p).atz i)
      (t, (T.bands p i).faces.height t)) :
    avo g T.refinement.coordinates T.refinement.basis q.1 =
      2 * Real.pi := by
  rcases (T.bands p i).faces.s84 ht with
    ⟨j, hj⟩ | ⟨j, k, hjk, htj⟩
  · exact T.s82 g p i j hj q hq
  · apply T.s85 g p i j k hjk q
    rw [hq, htj, ← T.hoL p i j,
      (T.bands p i).eoK]
end PoincareMT.Topology.Surface.awe
end
end
section
open Set
open scoped ContDiff
namespace Real
theorem rQI
    {a r b c : ℝ} (har : a < r) (hrb : r < b) (hrc : r < c) :
    ∃ e : Qg ℝ ℝ,
      e.source = Ioo a b ∧ e.target = Ioo a c ∧
      Qi ℝ ∞ (e : ℝ → ℝ) e.source ∧
      Qi ℝ ∞ e.symm e.target ∧
      StrictMonoOn (e : ℝ → ℝ) e.source ∧
      EqOn (e : ℝ → ℝ) id (Ioc a r) ∧
      EqOn (e.symm : ℝ → ℝ) id (Ioc a r) := by
  let u := (r + min b c) / 2
  have hru : r < u := by
    have h := lt_min hrb hrc
    dsimp only [u]
    linarith
  have hub : u < b := by
    have h := min_le_left b c
    dsimp only [u]
    linarith
  have huc : u < c := by
    have h := min_le_right b c
    dsimp only [u]
    linarith
  let f : ℝ → ℝ := fun s => s - a + 1
  have hf : ContDiff ℝ ∞ f := (contDiff_id.sub contDiff_const).add contDiff_const
  have hdf (s : ℝ) : Qx f 1 s :=
    ((hasDerivAt_id s).sub_const a).add_const 1
  have hd : ∀ s ∈ Icc a u, 0 < deriv f s := by
    intro s _
    rw [(hdf s).deriv]
    norm_num
  have ha1 : a - 1 < a := by linarith
  have hu1 : u < u + 1 := by linarith
  have hfpos : 0 < f a := by simp [f]
  obtain ⟨eb, hbs, hbt, hb, hbi, hbeq, eZk, _, _, _⟩ :=
    npr ha1 har hru hu1 hub hf.contDiffOn hd hfpos
  obtain ⟨ec, hcs, hct, hc, hci, bK1, f1A, _, _, _⟩ :=
    npr ha1 har hru hu1 huc hf.contDiffOn hd hfpos
  have agh : eb.target = ec.target := hbt.trans hct.symm
  let e := eb.trans' ec.symm agh
  have kFc : Qi ℝ ∞ (eb : ℝ → ℝ) eb.source := by
    apply hb.mono
    rw [hbs]
    exact fun s hs => ⟨ha1.trans hs.1, hs.2⟩
  have lTE : Qi ℝ ∞ (ec : ℝ → ℝ) ec.source := by
    apply hc.mono
    rw [hcs]
    exact fun s hs => ⟨ha1.trans hs.1, hs.2⟩
  have he : Qi ℝ ∞ (e : ℝ → ℝ) e.source :=
    hci.comp kFc (fun _ hx => agh ▸ eb.map_source hx)
  have hei : Qi ℝ ∞ e.symm e.target :=
    hbi.comp lTE (fun _ hy => agh.symm ▸ ec.map_source hy)
  have hmono : StrictMonoOn (e : ℝ → ℝ) e.source := by
    intro x hx y hy hxy
    have hxb : x ∈ Ioo a b := hbs ▸ hx
    have hyb : y ∈ Ioo a b := hbs ▸ hy
    have hxyb := eZk ⟨hxb.1.le, hxb.2⟩ ⟨hyb.1.le, hyb.2⟩ hxy
    have hxt : eb x ∈ ec.target := agh ▸ eb.map_source hx
    have hyt : eb y ∈ ec.target := agh ▸ eb.map_source hy
    have hxc : ec.symm (eb x) ∈ Ioo a c := hcs ▸ ec.map_target hxt
    have hyc : ec.symm (eb y) ∈ Ioo a c := hcs ▸ ec.map_target hyt
    change ec.symm (eb x) < ec.symm (eb y)
    by_contra h
    have hle := f1A.monotoneOn ⟨hyc.1.le, hyc.2⟩ ⟨hxc.1.le, hxc.2⟩
      (le_of_not_gt h)
    rw [ec.right_inv hyt, ec.right_inv hxt] at hle
    exact (not_le_of_gt hxyb) hle
  refine ⟨e, hbs, hcs, he, hei, hmono, ?_, ?_⟩
  · intro s hs
    change ec.symm (eb s) = s
    rw [hbeq ⟨hs.1.le, hs.2⟩, ← bK1 ⟨hs.1.le, hs.2⟩]
    exact ec.left_inv (hcs.symm ▸ ⟨hs.1, hs.2.trans_lt hrc⟩)
  · intro s hs
    change eb.symm (ec s) = s
    rw [bK1 ⟨hs.1.le, hs.2⟩, ← hbeq ⟨hs.1.le, hs.2⟩]
    exact eb.left_inv (hbs.symm ▸ ⟨hs.1, hs.2.trans_lt hrb⟩)
end Real
end
section
open Set Filter
open scoped ContDiff Topology
namespace Real
theorem rQQ
    {f : ℝ → ℝ} {d a b c R : ℝ}
    (hd : 0 < d) (hda : d < a) (hab : a < b)
    (hbc : b < c) (hcR : c < R)
    (hf : Qi ℝ ∞ f (Ioo d R))
    (hfpos : ∀ r ∈ Ioo d R, 0 < f r)
    (hfderiv : ∀ r ∈ Icc a c, 0 < deriv f r) :
    ∃ (tau : Qg ℝ ℝ) (k : ℝ),
      tau.source = Ioo (-c) c ∧
      tau.target = Ioo (-(f c)) (f c) ∧
      Qi ℝ ∞ (tau : ℝ → ℝ) tau.source ∧
      Qi ℝ ∞ tau.symm tau.target ∧
      Qp (tau : ℝ → ℝ) (Icc (-c) c) ∧
      StrictMonoOn (tau : ℝ → ℝ) (Icc (-c) c) ∧
      (∀ r ∈ tau.source, 0 < deriv (tau : ℝ → ℝ) r) ∧
      tau 0 = 0 ∧ tau.symm 0 = 0 ∧
      EqOn (tau : ℝ → ℝ) f (Icc b c) ∧
      (∀ r ∈ Icc (-c) c, tau (-r) = -tau r) ∧
      tau '' Ioo 0 c = Ioo 0 (f c) ∧
      0 < tau a ∧
      (∀ r ∈ Icc (-a) a,
        0 < 1 + k * r ^ 2 ∧
        tau r = r / Real.sqrt (1 + k * r ^ 2)) ∧
      (∀ r ∈ Icc (-(tau a)) (tau a),
        0 < 1 - k * r ^ 2 ∧
        tau.symm r = r / Real.sqrt (1 - k * r ^ 2)) := by
  classical
  have ha : 0 < a := hd.trans hda
  have hb : 0 < b := ha.trans hab
  have hc : 0 < c := hb.trans hbc
  have hR : 0 < R := hc.trans hcR
  have hac : a < c := hab.trans hbc
  have hdc : d < c := hda.trans hac
  have hRa : -R ^ 2 < -c ^ 2 := by nlinarith
  have hlm : -c ^ 2 < -b ^ 2 := by nlinarith
  have hmu : -b ^ 2 < -a ^ 2 := by nlinarith
  have huU : -a ^ 2 < -d ^ 2 := by nlinarith
  have hu0 : -a ^ 2 < 0 := by nlinarith
  have hl0 : -c ^ 2 < 0 := by nlinarith
  let F : ℝ → ℝ := fun s => (f (sqrt (-s)) ^ 2)⁻¹
  have yT {s : ℝ} (hs : s ∈ Ioo (-R ^ 2) (-d ^ 2)) :
      sqrt (-s) ∈ Ioo d R := by
    refine ⟨(lt_sqrt hd.le).mpr (by linarith [hs.2]), ?_⟩
    exact (sqrt_lt' hR).mpr (by linarith [hs.1])
  have bbI : Qi ℝ ∞ F (Ioo (-R ^ 2) (-d ^ 2)) := by
    apply isOpen_Ioo.contDiffOn_iff.mpr
    intro s hs
    have hsn : -s ≠ 0 := by nlinarith [sq_nonneg d, hs.2]
    have hsmooth := (contDiffAt_id.neg.sqrt hsn :
      Qo ℝ ∞ (fun t : ℝ => sqrt (-t)) s)
    exact (((hf.contDiffAt (isOpen_Ioo.mem_nhds (yT hs))).comp s hsmooth).pow 2).inv
      (pow_ne_zero 2 (hfpos _ (yT hs)).ne')
  have bxg : ∀ s ∈ Icc (-c ^ 2) (-a ^ 2), 0 < deriv F s := by
    intro s hs
    have hsopen : s ∈ Ioo (-R ^ 2) (-d ^ 2) :=
      ⟨hRa.trans_le hs.1, hs.2.trans_lt huU⟩
    have hsr := yT hsopen
    have bLj : 0 < -s := by nlinarith [hs.2]
    have hrpos : 0 < sqrt (-s) := sqrt_pos.mpr bLj
    have adcz : sqrt (-s) ∈ Icc a c := by
      exact ⟨(le_sqrt ha.le bLj.le).mpr (by linarith [hs.2]),
        (sqrt_le_left hc.le).mpr (by linarith [hs.1])⟩
    have hroot := (hasDerivAt_id s).neg.sqrt bLj.ne'
    have hcomp := ((hf.contDiffAt (isOpen_Ioo.mem_nhds hsr)).differentiableAt
      (by simp)).hasDerivAt.comp s hroot
    have hinv := (hcomp.pow 2).inv (pow_ne_zero 2 (hfpos _ hsr).ne')
    have heq : deriv F s = deriv f (sqrt (-s)) /
        (sqrt (-s) * f (sqrt (-s)) ^ 3) := by
      rw [show deriv F s = _ from hinv.deriv]
      simp only [Function.comp_apply, Pi.neg_apply, id_eq, Pi.pow_apply,
        Nat.cast_ofNat, Nat.reduceSub, pow_one]
      field_simp [hrpos.ne', (hfpos _ hsr).ne']
    rw [heq]
    exact div_pos (hfderiv _ adcz) (mul_pos hrpos (pow_pos (hfpos _ hsr) 3))
  have adcA : 0 < F (-c ^ 2) := by
    dsimp only [F]
    rw [neg_neg, sqrt_sq hc.le]
    exact inv_pos.mpr (sq_pos_of_pos (hfpos c ⟨hdc, hcR⟩))
  let P := cxz F (-c ^ 2) (-b ^ 2) (-a ^ 2) 0
  have i58 : Qi ℝ ∞ P (Ioo (-R ^ 2) 0) :=
    kwX hmu huU bbI ⟨hRa, hl0⟩
  have hPpos {s : ℝ} (hs : s ∈ Ico (-c ^ 2) 0) : 0 < P s :=
    rQO hRa hmu huU hl0 bbI bxg adcA hs
  have cQ9 {s : ℝ} (hs : s ∈ Ico (-c ^ 2) 0) : 0 < deriv P s :=
    npu hRa hmu huU hl0 bbI bxg hs
  have aQg : EqOn P F (Icc (-c ^ 2) (-b ^ 2)) :=
    rQN hRa hmu huU bbI
  let k := P (-a ^ 2) - (a ^ 2)⁻¹
  let U : ℝ → ℝ := fun r => (sqrt (P (-r ^ 2)))⁻¹
  let T : ℝ → ℝ := fun r => if r = 0 then 0 else if 0 < r then U r else -U r
  have aGz : T 0 = 0 := by simp [T]
  have adx {r : ℝ} (hr : r ∈ Icc (-c) c) (hne : r ≠ 0) :
      -r ^ 2 ∈ Ico (-c ^ 2) 0 := by
    constructor
    · nlinarith [hr.1, hr.2]
    · nlinarith [sq_pos_of_ne_zero hne]
  have npz (r : ℝ) : T (-r) = -T r := by
    have hU : U (-r) = U r := by simp [U]
    rcases lt_trichotomy r 0 with hr | hr | hr
    · simp [T, hr.ne, not_lt.mpr hr.le, neg_pos.mpr hr, hU]
    · simp [hr, T]
    · simp [T, hr.ne', not_lt.mpr (neg_nonpos.mpr hr.le), hr, hU]
  have hcenter (r : ℝ) (hr : r ∈ Icc (-a) a) :
      0 < 1 + k * r ^ 2 ∧ T r = r / sqrt (1 + k * r ^ 2) := by
    by_cases hzero : r = 0
    · simp [hzero, aGz]
    · have hrc : r ∈ Icc (-c) c := ⟨by linarith [hr.1], hr.2.trans hac.le⟩
      have hrt := adx hrc hzero
      have j4 : -r ^ 2 ∈ Ico (-a ^ 2) 0 :=
        ⟨by nlinarith [hr.1, hr.2], hrt.2⟩
      have hu := rQM hRa hlm hmu huU hu0 bbI j4
      have hval : P (-r ^ 2) = k + (r ^ 2)⁻¹ := by
        change P (-r ^ 2) = P (-a ^ 2) + (0 - -r ^ 2)⁻¹ - (0 - -a ^ 2)⁻¹ at hu
        simp only [zero_sub, neg_neg] at hu
        dsimp only [k]
        rw [hu]
        ring
      have hfac : 1 + k * r ^ 2 = r ^ 2 * P (-r ^ 2) := by
        rw [hval]
        field_simp
        ring
      have hpos : 0 < 1 + k * r ^ 2 := by
        rw [hfac]
        exact mul_pos (sq_pos_of_ne_zero hzero) (hPpos hrt)
      refine ⟨hpos, ?_⟩
      rw [hfac, sqrt_mul (sq_nonneg r), sqrt_sq_eq_abs]
      rcases lt_or_gt_of_ne hzero with fl8 | hrpos
      · simp only [T, if_neg hzero, if_neg (not_lt.mpr fl8.le), U, abs_of_neg fl8]
        field_simp
      · simp only [T, if_neg hzero, if_pos hrpos, U, abs_of_pos hrpos]
        field_simp
  have rQR (r : ℝ) (hr : r ∈ Icc (-c) c) (hne : r ≠ 0) :
      Qo ℝ ∞ U r ∧
      Qx U (r * deriv P (-r ^ 2) /
        (P (-r ^ 2) * sqrt (P (-r ^ 2)))) r := by
    have hrt := adx hr hne
    have hps : Qo ℝ ∞ P (-r ^ 2) :=
      i58.contDiffAt (isOpen_Ioo.mem_nhds ⟨hRa.trans_le hrt.1, hrt.2⟩)
    have hpp := hPpos hrt
    have hbase : Qo ℝ ∞ (fun t : ℝ => P (-t ^ 2)) r :=
      hps.comp (g := P) (f := fun t : ℝ => -t ^ 2) r (contDiffAt_id.pow 2).neg
    refine ⟨(hbase.sqrt hpp.ne').inv (sqrt_pos.mpr hpp).ne', ?_⟩
    have hdp : Qx P (deriv P (-r ^ 2)) (-r ^ 2) :=
      (hps.differentiableAt (by simp)).hasDerivAt
    have hcomp : Qx (fun t : ℝ => P (-t ^ 2))
        (deriv P (-r ^ 2) * (-(2 * r))) r := by
      convert! hdp.comp r ((hasDerivAt_id r).pow 2).neg using 1
      simp
    have hder := hcomp.sqrt hpp.ne'
    have hinv := hder.inv (sqrt_pos.mpr hpp).ne'
    convert! hinv using 1
    rw [sq_sqrt hpp.le]
    field_simp
  have czE (r : ℝ) (hr : r ∈ Icc (-c) c) : Qo ℝ ∞ T r := by
    by_cases hzero : r = 0
    · subst r
      have zF : Qo ℝ ∞ (fun t : ℝ => t / sqrt (1 + k * t ^ 2)) 0 :=
        contDiffAt_id.div ((contDiffAt_const.add (contDiffAt_const.mul
          (contDiffAt_id.pow 2))).sqrt (by norm_num)) (by norm_num)
      apply zF.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr ha) ha] with s hs
      exact (hcenter s ⟨hs.1.le, hs.2.le⟩).2
    · have hu := (rQR r hr hzero).1
      rcases lt_or_gt_of_ne hzero with hn | hp
      · apply hu.neg.congr_of_eventuallyEq
        filter_upwards [Iio_mem_nhds hn] with s hs
        change s < 0 at hs
        simp only [T, if_neg hs.ne, if_neg (not_lt.mpr hs.le)]
      · apply hu.congr_of_eventuallyEq
        filter_upwards [Ioi_mem_nhds hp] with s hs
        change 0 < s at hs
        simp only [T, if_neg hs.ne', if_pos hs]
  have fFj (r : ℝ) (hr : r ∈ Icc (-c) c) : 0 < deriv T r := by
    by_cases hzero : r = 0
    · subst r
      have zF : Qx (fun t : ℝ => t / sqrt (1 + k * t ^ 2)) 1 0 := by
        convert! (hasDerivAt_id (0 : ℝ)).div
          (((hasDerivAt_const 0 (1 : ℝ)).add
            (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul k)).sqrt (by norm_num))
          (by norm_num) using 1
        norm_num
      have heq : T =ᶠ[𝓝 (0 : ℝ)] fun t => t / sqrt (1 + k * t ^ 2) := by
        filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr ha) ha] with s hs
        exact (hcenter s ⟨hs.1.le, hs.2.le⟩).2
      rw [(zF.congr_of_eventuallyEq heq).deriv]
      norm_num
    · have hu := (rQR r hr hzero).2
      have hp := hPpos (adx hr hzero)
      have hdP := cQ9 (adx hr hzero)
      rcases lt_or_gt_of_ne hzero with hn | hpos
      · have heq : T =ᶠ[𝓝 r] fun t => -U t := by
          filter_upwards [Iio_mem_nhds hn] with s hs
          change s < 0 at hs
          simp only [T, if_neg hs.ne, if_neg (not_lt.mpr hs.le)]
        rw [(hu.neg.congr_of_eventuallyEq heq).deriv]
        exact neg_pos.mpr (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hn hdP)
          (mul_pos hp (sqrt_pos.mpr hp)))
      · have heq : T =ᶠ[𝓝 r] U := by
          filter_upwards [Ioi_mem_nhds hpos] with s hs
          change 0 < s at hs
          simp only [T, if_neg hs.ne', if_pos hs]
        rw [(hu.congr_of_eventuallyEq heq).deriv]
        exact div_pos (mul_pos hpos hdP) (mul_pos hp (sqrt_pos.mpr hp))
  have dyK : Qp T (Icc (-c) c) :=
    fun r hr => (czE r hr).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn T (Icc (-c) c) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) dyK
      (fun r hr => fFj r (interior_subset hr))
  have hmatch : EqOn T f (Icc b c) := by
    intro r hr
    have hrpos : 0 < r := hb.trans_le hr.1
    have harg : -r ^ 2 ∈ Icc (-c ^ 2) (-b ^ 2) := by
      constructor <;> nlinarith [hr.1, hr.2]
    rw [show T r = U r by simp only [T, if_neg hrpos.ne', if_pos hrpos]]
    dsimp only [U]
    rw [aQg harg]
    dsimp only [F]
    rw [neg_neg, sqrt_sq hrpos.le, sqrt_inv, sqrt_sq (hfpos r ⟨hda.trans (hab.trans_le hr.1),
      hr.2.trans_lt hcR⟩).le, inv_inv]
  have hTc : T c = f c := hmatch ⟨hbc.le, le_rfl⟩
  have hTnc : T (-c) = -(f c) := (npz c).trans (congrArg Neg.neg hTc)
  have himage : T '' Ioo (-c) c = Ioo (-(f c)) (f c) := by
    simpa only [hTc, hTnc] using
      dyK.image_Ioo_of_strictMonoOn (by linarith : -c ≤ c) hmono
  have kF : T '' Ioo 0 c = Ioo 0 (f c) := by
    simpa only [aGz, hTc] using
      (dyK.mono (show Icc 0 c ⊆ Icc (-c) c from fun r hr =>
        ⟨by linarith [hr.1], hr.2⟩)).image_Ioo_of_strictMonoOn hc.le
        (hmono.mono (fun r hr => ⟨by linarith [hr.1], hr.2⟩))
  have diK : StrictMonoOn T (Ioo (-c) c) := hmono.mono Ioo_subset_Icc_self
  have hstrict : StrictMono ((Ioo (-c) c).domRestrict T) :=
    fun x y hxy => diK x.property y.property hxy
  have hrange : range ((Ioo (-c) c).domRestrict T) = Ioo (-(f c)) (f c) := by
    rw [range_domRestrict, himage]
  have hemb := hstrict.isEmbedding_of_ordConnected (by rw [hrange]; infer_instance)
  have hopen : Topology.IsOpenEmbedding ((Ioo (-c) c).domRestrict T) :=
    ⟨hemb, by rw [hrange]; exact isOpen_Ioo⟩
  let pe := Set.InjOn.toPartialEquiv T (Ioo (-c) c) diK.injOn
  let tau := OpenPartialHomeomorph.ofContinuousOpenRestrict pe
    (dyK.mono Ioo_subset_Icc_self) hopen.isOpenMap isOpen_Ioo
  have hsource : tau.source = Ioo (-c) c := rfl
  have htarget : tau.target = Ioo (-(f c)) (f c) := himage
  have kB (r : ℝ) : tau r = T r := rfl
  have adcC : Qi ℝ ∞ (tau : ℝ → ℝ) tau.source :=
    fun r hr => (czE r ⟨hr.1.le, hr.2.le⟩).contDiffWithinAt
  have hiSm : Qi ℝ ∞ tau.symm tau.target := by
    intro y hy
    have hx := tau.map_target hy
    have hsm := czE (tau.symm y) ⟨hx.1.le, hx.2.le⟩
    exact (tau.contDiffAt_symm_deriv
      (fFj (tau.symm y) ⟨hx.1.le, hx.2.le⟩).ne' hy
      (hsm.differentiableAt (by simp)).hasDerivAt hsm).contDiffWithinAt
  have cZu : (0 : ℝ) ∈ tau.source := ⟨by linarith, hc⟩
  have adcE : tau.symm 0 = 0 := by
    simpa only [kB, aGz] using tau.left_inv cZu
  have afCh : a ∈ tau.source := ⟨by linarith, hac⟩
  have adcF : 0 < tau a := by
    change 0 < T a
    rw [← aGz]
    exact hmono ⟨by linarith, hc.le⟩ ⟨by linarith, hac.le⟩ ha
  refine ⟨tau, k, hsource, htarget, adcC, hiSm, dyK, hmono,
    (fun r hr => fFj r ⟨hr.1.le, hr.2.le⟩), aGz, adcE,
    hmatch, (fun r _ => npz r), kF, adcF, hcenter, ?_⟩
  intro y hy
  have afCi : tau a < f c := by
    rw [kB, ← hTc]
    exact hmono ⟨by linarith, hac.le⟩ ⟨by linarith, le_rfl⟩ hac
  have fTI : y ∈ tau.target := by
    rw [htarget]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  let x := tau.symm y
  have c2x : x ∈ tau.source := tau.map_target fTI
  have hxy : tau x = y := tau.right_inv fTI
  have adcG : x ∈ Icc (-a) a := by
    constructor
    · by_contra hn
      have hlt := hmono ⟨c2x.1.le, c2x.2.le⟩
        (show -a ∈ Icc (-c) c from ⟨by linarith, by linarith⟩) (lt_of_not_ge hn)
      rw [← kB x, hxy, npz a, ← kB a] at hlt
      exact (not_lt_of_ge hy.1) hlt
    · by_contra hn
      have hlt := hmono (show a ∈ Icc (-c) c from ⟨by linarith, hac.le⟩)
        ⟨c2x.1.le, c2x.2.le⟩ (lt_of_not_ge hn)
      rw [← kB a, ← kB x, hxy] at hlt
      exact (not_lt_of_ge hy.2) hlt
  obtain ⟨hxpos, adcH⟩ := hcenter x adcG
  have rQS : y = x / sqrt (1 + k * x ^ 2) := hxy.symm.trans adcH
  have gk3 : 0 < sqrt (1 + k * x ^ 2) := sqrt_pos.mpr hxpos
  have afCj := sq_sqrt hxpos.le
  have hinv : 1 - k * y ^ 2 = (1 + k * x ^ 2)⁻¹ := by
    rw [rQS]
    field_simp
    nlinarith
  refine ⟨hinv ▸ inv_pos.mpr hxpos, ?_⟩
  change x = y / sqrt (1 - k * y ^ 2)
  rw [hinv, sqrt_inv, rQS]
  rw [div_inv_eq_mul, div_mul_cancel₀ _ gk3.ne']
end Real
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M25
open abJ
theorem ac72
    {M : Type u} [Qb M]
    [Qe (Qa ℝ (Fin 3)) M]
    [Qf (𝓡 3) ∞ M] [T2Space M]
    (W : TopologicalSpace.Opens M) (hWclosed : IsClosed (W : Set M))
    {eta : ℝ} (jh : 0 < eta)
    (e : Fin 3 → Qg e8 M)
    (hsource : ∀ i : Fin 3,
      (e i).source = univ ×ˢ Ioo (-eta) (1 + eta))
    (hsmooth : ∀ i : Fin 3,
      Qc ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (e i) (e i).source ∧
      Qc (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (e i).symm (e i).target)
    (fq : ∀ i : Fin 3,
      range (fun q : aZ => e i (q, 1)) =
        range (fun q : aZ => e (i + 1) (q, 0)))
    (hinter : ∀ i : Fin 3,
      (e i '' (univ ×ˢ Icc (0 : ℝ) 1)) ∩
          (e (i + 1) '' (univ ×ˢ Icc (0 : ℝ) 1)) =
        range (fun q : aZ => e (i + 1) (q, 0)))
    (hcover : (⋃ i : Fin 3, e i '' (univ ×ˢ Icc (0 : ℝ) 1)) = (W : Set M)) :
    ∃ projection : W → auS,
      Qv projection ∧ Function.Surjective projection ∧
      Qj (𝓡 3) (𝓡 1) ∞ projection ∧
      (∀ b : auS, ∃ V : Set auS, IsOpen V ∧ b ∈ V ∧
        ∃ T : Qg W (aZ × auS),
          T.source = projection ⁻¹' V ∧ T.target = univ ×ˢ V ∧
          Qc (𝓡 3) ((𝓡 2).prod (𝓡 1)) ∞ T T.source ∧
          Qc ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ T.symm T.target ∧
          ∀ x ∈ T.source, (T x).2 = projection x) ∧
      (∀ i : Fin 3,
        (Subtype.val : W → M) ''
            (projection ⁻¹' {b3X 3 (i.val : ℝ)}) =
          range (fun q : aZ => e i (q, 0))) := by
  classical
  let : Qn aZ := by
    apply isConnected_iff_connectedSpace.mp
    exact isConnected_sphere
      (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
  let C : Set e8 := univ ×ˢ Icc (0 : ℝ) 1
  have hCs (i : Fin 3) : C ⊆ (e i).source := by
    intro z hz
    rw [hsource i]
    exact ⟨mem_univ _, by constructor <;> linarith only [hz.2.1, hz.2.2, jh]⟩
  have hzero (q : aZ) : (q, (0 : ℝ)) ∈ C := by simp [C]
  have hone (q : aZ) : (q, (1 : ℝ)) ∈ C := by simp [C]
  have aqP (i : Fin 3) : e i '' C ⊆ (W : Set M) := by
    intro x hx
    rw [← hcover]
    exact mem_iUnion.mpr ⟨i, hx⟩
  let q0 : aZ := Classical.choice inferInstance
  have htarget (i : Fin 3) : (e i).target ⊆ (W : Set M) := by
    have hs : IsConnected (e i).source := by
      rw [hsource i]
      exact isConnected_univ.prod (isConnected_Ioo (by linarith only [jh]))
    have ht : IsConnected (e i).target := by
      rw [← (e i).image_source_eq_target]
      exact hs.image (e i) (e i).continuousOn
    apply ht.isPreconnected.subset_isClopen ⟨hWclosed, W.isOpen⟩
    exact ⟨e i (q0, 0), (e i).map_source (hCs i (hzero q0)),
      aqP i ⟨(q0, 0), hzero q0, rfl⟩⟩
  let bxy : Nonempty W := ⟨⟨e 0 (q0, 0), aqP 0 ⟨(q0, 0), hzero q0, rfl⟩⟩⟩
  let r : Fin 3 → Qg e8 W :=
    fun i => ((e i).symm.subtypeRestr bxy).symm
  have hrs (i : Fin 3) : (r i).source = (e i).source := by
    change ((e i).symm.subtypeRestr bxy).target = (e i).source
    rw [OpenPartialHomeomorph.subtypeRestr_def, OpenPartialHomeomorph.trans_target,
      W.openPartialHomeomorphSubtypeCoe_target]
    exact inter_eq_left.mpr (fun z hz => htarget i ((e i).map_source hz))
  have hrt (i : Fin 3) : (r i).target = (Subtype.val : W → M) ⁻¹' (e i).target :=
    (e i).symm.subtypeRestr_source bxy
  have hval (i : Fin 3) (z : e8) (hz : z ∈ (r i).source) :
      (r i z).val = e i z := (e i).symm.subtypeRestr_symm_apply bxy hz
  have cKl (i : Fin 3) : (r i).source = univ ×ˢ Ioo (-eta) (1 + eta) :=
    (hrs i).trans (hsource i)
  have ie9 (i : Fin 3) :
      Qc ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (r i) (r i).source ∧
      Qc (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (r i).symm (r i).target := by
    constructor
    · have hcomp : Qc ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
          (Subtype.val ∘ r i) (r i).source :=
        ((hsmooth i).1.mono (fun _ hz => hrs i ▸ hz)).congr (hval i)
      intro z hz
      exact (ContMDiffWithinAt.subtypeVal_comp_iff W (r i) (r i).source z).mp (hcomp z hz)
    · change ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun x : W => (e i).symm x.val) (r i).target
      exact (hsmooth i).2.comp contMDiff_subtype_val.contMDiffOn
        (fun x hx => hrt i ▸ hx)
  have hclosed (i : Fin 3) :
      (Subtype.val : W → M) '' (r i '' C) = e i '' C := by
    rw [image_image]
    exact image_congr (fun z hz => hval i z ((hrs i).symm ▸ hCs i hz))
  have jG (i : Fin 3) :
      (Subtype.val : W → M) '' range (fun q : aZ => r i (q, 0)) =
        range (fun q : aZ => e i (q, 0)) := by
    rw [← range_comp]
    exact congrArg Set.range (funext fun q => hval i (q, 0)
      ((hrs i).symm ▸ hCs i (hzero q)))
  have j4 (i : Fin 3) :
      (Subtype.val : W → M) '' range (fun q : aZ => r i (q, 1)) =
        range (fun q : aZ => e i (q, 1)) := by
    rw [← range_comp]
    exact congrArg Set.range (funext fun q => hval i (q, 1)
      ((hrs i).symm ▸ hCs i (hone q)))
  have adbK (i : Fin 3) :
      range (fun q : aZ => r i (q, 1)) =
        range (fun q : aZ => r (i + 1) (q, 0)) := by
    apply Set.image_injective.mpr Subtype.val_injective
    rw [j4 i, jG (i + 1), fq i]
  have adbL (i : Fin 3) :
      (r i '' (univ ×ˢ Icc (0 : ℝ) 1)) ∩
          (r (i + 1) '' (univ ×ˢ Icc (0 : ℝ) 1)) =
        range (fun q : aZ => r (i + 1) (q, 0)) := by
    apply Set.image_injective.mpr Subtype.val_injective
    rw [image_inter Subtype.val_injective, hclosed i, hclosed (i + 1),
      hinter i, jG (i + 1)]
  have cpn : (⋃ i : Fin 3, r i '' (univ ×ˢ Icc (0 : ℝ) 1)) = univ := by
    apply eq_univ_of_forall
    intro x
    have hx : x.val ∈ ⋃ i : Fin 3, e i '' (univ ×ˢ Icc (0 : ℝ) 1) :=
      hcover.symm ▸ x.property
    obtain ⟨i, z, hz, hzx⟩ := mem_iUnion.mp hx
    refine mem_iUnion.mpr ⟨i, z, hz, ?_⟩
    apply Subtype.ext
    exact (hval i z ((hrs i).symm ▸ hCs i hz)).trans hzx
  obtain ⟨p, hp, hsurj, hsm, abp, dZy⟩ :=
    rQy jh r cKl ie9
      adbK adbL cpn
  refine ⟨p, hp, hsurj, hsm, abp, ?_⟩
  intro i
  rw [dZy i]
  exact jG i
end PoincareMT.M25
end
section
open Set Filter
open scoped Topology ContDiff
namespace PoincareMT.M25.abJ.aY1
theorem add1
    {κ : aZ × ℝ → E3} {δ : ℝ} (S : aY1 κ δ)
    (hκ : bIR κ) (hδ : 0 ≤ δ)
    {c h tl tm tu b : ℝ} (hh : 0 < h) (hlo : δ < tl)
    (hlm : tl < tm) (hmu : tm < tu) (hhi : tu < 1) (hb : c + h * tu < b) :
    ∃ rho : Qg ℝ ℝ,
      rho.source = Ioo (c + h * tl) b ∧ rho.target = Ioi (S.radial tl) ∧
      Qi ℝ ∞ (rho : ℝ → ℝ) (Ioo (c + h * δ) b) ∧
      Qi ℝ ∞ rho.symm rho.target ∧
      EqOn (rho : ℝ → ℝ) (fun s => S.radial ((s - c) / h))
        (Icc (c + h * tl) (c + h * tm)) ∧
      StrictMonoOn (rho : ℝ → ℝ) (Ico (c + h * tl) b) ∧
      (∀ s ∈ Ico (c + h * tl) b, 0 < rho s) ∧
      (∀ s ∈ Ico (c + h * tl) b, 0 < deriv (rho : ℝ → ℝ) s) ∧
      Tendsto (rho : ℝ → ℝ) (𝓝[<] b) atTop := by
  let f : ℝ → ℝ := fun s => S.radial ((s - c) / h)
  have hLl : c + h * δ < c + h * tl := by nlinarith
  have eFj : c + h * tl < c + h * tm := by nlinarith
  have fzL : c + h * tm < c + h * tu := by nlinarith
  have huU : c + h * tu < c + h := by nlinarith
  have aiA (s : ℝ) (hs : s ∈ Ioo (c + h * δ) (c + h)) :
      (s - c) / h ∈ Ioo δ 1 := by
    constructor
    · apply (lt_div_iff₀ hh).mpr
      nlinarith [hs.1]
    · apply (div_lt_iff₀ hh).mpr
      nlinarith [hs.2]
  have hf : Qi ℝ ∞ f (Ioo (c + h * δ) (c + h)) :=
    (S.ggq hκ hδ).comp
      ((contDiff_id.sub contDiff_const).div_const h).contDiffOn aiA
  have hfderiv : ∀ s ∈ Icc (c + h * tl) (c + h * tu), 0 < deriv f s := by
    intro s hs
    have hs' : s ∈ Ioo (c + h * δ) (c + h) :=
      ⟨hLl.trans_le hs.1, hs.2.trans_lt huU⟩
    have ht := aiA s hs'
    have hrad := ((S.ggq hκ hδ).contDiffAt
      (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)
    have hderiv : Qx f (deriv S.radial ((s - c) / h) / h) s := by
      simpa only [f, Function.comp_def, id_eq, one_div, div_eq_mul_inv, one_mul] using!
        hrad.hasDerivAt.comp s (((hasDerivAt_id s).sub_const c).div_const h)
    rw [hderiv.deriv]
    exact div_pos (S.kw6 hκ hδ ht) hh
  have add3 : (c + h * tl - c) / h = tl := by
    field_simp [hh.ne']
    ring
  have axB : f (c + h * tl) = S.radial tl := by
    change S.radial ((c + h * tl - c) / h) = S.radial tl
    rw [add3]
  have hfpos : 0 < f (c + h * tl) := by
    rw [axB]
    exact S.bqT tl ⟨hlo.le, (hlm.trans hmu).trans hhi⟩
  obtain ⟨rho, hsource, htarget, yI, yQ, heq, hmono, hpos, hderiv, hlim⟩ :=
    Real.npr hLl eFj fzL huU hb hf hfderiv hfpos
  rw [axB] at htarget
  exact ⟨rho, hsource, htarget, yI, yQ, heq, hmono, hpos, hderiv, hlim⟩
end PoincareMT.M25.abJ.aY1
end
section
namespace PoincareMT.M25.abJ
theorem qnb : cgn :=
  adnR adjY
end PoincareMT.M25.abJ
end
section
noncomputable section
open Set Metric Filter Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
theorem zO7
    {s t : S2 → E3} (hs : Topology.IsEmbedding s) (ht : Topology.IsEmbedding t)
    (A B : Qg (S1 × Real) S2) (height : E3 → Real)
    {b ε : Real} (hε : 0 < ε)
    (hAs : univ ×ˢ Icc (b - ε) (b + ε) ⊆ A.source)
    (hBs : univ ×ˢ Icc (b - ε) (b + ε) ⊆ B.source)
    (hAh : ∀ q z, z ∈ Icc (b - ε) (b + ε) → height (s (A (q, z))) = z)
    (hBh : ∀ q z, z ∈ Icc (b - ε) (b + ε) → height (t (B (q, z))) = z)
    (lW : range (fun q : S1 => s (A (q, b))) =
      range (fun q : S1 => t (B (q, b))))
    {U : Set E3} (hU : IsOpen U)
    (efb : range (fun q : S1 => s (A (q, b))) ⊆ U)
    (acP : range s ∩ U = range t ∩ U) :
    ∃ δ : Real, 0 < δ ∧ δ < ε ∧
      ∀ z ∈ Icc (b - δ) (b + δ),
        range (fun q : S1 => s (A (q, z))) =
          range (fun q : S1 => t (B (q, z))) := by
  let V : Set (S1 × Real) := univ ×ˢ Ioo (b - ε) (b + ε)
  have hV : IsOpen V := isOpen_univ.prod isOpen_Ioo
  have hVA : V ⊆ A.source := fun x hx => hAs ⟨hx.1, hx.2.1.le, hx.2.2.le⟩
  have hVB : V ⊆ B.source := fun x hx => hBs ⟨hx.1, hx.2.1.le, hx.2.2.le⟩
  obtain ⟨Ua, hUa, heqa⟩ := hs.isInducing.isOpen_iff.mp
    (A.isOpen_image_of_subset_source hV hVA)
  obtain ⟨Ub, hUb, heqb⟩ := ht.isInducing.isOpen_iff.mp
    (B.isOpen_image_of_subset_source hV hVB)
  let W := U ∩ Ua ∩ Ub
  have hW : IsOpen W := (hU.inter hUa).inter hUb
  have hbase (q : S1) : (q, b) ∈ V := ⟨mem_univ _, by linarith, by linarith⟩
  have hWa (q : S1) : s (A (q, b)) ∈ W := by
    refine ⟨⟨efb (mem_range_self q), ?_⟩, ?_⟩
    · change A (q, b) ∈ s ⁻¹' Ua
      rw [heqa]
      exact mem_image_of_mem A (hbase q)
    · obtain ⟨q', hq'⟩ := lW ▸ mem_range_self q
      rw [← hq']
      change B (q', b) ∈ t ⁻¹' Ub
      rw [heqb]
      exact mem_image_of_mem B (hbase q')
  have hWb (q : S1) : t (B (q, b)) ∈ W := by
    obtain ⟨q', hq'⟩ := lW.symm ▸ mem_range_self q
    rw [← hq']
    exact hWa q'
  have iJ : ∀ᶠ z in 𝓝 b, ∀ q : S1,
      s (A (q, z)) ∈ W ∧ t (B (q, z)) ∈ W := by
    have hh := (isCompact_univ : Qm (univ : Set S1)).eventually_forall_of_forall_eventually
      (x₀ := b) (P := fun z q => s (A (q, z)) ∈ W ∧ t (B (q, z)) ∈ W) (by
        intro q _
        have hswap : Qr (Prod.swap : Real × S1 → S1 × Real) (b, q) :=
          continuous_swap.continuousAt
        have zPc : Qr (fun x : Real × S1 => A (x.2, x.1)) (b, q) :=
          (A.continuousAt (hVA (hbase q))).comp (f := Prod.swap) hswap
        have zPd : Qr (fun x : Real × S1 => B (x.2, x.1)) (b, q) :=
          (B.continuousAt (hVB (hbase q))).comp (f := Prod.swap) hswap
        have hca : Qr (fun x : Real × S1 => s (A (x.2, x.1))) (b, q) :=
          hs.continuous.continuousAt.comp zPc
        have hcb : Qr (fun x : Real × S1 => t (B (x.2, x.1))) (b, q) :=
          ht.continuous.continuousAt.comp zPd
        have ha : ∀ᶠ x : Real × S1 in 𝓝 (b, q), s (A (x.2, x.1)) ∈ W :=
          hca.preimage_mem_nhds (hW.mem_nhds (hWa q))
        have hb : ∀ᶠ x : Real × S1 in 𝓝 (b, q), t (B (x.2, x.1)) ∈ W :=
          hcb.preimage_mem_nhds (hW.mem_nhds (hWb q))
        exact ha.and hb)
    simpa only [mem_univ, forall_const] using hh
  obtain ⟨r, hr, aQe⟩ := Metric.mem_nhds_iff.mp iJ
  let δ := min r ε / 2
  have hδ : 0 < δ := half_pos (lt_min hr hε)
  have hδr : δ < r := by dsimp [δ]; linarith [min_le_left r ε]
  have hδε : δ < ε := by dsimp [δ]; linarith [min_le_right r ε]
  refine ⟨δ, hδ, hδε, ?_⟩
  intro z hz
  have hze : z ∈ Icc (b - ε) (b + ε) := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hzr : z ∈ ball b r := by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hz.1, hz.2]
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    have hw := (aQe hzr q).1
    obtain ⟨p, hp⟩ := (acP ▸ (show s (A (q, z)) ∈ range s ∩ U from
      ⟨mem_range_self _, hw.1.1⟩)).1
    have hpB : p ∈ B '' V := by
      rw [← heqb]
      change t p ∈ Ub
      rw [hp]
      exact hw.2
    obtain ⟨⟨q', z'⟩, hz', rfl⟩ := hpB
    have hez : z' = z := by
      have hh := congrArg height hp
      rwa [hBh q' z' ⟨hz'.2.1.le, hz'.2.2.le⟩, hAh q z hze] at hh
    subst z'
    exact ⟨q', hp⟩
  · rintro ⟨q, rfl⟩
    have hw := (aQe hzr q).2
    obtain ⟨p, hp⟩ := (acP.symm ▸ (show t (B (q, z)) ∈ range t ∩ U from
      ⟨mem_range_self _, hw.1.1⟩)).1
    have hpA : p ∈ A '' V := by
      rw [← heqa]
      change s p ∈ Ua
      rw [hp]
      exact hw.1.2
    obtain ⟨⟨q', z'⟩, hz', rfl⟩ := hpA
    have hez : z' = z := by
      have hh := congrArg height hp
      rwa [hAh q' z' ⟨hz'.2.1.le, hz'.2.2.le⟩, hBh q z hze] at hh
    subst z'
    exact ⟨q', hp⟩
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
open Set Metric Filter Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
local notation "Iprod" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
local notation "Itime" => ModelWithCorners.prod 𝓘(Real, Real) (𝓡 1)
theorem Saddle.af4.mu3
    {ι : Type*} [Finite ι] (T : ι → Qg (S1 × Real) S2)
    {c : Real} (hs : ∀ i q, (q, c) ∈ (T i).source)
    (hinj : Injective (fun z : ι × S1 => T z.1 (z.2, c))) :
    ∃ ε : Real, 0 < ε ∧
      (∀ i, univ ×ˢ Icc (c - ε) (c + ε) ⊆ (T i).source) ∧
      ∀ t ∈ Icc (c - ε) (c + ε), Injective (fun z : ι × S1 => T z.1 (z.2, t)) := by
  have hsource (i : ι) : ∀ᶠ t in 𝓝 c, ∀ q : S1, (q, t) ∈ (T i).source := by
    have hh := (isCompact_univ : Qm (univ : Set S1)).eventually_forall_of_forall_eventually
      (x₀ := c) (P := fun t q => (q, t) ∈ (T i).source) (by
        intro q _
        exact continuous_swap.continuousAt.preimage_mem_nhds
          ((T i).open_source.mem_nhds (hs i q)))
    simpa only [mem_univ, forall_const] using hh
  have hpair (i j : ι) : ∀ᶠ t in 𝓝 c, i ≠ j → ∀ q r : S1, T i (q, t) ≠ T j (r, t) := by
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall (fun _ hne => False.elim (hne hij))
    have hh := (isCompact_univ : Qm (univ : Set (S1 × S1))).eventually_forall_of_forall_eventually
      (x₀ := c) (P := fun t qr => T i (qr.1, t) ≠ T j (qr.2, t)) (by
        rintro ⟨q, r⟩ _
        have hi : Qr (fun z : Real × (S1 × S1) => T i (z.2.1, z.1)) (c, (q, r)) :=
          ((T i).continuousAt (hs i q)).comp
            (f := fun z : Real × (S1 × S1) => (z.2.1, z.1)) (by fun_prop)
        have hj : Qr (fun z : Real × (S1 × S1) => T j (z.2.2, z.1)) (c, (q, r)) :=
          ((T j).continuousAt (hs j r)).comp
            (f := fun z : Real × (S1 × S1) => (z.2.2, z.1)) (by fun_prop)
        apply (hi.ne_iff_eventually_ne hj).mp
        intro heq
        exact hij (congrArg Prod.fst (@hinj (i, q) (j, r) heq)))
    filter_upwards [hh] with t ht _ q r
    exact ht (q, r) (mem_univ _)
  have iJ : ∀ᶠ t in 𝓝 c,
      (∀ i q, (q, t) ∈ (T i).source) ∧
      (∀ i j, i ≠ j → ∀ q r : S1, T i (q, t) ≠ T j (r, t)) :=
    (eventually_all.mpr hsource).and
      (eventually_all.mpr (fun i => eventually_all.mpr (hpair i)))
  obtain ⟨δ, hδ, bxD⟩ := Metric.mem_nhds_iff.mp iJ
  have cQ {t : Real} (ht : t ∈ Icc (c - δ / 2) (c + δ / 2)) : t ∈ ball c δ := by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  refine ⟨δ / 2, half_pos hδ, ?_, ?_⟩
  · rintro i ⟨q, t⟩ ⟨_, ht⟩
    exact (bxD (cQ ht)).1 i q
  · intro t ht
    rintro ⟨i, q⟩ ⟨j, r⟩ heq
    have h := bxD (cQ ht)
    have hij : i = j := by
      by_contra hne
      exact h.2 i j hne q r heq
    subst j
    exact Prod.ext rfl (congrArg Prod.fst ((T i).injOn (h.1 i q) (h.1 i r) heq))
open adw.axt
theorem Saddle.af4.mu4
    {ι : Type*} [Finite ι] {v : E3} (hv : ‖v‖ = 1) {g : S2 → E3}
    (hg : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g)
    (T : ι → Qg (S1 × Real) S2)
    (hT : ∀ i, Qc Iprod (𝓡 2) ∞ (T i) (T i).source)
    (hTi : ∀ i, Qc (𝓡 2) Iprod ∞ (T i).symm (T i).target)
    (c : Real)
    (aar : ∀ i, ∃ ε : Real, 0 < ε ∧
      univ ×ˢ Icc (c - ε) (c + ε) ⊆ (T i).source ∧
      ∀ q t, t ∈ Icc (c - ε) (c + ε) → inner Real v (g (T i (q, t))) = t)
    (hinj : Injective (fun z : ι × S1 => T z.1 (z.2, c))) :
    ∃ r : Real, 0 < r ∧ ∃ γ : ι → Real × S1 → (Real ∙ v)ᗮ,
      (∀ i, Qj Itime 𝓘(Real, (Real ∙ v)ᗮ) ∞ (γ i)) ∧
      (∀ i t, t ∈ Icc (-r) r → ∀ q,
        γ i (t, q) = (Real ∙ v)ᗮ.orthogonalProjectionOnto (g (T i (q, c + t)))) ∧
      (∀ i t, t ∈ Icc (-r) r → ∀ q, inner Real v (g (T i (q, c + t))) = c + t) ∧
      (∀ i t, _root_.Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(Real, (Real ∙ v)ᗮ) ∞
        (fun q : S1 => γ i (t, q))) ∧
      ∀ t, Injective (fun z : ι × S1 => γ z.1 (t, z.2)) := by
  have hs (i : ι) (q : S1) : (q, c) ∈ (T i).source := by
    obtain ⟨ε, hε, hsource, _⟩ := aar i
    exact hsource ⟨mem_univ _, by constructor <;> linarith⟩
  obtain ⟨η, hη, _, aox⟩ := Saddle.af4.mu3 T hs hinj
  have iJ (i : ι) : ∀ᶠ t in 𝓝 c, ∀ q,
      (q, t) ∈ (T i).source ∧ inner Real v (g (T i (q, t))) = t := by
    obtain ⟨ε, hε, hsource, ju⟩ := aar i
    filter_upwards [Icc_mem_nhds (by linarith : c - ε < c) (by linarith : c < c + ε)]
      with t ht q
    exact ⟨hsource ⟨mem_univ _, ht⟩, ju q t ht⟩
  obtain ⟨δ, hδ, bxD⟩ := Metric.mem_nhds_iff.mp (eventually_all.mpr iJ)
  let s := min η (δ / 2)
  have agR : 0 < s := lt_min hη (half_pos hδ)
  have hsη : s ≤ η := min_le_left _ _
  have hsδ : s ≤ δ / 2 := min_le_right _ _
  have z4 {t : Real} (ht : t ∈ Icc (c - s) (c + s)) (i : ι) (q : S1) :
      (q, t) ∈ (T i).source ∧ inner Real v (g (T i (q, t))) = t := by
    apply bxD _ i q
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have zNu {t : Real} (ht : t ∈ Icc (c - s) (c + s)) :
      Injective (fun z : ι × S1 => T z.1 (z.2, t)) :=
    aox t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨κ, hκ, iI2, _, _, mu5⟩ := mu6
    (a := -s) (b := s) (w := s / 4) (by positivity) (by linarith)
  have zNv {t : Real} (ht : t ∈ Icc (-(s / 2)) (s / 2)) : κ t = t := by
    rcases mu5 t ⟨by linarith [ht.1], by linarith [ht.2]⟩ with hl | hr | heq
    · linarith [hl.1.2, ht.1]
    · linarith [hr.1.1, ht.2]
    · exact heq
  have dPc (t : Real) : c + κ t ∈ Icc (c - s) (c + s) := by
    constructor <;> linarith [(iI2 t).1, (iI2 t).2]
  let γ : ι → Real × S1 → (Real ∙ v)ᗮ := fun i z =>
    (Real ∙ v)ᗮ.orthogonalProjectionOnto (g (T i (z.2, c + κ z.1)))
  refine ⟨s / 2, half_pos agR, γ, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hmap : Qj Itime Iprod ∞ (fun z : Real × S1 => (z.2, c + κ z.1)) :=
      contMDiff_snd.prodMk (contMDiff_const.add (hκ.contMDiff.comp contMDiff_fst))
    have lC : Qj Itime (𝓡 2) ∞ (fun z : Real × S1 => T i (z.2, c + κ z.1)) := by
      intro z
      exact ((hT i).contMDiffAt ((T i).open_source.mem_nhds
        (z4 (dPc z.1) i z.2).1)).comp z (hmap z)
    exact (Real ∙ v)ᗮ.orthogonalProjectionOnto.contMDiff.comp (hg.contMDiff.comp lC)
  · intro i t ht q
    dsimp only [γ]
    rw [zNv ht]
  · intro i t ht q
    exact (z4 (by constructor <;> linarith [ht.1, ht.2]) i q).2
  · intro i t
    obtain ⟨agL, zNw, zNx⟩ := mu7 (T i) (hT i) (hTi i)
      (c + κ t) (fun q => (z4 (dPc t) i q).1)
    exact zNy hg hv _ agL zNw zNx
      (fun q => (z4 (dPc t) i q).2)
  · intro t z y heq
    apply zNu (dPc t)
    apply hg.isEmbedding.injective
    apply (Poincare.Geometry.Euclidean.aDg hv).symm.injective
    exact Prod.ext ((z4 (dPc t) z.1 z.2).2.trans
      (z4 (dPc t) y.1 y.2).2.symm) heq
namespace adw.axt
variable {v : E3} {g : S2 → E3} {B : Set Real} {C : Set S2}
theorem zNz
    (ends : axt v g B C)
    (hg : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g) (hv : ‖v‖ = 1) :
    ∃ r : Real, 0 < r ∧ ∃ γ : ends.aE1 → Real × S1 → (Real ∙ v)ᗮ,
      (∀ i, Qj Itime 𝓘(Real, (Real ∙ v)ᗮ) ∞ (γ i)) ∧
      (∀ i t, t ∈ Icc (-r) r → ∀ q,
        γ i (t, q) = (Real ∙ v)ᗮ.orthogonalProjectionOnto
          (g ((ends.lower i.1.1 i.1.2 i.2).chart (q, ends.adT + t)))) ∧
      (∀ (i : ends.aE1) t, t ∈ Icc (-r) r → ∀ q,
        inner Real v (g ((ends.lower i.1.1 i.1.2 i.2).chart (q, ends.adT + t))) =
          ends.adT + t) ∧
      (∀ i t, _root_.Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(Real, (Real ∙ v)ᗮ) ∞
        (fun q : S1 => γ i (t, q))) ∧
      ∀ t, Injective (fun z : ends.aE1 × S1 => γ z.1 (t, z.2)) := by
  exact Saddle.af4.mu4 hv hg
    (fun i : ends.aE1 => (ends.lower i.1.1 i.1.2 i.2).chart)
    (fun i => (ends.lower i.1.1 i.1.2 i.2).smooth)
    (fun i => (ends.lower i.1.1 i.1.2 i.2).bru) ends.adT
    (fun i => ends.qwR i.1.1 i.1.2 i.2)
    ends.gN2
theorem zNA
    (ends : axt v g B C)
    (hg : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g) (hv : ‖v‖ = 1) :
    ∃ r : Real, 0 < r ∧ ∃ γ : ends.aLu → Real × S1 → (Real ∙ v)ᗮ,
      (∀ i, Qj Itime 𝓘(Real, (Real ∙ v)ᗮ) ∞ (γ i)) ∧
      (∀ i t, t ∈ Icc (-r) r → ∀ q,
        γ i (t, q) = (Real ∙ v)ᗮ.orthogonalProjectionOnto
          (g ((ends.upper i.1.1 i.1.2 i.2).chart (q, ends.adM + t)))) ∧
      (∀ (i : ends.aLu) t, t ∈ Icc (-r) r → ∀ q,
        inner Real v (g ((ends.upper i.1.1 i.1.2 i.2).chart (q, ends.adM + t))) =
          ends.adM + t) ∧
      (∀ i t, _root_.Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(Real, (Real ∙ v)ᗮ) ∞
        (fun q : S1 => γ i (t, q))) ∧
      ∀ t, Injective (fun z : ends.aLu × S1 => γ z.1 (t, z.2)) := by
  exact Saddle.af4.mu4 hv hg
    (fun i : ends.aLu => (ends.upper i.1.1 i.1.2 i.2).chart)
    (fun i => (ends.upper i.1.1 i.1.2 i.2).smooth)
    (fun i => (ends.upper i.1.1 i.1.2 i.2).bru) ends.adM
    (fun i => ends.qwS i.1.1 i.1.2 i.2)
    ends.j7V
end adw.axt
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.Wall.Smoothing.Exterior.af4
open adw
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
local notation "IP" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
theorem zMG
    {v : E3} {g : S2 → E3} {P : Set Real}
    {D : adw v g P} {C : Set S2} {h : S2 → Real} {a b : Real}
    (A : aUX D C h a b) (haD : a ≤ D.center)
    {c : Real} (hDc : D.center < c) (hcb : c < b)
    (acP : ∀ p ∈ D.chart '' sphere (0 : E2) 1,
      h =ᶠ[𝓝 p] (fun q => inner Real v (g q))) :
    ∃ δ : Real, 0 < δ ∧
      ∃ T : Qg (S1 × Real) S2,
        T.source = univ ×ˢ Ioo (D.center - δ) (c + δ) ∧
        Qc IP (𝓡 2) ∞ T T.source ∧
        Qc (𝓡 2) IP ∞ T.symm T.target ∧
        (∀ z, T z = A.chart z) ∧
        (∀ q t, t ∈ Ioo (D.center - δ) (c + δ) →
          inner Real v (g (T (q, t))) = t) ∧
        range (fun q : S1 => T (q, D.center)) = D.chart '' sphere (0 : E2) 1 := by
  have iJ : ∀ᶠ t in 𝓝 D.center, ∀ q : S1,
      inner Real v (g (A.chart (q, t))) = t := by
    have hh := (isCompact_univ : Qm (univ : Set S1)).eventually_forall_of_forall_eventually
      (x₀ := D.center) (P := fun t q => inner Real v (g (A.chart (q, t))) = t) (by
        intro q _
        have hqs := A.muT haD q ⟨le_rfl, hDc.le.trans hcb.le⟩
        have cy0 : A.chart (q, D.center) ∈ D.chart '' sphere (0 : E2) 1 :=
          A.boundary ▸ mem_range_self q
        have lC : Qr (fun z : Real × S1 => A.chart (z.2, z.1))
            (D.center, q) :=
          (A.chart.continuousAt hqs).comp (f := Prod.swap) continuous_swap.continuousAt
        have hsource : ∀ᶠ z : Real × S1 in 𝓝 (D.center, q),
            (z.2, z.1) ∈ A.chart.source :=
          continuous_swap.continuousAt.eventually (A.chart.open_source.mem_nhds hqs)
        filter_upwards [lC.eventually (acP _ cy0), hsource] with z hz hzs
        exact hz.symm.trans (A.height z.2 z.1 (A.source ▸ hzs).2))
    simpa only [mem_univ, forall_const] using hh
  obtain ⟨η, hη, zMH⟩ := Metric.mem_nhds_iff.mp iJ
  let δ := min (η / 2) (min (A.delta / 2) ((b - c) / 2))
  have hδ : 0 < δ := lt_min (half_pos hη)
    (lt_min (half_pos A.avI) (half_pos (sub_pos.mpr hcb)))
  have hδη : δ < η := (min_le_left _ _).trans_lt (by linarith)
  have hδA : δ < A.delta :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith [A.avI])
  have hδb : δ < b - c :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  let W : Set (S1 × Real) := univ ×ˢ Ioo (D.center - δ) (c + δ)
  have hW : IsOpen W := isOpen_univ.prod isOpen_Ioo
  have hWs : W ⊆ A.chart.source := by
    rintro ⟨q, t⟩ ⟨_, ht⟩
    rw [A.source]
    exact ⟨mem_univ _, by linarith [ht.1], by linarith [ht.2, A.avI]⟩
  let T := A.chart.restrOpen W hW
  refine ⟨δ, hδ, T, inter_eq_right.mpr hWs,
    A.smooth.mono inter_subset_left, A.bru.mono inter_subset_left,
    fun _ => rfl, ?_, A.boundary⟩
  intro q t ht
  change inner Real v (g (A.chart (q, t))) = t
  by_cases htc : t < D.center
  · apply zMH (show t ∈ ball D.center η from ?_) q
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith⟩
  · exact A.by4 q t ⟨le_of_not_gt htc, by linarith [ht.2]⟩
end Poincare.Manifold.kG.Saddle.Wall.Smoothing.Exterior.af4
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.ama
open ahp
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
local notation "IR2" => 𝓘(Real, Real × Real)
theorem zXc
    {f : S2 → E3} (M : ama f)
    {g : S2 → E3} (hg : g ∈ M.tree.leaves)
    (P : amr (M.v : E3) (fun p => M.D (f p)) g)
    (hP : P.aIS ((fun p => inner Real (M.v : E3) (M.D (f p))) ''
      {p | mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun q => inner Real (M.v : E3) (M.D (f q))) p = 0}))
    (adJ : P.a4M) {p : S2} (hp : p ∈ P.core)
    (hc : mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun q => inner Real (M.v : E3) (g q)) p = 0)
    (e : OpenPartialHomeomorph E2 S2) (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (zF : ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2)
    {ε : Real} (hε : 0 < ε) :
    let h := fun q => inner Real (M.v : E3) (g q)
    ∃ r : Real, 0 < r ∧ r < ε ∧ agC r ⊆ e.source ∧
      ∃ (a b : Fin 2 → Real) (w η : Real)
          (F : Fin 2 → OpenPartialHomeomorph (Real × Real) S2),
        0 < w ∧ 0 < η ∧ η < w ∧ η < ε ∧ (∀ i, a i < b i) ∧
        (∀ i, (F i).source = Ioo (a i - w) (b i + w) ×ˢ Ioo (-w) w) ∧
        (∀ i, ContMDiffOn IR2 (𝓡 2) ∞ (F i) (F i).source) ∧
        (∀ i, ContMDiffOn (𝓡 2) IR2 ∞ (F i).symm (F i).target) ∧
        (∀ i z, z ∈ (F i).source → h (F i z) = h p + z.2) ∧
        (⋃ i, F i '' (Icc (a i) (b i) ×ˢ ({0} : Set Real))) =
          (h ⁻¹' {h p}) \ e '' aiU r ∧
        Pairwise (fun i j => Disjoint (F i).target (F j).target) ∧
        (∀ i, range (fun j : Fin 2 × Fin 2 => e (contact r j)) ∩
            (F i '' (Icc (a i) (b i) ×ˢ ({0} : Set Real))) =
          {F i (a i, 0), F i (b i, 0)}) ∧
        h ⁻¹' Icc (h p - η) (h p + η) ⊆ interior P.core ∧
        h ⁻¹' Icc (h p - η) (h p + η) ⊆
          e '' aiU r ∪ ⋃ i, (F i).target ∧
        ((∀ i j : Fin 2 × Fin 2,
          e (contact r i) ∈ connectedComponentIn ((h ⁻¹' {h p}) \ e '' aiU r)
            (e (contact r j)) ↔ i.1 = j.1) ∨
         (∀ i j : Fin 2 × Fin 2,
          e (contact r i) ∈ connectedComponentIn ((h ⁻¹' {h p}) \ e '' aiU r)
            (e (contact r j)) ↔ i.2 = j.2)) := by
  dsimp only
  let h := fun q => inner Real (M.v : E3) (g q)
  have bDG := M.tree.bhS hg
  have hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h :=
    (innerSL Real (M.v : E3)).contMDiff.comp bDG.contMDiff
  have hunique : ∀ q, h q = h p → mfderiv (𝓡 2) 𝓘(Real, Real) h q = 0 → q = p :=
    fun q hq hqc => M.zXd hg P hP adJ hp hc hq hqc
  have xO : connectedComponentIn (h ⁻¹' {h p}) p = h ⁻¹' {h p} :=
    M.zXe hg P hP adJ hp hc
  obtain ⟨r, hr, hrε, hrs, hpair⟩ := qqN bDG
    (mem_sphere_zero_iff_norm.mp M.v.property) p hunique e he0 hep he hei zF hε
  obtain ⟨a, b, w, F, hw, hab, hFs, hF, hFi, ju, hcover, hdisjoint, rP, _⟩ :=
    mpG hh hunique e he0 hep he hei zF hr hrs
  dsimp only at hcover hpair
  change _ = connectedComponentIn (h ⁻¹' {h p}) p \ _ at hcover
  rw [xO] at hcover
  change (∀ i j, _ ∈ connectedComponentIn (connectedComponentIn (h ⁻¹' {h p}) p \ _)
      _ ↔ _) ∨ (∀ i j, _ ∈ connectedComponentIn
        (connectedComponentIn (h ⁻¹' {h p}) p \ _) _ ↔ _) at hpair
  rw [xO] at hpair
  let U := (e '' aiU r ∪ ⋃ i, (F i).target) ∩ interior P.core
  have hU : IsOpen U := ((e.isOpen_image_of_subset_source (drY r)
    ((bJP r).trans hrs)).union
      (isOpen_iUnion fun i => (F i).open_target)).inter isOpen_interior
  have kHE : h ⁻¹' {h p} ⊆ U := by
    intro q hq
    refine ⟨?_, M.j8M hg P hP adJ hp hc hq⟩
    by_cases dWj : q ∈ e '' aiU r
    · exact Or.inl dWj
    · right
      obtain ⟨i, ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩⟩ := mem_iUnion.mp (hcover.superset ⟨hq, dWj⟩)
      have ht0 : t = 0 := ht
      subst t
      apply mem_iUnion_of_mem i
      apply (F i).map_source
      rw [hFs i]
      exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ⟨by linarith, hw⟩⟩
  obtain ⟨δ, hδ, sW⟩ :=
    Poincare.Topology.f2Q hh.continuous hU kHE
  let η := min δ (min w ε) / 2
  have hη : 0 < η := half_pos (lt_min hδ (lt_min hw hε))
  have hηδ : η ≤ δ := (half_le_self (le_min hδ.le (le_min hw.le hε.le))).trans (min_le_left _ _)
  have hηw : η < w := (half_lt_self (lt_min hδ (lt_min hw hε))).trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  have hηε : η < ε := (half_lt_self (lt_min hδ (lt_min hw hε))).trans_le
    ((min_le_right _ _).trans (min_le_right _ _))
  have cQ : h ⁻¹' Icc (h p - η) (h p + η) ⊆ U := by
    intro q hq
    apply sW
    exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
  exact ⟨r, hr, hrε, hrs, a, b, w, η, F, hw, hη, hηw, hηε, hab, hFs,
    hF, hFi, ju, hcover, hdisjoint, rP,
    fun q hq => (cQ hq).2, fun q hq => (cQ hq).1, hpair⟩
end Poincare.Manifold.kG.ama
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.adw.axt
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
private instance : Qn S1 :=
  isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by simp [← Module.finrank_eq_rank, E2]) (0 : E2) zero_le_one)
private theorem qAp
    {ι : Type*} [Finite ι] (f : ι → S1 → S2) (hf : ∀ i, Qv (f i))
    (hinj : Injective (fun z : ι × S1 => f z.1 z.2))
    {L : Set S2} (hcover : (⋃ i, range (f i)) = L) :
    Nat.card ι = Nat.card (ConnectedComponents L) := by
  have hdisjoint : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro x ⟨p, hp⟩ ⟨q, hq⟩
    exact hij (congrArg Prod.fst
      (hinj (a₁ := (i, p)) (a₂ := (j, q)) (hp.trans hq.symm)))
  exact (Poincare.Topology.eAG
    (fun i => range (f i)) (fun i => (isCompact_range (hf i)).isClosed)
    (fun i => isConnected_range (hf i)) hdisjoint hcover).symm
variable {v : E3} {g : S2 → E3} {B : Set Real} {C : Set S2}
theorem qAq
    (A : axt v g B C) :
    Nat.card A.aE1 =
      Nat.card (ConnectedComponents {p : S2 | inner Real v (g p) = A.adT}) :=
  qAp A.bhT
    (fun i => (A.eeN i).1.continuous)
    A.gN2 A.ezM
theorem qAr
    (A : axt v g B C) :
    Nat.card A.aLu =
      Nat.card (ConnectedComponents {p : S2 | inner Real v (g p) = A.adM}) :=
  qAp A.bt5
    (fun i => (A.j59 i).1.continuous)
    A.j7V A.gNX
theorem qwf
    (A : axt v g B C)
    (hconn : IsConnected {p : S2 | inner Real v (g p) = A.adT}) :
    Nat.card A.aE1 = 1 := by
  let : Qn {p : S2 | inner Real v (g p) = A.adT} :=
    isConnected_iff_connectedSpace.mp hconn
  rw [A.qAq]
  exact Nat.card_unique
theorem zWN
    (A : axt v g B C)
    (hconn : IsConnected {p : S2 | inner Real v (g p) = A.adM}) :
    Nat.card A.aLu = 1 := by
  let : Qn {p : S2 | inner Real v (g p) = A.adM} :=
    isConnected_iff_connectedSpace.mp hconn
  rw [A.qAr]
  exact Nat.card_unique
theorem qAs
    (A : axt v g B C)
    (hcard : Nat.card
      (ConnectedComponents {p : S2 | inner Real v (g p) = A.adT}) = 2) :
    Nat.card A.aE1 = 2 :=
  A.qAq.trans hcard
theorem qAt
    (A : axt v g B C)
    (hcard : Nat.card
      (ConnectedComponents {p : S2 | inner Real v (g p) = A.adM}) = 2) :
    Nat.card A.aLu = 2 :=
  A.qAr.trans hcard
end Poincare.Manifold.kG.adw.axt
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
open PoincareMT.aY.dO
namespace Geometry.aaU.cjg
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "A" => (V1 × V2)
local notation "Rim" => Set.prod (sphere (0 : V1) 1) (sphere (0 : V2) 1)
variable {U M ι : Type*} [Qh U] [Ql ℝ U]
  [Qb M] {e : ι → Qg M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K : SimplicialComplex ℝ A} {j : A → t.Carrier} {R : Set M}
  {D : a9E step K j R Rim}
  {a b : K.space} {W : Set s.Carrier} {ε : ℝ}
  (N : cjg D a b W ε)
theorem iT0
    (hcard : ∀ q ∈ K.faces, q.card ≤ 3)
    (hW : W ∩ D.cMB ⊆ {D.projected a})
    {v : V3} (hv : v ∈ N.fixed.space) (hvJ : v ∈ interior N.support.space)
    (aom : (N.coordinates v).2 = 0) :
    ∃ H : Qg V3 C3,
      (0 : V3) ∈ H.source ∧ H 0 = 0 ∧
      k7 H.symm H.target ∧
      (∀ z ∈ H.source, z ∈ (fun x : V3 ↦ -v + x) '' N.arP.space ↔
        (H z).1.1 = 0) ∧
      ∀ z ∈ H.source, (N.coordinates z).2 = 0 ↔ (H z).2 = 0 := by
  obtain ⟨x, y, left, right, T, coord, hxl, hyr, dA2, f9P, hxz, hyz,
    hleq, hreq, hzT, aGz, aw1, e18, e19⟩ :=
    N.mWg hcard hW hv hvJ aom
  let p := step.projection ∘ step.inclusion
  let Q := N.chart
  let w := N.window
  let z₀ := Q.symm v
  have hzQ : z₀ ∈ Q.source := Q.map_target (N.aTZ (interior_subset hvJ))
  have hQz : Q z₀ = v := Q.right_inv (N.aTZ (interior_subset hvJ))
  let V₀ := (w.left.target ∩ w.left.symm ⁻¹' left.source) ∩
    (w.right.target ∩ w.right.symm ⁻¹' right.source)
  have hV₀ : IsOpen V₀ := (w.left.symm.isOpen_inter_preimage left.open_source).inter
    (w.right.symm.isOpen_inter_preimage right.open_source)
  have hzV : z₀ ∈ V₀ := by
    have hl : w.left (D.endpoint x) = z₀ := by rw [congrFun w.aU2]; exact hxz
    have hr : w.right (D.endpoint y) = z₀ := by rw [congrFun w.arF]; exact hyz
    refine ⟨⟨hl ▸ w.left.map_source hxl, ?_⟩,
      ⟨hr ▸ w.right.map_source hyr, ?_⟩⟩
    · change w.left.symm z₀ ∈ left.source
      rw [← hl, w.left.left_inv hxl]
      exact dA2
    · change w.right.symm z₀ ∈ right.source
      rw [← hr, w.right.left_inv hyr]
      exact f9P
  have dtZ (B₀ B₁ : Qg t.Carrier s.Carrier)
      (hB₀ : (B₀ : t.Carrier → s.Carrier) = p)
      (hB₁ : (B₁ : t.Carrier → s.Carrier) = p) (z : s.Carrier)
      (hz : z ∈ B₀.target ∩ B₀.symm ⁻¹' B₁.source) :
      (z ∈ p '' (D.endpoint '' K.space ∩ B₀.source) ↔
        z ∈ p '' (D.endpoint '' K.space ∩ B₁.source)) := by
    have hp : p (B₀.symm z) = z := by rw [← hB₀]; exact B₀.right_inv hz.1
    have hBz := B₀.map_target hz.1
    constructor
    · rintro ⟨u, ⟨hu, huB⟩, huz⟩
      have heu : u = B₀.symm z := B₀.injOn huB hBz
        (by rw [hB₀]; exact huz.trans hp.symm)
      exact ⟨u, ⟨hu, heu.symm ▸ hz.2⟩, huz⟩
    · rintro ⟨u, ⟨hu, huB⟩, huz⟩
      have heu : u = B₀.symm z := B₁.injOn huB hz.2
        (by rw [hB₁]; exact huz.trans hp.symm)
      exact ⟨u, ⟨hu, heu.symm ▸ hBz⟩, huz⟩
  obtain ⟨i, hzi⟩ := s.cover z₀
  let A₀ := (s.charts i).symm.trans Q
  let B₀ := (s.charts i).symm.trans T
  let F := A₀.symm.trans B₀
  have hF : F ∈ jz V3 :=
    (jz V3).trans
      ((jz V3).symm (N.dZf i)) (aw1 i)
  have hvA : v ∈ A₀.target := ⟨N.aTZ (interior_subset hvJ), hzi⟩
  have hvB : A₀.symm v ∈ B₀.source := by
    refine ⟨(s.charts i).map_source hzi, ?_⟩
    change (s.charts i).symm ((s.charts i) z₀) ∈ T.source
    rw [(s.charts i).left_inv hzi]
    exact hzT
  have hvF : v ∈ F.source := ⟨hvA, hvB⟩
  have cpA (z : V3) (hz : z ∈ F.source) : F z = T (Q.symm z) := by
    change T ((s.charts i).symm ((s.charts i) (Q.symm z))) = T (Q.symm z)
    rw [(s.charts i).left_inv hz.1.2]
  let shift : V3 ≃ᴬ[ℝ] V3 := ContinuousAffineEquiv.constVAdd ℝ V3 (-v)
  have hshift : shift v = 0 := by change -v + v = 0; exact neg_add_cancel v
  have dt0 : shift.symm 0 = v := by rw [← hshift, shift.symm_apply_apply]
  let b7S := coord.toLinearEquiv.toAffineEquiv.toContinuousAffineEquiv
  let H₀ := shift.symm.toHomeomorph.toOpenPartialHomeomorph.trans
    (F.trans b7S.toHomeomorph.toOpenPartialHomeomorph)
  let O := shift '' (interior N.support.space ∩ (Q.target ∩ Q.symm ⁻¹' V₀))
  have hO : IsOpen O := shift.toHomeomorph.isOpenMap _
    (isOpen_interior.inter (Q.symm.isOpen_inter_preimage hV₀))
  let H := H₀.restrOpen O hO
  have a6S : (0 : V3) ∈ H.source := by
    refine ⟨⟨mem_univ _, ?_, mem_univ _⟩, ?_⟩
    · change shift.symm 0 ∈ F.source
      rw [dt0]
      exact hvF
    · exact ⟨v, ⟨hvJ, N.aTZ (interior_subset hvJ), hzV⟩, hshift⟩
  have bkv : H 0 = 0 := by
    change b7S (F (shift.symm 0)) = 0
    rw [dt0, cpA v hvF, aGz]
    exact map_zero coord
  have aNc : k7 H.symm H.target := by
    have fO := hF.2.comp
      (adV b7S.symm.toContinuousAffineMap isOpen_univ)
    have kJ := (adV
      shift.toContinuousAffineMap isOpen_univ).comp fO
    apply kJ.mono H.open_target
    intro z hz
    exact ⟨⟨mem_univ _, hz.1.1.2⟩, mem_univ _⟩
  have ju (z : V3) : (N.coordinates (shift z)).2 = (N.coordinates z).2 := by
    change (N.coordinates (-v + z)).2 = (N.coordinates z).2
    rw [map_add, map_neg]
    change -(N.coordinates v).2 + (N.coordinates z).2 = (N.coordinates z).2
    rw [aom, neg_zero, zero_add]
  refine ⟨H, a6S, bkv, aNc, ?_⟩
  suffices ∀ z ∈ H.source,
      (z ∈ shift '' N.arP.space ↔ (H z).1.1 = 0) ∧
        ((N.coordinates z).2 = 0 ↔ (H z).2 = 0) from
    ⟨fun z hz ↦ (this z hz).1, fun z hz ↦ (this z hz).2⟩
  intro z hz
  let u := shift.symm z
  let y' := Q.symm u
  have huF : u ∈ F.source := hz.1.2.1
  have huJ : u ∈ interior N.support.space := by
    obtain ⟨a, ha, haz⟩ := hz.2
    change shift.symm z ∈ interior N.support.space
    rw [← haz, shift.symm_apply_apply]
    exact ha.1
  have hyV : y' ∈ V₀ := by
    obtain ⟨a, ha, haz⟩ := hz.2
    change Q.symm (shift.symm z) ∈ V₀
    rw [← haz, shift.symm_apply_apply]
    exact ha.2.2
  have hyQ : y' ∈ Q.source := Q.map_target (N.aTZ (interior_subset huJ))
  have hyT : y' ∈ T.source := by
    have h := huF.2.2
    change (s.charts i).symm ((s.charts i) y') ∈ T.source at h
    rwa [(s.charts i).left_inv huF.1.2] at h
  have hQy : Q y' = u := Q.right_inv (N.aTZ (interior_subset huJ))
  have e2a : u ∈ N.arP.space ↔
      y' ∈ p '' (D.endpoint '' K.space ∩ w.right.source) := by
    rw [N.bKl, N.ayU]
    constructor
    · rintro ⟨⟨q, ⟨hq, hqT⟩, hqu⟩, _⟩
      refine ⟨q, ⟨hq, hqT.1⟩, ?_⟩
      have hqQ : w.right q ∈ Q.source := hqT.2
      rw [congrFun w.arF q] at hqQ
      apply Q.injOn hqQ hyQ
      change Q (w.right q) = u at hqu
      rw [congrFun w.arF q] at hqu
      exact hqu.trans hQy.symm
    · rintro ⟨q, ⟨hq, hqw⟩, hqy⟩
      refine ⟨⟨q, ⟨hq, hqw, ?_⟩, ?_⟩, interior_subset huJ⟩
      · change w.right q ∈ Q.source
        rw [congrFun w.arF q]
        change p q ∈ Q.source
        rw [hqy]
        exact hyQ
      · change Q (w.right q) = u
        rw [congrFun w.arF q]
        change Q (p q) = u
        rw [hqy, hQy]
  have dXK : (N.coordinates u).2 = 0 ↔
      y' ∈ p '' (D.endpoint '' K.space ∩ w.left.source) := by
    have h := (N.eih y' hyQ).symm
    change (N.coordinates (Q y')).2 = 0 ↔
      y' ∈ p '' (D.endpoint '' K.space ∩ w.left.source) at h
    rwa [hQy] at h
  have wL : z ∈ shift '' N.arP.space ↔ u ∈ N.arP.space := by
    constructor
    · rintro ⟨q, hq, hqz⟩
      change shift.symm z ∈ N.arP.space
      rwa [← hqz, shift.symm_apply_apply]
    · intro h
      exact ⟨u, h, shift.apply_symm_apply z⟩
  have e2b : (N.coordinates z).2 = (N.coordinates u).2 := by
    have hh := ju u
    change (N.coordinates (shift (shift.symm z))).2 = (N.coordinates u).2 at hh
    simpa only [shift.apply_symm_apply] using hh
  have anh : H z = coord (T y') := by
    change b7S (F u) = coord (T y')
    rw [cpA u huF]
    rfl
  constructor
  · rw [wL, e2a, dtZ w.right right w.arF hreq y' hyV.2,
      e19 y' hyT, anh]
  · rw [e2b, dXK, dtZ w.left left w.aU2 hleq y' hyV.1,
      e18 y' hyT, anh]
end Geometry.aaU.cjg
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry PreAbstractSimplicialComplex.afK
open AbstractSimplicialComplex
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qh E] [Ql ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
open Classical in
theorem aba1
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (abz : ∀ v ∈ K.vertices, IsConnected (K.link v).space)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (number : E → ℕ) (aBt : InjOn number K.vertices)
    (sign : Finset E → ZMod 2)
    (hcancel : ∀ t ∈ K.faces, t.card = 3 → ∀ u ∈ K.faces, u.card = 3 → t ≠ u →
      ∀ s : Finset E, s.card = 2 → s ⊆ t → s ⊆ u →
        (sign t + aqM number t s) +
          (sign u + aqM number u s) = 1)
    (gamma : Bool → C(sphere (0 : Fin 2 → ℝ) 1, K.space))
    (radial : C(K.space, sphere (0 : Fin 2 → ℝ) 1))
    (hleft : ∀ b u, radial (gamma b u) = u)
    (hrank :
      letI : Fintype K.vertices := (K.asy hK).fintype
      let KA := K.lJ.toPreAbstractSimplicialComplex
      Module.finrank (ZMod 2) (LinearMap.ker (ak5 KA)) ≤
        Module.finrank (ZMod 2) (LinearMap.range (apR KA)) + 2) :
    ∃ C : K.lJ.pZ.ConnectedComponent,
      (∀ b u, (gamma b u : E) ∈ (K.abX C).space) ∧
        (K.abX C).aiu = 0 := by
  classical
  let : Fintype K.vertices := (K.asy hK).fintype
  let Q := sphere (0 : Fin 2 → ℝ) 1
  let : ConnectedSpace Q := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by simp) (0 : Fin 2 → ℝ) zero_le_one)
  have hcomp (b : Bool) :
      ∃ C : K.lJ.pZ.ConnectedComponent,
        ∀ u, (gamma b u : E) ∈ (K.abX C).space := by
    have hc : IsConnected (range (fun u : Q ↦ (gamma b u : E))) :=
      isConnected_range (continuous_subtype_val.comp (gamma b).continuous)
    obtain ⟨C, hC⟩ := K.fvN hK hc
      (by rintro _ ⟨u, rfl⟩; exact (gamma b u).property)
    exact ⟨C, fun u ↦ hC (mem_range_self u)⟩
  choose C hC using hcomp
  let J (b : Bool) := K.abX (C b)
  have hJ (b : Bool) : (J b).faces.Finite := hK.subset (K.aqj _)
  let (b : Bool) : Fintype (J b).vertices :=
    ((J b).asy (hJ b)).fintype
  have hp (b : Bool) : ∀ s ∈ (J b).faces,
      ∃ t ∈ (J b).faces, t.card = 3 ∧ s ⊆ t := by
    intro s hs
    obtain ⟨t, ht, hst, hc⟩ := K.ehs (C b)
      (fun s hs ↦ by obtain ⟨t, ht, hc, hst⟩ := hpure s hs; exact ⟨t, ht, hst, hc⟩) s hs
    exact ⟨t, ht, hc, hst⟩
  have hl (b : Bool) : ∀ v ∈ (J b).vertices, IsConnected ((J b).link v).space := by
    intro v hv
    rw [← (J b).aYo, K.cVQ (C b) hv,
      K.aYo]
    exact abz v (K.aqj _ hv)
  have ht (b : Bool) : ∀ s ∈ (J b).faces, s.card = 2 →
      {t : Finset E | t ∈ (J b).faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2 := by
    intro s hs hc
    rw [K.cEA (C b) hs 3]
    exact k9 s (K.aqj _ hs) hc
  have fvO (b : Bool) : IsConnected (J b).space :=
    (K.bD4 (C b)).isConnected
  have hbound (b : Bool) :
      (J b).aiu ≤ 0 ∧
      Module.finrank (ZMod 2) (LinearMap.range
        (apR (J b).lJ.toPreAbstractSimplicialComplex)) + 2 ≤
      Module.finrank (ZMod 2) (LinearMap.ker
        (ak5 (J b).lJ.toPreAbstractSimplicialComplex)) := by
    let g : C(Q, (J b).space) :=
      ⟨fun u ↦ ⟨gamma b u, hC b u⟩,
        (continuous_subtype_val.comp (gamma b).continuous).subtype_mk _⟩
    let r : C((J b).space, Q) :=
      ⟨fun x ↦ radial ⟨x, zV (K.aqj _) x.property⟩,
        radial.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
    apply (J b).abdY (hJ b) (hp b) (fvO b)
      (by intro v hv; convert! hl b v hv) (ht b) number
      (aBt.mono (fun _ hv ↦ K.aqj _ hv)) sign
      (by intro t ht hc u hu huc htu s hsc hst hsu
          convert! hcancel t ht.1 hc u hu.1 huc htu s hsc hst hsu) g r
    exact hleft b
  have heq : C false = C true := by
    by_contra hne
    have hsum := K.q6P (J false) (J true)
      (K.aqj _) (K.aqj _)
      (K.c4W hne)
      (fun hs ht hst ↦ K.cc8 _ hs ht hst)
      (fun hs ht hst ↦ K.cc8 _ hs ht hst)
    have h0 := (hbound false).2
    have h1 := (hbound true).2
    dsimp only at hrank
    omega
  have hmono := K.q6Q (J false)
    (K.aqj _)
    (fun hs ht hst ↦ K.cc8 _ hs ht hst)
  have hid := (J false).kjV (hJ false) (hp false)
    (fvO false) (by intro v hv; convert! hl false v hv) (ht false)
  have atw := (hbound false).1
  refine ⟨C false, ?_, ?_⟩
  · intro b u
    cases b with
    | false => exact hC false u
    | true => simpa only [heq] using hC true u
  · dsimp only at hid hrank
    change (J false).aiu = 0
    omega
end Geometry.SimplicialComplex
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
theorem iSH {A : Set P2} {l r : ℝ}
    (B : azb l r A) :
    interior A = B.outer.inside \ closure B.inner.inside := by
  conv_lhs => rw [B.carrier]
  rw [sdiff_eq, interior_inter, interior_compl,
    B.outer.bF3 B.aN9 B.aOa]
  rfl
theorem kja
    {A : Set P2} {l r L d : ℝ} (B : azb l r A)
    (hA : A ⊆ {p : P2 | -d < depth L p ∧ depth L p < d})
    (aZe : aeD L d ⊆ B.outer.inside)
    (hd : 0 < d) (oT : 2 * d < L) :
    ∃ (outer : Ann ≃ₜ (aeD L (-d) \ B.outer.inside : Set P2))
      (inner : Ann ≃ₜ (closure B.inner.inside \ interior (aeD L d) : Set P2)),
      outer.f8 ∧ inner.f8 ∧
      (∀ z : Ann, depth 8 (z : P2) = -1 ↔ depth L (outer z : P2) = -d) ∧
      (∀ z : Ann, depth 8 (z : P2) = 1 ↔ (outer z : P2) ∈ B.outer.boundary ℝ) ∧
      (∀ z : Ann, depth 8 (z : P2) = -1 ↔ (inner z : P2) ∈ B.inner.boundary ℝ) ∧
      (∀ z : Ann, depth 8 (z : P2) = 1 ↔ depth L (inner z : P2) = d) ∧
      (aeD L (-d) \ B.outer.inside) ∪
        (closure B.inner.inside \ interior (aeD L d)) =
          m9 L d \ interior A ∧
      Disjoint (aeD L (-d) \ B.outer.inside)
        (closure B.inner.inside \ interior (aeD L d)) := by
  have hb := b3v B
  have hinner := (mTN B hA).mp aZe
  obtain ⟨outer, _, ho, _, ho0, ho1, _, _, hu, _⟩ :=
    iSG B.outer B.aN9
      B.aOa hd oT (fun x hx ↦ hA (hb.1 hx)) aZe
  obtain ⟨_, inner, _, hi, _, _, hi0, hi1, hv, _⟩ :=
    iSG B.inner B.aGu
      B.aGv hd oT (fun x hx ↦ hA (hb.2 hx)) hinner
  refine ⟨outer, inner, ho, hi, ho0, ho1, hi0, hi1, ?_, ?_⟩
  · rw [iSH B]
    ext x
    constructor
    · rintro (hx | hx)
      · exact ⟨hu.subset (Or.inl hx), fun hh ↦ hx.2 hh.1⟩
      · exact ⟨hv.subset (Or.inr hx), fun hh ↦ hh.2 hx.1⟩
    · rintro ⟨hx, hnot⟩
      have hh := arO.mp hx
      by_cases hp : x ∈ B.outer.inside
      · exact Or.inr ⟨by by_contra hn; exact hnot ⟨hp, hn⟩,
          fun h ↦ (not_lt_of_ge hh.2) ((bgn L d x).mp h)⟩
      · exact Or.inl ⟨(a0d L (-d) x).mpr hh.1, hp⟩
  · exact disjoint_left.mpr fun x hx hy ↦ hx.2 (B.nested hy.1)
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
theorem q5t
    (J : SimplicialComplex ℝ P2) (hJ : J.faces.Finite)
    {A₀ A₁ : Set P2} {L d : ℝ}
    (B₀ : azb L d A₀) (B₁ : azb L d A₁)
    (ate : closure B₀.outer.inside ⊆ interior J.space)
    (ake : closure B₁.outer.inside ⊆ B₀.inner.inside) :
    ∃ (eb : B₁.inner.boundary ℝ ≃ₜ B₀.inner.boundary ℝ)
      (H : closure B₁.inner.inside ≃ₜ closure B₀.inner.inside)
      (copy : P2 → P2) (O : SimplicialComplex ℝ P2),
      eb.f8 ∧ H.f8 ∧
      fF copy (closure B₁.inner.inside) ∧
      (∀ x : closure B₁.inner.inside, copy x = (H x : P2)) ∧
      (∀ x : B₁.inner.boundary ℝ, copy x = (eb x : P2)) ∧
      (∀ x : closure B₁.inner.inside,
        copy x ∈ B₀.inner.boundary ℝ ↔ (x : P2) ∈ B₁.inner.boundary ℝ) ∧
      (∀ (p : m9 L d) (_hp : depth L p = d),
        copy (B₁.chart p) = B₀.chart p) ∧
      copy '' closure B₁.inner.inside = closure B₀.inner.inside ∧
      O.faces.Finite ∧ O.space = J.space \ B₀.outer.inside ∧
      (closure B₀.inner.inside ∪ A₀) ∪ O.space = J.space ∧
      closure B₀.inner.inside ∩ A₀ = B₀.inner.boundary ℝ ∧
      A₀ ∩ O.space = B₀.outer.boundary ℝ ∧
      Disjoint (closure B₀.inner.inside) O.space ∧
      closure B₁.inner.inside ⊆ J.space ∧
      frontier J.space ⊆ O.space := by
  have hb₀ := b3v B₀
  have hb₁ := b3v B₁
  obtain ⟨eb, heb, _, _, p8⟩ := kji
    B₁.inner B₀.inner B₁.aGu B₁.aGv hb₁.2 hb₀.2
    B₁.chart B₀.chart B₁.bwT B₀.bwT B₁.beE B₀.beE
  have hI := B₀.inner.aK1 B₀.aGu B₀.aGv
  have hQ := B₁.inner.aK1 B₁.aGu B₁.aGv
  have hP := B₀.outer.aK1 B₀.aN9 B₀.aOa
  obtain ⟨H, hH, hHb, bfl⟩ := hQ.exists_extension hI eb heb
  obtain ⟨copy, hcopy, iSR⟩ := hH
  have kjj (x : closure B₁.inner.inside) : copy x = (H x : P2) := (iSR x).symm
  have mTV (x : B₁.inner.boundary ℝ) : copy x = (eb x : P2) := by
    have h := congrArg Subtype.val (hHb x)
    rwa [iSR] at h
  have himage : copy '' closure B₁.inner.inside = closure B₀.inner.inside := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [kjj ⟨y, hy⟩]
      exact (H ⟨y, hy⟩).property
    · intro hx
      exact ⟨H.symm ⟨x, hx⟩, (H.symm ⟨x, hx⟩).property,
        (kjj _).trans (congrArg Subtype.val (H.apply_symm_apply _))⟩
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨P, hPf, hPs, _⟩, _⟩, _⟩ := hP
  obtain ⟨O, hO, hOs, hcover, ajN⟩ := iSS
    J P hJ hPf (hPs.subset.trans ate)
  have bLk : interior (closure B₀.outer.inside) = B₀.outer.inside :=
    B₀.outer.bF3 B₀.aN9 B₀.aOa
  have kjk : O.space = J.space \ B₀.outer.inside := by
    rw [hOs, hPs, bLk]
  have aFO : closure B₀.outer.inside ⊆ J.space := ate.trans interior_subset
  have dha : closure B₀.inner.inside ⊆ closure B₀.outer.inside :=
    B₀.nested.trans subset_closure
  have hIQ : closure B₁.inner.inside ⊆ B₀.inner.inside :=
    B₁.nested.trans (subset_closure.trans ake)
  have kjl : closure B₀.inner.inside ∪ A₀ = closure B₀.outer.inside := by
    conv_lhs => rhs; rw [B₀.carrier]
    ext x
    constructor
    · rintro (hx | hx)
      exacts [dha hx, hx.1]
    · intro hx
      by_cases hi : x ∈ B₀.inner.inside
      · exact Or.inl (subset_closure hi)
      · exact Or.inr ⟨hx, hi⟩
  have abbK : closure B₀.inner.inside ∩ A₀ = B₀.inner.boundary ℝ := by
    conv_lhs => rhs; rw [B₀.carrier]
    rw [← B₀.inner.aDc B₀.aGu B₀.aGv,
      frontier, (B₀.inner.aP6 B₀.aGu B₀.aGv).interior_eq]
    ext x
    exact ⟨fun hx ↦ ⟨hx.1, hx.2.2⟩, fun hx ↦ ⟨hx.1, dha hx.1, hx.2⟩⟩
  have abbL : A₀ ∩ O.space = B₀.outer.boundary ℝ := by
    conv_lhs => lhs; rw [B₀.carrier]
    rw [kjk,
      ← B₀.outer.aDc B₀.aN9 B₀.aOa,
      frontier, (B₀.outer.aP6 B₀.aN9 B₀.aOa).interior_eq]
    ext x
    constructor
    · intro hx
      exact ⟨hx.1.1, hx.2.2⟩
    · intro hx
      exact ⟨⟨hx.1, fun hi ↦ hx.2 (B₀.nested (subset_closure hi))⟩, aFO hx.1, hx.2⟩
  refine ⟨eb, H, copy, O, heb, ⟨copy, hcopy, iSR⟩, hcopy, kjj, mTV, ?_, ?_,
    himage, hO, kjk, ?_, abbK, abbL, ?_,
    hIQ.trans (subset_closure.trans (dha.trans aFO)), ?_⟩
  · intro x
    rw [kjj x]
    exact (bfl x).symm
  · intro p hp
    exact (mTV ⟨B₁.chart p, (B₁.beE p).mpr hp⟩).trans (p8 p hp)
  · rw [kjl, ← hPs, union_comm]
    exact hcover
  · rw [kjk]
    exact disjoint_left.mpr fun x hx hy ↦ hy.2 (B₀.nested hx)
  · intro x hx
    rw [kjk]
    exact ⟨(J.adC hJ).isClosed.frontier_subset hx,
      fun hp ↦ hx.2 (ate (subset_closure hp))⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry AbstractSimplicialComplex
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
variable {L : Submodule ℤ V2} {α : Type*}
  {e : α → Qg (lY (Fin 1) (Fin 2) L) V3}
  {h : Qg (V1 × V2) V3}
  {retained : aQR (Fin 1) (Fin 2) L e h}
  {d : cEK L retained}
theorem bnC.iSC (P : bnC L retained d) :
    (∀ s ∈ P.model.boundary.faces,
      ∃ t ∈ P.model.boundary.faces, s ⊆ t ∧ t.card = 3) ∧
    (∀ s ∈ P.model.boundary.faces, s.card = 2 →
      (P.model.boundary.aaQ s).vertices.ncard = 2) ∧
    ∀ p ∈ P.model.boundary.vertices, IsConnected (P.model.boundary.aaQ {p}).space := by
  classical
  let N := P.model
  apply dtL N.complex N.boundary N.finite N.boundary_le
    N.compact.isClosed.frontier_subset N.homeomorph N.inverse N.aU4 ?_ ?_
  · intro z hz
    rw [N.bM0]
    exact bUK N.homeomorph N.graph N.inverse
      N.bnB N.aU4 N.compact.isClosed.frontier_subset ⟨z, hz⟩
  · intro p hp
    obtain ⟨B, hB, _, hPL, wD⟩ := N.stars p hp
    exact ⟨B, hB, hPL, wD⟩
theorem bnC.q41 (P : bnC L retained d) :
    ∃ (number : (P.model.sample → ℝ × V3) → ℕ)
      (sign : Finset (P.model.sample → ℝ × V3) → ZMod 2),
      InjOn number P.model.boundary.vertices ∧
      ∀ t ∈ P.model.boundary.faces, t.card = 3 →
        ∀ u ∈ P.model.boundary.faces, u.card = 3 → t ≠ u →
          ∀ s : Finset (P.model.sample → ℝ × V3), s.card = 2 → s ⊆ t → s ⊆ u →
            (sign t + aqM number t s) +
              (sign u + aqM number u s) = 1 := by
  classical
  let N := P.model
  apply d.stage.abaR _ N.compact.isClosed
    N.complex N.boundary N.boundary_le (N.finite.subset N.boundary_le)
    N.homeomorph N.graph N.inverse N.bnB N.aU4 N.bM0 ?_
  intro p hp
  obtain ⟨B, hB, lV, hPL, wD⟩ := N.stars p hp
  exact ⟨B, hB, hPL, lV, wD⟩
noncomputable def bnC.abaS (P : bnC L retained d)
    (b : Bool) : C(Q2, P.model.boundary.space) where
  toFun u := ⟨P.parametrization b u,
    SimplicialComplex.zV (P.bwS b) (P.parametrization b u).property⟩
  continuous_toFun := (continuous_subtype_val.comp (P.parametrization b).continuous).subtype_mk _
end PoincareMT.aY.dO.afx
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "Ann" => m9 1 (1 / 8 : ℝ)
variable {L : Submodule ℤ V2} {α : Type*}
  {e : α → Qg (lY (Fin 1) (Fin 2) L) V3}
  {h : Qg (V1 × V2) V3}
  {retained : aQR (Fin 1) (Fin 2) L e h}
  {d : cEK L retained}
theorem bnC.abaY
    (P : bnC L retained d) [Fintype P.model.boundary.faces]
    (b side : Bool)
    (c : Ann ≃ₜ (P.model.boundary.ai9 (P.aia b)).space)
    (lP : ∀ x : Ann, (c x : P.model.sample → ℝ × V3) ∈ (P.aia b).space ↔
      depth 1 x = 0)
    {B : Set (P.model.sample → ℝ × V3)}
    (hBN : B ⊆ (P.model.boundary.ai9 (P.aia b)).space)
    (oW : ∀ x : Ann, (c x : P.model.sample → ℝ × V3) ∈ B ↔
      depth 1 x = if side then (1 / 8 : ℝ) else -(1 / 8 : ℝ))
    {T : Set (P.model.sample → ℝ × V3)} (hTW : T ⊆ P.model.complex.space) :
    ¬ c8 (ℝ × ℝ) T B := by
  intro aj9
  let : Fintype (P.aia b).faces :=
    (P.model.finite.subset ((P.bwS b).trans P.model.boundary_le)).fintype
  have hSN := P.model.boundary.c4t (P.bwS b)
  have hNW : (P.model.boundary.ai9 (P.aia b)).space ⊆
      P.model.complex.space := by
    intro x hx
    apply SimplicialComplex.zV P.model.boundary_le
    exact P.model.boundary.azA.aaN.subset
      (SimplicialComplex.zV
        (P.model.boundary.bJ4 (P.aia b)) hx)
  exact Annuli.abaZ c (P.parametrization b) hSN hNW lP
    side hBN oW P.radial (P.mTz b) hTW aj9.1 aj9
end PoincareMT.aY.dO.afx
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set PreAbstractSimplicialComplex.afK
namespace Geometry.SimplicialComplex
open Classical in
theorem nbk
    {E : Type*} [Qh E] [Ql ℝ E] [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hconn : IsConnected K.space)
    (x : K.space) [IsCyclic (FundamentalGroup K.space x)] :
    0 ≤ K.aiu := by
  classical
  let : Fintype K.vertices := (K.asy hK).fintype
  let A := K.lJ.toPreAbstractSimplicialComplex
  have hbound := K.ro6 hK hconn x
  have h0 := (apR A).finrank_range_add_finrank_ker
  rw [K.lJ.f9e
    (K.bns hK hconn), Module.finrank_pi] at h0
  have h1 := (ak5 A).finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at h1
  have h2 := (ak5 A).dualMap.finrank_range_add_finrank_ker
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range,
    Subspace.dual_finrank_eq, Module.finrank_pi] at h2
  rw [K.dut]
  simp only [Nat.card_eq_fintype_card, A] at h0 h1 h2 hbound ⊢
  omega
end Geometry.SimplicialComplex
end
