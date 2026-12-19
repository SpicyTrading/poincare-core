/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright (c) 2026 The PoincareLib contributors. -/
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Instances.ZMod
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Perfect
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Pairwise
import Mathlib.Algebra.Group.End
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import PoincareCore.Part055
import PoincareCore.Part057
import PoincareCore.Part056
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => NormedAddCommGroup
local notation:max "Qc" => NormedSpace
local notation:max "Qd" => OpenPartialHomeomorph
local notation:max "Qe" => TopologicalSpace
local notation:max "Qf" => ContMDiffOn
local notation:max "Qg" => DecidableEq
local notation:max "Qh" => ContMDiff
local notation:max "Qi" => AffineIndependent
local notation:max "Qj" => Continuous
local notation:max "Qk" => Diffeomorph
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.ahp
open Poincare.Geometry.Manifold.ahV
private abbrev E2 := Qa Real (Fin 2)
private abbrev S2 := sphere (0 : Qa Real (Fin 3)) 1
private instance : Fact (Module.finrank Real E2 = 1 + 1) := ⟨by simp⟩
private theorem zK9
    {h : S2 → Real} (hh : Qh (𝓡 2) 𝓘(Real, Real) ∞ h)
    {c : Real} (q : h ⁻¹' {c})
    (hq : mfderiv (𝓡 2) 𝓘(Real, Real) h q ≠ 0) :
    connectedComponent q ∈ 𝓝 q := by
  let U : Opens S2 := ⟨{x | mfderiv (𝓡 2) 𝓘(Real, Real) h x ≠ 0},
    (Poincare.Geometry.Manifold.jec
      (hh.of_le (by simp))).isOpen_compl⟩
  have hreg : ∀ x ∈ U, mfderiv (𝓡 2) 𝓘(Real, Real) h x ≠ 0 := fun _ hx => hx
  let N := akZ h U c
  let := ahu hh U hreg 1 c
  let := alx hh U hreg 1 c
  let : LocallyConnectedSpace N := ChartedSpace.locallyConnectedSpace
    (Qa Real (Fin 1)) N
  let j : N → h ⁻¹' {c} := fun x => ⟨x.1.1, x.2⟩
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.of_comp_iff.mp
    (bHy h U c)
  have hrange : range j = Subtype.val ⁻¹' (U : Set S2) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.1.2
    · intro hx
      exact ⟨⟨⟨x.1, hx⟩, x.2⟩, rfl⟩
  have hjo : IsOpenEmbedding j := ⟨hj, by
    rw [hrange]
    exact U.isOpen.preimage continuous_subtype_val⟩
  let z : N := ⟨⟨q, hq⟩, q.property⟩
  have hsub : j '' connectedComponent z ⊆ connectedComponent q :=
    (isPreconnected_connectedComponent.image j hj.continuous.continuousOn).subset_connectedComponent
      ⟨z, mem_connectedComponent, rfl⟩
  exact mem_of_superset (hjo.isOpenMap.image_mem_nhds
    (isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := z)))) hsub
theorem zLa
    {h : S2 → Real} (hh : Qh (𝓡 2) 𝓘(Real, Real) ∞ h)
    {p : S2} (hunique : ∀ q, h q = h p →
      mfderiv (𝓡 2) 𝓘(Real, Real) h q = 0 → q = p)
    (e : Qd E2 S2) (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (zF : ∀ x ∈ e.source, h (e x) = h p - x 0 ^ 2 + x 1 ^ 2) :
    ∃ O : Set S2, IsOpen O ∧
      connectedComponentIn (h ⁻¹' {h p}) p ⊆ O ∧
      O ∩ h ⁻¹' {h p} = connectedComponentIn (h ⁻¹' {h p}) p := by
  let L := h ⁻¹' {h p}
  let C := connectedComponentIn L p
  have hpL : p ∈ L := rfl
  have hCL : C ⊆ L := connectedComponentIn_subset L p
  obtain ⟨r, hr, hrs⟩ := zLb e he0
  have mD : e '' (agC r ∩ {x : E2 | x 0 ^ 2 = x 1 ^ 2}) ⊆ C := by
    simpa only [hep] using muq e hr hrs zF
  have amm : (e '' aiU r) ∩ L ⊆ C := by
    rintro q ⟨⟨x, hx, rfl⟩, hq⟩
    have hxs := hrs (bJP r hx)
    have heq : x 0 ^ 2 = x 1 ^ 2 := by
      change h (e x) = h p at hq
      rw [zF x hxs] at hq
      linarith
    exact mD ⟨x, ⟨bJP r hx, heq⟩, rfl⟩
  have hrel : IsOpen ((Subtype.val : L → S2) ⁻¹' C) := by
    apply isOpen_iff_mem_nhds.mpr
    intro q hq
    by_cases hqp : (q : S2) = p
    · have hopen := e.isOpen_image_of_subset_source (drY r)
        ((bJP r).trans hrs)
      have dWj : (q : S2) ∈ e '' aiU r :=
        hqp ▸ hep ▸ mem_image_of_mem e (mur hr)
      exact mem_of_superset ((hopen.preimage continuous_subtype_val).mem_nhds dWj)
        (fun y hy => amm ⟨hy, y.property⟩)
    · have cfr : mfderiv (𝓡 2) 𝓘(Real, Real) h q ≠ 0 :=
        fun hc => hqp (hunique q q.property hc)
      apply mem_of_superset (zK9 hh q cfr)
      intro y hy
      have heq : connectedComponentIn L (q : S2) = C :=
        (connectedComponentIn_eq hq).symm
      change (y : S2) ∈ C
      rw [← heq]
      rw [connectedComponentIn_eq_image q.property]
      exact ⟨y, hy, rfl⟩
  obtain ⟨O, hO, hOC⟩ := isOpen_induced_iff.mp hrel
  have hCO : C ⊆ O := by
    intro q hq
    have : (⟨q, hCL hq⟩ : L) ∈ (Subtype.val : L → S2) ⁻¹' C := hq
    rwa [← hOC] at this
  refine ⟨O, hO, hCO, ?_⟩
  ext q
  constructor
  · rintro ⟨hqO, hqL⟩
    have : (⟨q, hqL⟩ : L) ∈ (Subtype.val : L → S2) ⁻¹' O := hqO
    rwa [hOC] at this
  · intro hq
    exact ⟨hCO hq, hCL hq⟩
end Poincare.Manifold.kG.ahp
end
end
section
noncomputable section
open Set
namespace Poincare.Manifold.kG.Saddle.Nested
def bbk (z : Real) : Real := (10 / 3) * (z^2 - z + 3 / 10)
def dfi (z : Real) : Real := 1 - z^2 - (bbk z)^2
def cK5 (z : Real) : Real := -100*z^3 + 200*z^2 - 169*z + 60
theorem muj (z : Real) :
    dfi z = (z / 9) * cK5 z := by
  dsimp [dfi, bbk, cK5]
  ring
theorem zK1 (z : Real) :
    HasDerivAt cK5 (-300*z^2 + 400*z - 169) z := by
  convert! (((((hasDerivAt_id z).pow 3).const_mul (-100 : Real)).add
    (((hasDerivAt_id z).pow 2).const_mul 200)).sub
    ((hasDerivAt_id z).const_mul 169)).add_const 60 using 1
  dsimp [cK5]
  ring
theorem muk : StrictAnti cK5 := by
  apply strictAnti_of_deriv_neg
  intro z
  rw [(zK1 z).deriv]
  nlinarith [sq_nonneg (z - 2 / 3)]
theorem mum :
    ∃ z : Real, 0 < z ∧ z < 1 ∧ cK5 z = 0 := by
  have hc : Continuous cK5 := by unfold cK5; fun_prop
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc' (by norm_num : (0 : Real) ≤ 1)
    hc.continuousOn (by norm_num [cK5] :
      (0 : Real) ∈ Icc (cK5 1) (cK5 0))
  have hl : 0 < z := by
    by_contra hh
    have hz0 : z = 0 := le_antisymm (le_of_not_gt hh) hz.1
    rw [hz0] at he
    norm_num [cK5] at he
  have hu : z < 1 := by
    by_contra hh
    have hz1 : z = 1 := le_antisymm hz.2 (le_of_not_gt hh)
    rw [hz1] at he
    norm_num [cK5] at he
  exact ⟨z, hl, hu, he⟩
def eYV : Real := Classical.choose mum
theorem gOI : 0 < eYV :=
  (Classical.choose_spec mum).1
theorem j7v : cK5 eYV = 0 :=
  (Classical.choose_spec mum).2.2
theorem zK2 (z : Real) :
    0 < cK5 z ↔ z < eYV := by
  rw [← j7v, muk.lt_iff_gt]
theorem zK3 (z : Real) :
    cK5 z < 0 ↔ eYV < z := by
  rw [← j7v, muk.lt_iff_gt]
theorem mui (z : Real) :
    0 ≤ dfi z ↔ z ∈ Icc 0 eYV := by
  rw [muj]
  constructor
  · intro hp
    have hz : 0 ≤ z := by
      by_contra hh
      have hn : z / 9 < 0 := by linarith
      have hc : 0 < cK5 z :=
        (zK2 z).mpr (by linarith [gOI])
      exact (not_lt_of_ge hp) (mul_neg_of_neg_of_pos hn hc)
    refine ⟨hz, ?_⟩
    by_contra hh
    have hn : 0 < z / 9 := by linarith [gOI]
    have hc : cK5 z < 0 :=
      (zK3 z).mpr (lt_of_not_ge hh)
    exact (not_lt_of_ge hp) (mul_neg_of_pos_of_neg hn hc)
  · intro hz
    apply mul_nonneg (by linarith [hz.1])
    rw [← j7v]
    exact muk.antitone hz.2
@[simp] theorem afva : dfi 0 = 0 := by
  rw [muj]
  norm_num
@[simp] theorem afvb : dfi eYV = 0 := by
  rw [muj, j7v, mul_zero]
end Poincare.Manifold.kG.Saddle.Nested
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem zXO
    {f : S2 -> E3} (hf : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    (v : S2)
    (hfinite : {p : S2 | mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun q => inner Real (v : E3) (f q)) p = 0}.Finite)
    (aM4 : ∀ p : S2, mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun q => inner Real (v : E3) (f q)) p = 0 ->
      ∃ (e : Qd E2 S2) (σ : Fin 2 -> Real),
        (∀ i, σ i = -1 ∨ σ i = 1) ∧ 0 ∈ e.source ∧ e 0 = p ∧
        Qf (𝓡 2) (𝓡 2) ∞ e e.source ∧
        Qf (𝓡 2) (𝓡 2) ∞ e.symm e.target ∧
        ∀ x ∈ e.source, inner Real (v : E3) (f (e x)) =
          inner Real (v : E3) (f p) + ∑ i : Fin 2, σ i * x i ^ 2)
    {ε : Real} (hε : 0 < ε) :
    ∃ D : Qk (𝓡 3) (𝓡 3) E3 E3 ∞,
      (∃ K : Set E3, IsCompact K ∧ ∀ y ∉ K, D y = y) ∧
      (∀ p : S2, mfderiv (𝓡 2) 𝓘(Real, Real)
          (fun q => inner Real (v : E3) (D (f q))) p = 0 ↔
        mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real (v : E3) (f q)) p = 0) ∧
      InjOn (fun p => inner Real (v : E3) (D (f p)))
        {p : S2 | mfderiv (𝓡 2) 𝓘(Real, Real)
          (fun q => inner Real (v : E3) (f q)) p = 0} ∧
      (∀ p : S2, mfderiv (𝓡 2) 𝓘(Real, Real)
          (fun q => inner Real (v : E3) (f q)) p = 0 ->
        |inner Real (v : E3) (D (f p)) - inner Real (v : E3) (f p)| < ε) ∧
      ∀ p : S2, mfderiv (𝓡 2) 𝓘(Real, Real)
          (fun q => inner Real (v : E3) (f q)) p = 0 ->
        (fun q => inner Real (v : E3) (D (f q))) =ᶠ[𝓝 p]
          (fun q => inner Real (v : E3) (f q) +
            (inner Real (v : E3) (D (f p)) - inner Real (v : E3) (f p))) := by
  classical
  let h : S2 -> Real := fun p => inner Real (v : E3) (f p)
  let H (D : Qk (𝓡 3) (𝓡 3) E3 E3 ∞) : S2 -> Real :=
    fun p => inner Real (v : E3) (D (f p))
  let C : Set S2 := {p | mfderiv (𝓡 2) 𝓘(Real, Real) h p = 0}
  have haux : ∀ S : Set S2, S.Finite -> S ⊆ C ->
      ∃ D : Qk (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∃ K : Set E3, IsCompact K ∧ ∀ y ∉ K, D y = y) ∧
        (∀ p : S2, mfderiv (𝓡 2) 𝓘(Real, Real) (H D) p = 0 ↔
          mfderiv (𝓡 2) 𝓘(Real, Real) h p = 0) ∧
        InjOn (H D) S ∧ (∀ q ∈ C, |H D q - h q| < ε) ∧
        (∀ q ∈ C, q ∉ S -> H D q = h q) ∧
        ∀ q ∈ C, H D =ᶠ[𝓝 q] (fun x => h x + (H D q - h q)) := by
    intro S hS
    induction S, hS using Set.Finite.induction_on with
    | empty =>
      intro _
      refine ⟨Diffeomorph.refl (𝓡 3) E3 ∞,
        ⟨∅, isCompact_empty, fun _ _ => rfl⟩,
        fun _ => Iff.rfl, injOn_empty _, ?_, fun _ _ _ => rfl, ?_⟩
      · intro q _
        simpa [H, h] using hε
      · intro q _
        exact Eventually.of_forall (by simp [H, h])
    | @insert p S hpS hS ih =>
      intro hSC
      have hpC : p ∈ C := hSC (mem_insert p S)
      have eAM : S ⊆ C := (subset_insert p S).trans hSC
      obtain ⟨D, hDc, aFj, hinj, cQ, nT, acP⟩ := ih eAM
      have hDf : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞
          (fun q => D (f q)) := hf.emA D.isLocalDiffeomorph
            (D.injective.comp hf.isEmbedding.injective)
      have zXP := qyU
        aM4 (fun q hq => (aFj q).mp hq)
        (fun q hq => ⟨H D q - h q, acP q ((aFj q).mp hq)⟩)
      have hpD : mfderiv (𝓡 2) 𝓘(Real, Real) (H D) p = 0 := (aFj p).mpr hpC
      obtain ⟨e, σ, hσ, he0, hep, he, hei, zF⟩ := zXP p hpD
      obtain ⟨L, a, dQ, hL, ha, kO, _, _, b7n, mxn, zXQ, zXR⟩ :=
        zXK hDf v p hpD
          e he0 hep he hei σ hσ zF hε (hS.image (H D))
      let D' := D.trans (dQ 1)
      have hpoint : H D' =ᶠ[𝓝 p] (fun q => H D q + a) := by
        simpa [H, D'] using zXQ 1
      have abZ (q : S2) (hq : q ∈ C) (hqp : q ≠ p) :
          H D' =ᶠ[𝓝 q] H D := zXR q ((aFj q).mpr hq) hqp 1
      have heq (q : S2) (hq : q ∈ C) (hqp : q ≠ p) : H D' q = H D q :=
        (abZ q hq hqp).eq_of_nhds
      have gO6 (q : S2) (hq : q ∈ S) : H D' q = H D q :=
        heq q (eAM hq) (fun heq => hpS (heq ▸ hq))
      have mxo : H D' p = H D p + a := hpoint.eq_of_nhds
      refine ⟨D', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · obtain ⟨K, hK, cDa⟩ := hDc
        refine ⟨K ∪ L, hK.union hL, fun y hy => ?_⟩
        change dQ 1 (D y) = y
        rw [cDa y (fun hyK => hy (Or.inl hyK)), b7n 1 y (fun hyL => hy (Or.inr hyL))]
      · intro q
        exact (mxn 1 q).trans (aFj q)
      · apply (injOn_insert hpS).mpr
        constructor
        · intro x hx y hy hxy
          exact hinj hx hy (by simpa only [gO6 x hx, gO6 y hy] using hxy)
        · rintro ⟨q, hq, hqp⟩
          apply kO
          refine ⟨q, hq, ?_⟩
          exact (gO6 q hq).symm.trans (hqp.trans mxo)
      · intro q hq
        by_cases hqp : q = p
        · subst q
          simpa only [mxo, nT p hpC hpS, add_sub_cancel_left] using ha
        · simpa only [heq q hq hqp] using cQ q hq
      · intro q hq hqS
        have hqp : q ≠ p := fun heq => hqS (Or.inl heq)
        exact (heq q hq hqp).trans (nT q hq (fun zXS => hqS (Or.inr zXS)))
      · intro q hq
        by_cases hqp : q = p
        · subst q
          filter_upwards [hpoint, acP p hpC] with x hx hx'
          rw [hx, hx', mxo]
          ring
        · filter_upwards [abZ q hq hqp, acP q hq] with x hx hx'
          rw [hx, hx', heq q hq hqp]
  obtain ⟨D, hDc, aFj, hinj, cQ, _, acP⟩ := haux C hfinite subset_rfl
  exact ⟨D, hDc, aFj, hinj, cQ, acP⟩
theorem zVq
    (f : sphere (0 : Qa Real (Fin 3)) 1 -> Qa Real (Fin 3))
    (hf : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    {ε : Real} (hε : 0 < ε) :
    ∃ (v : sphere (0 : Qa Real (Fin 3)) 1)
      (D : Qk (𝓡 3) (𝓡 3)
        (Qa Real (Fin 3)) (Qa Real (Fin 3)) ∞),
      (∃ K : Set (Qa Real (Fin 3)), IsCompact K ∧
        ∀ y ∉ K, D y = y) ∧
      _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (fun p => D (f p)) ∧
      {p : sphere (0 : Qa Real (Fin 3)) 1 |
        mfderiv (𝓡 2) 𝓘(Real, Real)
          (fun q => inner Real (v : Qa Real (Fin 3)) (f q)) p = 0}.Finite ∧
      (∀ p : sphere (0 : Qa Real (Fin 3)) 1,
        mfderiv (𝓡 2) 𝓘(Real, Real)
          (fun q => inner Real (v : Qa Real (Fin 3)) (D (f q))) p = 0 ↔
        mfderiv (𝓡 2) 𝓘(Real, Real)
          (fun q => inner Real (v : Qa Real (Fin 3)) (f q)) p = 0) ∧
      InjOn (fun p => inner Real (v : Qa Real (Fin 3)) (D (f p)))
        {p : sphere (0 : Qa Real (Fin 3)) 1 |
          mfderiv (𝓡 2) 𝓘(Real, Real)
            (fun q => inner Real (v : Qa Real (Fin 3)) (f q)) p = 0} ∧
      (∀ p : sphere (0 : Qa Real (Fin 3)) 1,
        mfderiv (𝓡 2) 𝓘(Real, Real)
          (fun q => inner Real (v : Qa Real (Fin 3)) (f q)) p = 0 ->
        |inner Real (v : Qa Real (Fin 3)) (D (f p)) -
          inner Real (v : Qa Real (Fin 3)) (f p)| < ε) ∧
      ∀ p : sphere (0 : Qa Real (Fin 3)) 1,
        mfderiv (𝓡 2) 𝓘(Real, Real)
          (fun q => inner Real (v : Qa Real (Fin 3)) (D (f q))) p = 0 ->
        ∃ (e : Qd (Qa Real (Fin 2))
            (sphere (0 : Qa Real (Fin 3)) 1)) (σ : Fin 2 -> Real),
          (∀ i, σ i = -1 ∨ σ i = 1) ∧ 0 ∈ e.source ∧ e 0 = p ∧
          Qf (𝓡 2) (𝓡 2) ∞ e e.source ∧
          Qf (𝓡 2) (𝓡 2) ∞ e.symm e.target ∧
          ∀ x ∈ e.source,
            inner Real (v : Qa Real (Fin 3)) (D (f (e x))) =
              inner Real (v : Qa Real (Fin 3)) (D (f p)) +
                ∑ i : Fin 2, σ i * x i ^ 2 := by
  obtain ⟨v, hfinite, aM4⟩ := zIj f hf
  obtain ⟨D, hDc, aFj, hinj, cQ, acP⟩ :=
    zXO hf v hfinite aM4 hε
  have hDf : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞
      (fun p => D (f p)) := hf.emA D.isLocalDiffeomorph
        (D.injective.comp hf.isEmbedding.injective)
  refine ⟨v, D, hDc, hDf, hfinite, aFj, hinj, cQ, ?_⟩
  apply qyU aM4
    (fun p hp => (aFj p).mp hp)
  intro p hp
  exact ⟨_, acP p ((aFj p).mp hp)⟩
end Poincare.Manifold.kG
end
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Terminal
open ahp
private abbrev E2 := Qa Real (Fin 2)
private theorem zB0
    (F : Real × E2 → E2) (hF : Qj F)
    {C O : Set E2} (hC : IsCompact C) (hO : IsOpen O)
    (hzero : ∀ x ∈ C, F (0, x) ∈ O) :
    ∃ δ > 0, ∀ t : Real, |t| ≤ δ → ∀ x ∈ C, F (t, x) ∈ O := by
  obtain ⟨T, V, hT, _, h0T, hCV, hTV⟩ := generalized_tube_lemma
    (isCompact_singleton : IsCompact ({0} : Set Real)) hC (hO.preimage hF)
    (by rintro ⟨t, x⟩ ⟨ht, hx⟩; have ht0 : t = 0 := ht; subst t; exact hzero x hx)
  obtain ⟨δ, hδ, hδT⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hT.mem_nhds (h0T rfl))
  refine ⟨δ, hδ, ?_⟩
  intro t ht x hx
  apply hTV (a := (t, x))
  refine ⟨hδT ?_, hCV hx⟩
  simpa only [mem_closedBall, Real.dist_eq, sub_zero] using ht
theorem qqn
    (Q : Real → Qk (𝓡 2) (𝓡 2) E2 E2 ∞)
    (hQi : Qj (fun z : Real × E2 => (Q z.1).symm z.2))
    {C O : Set E2} (hC : IsCompact C) (hO : IsOpen O)
    (hzero : C ⊆ Q 0 '' O) :
    ∃ δ > 0, ∀ t : Real, |t| ≤ δ → C ⊆ Q t '' O := by
  obtain ⟨δ, hδ, hδO⟩ := zB0 _ hQi hC hO (by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hzero hx
    simpa only [(Q 0).symm_apply_apply] using hy)
  refine ⟨δ, hδ, ?_⟩
  intro t ht x hx
  exact ⟨(Q t).symm x, hδO t ht x hx, (Q t).apply_symm_apply x⟩
end Poincare.Manifold.kG.akl.Terminal
end
end
section
open Set
namespace Poincare.Manifold.kG.Plane
section Update
variable {E : Type*} {n : ℕ}
def eeZ (p : Polygon E n) (k : Fin n) (x : E) : Polygon E n :=
  ⟨Function.update p.vertices k x⟩
theorem eYJ (p : Polygon E n) (k : Fin n) (x : E) :
    eeZ p k x k = x := by
  simp [eeZ]
theorem deU (p : Polygon E n) (k : Fin n) (x : E)
    {j : Fin n} (hj : j ≠ k) : eeZ p k x j = p j := by
  exact Function.update_of_ne hj _ _
theorem zEW (p : Polygon E n) (k : Fin n) :
    eeZ p k (p k) = p := by
  cases p
  simp [eeZ]
end Update
variable {E : Type*} [Qb E] [Qc ℝ E]
  {n : ℕ} {p : Polygon E n}
theorem amq.gOn (hp : amq p)
    (k : Fin n) (had : eez p k) (j : Fin n) :
    p j ∈ aBo p k ↔
      j = k ∨ j = (finRotate n).symm k ∨ j = finRotate n k := by
  constructor
  · intro hj
    have hC : p j ∈ aBo p k ∩ p.boundary ℝ :=
      ⟨hj, cDn p j⟩
    change aBo p k ∩ p.boundary ℝ = _ at had
    rw [had] at hC
    rcases hC with hC | hC
    · have he : p j ∈ p.edgeSet ℝ ((finRotate n).symm k) := by
        rw [aRu, Equiv.apply_symm_apply, segment_symm]
        exact hC
      rcases (hp.aVV j _).mp he with hjp | hjk
      · exact Or.inr (Or.inl hjp)
      · exact Or.inl (by simpa only [Equiv.apply_symm_apply] using hjk)
    · exact ((hp.aVV j k).mp
        ((aRu p k).symm ▸ hC)).elim Or.inl (Or.inr ∘ Or.inr)
  · intro hj
    apply subset_convexHull ℝ _
    rcases hj with rfl | rfl | rfl <;> simp
theorem amq.ee0 (hp : amq p)
    (k : Fin n) (had : eez p k) (i : Fin n)
    (hik : i ≠ k) (hip : i ≠ (finRotate n).symm k) :
    aBo p k ∩ p.edgeSet ℝ i ⊆
      {p ((finRotate n).symm k), p (finRotate n k)} ∩ {p i, p (finRotate n i)} := by
  rintro z ⟨hzT, hzi⟩
  have hzk : z ≠ p k := by
    intro heq
    have hki := (hp.aVV k i).mp (heq ▸ hzi)
    rcases hki with hki | hki
    · exact hik hki.symm
    · apply hip
      simpa only [Equiv.symm_apply_apply] using (congrArg (finRotate n).symm hki).symm
  have hC : z ∈ aBo p k ∩ p.boundary ℝ :=
    ⟨hzT, bGN p i hzi⟩
  change aBo p k ∩ p.boundary ℝ = _ at had
  rw [had] at hC
  rcases hC with hC | hC
  · have zE6 : z ∈ p.edgeSet ℝ ((finRotate n).symm k) := by
      rw [aRu, Equiv.apply_symm_apply, segment_symm]
      exact hC
    have rP := hp.bt3 _ i hip.symm ⟨zE6, hzi⟩
    rw [Equiv.apply_symm_apply] at rP
    exact ⟨Or.inl (rP.1.resolve_right hzk), rP.2⟩
  · have rP := hp.bt3 k i hik.symm
      ⟨(aRu p k).symm ▸ hC, hzi⟩
    exact ⟨Or.inr (rP.1.resolve_left hzk), rP.2⟩
theorem amq.mso (hp : amq p)
    (k : Fin n) (had : eez p k) (x : E)
    (hxT : x ∈ aBo p k)
    (hxa : x ≠ p ((finRotate n).symm k)) (hxb : x ≠ p (finRotate n k))
    (hinter : segment ℝ x (p ((finRotate n).symm k)) ∩
      segment ℝ x (p (finRotate n k)) = {x}) :
    amq (eeZ p k x) := by
  let q := eeZ p k x
  have hpk : (finRotate n).symm k ≠ k := by
    intro h
    have alH := congrArg (finRotate n) h
    rw [Equiv.apply_symm_apply] at alH
    exact hp.hasNondegenerateEdges k (congrArg p alH)
  have hsk : finRotate n k ≠ k :=
    fun h => hp.hasNondegenerateEdges k (congrArg p h.symm)
  have hqk : q k = x := eYJ p k x
  have btg (j : Fin n) (hj : j ≠ k) : q j = p j :=
    deU p k x hj
  have eYL : q ((finRotate n).symm k) = p ((finRotate n).symm k) := btg _ hpk
  have eYM : q (finRotate n k) = p (finRotate n k) := btg _ hsk
  have bpk (i : Fin n) (hik : i ≠ k) (hip : i ≠ (finRotate n).symm k) :
      q i = p i ∧ q (finRotate n i) = p (finRotate n i) := by
    refine ⟨btg i hik, btg _ ?_⟩
    intro h
    apply hip
    simpa only [Equiv.symm_apply_apply] using congrArg (finRotate n).symm h
  have bH1 (i : Fin n) (hik : i ≠ k) (hip : i ≠ (finRotate n).symm k) :
      q.edgeSet ℝ i = p.edgeSet ℝ i := by
    rw [aRu, (bpk i hik hip).1,
      (bpk i hik hip).2, aRu]
  have msq : q.edgeSet ℝ ((finRotate n).symm k) =
      segment ℝ x (p ((finRotate n).symm k)) := by
    rw [aRu, Equiv.apply_symm_apply, eYL, hqk, segment_symm]
  have msr : q.edgeSet ℝ k = segment ℝ x (p (finRotate n k)) := by
    rw [aRu, hqk, eYM]
  have haT : p ((finRotate n).symm k) ∈ aBo p k :=
    subset_convexHull ℝ _ (by simp)
  have hbT : p (finRotate n k) ∈ aBo p k :=
    subset_convexHull ℝ _ (by simp)
  have hA : segment ℝ x (p ((finRotate n).symm k)) ⊆ aBo p k :=
    (convex_convexHull ℝ _).segment_subset hxT haT
  have hB : segment ℝ x (p (finRotate n k)) ⊆ aBo p k :=
    (convex_convexHull ℝ _).segment_subset hxT hbT
  have aF3 (j : Fin n) (hj : j ≠ k) : x ≠ p j := by
    intro h
    have aij := (hp.gOn k had j).mp (h ▸ hxT)
    rcases aij with aij | aij | aij
    · exact hj aij
    · exact hxa (h.trans (congrArg p aij))
    · exact hxb (h.trans (congrArg p aij))
  have a2U (i j : Fin n) (hi : i = (finRotate n).symm k ∨ i = k)
      (hjk : j ≠ k) (hjp : j ≠ (finRotate n).symm k) :
      q.edgeSet ℝ i ∩ q.edgeSet ℝ j ⊆
        {q i, q (finRotate n i)} ∩ {q j, q (finRotate n j)} := by
    rcases hi with hi | hi
    · subst i
      rintro z ⟨hzA, hzj⟩
      rw [msq] at hzA
      rw [bH1 j hjk hjp] at hzj
      have rP := hp.ee0 k had j hjk hjp ⟨hA hzA, hzj⟩
      have mss : z ≠ p (finRotate n k) := by
        intro h
        have hbA : p (finRotate n k) ∈ segment ℝ x (p ((finRotate n).symm k)) := h ▸ hzA
        have hbx : p (finRotate n k) ∈ ({x} : Set E) :=
          hinter ▸ ⟨hbA, right_mem_segment ℝ _ _⟩
        exact hxb (mem_singleton_iff.mp hbx).symm
      have hza := rP.1.resolve_right mss
      refine ⟨Or.inl ?_, ?_⟩
      · rw [eYL]
        exact hza
      · simpa only [(bpk j hjk hjp).1, (bpk j hjk hjp).2] using rP.2
    · subst i
      rintro z ⟨hzB, hzj⟩
      rw [msr] at hzB
      rw [bH1 j hjk hjp] at hzj
      have rP := hp.ee0 k had j hjk hjp ⟨hB hzB, hzj⟩
      have mst : z ≠ p ((finRotate n).symm k) := by
        intro h
        have haB : p ((finRotate n).symm k) ∈ segment ℝ x (p (finRotate n k)) := h ▸ hzB
        have hax : p ((finRotate n).symm k) ∈ ({x} : Set E) :=
          hinter ▸ ⟨right_mem_segment ℝ _ _, haB⟩
        exact hxa (mem_singleton_iff.mp hax).symm
      have hzb := rP.1.resolve_left mst
      refine ⟨Or.inr ?_, ?_⟩
      · rw [eYM]
        exact hzb
      · simpa only [(bpk j hjk hjp).1, (bpk j hjk hjp).2] using rP.2
  refine ⟨hp.three_le, ?_, ?_⟩
  · intro i j hij
    by_cases hik : i = k
    · subst i
      by_cases hjk : j = k
      · exact hjk.symm
      · exact (aF3 j hjk (hqk.symm.trans (hij.trans (btg j hjk)))).elim
    · by_cases hjk : j = k
      · subst j
        exact (aF3 i hik (hqk.symm.trans (hij.symm.trans (btg i hik)))).elim
      · exact hp.aTP ((btg i hik).symm.trans (hij.trans (btg j hjk)))
  · intro i j hij z hz
    change z ∈ {q i, q (finRotate n i)} ∩ {q j, q (finRotate n j)}
    change z ∈ q.edgeSet ℝ i ∩ q.edgeSet ℝ j at hz
    by_cases hi : i = (finRotate n).symm k ∨ i = k
    · by_cases hj : j = (finRotate n).symm k ∨ j = k
      · rcases hi with hi | hi <;> rcases hj with hj | hj
        · exact (hij (hi.trans hj.symm)).elim
        · subst i
          subst j
          have hzx : z ∈ ({x} : Set E) :=
            hinter ▸ (by simpa only [msq, msr] using hz)
          change z = x at hzx
          simp only [Equiv.apply_symm_apply, eYL, hqk, eYM]
          exact ⟨Or.inr hzx, Or.inl hzx⟩
        · subst i
          subst j
          have hswap : z ∈ q.edgeSet ℝ ((finRotate n).symm k) ∩ q.edgeSet ℝ k :=
            ⟨hz.2, hz.1⟩
          rw [msq, msr] at hswap
          have hzx : z ∈ ({x} : Set E) := hinter ▸ hswap
          change z = x at hzx
          simp only [Equiv.apply_symm_apply, eYL, hqk, eYM]
          exact ⟨Or.inl hzx, Or.inr hzx⟩
        · exact (hij (hi.trans hj.symm)).elim
      · exact a2U i j hi (not_or.mp hj).2 (not_or.mp hj).1 hz
    · by_cases hj : j = (finRotate n).symm k ∨ j = k
      · have h := a2U j i hj (not_or.mp hi).2 (not_or.mp hi).1 ⟨hz.2, hz.1⟩
        exact ⟨h.2, h.1⟩
      · have hi' := not_or.mp hi
        have hj' := not_or.mp hj
        rw [bH1 i hi'.2 hi'.1, bH1 j hj'.2 hj'.1] at hz
        simpa only [(bpk i hi'.2 hi'.1).1, (bpk i hi'.2 hi'.1).2,
          (bpk j hj'.2 hj'.1).1, (bpk j hj'.2 hj'.1).2] using
          hp.bt3 i j hij hz
end Poincare.Manifold.kG.Plane
end
section
open Set
namespace Poincare.Manifold.kG.Plane
variable {E : Type*} [Qb E] [Qc ℝ E] {n : ℕ}
  {p : Polygon E n}
theorem amq.j6V
    (hp : amq p) (k : Fin n) (f : E ≃ᴬ[ℝ] (ℝ × ℝ))
    (hfk : f (p k) = (0, 0))
    (hfp : f (p ((finRotate n).symm k)) = (1, 0))
    (hfs : f (p (finRotate n k)) = (0, 1))
    (i : Fin n) (hik : i ≠ k) (hip : i ≠ (finRotate n).symm k) :
    segment ℝ (f (p i)) (f (p (finRotate n i))) ∩ by5 ⊆
      {(1, 0), (0, 1)} := by
  have himage (a b : E) : f '' segment ℝ a b = segment ℝ (f a) (f b) :=
    image_segment ℝ f.toAffineEquiv.toAffineMap a b
  have wL (a b w : E) (hw : f w ∈ segment ℝ (f a) (f b)) :
      w ∈ segment ℝ a b := by
    rw [← himage] at hw
    obtain ⟨v, hv, heq⟩ := hw
    exact f.injective heq ▸ hv
  intro z hz
  rw [← himage] at hz
  obtain ⟨⟨w, hw, rfl⟩, hwC⟩ := hz
  have hwi : w ∈ p.edgeSet ℝ i := by
    rw [aRu]
    exact hw
  have hwk : w ≠ p k := by
    intro heq
    rw [heq] at hwi
    rcases (hp.aVV k i).mp hwi with hki | hki
    · exact hik hki.symm
    · exact hip ((finRotate n).injective
        (hki.symm.trans ((finRotate n).apply_symm_apply k).symm))
  rcases hwC with hwC | hwC
  · rw [← hfk, ← hfp] at hwC
    have hwp : w ∈ p.edgeSet ℝ ((finRotate n).symm k) := by
      rw [aRu, (finRotate n).apply_symm_apply, segment_symm]
      exact wL _ _ _ hwC
    rcases (hp.bt3 i _ hip ⟨hwi, hwp⟩).2 with heq | heq
    · exact Or.inl (by rw [heq, hfp])
    · exact (hwk (by
        simpa only [mem_singleton_iff, (finRotate n).apply_symm_apply] using heq)).elim
  · rw [← hfk, ← hfs] at hwC
    have b5C : w ∈ p.edgeSet ℝ k := by
      rw [aRu]
      exact wL _ _ _ hwC
    rcases (hp.bt3 i k hik ⟨hwi, b5C⟩).2 with heq | heq
    · exact (hwk heq).elim
    · right
      change f w = (0, 1)
      rw [heq, hfs]
theorem amq.eYN (hp : amq p)
    (k : Fin n) (f : E ≃ᴬ[ℝ] (ℝ × ℝ)) (hfk : f (p k) = (0, 0))
    (hfp : f (p ((finRotate n).symm k)) = (1, 0))
    (hfs : f (p (finRotate n k)) = (0, 1))
    (j : Fin n) (hjk : j ≠ k) (hjp : j ≠ (finRotate n).symm k)
    (hjs : j ≠ finRotate n k) (hjT : f (p j) ∈ aFX) :
    0 < (f (p j)).1 ∧ 0 < (f (p j)).2 := by
  have wL (a b : E) (h : f (p j) ∈ segment ℝ (f a) (f b)) :
      p j ∈ segment ℝ a b := by
    have him := image_segment ℝ f.toAffineEquiv.toAffineMap a b
    change f '' segment ℝ a b = segment ℝ (f a) (f b) at him
    rw [← him] at h
    obtain ⟨w, hw, heq⟩ := h
    exact f.injective heq ▸ hw
  have hjC : f (p j) ∉ by5 := by
    rintro (h | h)
    · rw [← hfk, ← hfp] at h
      have f3x : p j ∈ p.edgeSet ℝ ((finRotate n).symm k) := by
        rw [aRu, (finRotate n).apply_symm_apply, segment_symm]
        exact wL _ _ h
      rcases (hp.aVV j _).mp f3x with heq | heq
      · exact hjp heq
      · exact hjk (by simpa only [(finRotate n).apply_symm_apply] using heq)
    · rw [← hfk, ← hfs] at h
      have f3x : p j ∈ p.edgeSet ℝ k := by
        rw [aRu]
        exact wL _ _ h
      exact ((hp.aVV j k).mp f3x).elim hjk hjs
  constructor
  · by_contra! h
    have heq : (f (p j)).1 = 0 := le_antisymm h hjT.1
    exact hjC ((b7q _).mpr (Or.inr ⟨heq, hjT.2.1, by linarith [hjT.2.2]⟩))
  · by_contra! h
    have heq : (f (p j)).2 = 0 := le_antisymm h hjT.2.1
    exact hjC ((b7q _).mpr (Or.inl ⟨hjT.1, by linarith [hjT.2.2], heq⟩))
theorem amq.zE7
    (hp : amq p) (k : Fin n) (f : E ≃ᴬ[ℝ] (ℝ × ℝ))
    (hfk : f (p k) = (0, 0))
    (hfp : f (p ((finRotate n).symm k)) = (1, 0))
    (hfs : f (p (finRotate n k)) = (0, 1))
    (j : Fin n) (hjk : j ≠ k) (hjp : j ≠ (finRotate n).symm k)
    (hjs : j ≠ finRotate n k) (hjT : f (p j) ∈ aFX)
    (hmin : ∀ l, l ≠ k → l ≠ (finRotate n).symm k → l ≠ finRotate n k →
      f (p l) ∈ aFX → (f (p j)).1 + (f (p j)).2 ≤ (f (p l)).1 + (f (p l)).2) :
    Disjoint (openSegment ℝ (p k) (p j)) (p.boundary ℝ) := by
  have hpos := hp.eYN k f hfk hfp hfs j hjk hjp hjs hjT
  apply Set.disjoint_left.mpr
  intro z hz hzB
  rw [openSegment_eq_image_lineMap] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  let z := AffineMap.lineMap (p k) (p j) t
  have hfz : f z = (t * (f (p j)).1, t * (f (p j)).2) := by
    have h := f.toAffineEquiv.toAffineMap.apply_lineMap (p k) (p j) t
    change f z = AffineMap.lineMap (f (p k)) (f (p j)) t at h
    rw [h, hfk]
    ext <;> simp [AffineMap.lineMap_apply_module]
  have hzx : 0 < (f z).1 := by rw [hfz]; exact mul_pos ht.1 hpos.1
  have hzy : 0 < (f z).2 := by rw [hfz]; exact mul_pos ht.1 hpos.2
  have hzH : (f z).1 + (f z).2 < (f (p j)).1 + (f (p j)).2 := by
    rw [hfz]
    dsimp only
    nlinarith [mul_pos (sub_pos.mpr ht.2) (add_pos hpos.1 hpos.2)]
  have hzT : f z ∈ interior aFX := by
    rw [coj]
    exact ⟨hzx, hzy, hzH.trans_le hjT.2.2⟩
  have hzC : f z ∉ by5 := by
    intro h
    rcases (b7q _).mp h with h | h
    · exact hzy.ne' h.2.2
    · exact hzx.ne' h.1
  obtain ⟨i, hi⟩ := (cK0 p z).mp hzB
  have himage (l : Fin n) :
      f '' p.edgeSet ℝ l = segment ℝ (f (p l)) (f (p (finRotate n l))) := by
    rw [aRu]
    exact image_segment ℝ f.toAffineEquiv.toAffineMap _ _
  have hzi : f z ∈ segment ℝ (f (p i)) (f (p (finRotate n i))) := by
    rw [← himage]
    exact mem_image_of_mem f hi
  have hik : i ≠ k := by
    intro heq
    rw [heq, hfk, hfs] at hzi
    exact hzC (Or.inr hzi)
  have hip : i ≠ (finRotate n).symm k := by
    intro heq
    rw [heq, (finRotate n).apply_symm_apply, hfp, hfk, segment_symm] at hzi
    exact hzC (Or.inl hzi)
  obtain ⟨c, hc, hcT, hcH⟩ := iIk hzi hzT
    (hp.j6V k f hfk hfp hfs i hik hip)
  obtain ⟨l, hcl⟩ : ∃ l : Fin n, c = f (p l) := by
    rcases hc with hc | hc
    · exact ⟨i, hc⟩
    · exact ⟨finRotate n i, hc⟩
  rw [hcl] at hcT hcH
  have aae := hcT
  rw [coj] at aae
  have hlk : l ≠ k := by
    intro heq
    rw [heq, hfk] at aae
    exact (lt_irrefl 0) aae.1
  have hlp : l ≠ (finRotate n).symm k := by
    intro heq
    rw [heq, hfp] at aae
    exact (lt_irrefl 0) aae.2.1
  have hls : l ≠ finRotate n k := by
    intro heq
    rw [heq, hfs] at aae
    exact (lt_irrefl 0) aae.1
  exact (not_lt_of_ge (hmin l hlk hlp hls (interior_subset hcT))) (hcH.trans_lt hzH)
theorem amq.zE8
    [FiniteDimensional ℝ E] (hp : amq p)
    (hdim : Module.finrank ℝ E = 2) (k : Fin n)
    (hli : LinearIndependent ℝ
      ![p ((finRotate n).symm k) - p k, p (finRotate n k) - p k])
    (X : E →L[ℝ] ℝ) (hX : Function.Surjective X)
    (hsupport : ∀ l, X (p k) ≤ X (p l))
    (guq : ∃ j, j ≠ k ∧ j ≠ (finRotate n).symm k ∧ j ≠ finRotate n k ∧
      p j ∈ convexHull ℝ {p k, p ((finRotate n).symm k), p (finRotate n k)}) :
    ∃ j, j ≠ k ∧ j ≠ (finRotate n).symm k ∧ j ≠ finRotate n k ∧
      openSegment ℝ (p k) (p j) ⊆ awZ p ∧
      segment ℝ (p k) (p j) ⊆ closure (awZ p) := by
  classical
  obtain ⟨f, hfk, hfp, hfs, r, hr, hr1, dmA, _⟩ :=
    hp.qsy hdim k hli X hX hsupport
  have hnorm :
      f '' convexHull ℝ {p k, p ((finRotate n).symm k), p (finRotate n k)} =
        aFX := by
    have him := f.toAffineEquiv.toAffineMap.image_convexHull
      {p k, p ((finRotate n).symm k), p (finRotate n k)}
    change f '' convexHull ℝ {p k, p ((finRotate n).symm k), p (finRotate n k)} =
      convexHull ℝ (f '' {p k, p ((finRotate n).symm k), p (finRotate n k)}) at him
    rw [him, image_insert_eq, image_insert_eq, image_singleton, hfk, hfp, hfs,
      ← f3y]
  let S := Finset.univ.filter fun l =>
    l ≠ k ∧ l ≠ (finRotate n).symm k ∧ l ≠ finRotate n k ∧ f (p l) ∈ aFX
  have hS (l : Fin n) : l ∈ S ↔
      l ≠ k ∧ l ≠ (finRotate n).symm k ∧ l ≠ finRotate n k ∧ f (p l) ∈ aFX := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  have hSne : S.Nonempty := by
    obtain ⟨l, hlk, hlp, hls, hlT⟩ := guq
    refine ⟨l, (hS l).mpr ⟨hlk, hlp, hls, ?_⟩⟩
    rw [← hnorm]
    exact mem_image_of_mem f hlT
  obtain ⟨j, hjS, fTV⟩ := S.exists_min_image (fun l => (f (p l)).1 + (f (p l)).2) hSne
  obtain ⟨hjk, hjp, hjs, hjT⟩ := (hS j).mp hjS
  have hpos := hp.eYN k f hfk hfp hfs j hjk hjp hjs hjT
  have hdis := hp.zE7
    k f hfk hfp hfs j hjk hjp hjs hjT
    (fun l hlk hlp hls hlT => fTV l ((hS l).mpr ⟨hlk, hlp, hls, hlT⟩))
  have ht : r / 2 ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith
  let z := AffineMap.lineMap (p k) (p j) (r / 2)
  have cSD : z ∈ openSegment ℝ (p k) (p j) := lineMap_mem_openSegment ℝ _ _ ht
  have hfz : f z = (r / 2 * (f (p j)).1, r / 2 * (f (p j)).2) := by
    have h := f.toAffineEquiv.toAffineMap.apply_lineMap (p k) (p j) (r / 2)
    change f z = AffineMap.lineMap (f (p k)) (f (p j)) (r / 2) at h
    rw [h, hfk]
    ext <;> simp [AffineMap.lineMap_apply_module]
  have hbound (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) : r / 2 * a ∈ Ioo 0 r := by
    refine ⟨mul_pos ht.1 ha, ?_⟩
    have hle := mul_le_mul_of_nonneg_left ha1 ht.1.le
    nlinarith
  have hzI : z ∈ awZ p := by
    apply dmA
    change f z ∈ Ioo 0 r ×ˢ Ioo 0 r
    rw [hfz]
    exact ⟨hbound _ hpos.1 (by linarith [hjT.2.1, hjT.2.2]),
      hbound _ hpos.2 (by linarith [hjT.1, hjT.2.2])⟩
  obtain ⟨hI, hO, _, _, hIO, hcover, _⟩ := hp.cK2 hdim
  have lU : openSegment ℝ (p k) (p j) ⊆ awZ p := by
    apply IsPreconnected.subset_left_of_subset_union hI hO hIO
    · rw [hcover]
      intro w hw
      exact Set.disjoint_left.mp hdis hw
    · exact ⟨z, cSD, hzI⟩
    · exact (convex_openSegment (𝕜 := ℝ) (p k) (p j)).isPreconnected
  exact ⟨j, hjk, hjp, hjs, lU,
    segment_subset_closure_openSegment.trans (closure_mono lU)⟩
end Poincare.Manifold.kG.Plane
end
section
open Set
open scoped BigOperators
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qc ℝ E]
  {K : SimplicialComplex ℝ E} {f : E → ℝ}
private theorem rfi (hf : K.n9 f)
    {s : Finset E} (hs : s ∈ K.faces) (A : Set E) :
    f (s.br3 A) = ∑ v ∈ s, s.cWB A v * f v := by
  have hne := K.nonempty_of_mem_faces hs
  have hsum := s.m1T hne A
  have hx : s.br3 A ∈ convexHull ℝ (s : Set E) :=
    Finset.mem_convexHull'.mpr ⟨s.cWB A,
      fun v _ => (s.rfj hne A v).le, hsum, rfl⟩
  obtain ⟨a, ha⟩ := hf s hs
  have hmap := s.map_affineCombination id (s.cWB A) hsum a.toAffineMap
  simp only [Finset.affineCombination_eq_linear_combination _ _ _ hsum,
    id_eq, Function.comp_apply, smul_eq_mul] at hmap
  change a (s.br3 A) = ∑ v ∈ s, s.cWB A v * a v at hmap
  rw [ha hx, hmap]
  apply Finset.sum_congr rfl
  intro v hv
  rw [ha (subset_convexHull ℝ _ hv)]
theorem n9.gWp (hf : K.n9 f)
    {s : Finset E} (hs : s ∈ K.faces) (A : Set E) (b : ℝ)
    (hb : ∀ v ∈ s, f v = b) : f (s.br3 A) = b := by
  rw [rfi hf hs A]
  calc
    _ = ∑ v ∈ s, s.cWB A v * b :=
      Finset.sum_congr rfl (fun v hv => congrArg (s.cWB A v * ·) (hb v hv))
    _ = b := by
      rw [← Finset.sum_mul, s.m1T (K.nonempty_of_mem_faces hs) A, one_mul]
theorem n9.kl1 (hf : K.n9 f)
    {s : Finset E} (hs : s ∈ K.faces) (A : Set E) :
    letI : DecidablePred (fun x : E => x ∈ A) := fun _ => Classical.propDecidable _
    (s.filter (fun x => x ∈ A)).Nonempty ∧
      (s.filter (fun x => x ∉ A)).Nonempty →
    (∀ v ∈ s, (v ∈ A → f v = 1) ∧ (v ∉ A → f v = 0)) →
    f (s.br3 A) = (1 / 2 : ℝ) := by
  classical
  intro hm ae5
  rw [rfi hf hs A]
  have hp : ((s.filter (fun x => x ∈ A)).card : ℝ) ≠ 0 := by
    exact_mod_cast hm.1.card_pos.ne'
  calc
    _ = ∑ v ∈ s, if v ∈ A then
        (1 / 2 : ℝ) * ((s.filter (fun x => x ∈ A)).card : ℝ)⁻¹ else 0 := by
      apply Finset.sum_congr rfl
      intro v hv
      by_cases hA : v ∈ A
      · rw [(ae5 v hv).1 hA]
        simp only [Finset.cWB, if_pos hm, if_pos hA, mul_one]
      · rw [(ae5 v hv).2 hA]
        simp only [if_neg hA, mul_zero]
    _ = (1 / 2 : ℝ) := by
      simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
      calc
        _ = (1 / 2 : ℝ) * (((s.filter (fun x => x ∈ A)).card : ℝ) *
            ((s.filter (fun x => x ∈ A)).card : ℝ)⁻¹) := by ring
        _ = (1 / 2 : ℝ) := by rw [mul_inv_cancel₀ hp, mul_one]
theorem abx3 [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) (A : Set E) :
    ∃ f : E → ℝ, K.n9 f ∧
      (∀ v ∈ K.vertices, (v ∈ A → f v = 1) ∧ (v ∉ A → f v = 0)) ∧
      MapsTo f K.space (Icc (0 : ℝ) 1) := by
  classical
  let b : E → ℝ := fun v => if v ∈ A then 1 else 0
  obtain ⟨f, hf, hv⟩ := K.cMj b
  have ae5 (v : E) (hvK : v ∈ K.vertices) :
      (v ∈ A → f v = 1) ∧ (v ∉ A → f v = 0) := by
    rw [hv hvK]
    exact ⟨fun h => if_pos h, fun h => if_neg h⟩
  refine ⟨f, hf, ae5, ?_⟩
  intro x hx
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
  obtain ⟨a, ha⟩ := hf s hs
  have am4 : (s : Set E) ⊆ a ⁻¹' Icc (0 : ℝ) 1 := by
    intro v hv
    have hvK : v ∈ K.vertices := K.down_closed hs
      (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
    change a v ∈ Icc (0 : ℝ) 1
    rw [← ha (subset_convexHull ℝ _ hv)]
    by_cases hA : v ∈ A
    · rw [(ae5 v hvK).1 hA]
      exact ⟨zero_le_one, le_rfl⟩
    · rw [(ae5 v hvK).2 hA]
      exact ⟨le_rfl, zero_le_one⟩
  have hax : a x ∈ Icc (0 : ℝ) 1 :=
    convexHull_min am4 ((convex_Icc (0 : ℝ) 1).affine_preimage a.toAffineMap) hxs
  rwa [← ha hxs] at hax
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem n9.mWa
    {K : SimplicialComplex ℝ E} (hK : K.faces.Finite)
    {f : E → E} (hf : K.n9 f) (hinj : InjOn f K.space)
    (P : SimplicialComplex ℝ E) (hfix : EqOn f id P.space)
    {w : E} (hw : w ∈ f '' K.space) (hnot : w ∉ P.space) :
    ∃ a : Finset E, a ∈ K.faces ∧ a ∉ P.faces ∧
      w ∈ intrinsicInterior ℝ (convexHull ℝ (f '' (a : Set E))) ∧
      ∃ b : Finset E, (b : Set E) = f '' (a : Set E) ∧ b.card = a.card ∧
        Qi ℝ ((↑) : b → E) := by
  classical
  let L := hf.afc hinj
  have hwL : w ∈ L.space := by
    rw [hf.akX hinj]
    exact hw
  obtain ⟨b, hb, hwb⟩ := L.aYl
    (hf.apx hinj hK) hwL
  have abgP := L.indep hb
  rw [hf.aq0 hinj] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  have cEo : w ∈ intrinsicInterior ℝ (convexHull ℝ (f '' (a : Set E))) := by
    simpa only [Finset.coe_image] using hwb
  refine ⟨a, ha, ?_, cEo, a.image f, Finset.coe_image,
    Finset.card_image_iff.mpr (hinj.mono (K.subset_space ha)), abgP⟩
  intro haP
  have q79 := intrinsicInterior_subset cEo
  rw [← hf.image_convexHull ha] at q79
  obtain ⟨x, hx, hfx⟩ := q79
  have hxP := P.convexHull_subset_space haP hx
  have hxw : x = w := (hfix hxP).symm.trans hfx
  exact hnot (hxw ▸ hxP)
end Geometry.SimplicialComplex
end
section
open Set Topology
namespace FiberBundleCore
theorem abgV {ι B F : Type*} [Qe B] [Qe F]
    [T2Space B] [T2Space F] (Z : FiberBundleCore ι B F) : T2Space Z.TotalSpace := by
  constructor
  intro x y hxy
  by_cases hbase : Z.proj x = Z.proj y
  · let T := Z.localTriv (Z.indexAt (Z.proj x))
    have hx : x ∈ T.source := Z.mem_baseSet_at (Z.proj x)
    have hy : y ∈ T.source := by
      change Z.proj y ∈ Z.baseSet (Z.indexAt (Z.proj x))
      rw [← hbase]
      exact Z.mem_baseSet_at (Z.proj x)
    have hne : T x ≠ T y := fun h => hxy (T.toOpenPartialHomeomorph.injOn hx hy h)
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hne
    refine ⟨T.source ∩ T ⁻¹' U, T.source ∩ T ⁻¹' V,
      T.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage T.open_source hU,
      T.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage T.open_source hV,
      ⟨hx, hxU⟩, ⟨hy, hyV⟩, ?_⟩
    exact disjoint_left.mpr fun _ hzU hzV => disjoint_left.mp hUV hzU.2 hzV.2
  · obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hbase
    exact ⟨Z.proj ⁻¹' U, Z.proj ⁻¹' V,
      hU.preimage Z.continuous_proj, hV.preimage Z.continuous_proj,
      hxU, hyV, hUV.preimage Z.proj⟩
end FiberBundleCore
namespace PreAbstractSimplicialComplex
variable {ι : Type*} [Fintype ι]
structure aAa (A : PreAbstractSimplicialComplex ι) where
  value : ι → ι → ZMod 2
  diagonal : ∀ i, value i i = 0
  compose : ∀ s ∈ A.faces, ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s,
    value i j + value j k = value i k
namespace aAa
variable {A : PreAbstractSimplicialComplex ι}
def IsCoboundary (c : A.aAa) : Prop :=
  ∃ a : ι → ZMod 2, ∀ s ∈ A.faces, ∀ i ∈ s, ∀ j ∈ s,
    c.value i j = a i + a j
noncomputable def bundle (c : A.aAa) :
    FiberBundleCore ι A.asf (ZMod 2) where
  baseSet := A.bEf
  isOpen_baseSet := A.gUD
  indexAt q := Classical.choose (A.f9d q)
  mem_baseSet_at q := Classical.choose_spec (A.f9d q)
  coordChange i j _ b := b + c.value i j
  coordChange_self i _ _ b := by rw [c.diagonal i, add_zero]
  continuousOn_coordChange i j :=
    ((continuous_of_discreteTopology : Qj (fun b : ZMod 2 => b + c.value i j)).comp
      continuous_snd).continuousOn
  coordChange_comp i j k q hq b := by
    obtain ⟨s, hs, aeu⟩ := A.q8i q
    have hc := c.compose s hs i (aeu i hq.1.1) j (aeu j hq.1.2)
      k (aeu k hq.2)
    exact (add_assoc b (c.value i j) (c.value j k)).trans (congrArg (b + ·) hc)
theorem isCoveringMap (c : A.aAa) : IsCoveringMap c.bundle.proj :=
  FiberBundle.isCoveringMap (F := ZMod 2) (E := c.bundle.Fiber)
instance afzy (c : A.aAa) : T2Space c.bundle.TotalSpace :=
  c.bundle.abgV
theorem iRa (c : A.aAa) (q : A.asf) :
    (c.bundle.proj ⁻¹' {q}).ncard = 2 := by
  let H := (c.bundle.localTrivAt q).preimageSingletonHomeomorph
    (c.bundle.mem_baseSet_at q)
  change Nat.card (c.bundle.proj ⁻¹' {q}) = 2
  rw [Nat.card_congr H.toEquiv, Nat.card_eq_fintype_card, ZMod.card]
theorem abgW (c : A.aAa) {i j : ι}
    {q : A.asf} (hi : q ∈ A.bEf i)
    (hj : q ∈ A.bEf j) (b : ZMod 2) :
    c.bundle.localTriv j ((c.bundle.localTriv i).toOpenPartialHomeomorph.symm (q, b)) =
      (q, b + c.value i j) := by
  obtain ⟨s, hs, aeu⟩ := A.q8i q
  have hc := c.compose s hs i (aeu i hi)
    (c.bundle.indexAt q) (aeu _ (c.bundle.mem_baseSet_at q)) j (aeu j hj)
  change (q, (b + c.value i (c.bundle.indexAt q)) + c.value (c.bundle.indexAt q) j) =
    (q, b + c.value i j)
  rw [add_assoc, hc]
end aAa
end PreAbstractSimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qc ℝ E]
def f7b (K : SimplicialComplex ℝ E) (A : E →ᵃ[ℝ] ℝ) :
    SimplicialComplex ℝ E where
  faces := {s | s ∈ K.faces ∧ ∀ x ∈ s, A x = 0}
  indep hs := K.indep hs.1
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨K.nonempty_of_mem_faces hs.1, ?_⟩
    intro t hts ht
    exact ⟨K.down_closed hs.1 hts ht, fun x hx => hs.2 x (hts hx)⟩
  inter_subset_convexHull hs ht := K.inter_subset_convexHull hs.1 ht.1
theorem gSh (K : SimplicialComplex ℝ E)
    (A : E →ᵃ[ℝ] ℝ) (hA : K.aTV A) :
    (K.f7b A).space = K.space ∩ {x | A x = 0} := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    refine ⟨mem_space_iff.mpr ⟨s, hs.1, hxs⟩, ?_⟩
    exact (AffineMap.eqOn_affineSpan
      (f := A) (g := AffineMap.const ℝ E 0) (fun v hv => hs.2 v hv))
      (convexHull_subset_affineSpan _ hxs)
  · rintro ⟨hx, hAx⟩
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    let t := s.filter (fun v => A v = 0)
    have hxt : x ∈ convexHull ℝ (t : Set E) := by
      have ht : (t : Set E) = (s : Set E) ∩ {v | A v = 0} := by
        ext v
        simp only [t, Finset.mem_coe, Finset.mem_filter, mem_inter_iff, mem_ofPred_eq]
      rw [ht]
      rcases hA s hs with hneg | hpos
      · have h := s.ciY (-A)
          (fun v hv => neg_nonneg.mpr (hneg v (subset_convexHull ℝ _ hv))) hxs
          (by change -A x = 0; rw [hAx, neg_zero])
        simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero] using h
      · exact s.ciY A
          (fun v hv => hpos v (subset_convexHull ℝ _ hv)) hxs hAx
    have htne := Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, hxt⟩)
    exact mem_space_iff.mpr ⟨t,
      ⟨K.down_closed hs (Finset.filter_subset _ _) htne,
        fun v hv => (Finset.mem_filter.mp hv).2⟩, hxt⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qb E] [Qc ℝ E]
  [Qb F] [Qc ℝ F] [FiniteDimensional ℝ F]
  {K : SimplicialComplex ℝ E} {f : E → F}
theorem n9.rD2 (hf : K.n9 f)
    (hfinite : K.faces.Finite) {N : ℕ} (hN : ∀ s ∈ K.faces, s.card ≤ N + 1)
    {ι : Type*} [Finite ι] (T : ι → Finset F)
    (hT : ∀ i, Qi ℝ ((↑) : T i → F))
    (hcover : ∀ x ∈ K.space, ∃ i, f x ∈ convexHull ℝ (T i : Set F)) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ L.aqi K ∧
      (∀ s ∈ L.faces, s.card ≤ N + 1) ∧
      ∀ s ∈ L.faces, ∃ i, MapsTo f (convexHull ℝ (s : Set E))
        (convexHull ℝ (T i : Set F)) := by
  classical
  let : Fintype K.faces := hfinite.fintype
  let : Fintype ι := Fintype.ofFinite ι
  choose a ha using fun s : K.faces => hf s.val s.property
  choose H hH using fun i => (T i).cLO (hT i)
  let ccW : Finset (E →ᵃ[ℝ] ℝ) := Finset.univ.biUnion fun s : K.faces =>
    Finset.univ.biUnion fun i : ι => (H i).image (fun A => A.comp (a s).toAffineMap)
  obtain ⟨L, hL, hLK, hLN, hLH⟩ :=
    K.bNi hfinite hN ccW
  refine ⟨L, hL, hLK, hLN, fun r hr => ?_⟩
  have hrne := L.nonempty_of_mem_faces hr
  have hcr : r.centroid ℝ id ∈ convexHull ℝ (r : Set E) := r.centroid_mem_convexHull hrne
  have hcK : r.centroid ℝ id ∈ K.space :=
    hLK.aaN ▸ L.convexHull_subset_space hr hcr
  obtain ⟨i, hi⟩ := hcover _ hcK
  obtain ⟨s, hs, hrs⟩ := hLK.bDU r hr
  let j : K.faces := ⟨s, hs⟩
  refine ⟨i, fun x hx => ?_⟩
  rw [hH i] at hi ⊢
  intro A hA
  have gfC : A.comp (a j).toAffineMap ∈ ccW := Finset.mem_biUnion.mpr
    ⟨j, Finset.mem_univ j, Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨A, hA, rfl⟩⟩⟩
  have kH := (hLH _ gfC r hr).imp
    (fun h v hv => h v (subset_convexHull ℝ _ hv))
    (fun h v hv => h v (subset_convexHull ℝ _ hv))
  have aWL : (A.comp (a j).toAffineMap) (r.centroid ℝ id) ≤ 0 := by
    change A (a j (r.centroid ℝ id)) ≤ 0
    rw [← ha j (hrs hcr)]
    exact hi A hA
  have h := r.fs8 hrne _ kH aWL x hx
  change A (a j x) ≤ 0 at h
  rwa [← ha j (hrs hx)] at h
end Geometry.SimplicialComplex
end
section
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qc ℝ E]
  [Qg E] (K : SimplicialComplex ℝ E) [Fintype K.faces]
theorem dhs (t : Finset E) :
    t ∈ K.aaB.faces ↔
      ∃ a : Finset K.faces, a.Nonempty ∧
        (∀ i ∈ a, ∀ j ∈ a, i ≤ j ∨ j ≤ i) ∧
        t = a.image (fun s => s.val.centroid ℝ id) := by
  unfold aaB
  exact K.bwX _ _ t
theorem gRB {p : E}
    (hp : {p} ∈ K.faces) (t : Finset E) :
    t ∈ (K.aaB.jZ p).faces ↔
      ∃ a : Finset K.faces, a.Nonempty ∧
        (∀ i ∈ a, ∀ j ∈ a, i ≤ j ∨ j ≤ i) ∧
        t = a.image (fun s => s.val.centroid ℝ id) ∧ ∀ s ∈ a, p ∈ s.val := by
  unfold aaB
  exact K.nmr _ _ hp t
end Geometry.SimplicialComplex
end
section
open Set
open scoped BigOperators
namespace Geometry.SimplicialComplex
open PoincareMT.Proofs.M02.Topology
variable {E : Type*} [Qb E] [Qc ℝ E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]
  (c : K.faces → E)
  (hc : ∀ s : K.faces, ∃ w : E → ℝ, (∀ v ∈ s.val, 0 < w v) ∧
    (∑ v ∈ s.val, w v) = 1 ∧ (∑ v ∈ s.val, w v • v) = c s)
theorem ac3l [Qg E]
    (s : K.faces) (hmax : ∀ t : K.faces, s ≤ t → t = s) :
    ((K.aK3 c hc).jZ (c s)).space =
      convexHull ℝ (s.val : Set E) := by
  classical
  have bbZ := K.du0 c hc
  have hcenter (i : K.faces) : c i ∈ convexHull ℝ (i.val : Set E) := by
    obtain ⟨w, hw, hsum, hval⟩ := hc i
    exact Finset.mem_convexHull'.mpr
      ⟨w, fun v hv => (hw v hv).le, hsum, hval⟩
  ext x
  constructor
  · intro hx
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
    obtain ⟨b, _, hchain, hbt⟩ :=
      (K.bwX c hc (insert (c s) t)).mp ht.2
    have hsb : s ∈ b := by
      have hcs : c s ∈ b.image c := by
        rw [← hbt]
        exact Finset.mem_insert_self _ _
      obtain ⟨j, hj, hjs⟩ := Finset.mem_image.mp hcs
      exact bbZ hjs ▸ hj
    apply (convexHull_min ?_ (convex_convexHull ℝ _)) hxt
    intro z hz
    have hzb : z ∈ b.image c := by
      rw [← hbt]
      exact Finset.mem_insert_of_mem hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hzb
    have hjs : j ≤ s := by
      rcases hchain j hj s hsb with h | h
      · exact h
      · rw [hmax j h]
    exact convexHull_mono hjs (hcenter j)
  · intro hx
    have hclosed (u : Finset E) (hu : u ∈ K.faces) (t : Finset E) (htu : t ⊆ u)
        (ht : ∃ z ∈ convexHull ℝ (t : Set E), (0 : E →ᵃ[ℝ] ℝ) z = 0) :
        t ∈ K.faces := by
      obtain ⟨z, hz, _⟩ := ht
      exact K.down_closed hu htu
        (Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨z, hz⟩))
    obtain ⟨a, ha, hchain, has, hxa⟩ := j8Z
      (0 : E →ᵃ[ℝ] ℝ) K.faces hclosed c (fun i => ⟨rfl, hc i⟩) s x hx rfl
    apply mem_space_iff.mpr
    refine ⟨a.image c, ⟨?_, ?_⟩, ?_⟩
    · exact (K.bwX c hc _).mpr ⟨a, ha, hchain, rfl⟩
    · apply (K.bwX c hc _).mpr
      refine ⟨insert s a, Finset.insert_nonempty _ _, ?_, ?_⟩
      · intro i hi j hj
        rcases Finset.mem_insert.mp hi with his | hi
        · rw [his]
          rcases Finset.mem_insert.mp hj with hjs | hj
          · rw [hjs]
            exact Or.inl le_rfl
          · exact Or.inr (has j hj)
        · rcases Finset.mem_insert.mp hj with hjs | hj
          · rw [hjs]
            exact Or.inl (has i hi)
          · exact hchain i hi j hj
      · simp only [Finset.image_insert]
    · simpa only [Finset.coe_image] using hxa
theorem rNM [Qg E]
    (s : K.faces) (hmax : ∀ t : K.faces, s ≤ t → t = s) :
    ((K.aK3 c hc).link (c s)).space =
      intrinsicFrontier ℝ (convexHull ℝ (s.val : Set E)) := by
  classical
  have bbZ := K.du0 c hc
  have hcenter (i : K.faces) : c i ∈ convexHull ℝ (i.val : Set E) := by
    obtain ⟨w, hw, hsum, hval⟩ := hc i
    exact Finset.mem_convexHull'.mpr
      ⟨w, fun v hv => (hw v hv).le, hsum, hval⟩
  ext x
  constructor
  · intro hx
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
    obtain ⟨a, ha, ac3m, hat⟩ := (K.bwX c hc t).mp ht.1
    obtain ⟨b, _, nmt, hbt⟩ :=
      (K.bwX c hc (insert (c s) t)).mp ht.2.2
    have hsb : s ∈ b := by
      have hcs : c s ∈ b.image c := by
        rw [← hbt]
        exact Finset.mem_insert_self _ _
      obtain ⟨j, hj, hjs⟩ := Finset.mem_image.mp hcs
      exact bbZ hjs ▸ hj
    obtain ⟨m, hm, ac3n⟩ := Finset.exists_maximal ha
    have rNN : c m ∈ t := by
      rw [hat]
      exact Finset.mem_image.mpr ⟨m, hm, rfl⟩
    have hmb : m ∈ b := by
      have hcmb : c m ∈ b.image c := by
        rw [← hbt]
        exact Finset.mem_insert_of_mem rNN
      obtain ⟨j, hj, hjm⟩ := Finset.mem_image.mp hcmb
      exact bbZ hjm ▸ hj
    have hms : m ≤ s := by
      rcases nmt m hmb s hsb with h | h
      · exact h
      · rw [hmax m h]
    have hne : m.val ≠ s.val := by
      intro h
      have hms' : m = s := Subtype.ext h
      exact ht.2.1 (hms' ▸ rNN)
    apply (K.indep s.property).bGV
      (lt_of_le_of_ne hms hne)
    apply (convexHull_min ?_ (convex_convexHull ℝ _)) hxt
    intro z hz
    rw [hat] at hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    have him : i ≤ m := by
      rcases ac3m i hi m hm with h | h
      · exact h
      · exact ac3n hi h
    exact convexHull_mono him (hcenter i)
  · intro hx
    obtain ⟨v, hv, hxv⟩ := ((K.indep s.property).bYE
      (K.nonempty_of_mem_faces s.property) x).mp hx
    have hnonempty : (s.val.erase v).Nonempty :=
      Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, hxv⟩)
    let u : K.faces := ⟨s.val.erase v,
      K.down_closed s.property (Finset.erase_subset _ _) hnonempty⟩
    have hclosed (w : Finset E) (hw : w ∈ K.faces) (t : Finset E) (htw : t ⊆ w)
        (ht : ∃ z ∈ convexHull ℝ (t : Set E), (0 : E →ᵃ[ℝ] ℝ) z = 0) :
        t ∈ K.faces := by
      obtain ⟨z, hz, _⟩ := ht
      exact K.down_closed hw htw
        (Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨z, hz⟩))
    obtain ⟨a, ha, hchain, hau, hxa⟩ := j8Z
      (0 : E →ᵃ[ℝ] ℝ) K.faces hclosed c (fun i => ⟨rfl, hc i⟩) u x hxv rfl
    have has (i : K.faces) (hi : i ∈ a) : i ≤ s :=
      (hau i hi).trans (Finset.erase_subset _ _)
    have hsa : s ∉ a := by
      intro hs
      exact Finset.notMem_erase v s.val (hau s hs hv)
    apply mem_space_iff.mpr
    refine ⟨a.image c, ⟨?_, ?_, ?_⟩, ?_⟩
    · exact (K.bwX c hc _).mpr ⟨a, ha, hchain, rfl⟩
    · rintro hcs
      obtain ⟨i, hi, his⟩ := Finset.mem_image.mp hcs
      exact hsa (bbZ his ▸ hi)
    · apply (K.bwX c hc _).mpr
      refine ⟨insert s a, Finset.insert_nonempty _ _, ?_, ?_⟩
      · intro i hi j hj
        rcases Finset.mem_insert.mp hi with his | hi
        · rw [his]
          rcases Finset.mem_insert.mp hj with hjs | hj
          · rw [hjs]
            exact Or.inl le_rfl
          · exact Or.inr (has j hj)
        · rcases Finset.mem_insert.mp hj with hjs | hj
          · rw [hjs]
            exact Or.inl (has i hi)
          · exact hchain i hi j hj
      · simp only [Finset.image_insert]
    · simpa only [Finset.coe_image] using hxa
end Geometry.SimplicialComplex
end
section
open Set
open scoped BigOperators
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qc ℝ E] [Qg E]
omit [Qg E] in
theorem gU6
    (K S T : SimplicialComplex ℝ E) (hS : S ≤ K) (hT : T ≤ K)
    {x : E} (hx : x ∈ S.space ∩ T.space) :
    ∃ s, s ∈ S.faces ∧ s ∈ T.faces ∧ x ∈ convexHull ℝ (s : Set E) := by
  classical
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx.1
  obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx.2
  have hxi : x ∈ convexHull ℝ ((s ∩ t : Finset E) : Set E) := by
    simpa only [Finset.coe_inter] using
      K.inter_subset_convexHull (hS hs) (hT ht) ⟨hxs, hxt⟩
  have hne : (s ∩ t).Nonempty :=
    Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, hxi⟩)
  exact ⟨s ∩ t, S.down_closed hs Finset.inter_subset_left hne,
    T.down_closed ht Finset.inter_subset_right hne, hxi⟩
end Geometry.SimplicialComplex
end
section
open Set
open scoped BigOperators
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qc ℝ E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]
  (c : K.faces → E)
  (hc : ∀ s : K.faces, ∃ w : E → ℝ, (∀ v ∈ s.val, 0 < w v) ∧
    (∑ v ∈ s.val, w v) = 1 ∧ (∑ v ∈ s.val, w v • v) = c s)
theorem rNC
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t) :
    ∀ s ∈ (K.aK3 c hc).faces,
      ∃ t ∈ (K.aK3 c hc).faces, t.card = 3 ∧ s ⊆ t := by
  classical
  intro s hs
  obtain ⟨a, ha, hchain, rfl⟩ := (K.bwX c hc s).mp hs
  obtain ⟨m, hm, hmax⟩ := Finset.exists_maximal ha
  have him (i : K.faces) (hi : i ∈ a) : i.val ⊆ m.val := by
    rcases hchain i hi m hm with h | h
    · exact h
    · exact hmax hi h
  obtain ⟨t, ht, htc, hmt⟩ := hpure m.val m.property
  have ae5 : ∀ u ∈ a.image Subtype.val, u.Nonempty ∧ u ⊆ t := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨K.nonempty_of_mem_faces i.property, (him i hi).trans hmt⟩
  obtain ⟨p, e, het, hec, hpe, hcover⟩ :=
    Finset.acYl (ha.image Subtype.val) (by
      intro u hu v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
      exact hchain i hi j hj) htc ae5
  have he : e ∈ K.faces := K.down_closed ht het (Finset.card_pos.mp (by omega))
  have hp : {p} ∈ K.faces := K.down_closed he
    (Finset.singleton_subset_iff.mpr hpe) (Finset.singleton_nonempty p)
  let p₀ : K.faces := ⟨{p}, hp⟩
  let e₀ : K.faces := ⟨e, he⟩
  let t₀ : K.faces := ⟨t, ht⟩
  let b : Finset K.faces := {p₀, e₀, t₀}
  have nmx : p₀ ≤ e₀ := Finset.singleton_subset_iff.mpr hpe
  have nmy : e₀ ≤ t₀ := het
  have i3w : p₀ ≤ t₀ := nmx.trans nmy
  have ac3G : p₀ ≠ e₀ := by
    intro h
    have hh := congrArg (fun i : K.faces => i.val.card) h
    change ({p} : Finset E).card = e.card at hh
    simp only [Finset.card_singleton, hec] at hh
    omega
  have ac3H : p₀ ≠ t₀ := by
    intro h
    have hh := congrArg (fun i : K.faces => i.val.card) h
    change ({p} : Finset E).card = t.card at hh
    simp only [Finset.card_singleton, htc] at hh
    omega
  have ac3I : e₀ ≠ t₀ := by
    intro h
    have hh := congrArg (fun i : K.faces => i.val.card) h
    change e.card = t.card at hh
    omega
  have hbc : b.card = 3 := by simp [b, ac3G, ac3H, ac3I]
  have hbf : b.image c ∈ (K.aK3 c hc).faces := by
    apply (K.bwX c hc _).mpr
    refine ⟨b, Finset.insert_nonempty _ _, ?_, rfl⟩
    intro i hi j hj
    simp only [b, Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
    · exact Or.inl le_rfl
    · exact Or.inl nmx
    · exact Or.inl i3w
    · exact Or.inr nmx
    · exact Or.inl le_rfl
    · exact Or.inl nmy
    · exact Or.inr i3w
    · exact Or.inr nmy
    · exact Or.inl le_rfl
  refine ⟨b.image c, hbf, ?_, Finset.image_subset_image ?_⟩
  · exact (Finset.card_image_of_injective b (K.du0 c hc)).trans hbc
  · intro i hi
    rcases hcover i.val (Finset.mem_image.mpr ⟨i, hi, rfl⟩) with h | h | h
    · have hi₀ : i = p₀ := Subtype.ext h
      simp [b, hi₀]
    · have hi₀ : i = e₀ := Subtype.ext h
      simp [b, hi₀]
    · have hi₀ : i = t₀ := Subtype.ext h
      simp [b, hi₀]
end Geometry.SimplicialComplex
end
section
open Set bnj
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qc ℝ E]
theorem acOa
    {K L : SimplicialComplex ℝ E} (hLK : L ≤ K)
    (kL : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ L.vertices) → s ∈ L.faces) :
    K.ayT L.vertices = L := by
  apply le_antisymm
  · intro s hs
    exact kL s hs.1 hs.2
  · exact acNL hLK Subset.rfl
open scoped Classical in
theorem acN9
    (K : SimplicialComplex ℝ E) [Fintype K.vertices] (V : Set E) :
    let s := Finset.univ.filter (fun v : K.vertices => (v : E) ∈ V)
    bQ8 ((↑) : K.vertices → E) ''
      (K.lJ.toPreAbstractSimplicialComplex.asf ∩
        aSo s) = (K.ayT V).space := by
  classical
  let s := Finset.univ.filter (fun v : K.vertices => (v : E) ∈ V)
  let A := K.lJ.toPreAbstractSimplicialComplex
  change bQ8 ((↑) : K.vertices → E) ''
    (A.asf ∩ aSo s) = (K.ayT V).space
  apply Subset.antisymm
  · rintro _ ⟨q, ⟨hqA, hqs⟩, rfl⟩
    obtain ⟨t, ht, hqt⟩ := mem_iUnion₂.mp hqA
    let r := t ∩ s
    have hqr : q ∈ aSo r := by
      refine ⟨hqt.1, ?_⟩
      intro i hi
      by_cases hit : i ∈ t
      · exact hqs.2 i (fun his => hi (Finset.mem_inter.mpr ⟨hit, his⟩))
      · exact hqt.2 i hit
    have hrne : r.Nonempty := by
      by_contra h
      have ac3D := Finset.not_nonempty_iff_eq_empty.mp h
      have hsum := gfm hqr
      simp only [ac3D, Finset.sum_empty] at hsum
      exact zero_ne_one hsum
    have hrA : r ∈ A.faces :=
      (A.isRelLowerSet_faces ht).2 Finset.inter_subset_left hrne
    let u := r.map (Function.Embedding.subtype (fun x => x ∈ K.vertices))
    have hu : u ∈ (K.ayT V).faces := by
      refine ⟨hrA, ?_⟩
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
      exact (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
    apply (K.ayT V).convexHull_subset_space hu
    rw [Finset.coe_map, Function.Embedding.coe_subtype, ← dY3]
    exact mem_image_of_mem _ hqr
  · intro x hx
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
    obtain ⟨u, hu, he⟩ := K.gUE ▸ ht.1
    have hus : u ⊆ s := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      apply ht.2 i.val
      change (i : E) ∈ (t : Set E)
      rw [he]
      exact mem_image_of_mem Subtype.val hi
    rw [he, ← dY3 ((↑) : K.vertices → E) u] at hxt
    obtain ⟨q, hqu, hqx⟩ := hxt
    exact ⟨q, ⟨mem_iUnion₂.mpr ⟨u, hu, hqu⟩,
      ⟨hqu.1, fun i hi => hqu.2 i (fun hiu => hi (hus hiu))⟩⟩, hqx⟩
end Geometry.SimplicialComplex
end
section
open Set
open scoped BigOperators
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qc ℝ E] [Qg E]
theorem ac3q (K : SimplicialComplex ℝ E) (c : Finset E → E)
    (hc : ∀ s ∈ K.faces, ∃ w : E → ℝ, (∀ v ∈ s, 0 < w v) ∧
      (∑ v ∈ s, w v) = 1 ∧ (∑ v ∈ s, w v • v) = c s) :
    ∃ D : SimplicialComplex ℝ E, D.aqi K ∧
      ∀ t : Finset E, t ∈ D.faces ↔
        ∃ a : Finset (Finset E), a.Nonempty ∧ (∀ s ∈ a, s ∈ K.faces) ∧
          (∀ s ∈ a, ∀ u ∈ a, s ⊆ u ∨ u ⊆ s) ∧ t = a.image c := by
  classical
  let L (A : Finset K.faces) : SimplicialComplex ℝ E := by
    let : Fintype (K.bD0 A).faces := (K.egU A).fintype
    exact (K.bD0 A).aK3 (fun s => c s.val)
      (fun s => hc s.val (K.dJE A s.property))
  have hLA (A : Finset K.faces) : (L A).aqi (K.bD0 A) := by
    let : Fintype (K.bD0 A).faces := (K.egU A).fintype
    exact (K.bD0 A).kmQ (fun s => c s.val)
      (fun s => hc s.val (K.dJE A s.property))
  have f6I (A : Finset K.faces) (t : Finset E) :
      t ∈ (L A).faces ↔ ∃ a : Finset (Finset E), a.Nonempty ∧
        (∀ s ∈ a, s ∈ (K.bD0 A).faces) ∧
        (∀ s ∈ a, ∀ u ∈ a, s ⊆ u ∨ u ⊆ s) ∧ t = a.image c := by
    let : Fintype (K.bD0 A).faces := (K.egU A).fintype
    exact (K.bD0 A).nmq c
      (fun s hs => hc s (K.dJE A hs)) t
  have hmono : Monotone L := by
    intro A B hAB
    let : Fintype (K.bD0 A).faces := (K.egU A).fintype
    let : Fintype (K.bD0 B).faces := (K.egU B).fintype
    exact (K.bD0 A).ac24 (K.acYs hAB) c
      (fun s hs => hc s (K.dJE B hs))
  have hdir : Directed (· ≤ ·) L := fun A B =>
    ⟨A ∪ B, hmono Finset.subset_union_left, hmono Finset.subset_union_right⟩
  let D := i4n L hdir
  have oD : D.space = K.space := by
    change (i4n L hdir).space = K.space
    rw [rIM]
    calc
      (⋃ A, (L A).space) = ⋃ A, (K.bD0 A).space :=
        iUnion_congr fun A => (hLA A).aaN
      _ = K.space := K.acYu
  refine ⟨D, ⟨oD, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨A, hA⟩ := mem_iUnion.mp ht
    obtain ⟨s, hs, hts⟩ := (hLA A).bDU t hA
    exact ⟨s, K.dJE A hs, hts⟩
  · intro t
    constructor
    · intro ht
      obtain ⟨A, hA⟩ := mem_iUnion.mp ht
      obtain ⟨a, ha, q7, hchain, he⟩ := (f6I A t).mp hA
      exact ⟨a, ha, fun s hs => K.dJE A (q7 s hs), hchain, he⟩
    · rintro ⟨a, ha, q7, hchain, rfl⟩
      let v : a → K.faces := fun s => ⟨s.val, q7 s.val s.property⟩
      let A := a.attach.image v
      apply mem_iUnion.mpr
      refine ⟨A, (f6I A (a.image c)).mpr ⟨a, ha, ?_, hchain, rfl⟩⟩
      intro s hs
      apply (K.dYi A s).mpr
      refine ⟨K.nonempty_of_mem_faces (q7 s hs), v ⟨s, hs⟩, ?_, Finset.Subset.refl s⟩
      exact Finset.mem_image.mpr ⟨⟨s, hs⟩, Finset.mem_attach a ⟨s, hs⟩, rfl⟩
theorem ac3s {K D : SimplicialComplex ℝ E} {c : Finset E → E}
    (hD : ∀ t ∈ D.faces, ∃ a : Finset (Finset E), a.Nonempty ∧
      (∀ s ∈ a, s ∈ K.faces) ∧ (∀ s ∈ a, ∀ u ∈ a, s ⊆ u ∨ u ⊆ s) ∧ t = a.image c)
    {N : ℕ} (hN : ∀ s ∈ K.faces, s.card ≤ N + 1) :
    ∀ t ∈ D.faces, t.card ≤ N + 1 := by
  classical
  intro t ht
  obtain ⟨a, _, q7, hchain, rfl⟩ := hD t ht
  have hcard : a.card ≤ (Finset.Icc 1 (N + 1)).card := by
    apply Finset.card_le_card_of_injOn Finset.card
    · intro s hs
      exact Finset.mem_Icc.mpr
        ⟨(K.nonempty_of_mem_faces (q7 s hs)).card_pos, hN s (q7 s hs)⟩
    · intro s hs u hu he
      rcases hchain s hs u hu with h | h
      · exact Finset.eq_of_subset_of_card_le h he.ge
      · exact (Finset.eq_of_subset_of_card_le h he.le).symm
  exact Finset.card_image_le.trans (by simpa using hcard)
end Geometry.SimplicialComplex
end
section
open Set
namespace Polygon
variable {E ι : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem rhB
    (n : ι → ℕ) (P : ∀ i, Polygon E (n i + 3))
    (hP : ∀ i, Function.Injective (P i) ∧ (P i).vH)
    (q : E) (hpair : Pairwise (fun i j =>
      (P i).boundary ℝ ∩ (P j).boundary ℝ ⊆ {q}))
    (ajQ : ¬ Pairwise (fun i j =>
      Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ)))
    {S : Set E} (hcover : ∀ i, (P i).boundary ℝ ⊆ S) :
    q ∈ closure (S \ {q}) := by
  classical
  change ¬ ∀ i j, i ≠ j → Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ) at ajQ
  push Not at ajQ
  obtain ⟨i, j, hij, nZ⟩ := ajQ
  obtain ⟨x, hxi, hxj⟩ := not_disjoint_iff.mp nZ
  have hxq : x = q := hpair hij ⟨hxi, hxj⟩
  have hqi : q ∈ (P i).boundary ℝ := hxq ▸ hxi
  obtain ⟨e⟩ := (P i).blL (hP i).2 (hP i).1
  have hconn : IsConnected ((P i).boundary ℝ) :=
    isConnected_iff_connectedSpace.mpr (e.connectedSpace_iff.mpr inferInstance)
  have h4Q := dZ1 ((P i).boundary ℝ) e q
  have hcl := hconn.isPreconnected.closure_sdiff_singleton_eq
    (P i).isClosed_boundary q h4Q.nonempty
  exact closure_mono (sdiff_subset_sdiff_left (hcover i)) (hcl.symm ▸ hqi)
end Polygon
end
section
open Set
namespace Set
variable {E : Type*} [Qb E] [Qc ℝ E]
def aP9 (s : Set E) (a : ℕ) : Prop :=
  ∃ (m : ℕ) (n : Fin m → ℕ) (P : ∀ i, Polygon E (n i + 3)) (r : Set E),
    (∀ i, Function.Injective (P i) ∧ (P i).vH) ∧
    r.Subsingleton ∧ s = r ∪ ⋃ i, (P i).boundary ℝ ∧
    Pairwise (fun i j => (P i).boundary ℝ ∩ (P j).boundary ℝ ⊆ r) ∧
    aJW (fun i => (P i).boundary ℝ) = a
theorem i3V {ι : Type*} [Finite ι]
    (n : ι → ℕ) (P : ∀ i, Polygon E (n i + 3))
    (hP : ∀ i, Function.Injective (P i) ∧ (P i).vH)
    {s r : Set E} (hr : r.Subsingleton)
    (hcover : s = r ∪ ⋃ i, (P i).boundary ℝ)
    (hpair : Pairwise (fun i j => (P i).boundary ℝ ∩ (P j).boundary ℝ ⊆ r)) :
    aP9 s (aJW (fun i => (P i).boundary ℝ)) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun i => n (e i), fun i => P (e i), r,
    fun i => hP (e i), hr, ?_, ?_, ?_⟩
  · change s = r ∪ ⋃ i : Fin (Fintype.card ι), (P (e i)).boundary ℝ
    rw [e.surjective.iUnion_comp (fun i => (P i).boundary ℝ)]
    exact hcover
  · intro i j hij
    exact hpair (fun h => hij (e.injective h))
  · exact acMa
      (fun i : Fin (Fintype.card ι) => (P (e i)).boundary ℝ)
      (fun i => (P i).boundary ℝ) e (fun _ => rfl)
end Set
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qc ℝ E]
theorem aTV.abPh
    {K : SimplicialComplex ℝ E} {A : E →ᵃ[ℝ] ℝ}
    (aRQ : K.aTV A)
    (hacc : ∀ p ∈ K.vertices, A p = 0 →
      p ∈ closure ((K.space ∩ {y | A y = 0}) \ {p}))
    {x : E} (hx : x ∈ K.space ∩ {y | A y = 0}) :
    x ∈ closure ((K.space ∩ {y | A y = 0}) \ {x}) := by
  classical
  have hxA : A x = 0 := hx.2
  by_cases hxv : x ∈ K.vertices
  · exact hacc x hxv hxA
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx.1
  have dYJ : x ∈ convexHull ℝ ((s : Set E) ∩ {v | A v = 0}) := by
    rcases aRQ s hs with hneg | hpos
    · have h := s.ciY (-A)
        (fun v hv => neg_nonneg.mpr (hneg v (subset_convexHull ℝ _ hv))) hxs
        (by simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero] using hxA)
      simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero] using h
    · exact s.ciY A
        (fun v hv => hpos v (subset_convexHull ℝ _ hv)) hxs hxA
  obtain ⟨v, hvs, hvA⟩ := convexHull_nonempty_iff.mp ⟨x, dYJ⟩
  have aF3 : x ≠ v := by
    intro h
    have hvK : v ∈ K.vertices := K.down_closed hs
      (Finset.singleton_subset_iff.mpr hvs) (Finset.singleton_nonempty v)
    exact hxv (h.symm ▸ hvK)
  have aJQ : convexHull ℝ ((s : Set E) ∩ {v | A v = 0}) ⊆
      K.space ∩ {y | A y = 0} := by
    intro y hy
    exact ⟨K.convexHull_subset_space hs (convexHull_mono inter_subset_left hy),
      convexHull_min inter_subset_right ((convex_singleton (0 : ℝ)).affine_preimage A) hy⟩
  have ahG : segment ℝ x v ⊆ K.space ∩ {y | A y = 0} :=
    ((convex_convexHull ℝ _).segment_subset dYJ
      (subset_convexHull ℝ _ ⟨hvs, hvA⟩)).trans aJQ
  have hnontrivial : (segment ℝ x v).Nontrivial :=
    ⟨x, left_mem_segment ℝ x v, v, right_mem_segment ℝ x v, aF3⟩
  have hpoint := IsPreconnected.preperfect_of_nontrivial hnontrivial
    (convex_segment x v).isPreconnected x (left_mem_segment ℝ x v)
  apply closure_mono _ ((accPt_principal_iff_clusterPt.mp hpoint).mem_closure)
  exact fun y hy => ⟨ahG hy.1, hy.2⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E F G : Type*}
  [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qb F] [Qc ℝ F] [FiniteDimensional ℝ F]
  [Qb G] [Qc ℝ G]
  {K : SimplicialComplex ℝ E} {f : E → F} {g : E → G} {u : F → E}
theorem n9.fuV
    (hf : K.n9 f) (hg : K.n9 g)
    (hinj : InjOn f K.space) (hleft : LeftInvOn u f K.space) :
    (hf.afc hinj).n9 (g ∘ u) := by
  classical
  apply (hf.iYx hinj hleft).f98 hg
  intro t ht
  rw [hf.aq0 hinj] at ht
  obtain ⟨s, hs, rfl⟩ := ht
  refine ⟨s, hs, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  rw [hleft (K.subset_space hs hx)]
  exact hx
omit [FiniteDimensional ℝ F] [Qb G] [Qc ℝ G] in
theorem n9.gTO
    (hf : K.n9 f) (erP : InjOn f K.space)
    (c0m : InjOn g K.space) (hleft : LeftInvOn u f K.space) :
    InjOn (g ∘ u) (hf.afc erP).space := by
  rw [hf.akX erP]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
  change g (u (f x)) = g (u (f y)) at hxy
  rw [hleft hx, hleft hy] at hxy
  exact congrArg f (c0m hx hy hxy)
theorem n9.acMp
    (hf : K.n9 f) (hg : K.n9 g)
    (erP : InjOn f K.space) (c0m : InjOn g K.space)
    (hleft : LeftInvOn u f K.space)
    (hcomp : (hf.afc erP).n9 (g ∘ u))
    (rHF : InjOn (g ∘ u) (hf.afc erP).space) :
    hcomp.afc rHF = hg.afc c0m := by
  classical
  have q7 (s : Finset E) (hs : s ∈ K.faces) :
      (s.image f).image (g ∘ u) = s.image g := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro x hx
    change g (u (f x)) = g x
    rw [hleft (K.subset_space hs hx)]
  ext t
  rw [hcomp.aq0 rHF, hf.aq0 erP,
    hg.aq0 c0m]
  constructor
  · rintro ⟨s, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨r, hr, (q7 r hr).symm⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s.image f, ⟨s, hs, rfl⟩, q7 s hs⟩
end Geometry.SimplicialComplex
end
section
open Set Metric
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qc ℝ E]
theorem aqi.diam_le {K L : SimplicialComplex ℝ E}
    (hKL : K.aqi L) {D : ℝ}
    (hD : ∀ s ∈ L.faces, diam (convexHull ℝ (s : Set E)) ≤ D) :
    ∀ s ∈ K.faces, diam (convexHull ℝ (s : Set E)) ≤ D := by
  intro s hs
  obtain ⟨t, ht, hst⟩ := hKL.bDU s hs
  exact (diam_mono hst (t.finite_toSet.isCompact_convexHull ℝ).isBounded).trans (hD t ht)
variable (E) [FiniteDimensional ℝ E]
theorem abRR :
    ∃ (K : SimplicialComplex ℝ E) (D : ℝ), 0 ≤ D ∧ K.space = univ ∧
      LocallyFinite (fun s : K.faces => convexHull ℝ (s.val : Set E)) ∧
      ∀ s ∈ K.faces, diam (convexHull ℝ (s : Set E)) ≤ D := by
  classical
  let N := Module.finrank ℝ E
  let e : Qa ℝ (Fin N) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [N])
  obtain ⟨J, kmV, a1w, hJ⟩ := rGg (N := N) 1 (by norm_num)
  have acL5 (s : Finset (Qa ℝ (Fin N))) (hs : s ∈ J.faces) :
      diam (convexHull ℝ (s : Set (Qa ℝ (Fin N)))) ≤ (N + 1 : ℝ) := by
    rw [kmV] at hs
    obtain ⟨hne, z, q, hsub⟩ := hs
    simpa only [mul_one] using
      (PoincareMT.Proofs.M02.Topology.f4i 1
        (by norm_num) z q s hne hsub).2.2.1
  have hf : J.n9 e :=
    J.wY e.toContinuousLinearMap.toContinuousAffineMap
  let p := e.toHomeomorph.toOpenPartialHomeomorph
  have hsource : J.space ⊆ p.source := subset_univ _
  have hind (s : Finset (Qa ℝ (Fin N))) (hs : s ∈ J.faces) :
      Qi ℝ ((↑) : ↥(p '' (s : Set _)) → E) :=
    hf.gWD e.injective.injOn hs
  have aJQ (s : Finset (Qa ℝ (Fin N))) (hs : s ∈ J.faces) :
      p '' convexHull ℝ (s : Set _) = convexHull ℝ (p '' (s : Set _)) := hf.image_convexHull hs
  let K := J.eEW p (p.injOn.mono hsource) hind aJQ
  have btX : K.space = univ := by
    change (J.eEW p (p.injOn.mono hsource) hind aJQ).space = univ
    rw [kt8, a1w, image_univ]
    exact e.surjective.range_eq
  refine ⟨K, ‖e.toContinuousLinearMap‖ * (N + 1), by positivity, btX, ?_, ?_⟩
  · intro y
    exact J.ni1 p hsource hind aJQ (fun x _ => hJ x)
      y (btX.symm ▸ mem_univ y)
  · intro t ht
    rw [gZ1] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    rw [Finset.coe_image, ← aJQ s hs]
    exact (e.toContinuousLinearMap.lipschitz.diam_image_le _
      (s.finite_toSet.isCompact_convexHull ℝ).isBounded).trans
      (mul_le_mul_of_nonneg_left (acL5 s hs) (norm_nonneg _))
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qb F] [Qc ℝ F]
  [FiniteDimensional ℝ F]
theorem acK3 (K : SimplicialComplex ℝ E)
    (b : Module.Basis K.vertices ℝ F) :
    ∃ (f : E → F) (hf : K.n9 f) (hinj : InjOn f K.space),
      Qi ℝ ((↑) : (hf.afc hinj).vertices → F) ∧
      LeftInvOn (b.constr ℝ ((↑) : K.vertices → E)) f K.space ∧
      ∀ v : K.vertices, f v = b v := by
  classical
  let v : E → F := Function.extend ((↑) : K.vertices → E) b (fun _ => 0)
  have hv (x : K.vertices) : v x = b x := Subtype.val_injective.extend_apply b (fun _ => 0) x
  obtain ⟨f, hf, hfv⟩ := K.cMj v
  let Q := b.constr ℝ ((↑) : K.vertices → E)
  let a : F →ᴬ[ℝ] E := ⟨Q.toAffineMap, Q.continuous_of_finiteDimensional⟩
  have hleft : LeftInvOn Q f K.space :=
    (hf.postcomp a).c5b
      (K.wY (ContinuousAffineMap.id ℝ E)) (by
        intro x hx
        change Q (f x) = x
        rw [hfv hx, hv ⟨x, hx⟩]
        exact b.constr_basis ℝ ((↑) : K.vertices → E) ⟨x, hx⟩)
  have hinj : InjOn f K.space := hleft.injOn
  have hfb (x : K.vertices) : f x = b x := (hfv x.property).trans (hv x)
  have hr : f '' K.vertices = range b := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, (hfb ⟨x, hx⟩).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x, x.property, hfb x⟩
  refine ⟨f, hf, hinj, ?_, hleft, hfb⟩
  rw [hf.aTS hinj, hr]
  exact b.linearIndependent.affineIndependent.range
theorem abS5 (K : SimplicialComplex ℝ E)
    [Fintype K.vertices] :
    ∃ (f : E → Qa ℝ K.vertices) (hf : K.n9 f)
      (hinj : InjOn f K.space),
      Qi ℝ ((↑) : (hf.afc hinj).vertices → Qa ℝ K.vertices) ∧
      ∀ v : K.vertices, f v = EuclideanSpace.basisFun K.vertices ℝ v := by
  obtain ⟨f, hf, hinj, aeu, _, hfb⟩ :=
    K.acK3 (EuclideanSpace.basisFun K.vertices ℝ).toBasis
  exact ⟨f, hf, hinj, aeu, hfb⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace AbstractSimplicialComplex
variable {ι E : Type*} [Qb E] [Qc ℝ E]
  {A : AbstractSimplicialComplex ι}
theorem aKx.i3Q (v : A.aKx E) :
    v.cone.space = ⋃ s ∈ insert ∅ A.faces,
      convexHull ℝ (insert 0 (v.val '' (s : Set ι))) := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.mp hx
    have ht' : t.Nonempty ∧ (t.erase 0 = ∅ ∨ t.erase 0 ∈ v.complex.faces) := ht
    have hsub : (t : Set E) ⊆ insert 0 (t.erase 0 : Set E) := by
      simpa only [Finset.coe_insert] using
        (show (t : Set E) ⊆ (insert 0 (t.erase 0) : Finset E) from
          Finset.insert_erase_subset _ _)
    rcases ht'.2 with he | he
    · refine mem_iUnion₂.mpr ⟨∅, mem_insert _ _, ?_⟩
      have h := convexHull_mono hsub hxt
      simpa only [he, Finset.coe_empty, Set.image_empty] using h
    · rw [v.gZ6] at he
      obtain ⟨s, hs, hts⟩ := he
      exact mem_iUnion₂.mpr ⟨s, mem_insert_of_mem _ hs,
        convexHull_mono (hts ▸ hsub) hxt⟩
  · intro hx
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
    rcases hs with rfl | hs
    · have hx0 : x = 0 := by simpa using hxs
      subst x
      exact SimplicialComplex.vertices_subset_space
        (SimplicialComplex.dJm
          v.ekn v.fy6)
    · have n8 : s.image v.val ∈ v.complex.faces := by
        rw [v.gZ7]
        exact mem_image_of_mem _ hs
      have hcone := SimplicialComplex.e29
        v.ekn v.fy6 n8
      apply SimplicialComplex.convexHull_subset_space hcone
      simpa only [Finset.coe_insert, Finset.coe_image] using hxs
end AbstractSimplicialComplex
end
section
open Set Geometry
namespace Finset
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
theorem acNK (s : Finset E)
    (A B : E →ᵃ[ℝ] ℝ) (hA : ∀ v ∈ s, 0 ≤ A v) (hB : ∀ v ∈ s, 0 ≤ B v)
    (hzero : ∀ v ∈ s, A v = 0 ↔ B v = 0) {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) : A x = 0 ↔ B x = 0 := by
  constructor
  · intro hAx
    have hz := s.ciY A hA hx hAx
    exact convexHull_min (fun v hv => (hzero v hv.1).mp hv.2)
      ((convex_singleton (0 : ℝ)).affine_preimage B) hz
  · intro hBx
    have hz := s.ciY B hB hx hBx
    exact convexHull_min (fun v hv => (hzero v hv.1).mpr hv.2)
      ((convex_singleton (0 : ℝ)).affine_preimage A) hz
end Finset
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qc ℝ E]
  {K : SimplicialComplex ℝ E} {f : E → E}
theorem n9.kuC
    (hf : K.n9 f) (r : E → ℝ) (hr : ∀ x ∈ K.vertices, 0 < r x)
    (agu : EqOn f (fun x => r x • x) K.vertices)
    (C : E →ₗ[ℝ] ℝ) (hC : K.aTV C.toAffineMap) :
    ∀ x ∈ K.space, C (f x) = 0 ↔ C x = 0 := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
  obtain ⟨a, ha⟩ := hf s hs
  have mo (L : E →ₗ[ℝ] ℝ) (hL : ∀ v ∈ s, 0 ≤ L v) :
      L (f x) = 0 ↔ L x = 0 := by
    have hval (v : E) (hv : v ∈ s) : L (a v) = r v * L v := by
      rw [← ha (subset_convexHull ℝ _ hv), agu (K.ala hs hv),
        map_smul, smul_eq_mul]
    have hLa (v : E) (hv : v ∈ s) : 0 ≤ L (a v) := by
      rw [hval v hv]
      exact mul_nonneg (hr v (K.ala hs hv)).le (hL v hv)
    have aUI (v : E) (hv : v ∈ s) : L (a v) = 0 ↔ L v = 0 := by
      rw [hval v hv]
      simp only [mul_eq_zero, (hr v (K.ala hs hv)).ne', false_or]
    have h := s.acNK
      (L.toAffineMap.comp a.toAffineMap) L.toAffineMap hLa hL aUI hxs
    change L (a x) = 0 ↔ L x = 0 at h
    rwa [← ha hxs] at h
  rcases hC s hs with hneg | hpos
  · have h := mo (-C) (fun v hv =>
      neg_nonneg.mpr (hneg v (subset_convexHull ℝ _ hv)))
    simpa only [LinearMap.neg_apply, neg_eq_zero] using h
  · exact mo C (fun v hv => hpos v (subset_convexHull ℝ _ hv))
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Qg E]
theorem acWh (K : SimplicialComplex ℝ E)
    {A : Finset E → E →ᵃ[ℝ] ℝ} (hA : K.cjk A)
    (k9 : ∀ e : K.bVp A,
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e.val ⊆ t}.ncard = 2)
    (e : K.bVp A) :
    ((K.cFt A).neighborSet (.inr e)).ncard = 2 := by
  classical
  obtain ⟨t, u, htu, hset⟩ := Set.ncard_eq_two.mp (k9 e)
  have ht : t ∈ K.faces ∧ t.card = 3 ∧ e.val ⊆ t := by
    change t ∈ {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e.val ⊆ t}
    rw [hset]
    exact mem_insert _ _
  have hu : u ∈ K.faces ∧ u.card = 3 ∧ e.val ⊆ u := by
    change u ∈ {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e.val ⊆ t}
    rw [hset]
    exact mem_insert_of_mem _ (mem_singleton _)
  obtain ⟨v, hv, njs⟩ := K.rLr
    hA e ht.1 ht.2.1 ht.2.2
  obtain ⟨w, hw, njt⟩ := K.rLr
    hA e hu.1 hu.2.1 hu.2.2
  have hvw : v ≠ w := by
    intro h
    subst w
    exact htu (hv.symm.trans hw)
  have ccA : (K.cFt A).neighborSet (.inr e) = {v, w} := by
    ext k
    change (e.val ∪ K.c6j A k ∈ K.faces ∧
      (e.val ∪ K.c6j A k).card = 3) ↔ k ∈ ({v, w} : Set _)
    constructor
    · intro hk
      have i3Z : e.val ∪ K.c6j A k ∈
          {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e.val ⊆ t} :=
        ⟨hk.1, hk.2, Finset.subset_union_left⟩
      rw [hset] at i3Z
      rcases mem_insert_iff.mp i3Z with hkt | hku
      · exact Or.inl (njs k hkt)
      · exact Or.inr (njt k (mem_singleton_iff.mp hku))
    · rintro (rfl | rfl)
      · rw [hv]
        exact ⟨ht.1, ht.2.1⟩
      · rw [hw]
        exact ⟨hu.1, hu.2.1⟩
  rw [ccA]
  exact ncard_pair hvw
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Qg E]
theorem acWl (K : SimplicialComplex ℝ E)
    {A : Finset E → E →ᵃ[ℝ] ℝ} (hA : K.cjk A)
    {q a b u v : E} (hq : q ∈ K.cpT A)
    (hau : ({q, a, u} : Finset E) ∈ K.faces) (g0t : ({q, a, u} : Finset E).card = 3)
    (hav : ({q, a, v} : Finset E) ∈ K.faces) (g0u : ({q, a, v} : Finset E).card = 3)
    (hbu : ({q, b, u} : Finset E) ∈ K.faces) (i4Q : ({q, b, u} : Finset E).card = 3)
    (hbv : ({q, b, v} : Finset E) ∈ K.faces) (kvD : ({q, b, v} : Finset E).card = 3)
    (b3D : ∀ t ∈ K.faces, t.card = 3 → q ∈ t →
      t = {q, a, u} ∨ t = {q, a, v} ∨ t = {q, b, u} ∨ t = {q, b, v})
    (hab : a ≠ b)
    (ha : A {q, a, u} a ≠ 0) (haa : A {q, a, u} a = A {q, a, v} a)
    (hb : A {q, b, u} b ≠ 0) (hbb : A {q, b, u} b = A {q, b, v} b)
    (hua : A {q, a, u} u < 0) (hva : 0 < A {q, a, v} v)
    (hub : A {q, b, u} u < 0) (hvb : 0 < A {q, b, v} v) :
    ∃ e f : K.bVp A, e ≠ f ∧
      ∀ w : K.eE5 A,
        (K.cFt A).Adj (.inl ⟨q, hq⟩) w ↔ w = .inr e ∨ w = .inr f := by
  obtain ⟨e, hec, kvE⟩ :=
    K.rLs hA hau g0t hav g0u ha haa hua hva
  obtain ⟨f, hfc, rLx⟩ :=
    K.rLs hA hbu i4Q hbv kvD hb hbb hub hvb
  have rLy : A {q, a, u} q = 0 := K.g0s hA ⟨q, hq⟩ hau g0t (by simp)
  have kUR : A {q, a, v} q = 0 := K.g0s hA ⟨q, hq⟩ hav g0u (by simp)
  have hqbu : A {q, b, u} q = 0 := K.g0s hA ⟨q, hq⟩ hbu i4Q (by simp)
  have hqa : q ≠ a := fun h => ha (h ▸ rLy)
  have hqb : q ≠ b := fun h => hb (h ▸ hqbu)
  have hqu : q ≠ u := fun h => hua.ne (h ▸ rLy)
  have hqv : q ≠ v := fun h => hva.ne' (h ▸ kUR)
  have hau' : a ≠ u := by intro h; simp [h, hqu] at g0t
  have hav' : a ≠ v := by intro h; simp [h, hqv] at g0u
  have hef : e ≠ f := by
    intro h
    have ham : a ∈ e.val := by rcases hec with hec | hec <;> rw [hec] <;> simp
    rw [h] at ham
    rcases hfc with hfc | hfc <;> rw [hfc] at ham
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ham
      exact ham.elim hab hau'
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ham
      exact ham.elim hab hav'
  have acWu : (K.cFt A).Adj (.inl ⟨q, hq⟩) (.inr e) := by
    change {q} ∪ e.val ∈ K.faces ∧ ({q} ∪ e.val).card = 3
    rw [Finset.singleton_union]
    rcases hec with hec | hec
    · rw [hec]; exact ⟨hau, g0t⟩
    · rw [hec]; exact ⟨hav, g0u⟩
  have acWv : (K.cFt A).Adj (.inl ⟨q, hq⟩) (.inr f) := by
    change {q} ∪ f.val ∈ K.faces ∧ ({q} ∪ f.val).card = 3
    rw [Finset.singleton_union]
    rcases hfc with hfc | hfc
    · rw [hfc]; exact ⟨hbu, i4Q⟩
    · rw [hfc]; exact ⟨hbv, kvD⟩
  refine ⟨e, f, hef, ?_⟩
  intro w
  constructor
  · intro hw
    cases w with
    | inl r => exact False.elim (K.rLv A ⟨q, hq⟩ r hw)
    | inr d =>
      change {q} ∪ d.val ∈ K.faces ∧ ({q} ∪ d.val).card = 3 at hw
      rw [Finset.singleton_union] at hw
      have hzero := K.g0s hA ⟨q, hq⟩ hw.1 hw.2 (by simp)
      have ekx := K.e5Y hA d hw.1 hw.2 (Finset.subset_insert _ _)
      have hqd : q ∉ d.val := fun h => ekx.ne_zero h hzero
      have ctp := b3D (insert q d.val) hw.1 hw.2 (by simp)
      have bM5 : ∀ x y : E, q ≠ x → q ≠ y →
          insert q d.val = {q, x, y} → d.val = {x, y} := by
        intro x y hqx hqy h
        have hh := congrArg (fun s : Finset E => s.erase q) h
        simpa [hqd, hqx, hqy] using hh
      rcases ctp with h | h | h | h
      · exact Or.inl (congrArg Sum.inr (kvE d (Or.inl (bM5 a u hqa hqu h))))
      · exact Or.inl (congrArg Sum.inr (kvE d (Or.inr (bM5 a v hqa hqv h))))
      · exact Or.inr (congrArg Sum.inr (rLx d (Or.inl (bM5 b u hqb hqu h))))
      · exact Or.inr (congrArg Sum.inr (rLx d (Or.inr (bM5 b v hqb hqv h))))
  · rintro (rfl | rfl)
    · exact acWu
    · exact acWv
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Qg E]
private theorem rLt (K : SimplicialComplex ℝ E)
    {A : Finset E → E →ᵃ[ℝ] ℝ} (hA : K.cjk A)
    (q : K.cpT A) (e : K.bVp A)
    (ht : insert q.val e.val ∈ K.faces) (htc : (insert q.val e.val).card = 3) :
    segment ℝ q.val (K.dvO A e) =
      convexHull ℝ (↑(insert q.val e.val) : Set E) ∩ K.c5M A := by
  let t := insert q.val e.val
  have hqt : A t q.val = 0 := K.g0s hA q ht htc (by simp [t])
  have he := K.e5Y hA e ht htc (Finset.subset_insert _ _)
  rw [K.rLu hA ht htc,
    K.g0r hA e ht htc (Finset.subset_insert _ _) he]
  have bjN := he
  obtain ⟨u, v, hu, hv, heq⟩ := bjN
  rw [(A (insert q.val e.val)).gfd he hu hv heq,
    Finset.coe_insert, heq]
  exact ((A t).f6A hqt hu hv).symm
theorem i4R (K : SimplicialComplex ℝ E)
    {A : Finset E → E →ᵃ[ℝ] ℝ} (hA : K.cjk A)
    {a b : K.eE5 A} (hab : (K.cFt A).Adj a b) :
    segment ℝ (K.cXj A a) (K.cXj A b) =
      convexHull ℝ (↑(K.c6j A a ∪
        K.c6j A b) : Set E) ∩ K.c5M A := by
  cases a with
  | inl q =>
    cases b with
    | inl r => exact False.elim (K.rLv A q r hab)
    | inr e =>
      change ({q.val} ∪ e.val ∈ K.faces ∧ ({q.val} ∪ e.val).card = 3) at hab
      simp only [Finset.singleton_union] at hab
      simpa only [c6j, cXj, Finset.singleton_union]
        using K.rLt hA q e hab.1 hab.2
  | inr e =>
    cases b with
    | inl q =>
      change (e.val ∪ {q.val} ∈ K.faces ∧ (e.val ∪ {q.val}).card = 3) at hab
      simp only [Finset.union_singleton] at hab
      simpa only [c6j, cXj, Finset.union_singleton]
        using (segment_symm ℝ (K.dvO A e) q.val).trans
          (K.rLt hA q e hab.1 hab.2)
    | inr f =>
      change e.val ∪ f.val ∈ K.faces ∧ (e.val ∪ f.val).card = 3 at hab
      let t := e.val ∪ f.val
      have he := K.e5Y hA e hab.1 hab.2 Finset.subset_union_left
      have hf := K.e5Y hA f hab.1 hab.2 Finset.subset_union_right
      have hef : e.val ≠ f.val := by
        intro h
        have hc := hab.2
        rw [h, Finset.union_self, K.i4N A f] at hc
        omega
      have hreg : ∀ v ∈ t, A t v ≠ 0 := by
        intro v hv
        rcases Finset.mem_union.mp hv with hv | hv
        · exact he.ne_zero hv
        · exact hf.ne_zero hv
      change segment ℝ (K.dvO A e) (K.dvO A f) =
        convexHull ℝ (t : Set E) ∩ K.c5M A
      rw [K.rLu hA hab.1 hab.2,
        K.g0r hA e hab.1 hab.2 Finset.subset_union_left he,
        K.g0r hA f hab.1 hab.2 Finset.subset_union_right hf]
      exact (A t).njV he hf hab.2 hreg
        Finset.subset_union_left Finset.subset_union_right hef
end Geometry.SimplicialComplex
end
section
open Set
namespace Polygon
variable {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 3))
  (hP : P.vH) (hinj : Function.Injective P)
include hP hinj
theorem msA : ¬ IsPreconnected (P.boundary ℝ)ᶜ := by
  obtain ⟨e, he⟩ := (finite_range P).nkh
  let f := e.toLinearEquiv.toAffineEquiv.toAffineMap
  let Q := P.aUZ f
  have hf : Function.Injective f := e.injective
  have hQ : Q.vH := P.dXC hP f hf
  have hQi : Function.Injective Q := e.injective.comp hinj
  have fO : Function.Injective (fun i => (Q i).1) := by
    intro i j hij
    exact hinj (he (mem_range_self i) (mem_range_self j) hij)
  have hnv : Q.cjG := by
    intro i hi
    have alH := (fO hi).symm
    have h1 : (1 : Fin (n + 3)) = 0 := add_left_cancel
      (show i + 1 = i + 0 by simpa only [finRotate_apply, add_zero] using alH)
    have hval := congrArg Fin.val h1
    change 1 % (n + 3) = 0 at hval
    rw [Nat.mod_eq_of_lt (by omega)] at hval
    exact Nat.one_ne_zero hval
  have fq : Q.boundary ℝ = e '' P.boundary ℝ := P.bYD f
  have hcompl : e '' (P.boundary ℝ)ᶜ = (Q.boundary ℝ)ᶜ := by
    rw [fq]
    exact e.toHomeomorph.image_compl _
  intro hconn
  apply Q.acU0 hQ hQi hnv
  rw [← hcompl]
  exact hconn.image e e.continuous.continuousOn
theorem acVX :
    ∃ a ∈ (P.boundary ℝ)ᶜ, ∃ b ∈ (P.boundary ℝ)ᶜ,
      connectedComponentIn (P.boundary ℝ)ᶜ a ≠ connectedComponentIn (P.boundary ℝ)ᶜ b ∧
      (P.boundary ℝ)ᶜ = connectedComponentIn (P.boundary ℝ)ᶜ a ∪
        connectedComponentIn (P.boundary ℝ)ᶜ b := by
  obtain ⟨a, ha, b, hb, hcover⟩ := P.acU8 hP hinj
  refine ⟨a, ha, b, hb, ?_, hcover⟩
  intro heq
  have af9 : (P.boundary ℝ)ᶜ = connectedComponentIn (P.boundary ℝ)ᶜ b := by
    simpa only [heq, union_self] using hcover
  apply P.msA hP hinj
  rw [af9]
  exact isPreconnected_connectedComponentIn
end Polygon
end
section
open Set
namespace Polygon
variable {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 3))
  (hP : P.vH) (hinj : Function.Injective P)
include hP hinj
theorem rJj (q : ℝ × ℝ) :
    IsConnected (P.boundary ℝ \ {q}) := by
  classical
  by_cases hq : q ∈ P.boundary ℝ
  · obtain ⟨e⟩ := P.blL hP hinj
    let x : P.boundary ℝ := ⟨q, hq⟩
    have hc := (Circle.kuf (e x)).image e.symm
      e.symm.continuous.continuousOn
    rw [e.symm.image_compl, image_singleton, e.symm_apply_apply] at hc
    have h := hc.image ((↑) : P.boundary ℝ → ℝ × ℝ) continuous_subtype_val.continuousOn
    rw [image_compl_eq_range_sdiff_image Subtype.val_injective,
      Subtype.range_coe, image_singleton] at h
    exact h
  · rw [sdiff_singleton_eq_self hq]
    exact P.cvZ hP hinj
theorem rKG (q : ℝ × ℝ) :
    closure (P.boundary ℝ \ {q}) = P.boundary ℝ := by
  classical
  by_cases hq : q ∈ P.boundary ℝ
  · obtain ⟨e⟩ := P.blL hP hinj
    let : ConnectedSpace (P.boundary ℝ) := e.connectedSpace_iff.mpr inferInstance
    let : Nontrivial Circle := ⟨⟨Circle.exp Real.pi, 1, Circle.exp_pi_ne_one⟩⟩
    let : Nontrivial (P.boundary ℝ) := e.surjective.nontrivial
    let x : P.boundary ℝ := ⟨q, hq⟩
    have hd := (dense_compl_singleton x).closure_eq
    have h := image_closure_subset_closure_image continuous_subtype_val
      (s := ({x}ᶜ : Set (P.boundary ℝ)))
    rw [hd, image_univ, Subtype.range_coe,
      image_compl_eq_range_sdiff_image Subtype.val_injective,
      Subtype.range_coe, image_singleton] at h
    exact (closure_minimal sdiff_subset P.isClosed_boundary).antisymm h
  · rw [sdiff_singleton_eq_self hq, P.isClosed_boundary.closure_eq]
end Polygon
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qb E] [Qc ℝ E]
  [Qb F] [Qc ℝ F]
theorem eD8 (K : SimplicialComplex ℝ E)
    (H : Finset (E →ᵃ[ℝ] ℝ)) (hH : ∀ A ∈ H, K.aTV A)
    {x : E} (hx : x ∈ K.space) (hxH : ∀ A ∈ H, A x ≤ 0) :
    ∃ s ∈ K.faces, x ∈ convexHull ℝ (s : Set E) ∧ ∀ v ∈ s, ∀ A ∈ H, A v ≤ 0 := by
  classical
  induction H using Finset.induction_on with
  | empty =>
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    exact ⟨s, hs, hxs, by simp⟩
  | @insert A H _ ih =>
    obtain ⟨s, hs, hxs, am4⟩ := ih
      (fun B hB => hH B (Finset.mem_insert_of_mem hB))
      (fun B hB => hxH B (Finset.mem_insert_of_mem hB))
    rcases hH A (Finset.mem_insert_self A H) s hs with h | h
    · refine ⟨s, hs, hxs, fun v hv B hB => ?_⟩
      rcases Finset.mem_insert.mp hB with rfl | hB
      · exact h v (subset_convexHull ℝ _ hv)
      · exact am4 v hv B hB
    · have hAx : A x = 0 := le_antisymm (hxH A (Finset.mem_insert_self A H)) (h x hxs)
      let t := s.filter (fun v => A v = 0)
      have hxt : x ∈ convexHull ℝ (t : Set E) := by
        have he : (t : Set E) = (s : Set E) ∩ {v | A v = 0} := by
          ext v
          simp only [t, Finset.mem_coe, Finset.mem_filter, mem_inter_iff, mem_ofPred_eq]
        rw [he]
        exact s.ciY A
          (fun v hv => h v (subset_convexHull ℝ _ hv)) hxs hAx
      have htne : t.Nonempty :=
        Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, hxt⟩)
      refine ⟨t, K.down_closed hs (Finset.filter_subset _ _) htne, hxt, fun v hv B hB => ?_⟩
      rcases Finset.mem_insert.mp hB with rfl | hB
      · exact (Finset.mem_filter.mp hv).2.le
      · exact am4 v (Finset.mem_filter.mp hv).1 B hB
theorem n9.koI {K : SimplicialComplex ℝ E}
    {f : E → F} (hf : K.n9 f) (H : Finset (E →ᵃ[ℝ] ℝ))
    (hH : ∀ A ∈ H, K.aTV A) {T : Set F} (hT : Convex ℝ T)
    (hv : ∀ v ∈ K.vertices, (∀ A ∈ H, A v ≤ 0) → f v ∈ T) :
    ∀ x ∈ K.space, (∀ A ∈ H, A x ≤ 0) → f x ∈ T := by
  intro x hx hxH
  obtain ⟨s, hs, hxs, am4⟩ := K.eD8 H hH hx hxH
  have nkC : (s : Set E) ⊆ K.vertices := by
    rw [vertices_eq]
    exact subset_biUnion_of_mem hs
  have himage : f '' (s : Set E) ⊆ T := by
    rintro _ ⟨v, hvS, rfl⟩
    exact hv v (nkC hvS) (am4 v hvS)
  exact convexHull_min himage hT (hf.e3n hs Subset.rfl hxs)
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
theorem i1t (K : SimplicialComplex ℝ E)
    (hfinite : K.faces.Finite) {N : ℕ} (hN : ∀ s ∈ K.faces, s.card ≤ N + 1)
    {ι : Type*} [Finite ι] (T : ι → Finset E)
    (hT : ∀ i, Qi ℝ ((↑) : T i → E))
    (hcover : ∀ x ∈ K.space, ∃ i, x ∈ convexHull ℝ (T i : Set E)) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ L.aqi K ∧
      (∀ s ∈ L.faces, s.card ≤ N + 1) ∧
      ∀ s ∈ L.faces, ∃ i, convexHull ℝ (s : Set E) ⊆ convexHull ℝ (T i : Set E) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  choose H hH using fun i => (T i).cLO (hT i)
  let ccW := Finset.univ.biUnion H
  obtain ⟨L, hL, hLK, hLN, hLH⟩ :=
    K.bNi hfinite hN ccW
  refine ⟨L, hL, hLK, hLN, fun s hs => ?_⟩
  have hsne := L.nonempty_of_mem_faces hs
  have hcL : s.centroid ℝ id ∈ L.space :=
    L.convexHull_subset_space hs (s.centroid_mem_convexHull hsne)
  have hcK : s.centroid ℝ id ∈ K.space := hLK.aaN ▸ hcL
  obtain ⟨i, hi⟩ := hcover _ hcK
  refine ⟨i, fun x hx => ?_⟩
  rw [hH i] at hi ⊢
  intro A hA
  have gfC : A ∈ ccW := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hA⟩
  have kH := (hLH A gfC s hs).imp
    (fun h v hv => h v (subset_convexHull ℝ _ hv))
    (fun h v hv => h v (subset_convexHull ℝ _ hv))
  exact s.fs8 hsne A kH (hi A hA) x hx
theorem dgp (K L : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (hL : L.faces.Finite) (oD : K.space = L.space) :
    ∃ R : SimplicialComplex ℝ E,
      R.faces.Finite ∧ R.aqi K ∧ R.aqi L := by
  classical
  let : Fintype L.faces := hL.fintype
  let N := hK.toFinset.sup Finset.card
  have hN (s : Finset E) (hs : s ∈ K.faces) : s.card ≤ N + 1 :=
    (Finset.le_sup (hK.mem_toFinset.mpr hs)).trans (Nat.le_succ N)
  have hcover (x : E) (hx : x ∈ K.space) :
      ∃ i : L.faces, x ∈ convexHull ℝ (i.val : Set E) := by
    rw [oD] at hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    exact ⟨⟨s, hs⟩, hxs⟩
  obtain ⟨R, hR, hRK, _, href⟩ := K.i1t hK hN
    ((↑) : L.faces → Finset E) (fun i => L.indep i.property) hcover
  refine ⟨R, hR, hRK, hRK.aaN.trans oD, fun s hs => ?_⟩
  obtain ⟨i, hi⟩ := href s hs
  exact ⟨i.val, i.property, hi⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qg E]
theorem m2H (K : SimplicialComplex ℝ E)
    (hdim : Module.finrank ℝ E = 2) {t : Finset E}
    (ht : t ∈ K.faces) (hcard : t.card = 3) :
    ∃ J : SimplicialComplex ℝ E,
      J.faces.Finite ∧ J ≤ K ∧ J.space = frontier (convexHull ℝ (t : Set E)) ∧
      (∀ s : Finset E, s ∈ J.faces ↔ s.Nonempty ∧ ∃ p : t, s ⊆ t.erase p) ∧
      (∀ s ∈ J.faces, s.card ≤ 2) ∧
      ∀ p : t, t.erase p ∈ J.faces := by
  classical
  let edge (p : t) : K.faces :=
    ⟨t.erase p, (K.gWL ht hcard p.property).1⟩
  let A : Finset K.faces := Finset.univ.image edge
  let J := K.bD0 A
  have q7 (s : Finset E) : s ∈ J.faces ↔ s.Nonempty ∧ ∃ p : t, s ⊆ t.erase p := by
    rw [K.dYi]
    constructor
    · rintro ⟨hs, u, hu, hsu⟩
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hu
      exact ⟨hs, p, hsu⟩
    · rintro ⟨hs, p, hsp⟩
      exact ⟨hs, edge p, Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩, hsp⟩
  have alO (p : t) : t.erase p ∈ J.faces := by
    apply (q7 _).mpr
    have hp := K.gWL ht hcard p.property
    exact ⟨K.nonempty_of_mem_faces hp.1, p, Finset.Subset.refl _⟩
  have oD : J.space = frontier (convexHull ℝ (t : Set E)) := by
    rw [K.kmU hdim ht hcard]
    ext x
    constructor
    · intro hx
      obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
      obtain ⟨_, p, hsp⟩ := (q7 s).mp hs
      exact mem_iUnion.mpr ⟨p, convexHull_mono hsp hxs⟩
    · intro hx
      obtain ⟨p, hxp⟩ := mem_iUnion.mp hx
      exact J.convexHull_subset_space (alO p) hxp
  refine ⟨J, K.egU A, K.dJE A, oD, q7, ?_, alO⟩
  intro s hs
  obtain ⟨_, p, hsp⟩ := (q7 s).mp hs
  exact (Finset.card_le_card hsp).trans_eq (K.gWL ht hcard p.property).2.1
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qg E]
theorem acYD
    (K L M : SimplicialComplex ℝ E) (hdim : Module.finrank ℝ E = 2)
    {s t r : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (hscard : s.card = 3) (htcard : t.card = 3)
    (hLS : L.space ⊆ convexHull ℝ (s : Set E))
    (hMT : M.space ⊆ convexHull ℝ (t : Set E))
    (hrL : r ∈ L.faces) (hrM : r ∈ M.faces) (cv7 : r.card = 3) : s = t := by
  have hc := L.gbE hdim hrL cv7
  have hcS := interior_mono ((L.convexHull_subset_space hrL).trans hLS) hc
  have hcT := interior_mono ((M.convexHull_subset_space hrM).trans hMT) hc
  by_contra hne
  have cW := K.m2G hs ht hscard htcard hne
    ⟨interior_subset hcS, interior_subset hcT⟩
  exact cW.1.2 hcS
theorem rgJ (K : SimplicialComplex ℝ E)
    (hdim : Module.finrank ℝ E = 2)
    (C : {s : K.faces // s.val.card = 3} → SimplicialComplex ℝ E)
    (hCS : ∀ s, (C s).space ⊆ convexHull ℝ (s.val.val : Set E))
    {s t : {s : K.faces // s.val.card = 3}} {r : Finset E}
    (hrs : r ∈ (C s).faces) (hrt : r ∈ (C t).faces) (cv7 : r.card = 3) : s = t := by
  apply Subtype.ext
  apply Subtype.ext
  exact K.acYD (C s) (C t) hdim
    s.val.property t.val.property s.property t.property (hCS s) (hCS t) hrs hrt cv7
end Geometry.SimplicialComplex
end
section
open Set Module
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem qMu
    (K T : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hdim : finrank ℝ E = 3)
    (hcard : ∀ s ∈ K.faces, s.card ≤ 3) {Z : Set E}
    (hZ : Disjoint Z T.vertices)
    (aapd : ∀ t ∈ T.faces, t.card ≤ 2 → (Z ∩ convexHull ℝ (t : Set E)).Finite)
    (arx : ∀ s ∈ K.faces,
      convexHull ℝ (s : Set E) ⊆ Z ∨
        ∀ t ∈ T.faces, affineSpan ℝ ((s : Set E) ∪ (t : Set E)) = ⊤ ∨
          Disjoint (intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
            (convexHull ℝ (t : Set E))) :
    Disjoint K.space T.vertices ∧
      ∀ t ∈ T.faces, t.card ≤ 2 →
        (K.space ∩ convexHull ℝ (t : Set E)).Finite := by
  classical
  have hrank (s : Finset E) (hs : s ∈ K.faces) :
      finrank ℝ (affineSpan ℝ (s : Set E)).direction ≤ 2 :=
    cUY (K.nonempty_of_mem_faces hs) (hcard s hs)
  constructor
  · apply Set.disjoint_left.mpr
    intro x hxK hxT
    obtain ⟨s, hs, hxs⟩ := K.aYl hK hxK
    have hxt : x ∈ convexHull ℝ (({x} : Finset E) : Set E) := by simp
    rcases arx s hs with hz | hpos
    · exact Set.disjoint_left.mp hZ (hz (intrinsicInterior_subset hxs)) hxT
    · rcases hpos {x} hxT with hspan | hdisjoint
      · have ht := cUY (Finset.singleton_nonempty x)
          (d := 0) (by simp)
        have hd := AffineSubspace.aape hspan
          (by rw [hdim]; have := hrank s hs; omega)
        exact Set.disjoint_left.mp hd (intrinsicInterior_subset hxs) hxt
      · exact Set.disjoint_left.mp hdisjoint hxs hxt
  · intro t ht htc
    have aapf : finrank ℝ (affineSpan ℝ (t : Set E)).direction ≤ 1 :=
      cUY (T.nonempty_of_mem_faces ht) htc
    let C : Finset E → Set E := fun s =>
      intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ∩ convexHull ℝ (t : Set E)
    have hC (s : Finset E) (hs : s ∈ K.faces) : (C s).Finite := by
      rcases arx s hs with hz | hpos
      · exact (aapd t ht htc).subset (fun _ hx =>
          ⟨hz (intrinsicInterior_subset hx.1), hx.2⟩)
      · rcases hpos t ht with hspan | hdisjoint
        · have hr : finrank ℝ (affineSpan ℝ (s : Set E)).direction +
              finrank ℝ (affineSpan ℝ (t : Set E)).direction ≤ finrank ℝ E := by
            rw [hdim]
            exact (Nat.add_le_add (hrank s hs) aapf)
          exact (aapg hspan hr).finite.subset
            (fun _ hx => ⟨intrinsicInterior_subset hx.1, hx.2⟩)
        · have he : C s = ∅ := Set.disjoint_iff_inter_eq_empty.mp hdisjoint
          rw [he]
          exact Set.finite_empty
    apply (hK.biUnion hC).subset
    intro x hx
    obtain ⟨s, hs, hxs⟩ := K.aYl hK hx.1
    exact mem_iUnion.mpr ⟨s, mem_iUnion.mpr ⟨hs, ⟨hxs, hx.2⟩⟩⟩
end Geometry.SimplicialComplex
end
section
open Set Filter
open scoped Topology
namespace PoincareMT.aY.aeQ
theorem aaV6
    {X Y A : Type*} [Qe X] [T2Space X] [CompactSpace X]
    [Qe Y] [T2Space Y] [Qe A] [LocallyPathConnectedSpace A]
    {D : Set X} {B M S O K : Set Y} (f : X → Y) (hf : Qj f)
    (H : D ≃ₜ B) (hH : ∀ x : D, f x = H x)
    (W : (A × unitInterval) ≃ₜ K)
    (hO : IsOpen O) (hOK : O ⊆ K) (hOM : O ⊆ M) (hSO : S ⊆ O)
    (hcenter : ∀ z, (W z : Y) ∈ S ↔ (z.2 : ℝ) = 1/2)
    (y₀ : Y) (hcover : connectedComponentIn (M \ S) y₀ ⊆ B)
    (hfinite : ∀ a, (f ⁻¹' {(W (a,⟨1/2,by norm_num,by norm_num⟩) : Y)}).Finite)
    (x₀ : X)
    (Γ : C(connectedComponentIn (f ⁻¹' S) x₀ × unitInterval,X))
    (bsF : ∀ p, Γ (p,0) = p)
    (az2 : ∀ p (t : unitInterval), 0 < (t : ℝ) → (t : ℝ) < 1 →
      Γ (p,t) ∈ D ∧ f (Γ (p,t)) ∈ connectedComponentIn (M \ S) y₀) :
    ∃ π : C(connectedComponentIn (f ⁻¹' S) x₀,S),
      (∀ p, (π p : Y) = f p) ∧
      IsLocalHomeomorph π := by
  let P := connectedComponentIn (f ⁻¹' S) x₀
  let m : unitInterval := ⟨1/2,by norm_num,by norm_num⟩
  have hP (p : P) : f p ∈ S := connectedComponentIn_subset (f ⁻¹' S) x₀ p.property
  let v (p : P) : K := ⟨f p,hOK (hSO (hP p))⟩
  let π : C(P,A) := ⟨fun p => (W.symm (v p)).1,
    continuous_fst.comp (W.symm.continuous.comp ((hf.comp continuous_subtype_val).subtype_mk _))⟩
  have hπ (p : P) : (W (π p,m) : Y) = f p := by
    have hz : (W.symm (v p)).2 = m := by
      apply Subtype.ext
      apply (hcenter _).mp
      simpa only [W.apply_symm_apply] using hP p
    change (W ((W.symm (v p)).1,m) : Y) = f p
    rw [← hz]
    exact congrArg Subtype.val (W.apply_symm_apply (v p))
  have f7U (a : A) : (W (a,m) : Y) ∈ O := hSO ((hcenter _).mpr rfl)
  have hzero (p : P) : f (Γ (p,0)) ∈ S := by rw [bsF]; exact hP p
  have mNj (p : P) : (f ⁻¹' {f (Γ (p,0))}).Finite := by
    rw [bsF,← hπ]
    exact hfinite (π p)
  have aaV7 : Function.Injective (fun p : P => Γ (p,0)) := by
    intro p q he
    change Γ (p,0) = Γ (q,0) at he
    rw [bsF,bsF] at he
    exact Subtype.ext he
  have hlocal (p : P) : ∃ V : Set P, IsOpen V ∧ p ∈ V ∧ InjOn π V := by
    obtain ⟨V,hV,hpV,hinj⟩ := aaV8
      f hf H hH W hO hOK hOM hcenter y₀ hcover Γ hzero mNj az2 aaV7 p
      (hSO (hzero p))
    refine ⟨V,hV,hpV,?_⟩
    intro q hq z hz he
    apply hinj hq hz
    change f (Γ (q,0)) = f (Γ (z,0))
    rw [bsF,bsF,← hπ q,← hπ z,he]
  have hopen : IsOpenMap π := by
    intro N hN
    apply isOpen_iff_mem_nhds.mpr
    rintro a ⟨p,hp,rfl⟩
    let γ : C(unitInterval,X) :=
      ⟨fun t => Γ (p,t),Γ.continuous.comp (continuous_const.prodMk continuous_id)⟩
    have f0Q : γ 0 = (p : X) := bsF p
    have hstart : f (γ 0) = W (π p,m) := by rw [f0Q,hπ]
    obtain ⟨u,hu,hau,σ,cMc,hσ,_hpath⟩ := aaVV
      f hf H hH W (π p) hO hOK hOM hcenter f7U y₀ hcover γ hstart hfinite (az2 p)
    have xO : connectedComponentIn (f ⁻¹' S) (γ 0) = P := by
      rw [f0Q]
      exact (connectedComponentIn_eq p.property).symm
    let σ' : C(u,P) := ⟨fun b => ⟨σ b,xO.subset (σ b).property⟩,
      (continuous_subtype_val.comp σ.continuous).subtype_mk _⟩
    have aaV9 : σ' ⟨π p,hau⟩ = p := Subtype.ext (cMc.trans f0Q)
    have adi (b : u) : π (σ' b) = (b : A) := by
      have hh : W (π (σ' b),m) = W (b,m) :=
        Subtype.ext ((hπ (σ' b)).trans (hσ b))
      exact congrArg Prod.fst (W.injective hh)
    have htarget : IsOpen (Subtype.val '' (σ' ⁻¹' N)) :=
      hu.isOpenMap_subtype_val _ (hN.preimage σ'.continuous)
    have bb2 : π p ∈ Subtype.val '' (σ' ⁻¹' N) :=
      ⟨⟨π p,hau⟩,by change σ' ⟨π p,hau⟩ ∈ N; rw [aaV9]; exact hp,rfl⟩
    apply mem_of_superset (htarget.mem_nhds bb2)
    rintro _ ⟨b,hb,rfl⟩
    exact ⟨σ' b,hb,adi b⟩
  have aaWa : IsLocalHomeomorph π := by
    apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
    intro p
    obtain ⟨V,hV,hp,hinj⟩ := hlocal p
    exact ⟨V,hV.mem_nhds hp,Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (π.continuous.comp continuous_subtype_val) (injOn_iff_injective.mp hinj)
      (hopen.comp hV.isOpenMap_subtype_val)⟩
  let c : A ≃ₜ S :=
    { toFun := fun a => ⟨W (a,m),(hcenter _).mpr rfl⟩
      invFun := fun y => (W.symm ⟨y,hOK (hSO y.property)⟩).1
      left_inv := fun a => by
        change (W.symm (W (a,m))).1 = a
        rw [W.symm_apply_apply]
      right_inv := fun y => by
        apply Subtype.ext
        have hz : (W.symm ⟨y,hOK (hSO y.property)⟩).2 = m := by
          apply Subtype.ext
          apply (hcenter _).mp
          simpa only [W.apply_symm_apply] using y.property
        change (W ((W.symm ⟨y,hOK (hSO y.property)⟩).1,m) : Y) = y
        rw [← hz]
        exact congrArg Subtype.val (W.apply_symm_apply _)
      continuous_toFun := (continuous_subtype_val.comp (W.continuous.comp
        (continuous_id.prodMk continuous_const))).subtype_mk _
      continuous_invFun := continuous_fst.comp (W.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _)) }
  exact ⟨⟨fun p => c (π p),c.continuous.comp π.continuous⟩,hπ,
    c.isLocalHomeomorph.comp aaWa⟩
end PoincareMT.aY.aeQ
end
section
open Set Metric
open scoped OnePoint
namespace cxa
variable {E X : Type*} [Qb E] [Qc ℝ E]
  [Qe X]
omit [Qc ℝ E] in
theorem m0t
    (e : Qd (sphere (0 : E) 1 × Ioo (-1 : ℝ) 1) X)
    (hes : e.source = univ) (z : sphere (0 : E) 1 × Icc (-1 : ℝ) 1) :
    a4W e hes z ∈ c5I e ↔ (z.2 : ℝ) = 0 := by
  change e (fwG z) ∈ c5I e ↔ _
  rw [m0a e hes]
  change (z.2 : ℝ) / 2 = 0 ↔ (z.2 : ℝ) = 0
  constructor <;> intro h <;> linarith
theorem absl
    (e : Qd (sphere (0 : E) 1 × Ioo (-1 : ℝ) 1) X)
    (hes : e.source = univ) {A B D : Set X}
    (hcover : A ∪ range (a4W e hes) ∪ B = univ)
    (bVa : ∀ z, a4W e hes z ∈ A ↔ (z.2 : ℝ) = -1)
    (dZK : ∀ z, a4W e hes z ∈ B ↔ (z.2 : ℝ) = 1)
    (hAD : A ⊆ D) (hBD : B ⊆ Dᶜ)
    (ju : ∀ z, e z ∈ D ↔ (z.2 : ℝ) ≤ 0)
    (q : X → OnePoint E)
    (hqA : ∀ x ∈ A, q x = ((0 : E) : OnePoint E))
    (hqB : ∀ x ∈ B, q x = ∞)
    (hqC : ∀ z, q (a4W e hes z) = bux z) :
    (∀ x, q x ∈ ((↑) : E → OnePoint E) '' sphere (0 : E) 1 ↔ x ∈ c5I e) ∧
      ∀ x, q x ∈ ((↑) : E → OnePoint E) '' closedBall (0 : E) 1 ↔ x ∈ D := by
  have b0P : c5I e ⊆ range (a4W e hes) :=
    (mZ9 e).trans (rc6 e hes)
  have abs0 (x : X) (hx : x ∈ A) : x ∉ c5I e := by
    intro hp
    obtain ⟨z, hz⟩ := b0P hp
    have hzA : a4W e hes z ∈ A := by rw [hz]; exact hx
    have hzP : a4W e hes z ∈ c5I e := by rw [hz]; exact hp
    have htA := (bVa z).mp hzA
    have htP := (m0t e hes z).mp hzP
    linarith
  have abs1 (x : X) (hx : x ∈ B) : x ∉ c5I e := by
    intro hp
    obtain ⟨z, hz⟩ := b0P hp
    have hzB : a4W e hes z ∈ B := by rw [hz]; exact hx
    have hzP : a4W e hes z ∈ c5I e := by rw [hz]; exact hp
    have htB := (dZK z).mp hzB
    have htP := (m0t e hes z).mp hzP
    linarith
  have abs2 (z : sphere (0 : E) 1 × Icc (-1 : ℝ) 1) :
      a4W e hes z ∈ D ↔ (z.2 : ℝ) ≤ 0 := by
    change e (fwG z) ∈ D ↔ _
    rw [ju]
    change (z.2 : ℝ) / 2 ≤ 0 ↔ (z.2 : ℝ) ≤ 0
    constructor <;> intro h <;> linarith
  constructor
  · intro x
    have hxc : x ∈ A ∪ range (a4W e hes) ∪ B :=
      hcover.symm.subset (mem_univ x)
    rcases hxc with (hxA | ⟨z, rfl⟩) | hxB
    · rw [hqA x hxA]
      refine iff_of_false ?_ (abs0 x hxA)
      rw [OnePoint.coe_injective.mem_set_image, mem_sphere_zero_iff_norm, norm_zero]
      norm_num
    · rw [hqC, absY, m0t]
    · rw [hqB x hxB]
      exact iff_of_false OnePoint.infty_notMem_image_coe (abs1 x hxB)
  · intro x
    have hxc : x ∈ A ∪ range (a4W e hes) ∪ B :=
      hcover.symm.subset (mem_univ x)
    rcases hxc with (hxA | ⟨z, rfl⟩) | hxB
    · rw [hqA x hxA]
      exact iff_of_true ⟨0, by simp, rfl⟩ (hAD hxA)
    · rw [hqC, absZ, abs2]
    · rw [hqB x hxB]
      exact iff_of_false OnePoint.infty_notMem_image_coe (hBD hxB)
end cxa
end
section
open Set Metric
namespace ContinuousMap
variable {X Y : Type*} [MetricSpace X] [CompactSpace X]
  [Qe Y] [T2Space Y] [RegularSpace Y]
theorem abse (q : C(X, Y))
    (hq : Function.Surjective q) (a b : Y) (hab : a ≠ b)
    (abD : ∀ x y, q x = q y ↔ x = y ∨
      (q x = a ∧ q y = a) ∨ (q x = b ∧ q y = b))
    (eX : X ≃ₜ sphere (0 : Qa ℝ (Fin 4)) 1)
    (eY : Y ≃ₜ sphere (0 : Qa ℝ (Fin 4)) 1)
    (p : X) (hpa : q p ≠ a) (hpb : q p ≠ b)
    {U V D P : Set X} {C B : Set Y}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hAU : q ⁻¹' {a} ⊆ U) (hBV : q ⁻¹' {b} ⊆ V)
    (hUD : U ⊆ D) (hVD : V ⊆ Dᶜ) (hP : P ⊆ (U ∪ V)ᶜ)
    (hmark : ∀ x, q x ∈ B ↔ x ∈ P) (wD : ∀ x, q x ∈ C ↔ x ∈ D) :
    ∃ H : X ≃ₜ Y, EqOn H q P ∧ (∀ x, H x ∈ B ↔ x ∈ P) ∧
      ∀ x, H x ∈ C ↔ x ∈ D := by
  obtain ⟨K, L, hK, hL, iV2, iV3, f71, f9X, hdis, hK0, hL0, hKA, hLB⟩ :=
    q.absf hq a b hab abD eX eY p hpa hpb
      hU hV hUV hAU hBV
  have hPc : P ⊆ (interior (K 0) ∪ interior (L 0))ᶜ := by
    intro x hx
    rintro (hxK | hxL)
    · exact hP hx (Or.inl (hK0 (interior_subset hxK)))
    · exact hP hx (Or.inr (hL0 (interior_subset hxL)))
  have bPQ (x y : X) : q x = q y ↔ x = y ∨
      (x ∈ ⋂ n, K n) ∧ (y ∈ ⋂ n, K n) ∨
      (x ∈ ⋂ n, L n) ∧ (y ∈ ⋂ n, L n) := by
    simpa only [hKA, hLB, mem_preimage, mem_singleton_iff] using abD x y
  exact Homeomorph.absg K L hK hL iV2 iV3
    f71 f9X hdis q hq bPQ (hK0.trans hUD) (hL0.trans hVD) hPc hmark wD
end ContinuousMap
end
section
open Set NormedSpace
namespace PoincareMT.aY.Smoothing
variable {n : ℕ} {theta : ℝ}
def koR (n : ℕ) (theta : ℝ) :
    Set ((bbA n).cjq ℂ) :=
  {v | a9I v 0 = 1 ∧ a9I v 1 = Circle.exp theta}
theorem koS (w : a0f n theta) (i : Fin (n + 3)) :
    a9I (gXC w) i = Circle.exp (a9H w i) := rfl
noncomputable def abTY (w : a0f n theta) :
    koR n theta :=
  ⟨gXC w, by
    constructor
    · rw [koS, koN, Circle.exp_zero]
    · rw [koS, abTR w.property]⟩
theorem abTZ (w : a0f n theta) (i : Fin (n + 3)) :
    bHi (gXC w) i = w.val i := by
  have j6 : a9I (gXC w) (i + 1) =
      a9I (gXC w) i * Circle.exp (w.val i) := by
    rw [koS, koS,
      ← Circle.exp_add]
    apply Circle.ext
    exact (m7w w i).symm
  unfold bHi Circle.gcF
  rw [j6, mul_div_cancel_left]
  exact Circle.arg_exp (by linarith [Real.pi_pos, (w.property.1 i).1]) (w.property.1 i).2.le
theorem rnc (i : Fin (n + 3)) :
    Qj (fun v : (bbA n).cjq ℂ => a9I v i) :=
  ((continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
theorem abT0 :
    Qj (bHi : (bbA n).cjq ℂ →
      Fin (n + 3) → ℝ) := by
  apply continuous_pi
  intro i
  have hc : Qj (fun v : (bbA n).cjq ℂ =>
      ((a9I v (i + 1) / a9I v i : Circle) : ℂ)) :=
    continuous_subtype_val.comp
      ((rnc (i + 1)).div' (rnc i))
  apply continuous_iff_continuousAt.mpr
  intro v
  have hs : ((a9I v (i + 1) / a9I v i : Circle) : ℂ) ∈
      Complex.slitPlane :=
    Complex.mem_slitPlane_iff_arg.mpr
      ⟨(gcG v i).2.ne, Circle.coe_ne_zero _⟩
  exact (Complex.continuousAt_arg hs).comp
    (f := fun v : (bbA n).cjq ℂ =>
      ((a9I v (i + 1) / a9I v i : Circle) : ℂ)) hc.continuousAt
noncomputable def abT1 (n : ℕ) {theta : ℝ}
    (lX : theta ∈ Ioo (0 : ℝ) Real.pi) :
    a0f n theta ≃ₜ koR n theta where
  toFun := abTY
  invFun v := ⟨bHi v.val,
    rnd v.val lX v.property.1 v.property.2⟩
  left_inv w := Subtype.ext (funext (abTZ w))
  right_inv v := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact abT2 v.val lX v.property.1 v.property.2
  continuous_toFun := abTQ.subtype_mk _
  continuous_invFun := (abT0.comp continuous_subtype_val).subtype_mk _
theorem abT3 (n : ℕ) {theta : ℝ}
    (lX : theta ∈ Ioo (0 : ℝ) Real.pi) :
    ContractibleSpace (koR n theta) := by
  let := abTA n lX
  exact (abT1 n lX).symm.contractibleSpace
end PoincareMT.aY.Smoothing
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qc ℝ E]
  [Qg E]
theorem abQI (K : SimplicialComplex ℝ E)
    (A : E →ᵃ[ℝ] ℝ) (hK : K.faces.Finite) (hreg : ∀ v ∈ K.vertices, A v ≠ 0)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
    (a : (ℝ × ℝ) →ᴬ[ℝ] E) (r : E →ᴬ[ℝ] (ℝ × ℝ))
    (hleft : Function.LeftInverse r a)
    (hright : LeftInvOn a r {x | A x = 0}) (ha : ∀ y, A (a y) = 0) :
    ∃ (n : (K.dtv A).ConnectedComponent → ℕ)
      (Q : ∀ i, Polygon (ℝ × ℝ) (n i + 3)),
      (∀ i, Function.Injective (Q i) ∧ (Q i).vH) ∧
      a ⁻¹' K.space = ⋃ i, (Q i).boundary ℝ ∧
      Pairwise (fun i j => Disjoint ((Q i).boundary ℝ) ((Q j).boundary ℝ)) := by
  obtain ⟨n, P, hP, hcover, hdisj⟩ :=
    K.m3s A hK hreg hpure k9
  have hbd (i) : (P i).boundary ℝ ⊆ K.space ∩ {x | A x = 0} := by
    rw [hcover]
    exact fun _ hx => mem_iUnion.mpr ⟨i, hx⟩
  have hPi (i) : LeftInvOn a r ((P i).boundary ℝ) := fun _ hx => hright (hbd i hx).2
  let Q := fun i => (P i).aUZ r.toAffineMap
  have hQ (i) : Function.Injective (Q i) ∧ (Q i).vH ∧
      a '' (Q i).boundary ℝ = (P i).boundary ℝ :=
    (P i).cLE (hP i).2 (hP i).1 r.toAffineMap a.toAffineMap (hPi i)
  refine ⟨n, Q, fun i => ⟨(hQ i).1, (hQ i).2.1⟩, ?_, ?_⟩
  · ext y
    constructor
    · intro hy
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover ▸ (show a y ∈ K.space ∩ {x | A x = 0}
        from ⟨hy, ha y⟩))
      rw [← (hQ i).2.2] at hi
      exact mem_iUnion.mpr ⟨i, hleft.injective.mem_set_image.mp hi⟩
    · intro hy
      obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      exact (hbd i ((hQ i).2.2 ▸ mem_image_of_mem a hi)).1
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro y hyi hyj
    exact Set.disjoint_left.mp (hdisj hij)
      ((hQ i).2.2 ▸ mem_image_of_mem a hyi) ((hQ j).2.2 ▸ mem_image_of_mem a hyj)
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem abEJ
    (K : SimplicialComplex ℝ E) (A : E →ᵃ[ℝ] ℝ) (hK : K.faces.Finite)
    (hA : InjOn A K.vertices)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
    (c : ℝ) :
    ∃ (m : ℕ) (n : Fin m → ℕ) (P : ∀ i, Polygon E (n i + 3)) (r : Set E),
      (∀ i, Function.Injective (P i) ∧ (P i).vH) ∧
      r.Subsingleton ∧ r ⊆ K.vertices ∩ {x | A x = c} ∧
      K.space ∩ {x | A x = c} = r ∪ ⋃ i, (P i).boundary ℝ ∧
      Pairwise (fun i j => (P i).boundary ℝ ∩ (P j).boundary ℝ ⊆ r) ∧
      (c ∉ A '' K.vertices → Pairwise (fun i j =>
        Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ))) := by
  classical
  let B : E →ᵃ[ℝ] ℝ := A - AffineMap.const ℝ E c
  have hB (x : E) : B x = 0 ↔ A x = c := by
    change A x - c = 0 ↔ A x = c
    exact sub_eq_zero
  by_cases agu : c ∈ A '' K.vertices
  · obtain ⟨q, hq, hqc⟩ := agu
    have hzero : ∀ v ∈ K.vertices, B v = 0 → v = q := by
      intro v hv hvB
      exact hA hv hq (((hB v).mp hvB).trans hqc.symm)
    obtain ⟨m, n, P, hP, hcover, hpair⟩ := K.rhM
      B hK hq ((hB q).mpr hqc) hzero hpure k9
    refine ⟨m, n, P, {q}, hP, subsingleton_singleton,
      singleton_subset_iff.mpr ⟨hq, hqc⟩, ?_, hpair, ?_⟩
    · simpa only [hB] using hcover
    · intro hc
      exact (hc ⟨q, hq, hqc⟩).elim
  · have hreg : ∀ v ∈ K.vertices, B v ≠ 0 := by
      intro v hv hvB
      exact agu ⟨v, hv, (hB v).mp hvB⟩
    obtain ⟨n, P, hP, hcover, hdisj⟩ :=
      K.m3s B hK hreg hpure k9
    let C := (K.dtv B).ConnectedComponent
    have : Finite C := K.m3t B hK
    let : Fintype C := Fintype.ofFinite C
    let e : Fin (Fintype.card C) ≃ C := (Fintype.equivFin C).symm
    have hdisj' : Pairwise (fun i j : Fin (Fintype.card C) =>
        Disjoint ((P (e i)).boundary ℝ) ((P (e j)).boundary ℝ)) := by
      intro i j hij
      exact hdisj (fun h => hij (e.injective h))
    refine ⟨Fintype.card C, fun i => n (e i), fun i => P (e i), ∅,
      fun i => hP (e i), subsingleton_empty, empty_subset _, ?_, ?_, fun _ => hdisj'⟩
    · rw [empty_union]
      change K.space ∩ {x | A x = c} =
        ⋃ i : Fin (Fintype.card C), (P (e i)).boundary ℝ
      rw [e.surjective.iUnion_comp (fun i => (P i).boundary ℝ)]
      simpa only [hB] using hcover
    · intro i j hij
      exact (disjoint_iff_inter_eq_empty.mp (hdisj' hij)).subset
theorem abEb
    (K : SimplicialComplex ℝ E) (A : E →ᵃ[ℝ] ℝ) (hK : K.faces.Finite)
    (hA : InjOn A K.vertices)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2) :
    ∃ (m : ℝ → ℕ) (n : ∀ c, Fin (m c) → ℕ)
      (P : ∀ c i, Polygon E (n c i + 3)) (r : ℝ → Set E),
      (∀ c i, Function.Injective (P c i) ∧ (P c i).vH) ∧
      (∀ c, (r c).Subsingleton) ∧
      (∀ c, r c ⊆ K.vertices ∩ {x | A x = c}) ∧
      (∀ c, K.space ∩ {x | A x = c} = r c ∪ ⋃ i, (P c i).boundary ℝ) ∧
      (∀ c, Pairwise (fun i j => (P c i).boundary ℝ ∩ (P c j).boundary ℝ ⊆ r c)) ∧
      (∀ c, c ∉ A '' K.vertices →
        Pairwise (fun i j => Disjoint ((P c i).boundary ℝ) ((P c j).boundary ℝ))) ∧
      Function.support (fun c => aJW (fun i => (P c i).boundary ℝ)) ⊆
        A '' K.vertices ∧
      (Function.support (fun c => aJW (fun i => (P c i).boundary ℝ))).Finite := by
  classical
  choose m n P r hP hr iX6 hcover hpair hreg using
    K.abEJ A hK hA hpure k9
  have hsupp : Function.support (fun c =>
      aJW (fun i => (P c i).boundary ℝ)) ⊆ A '' K.vertices := by
    intro c hc
    by_contra hcv
    exact hc (by simp only [aJW, if_pos (hreg c hcv)])
  exact ⟨m, n, P, r, hP, hr, iX6, hcover, hpair, hreg, hsupp,
    ((K.asy hK).image A).subset hsupp⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qc ℝ E]
theorem abKP (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) :
    ∃ (n : ℕ) (f : Fin n → Finset E),
      Function.Injective f ∧ range f = K.faces ∧
      Monotone (fun i => (f i).card) ∧
      (⋃ i, convexHull ℝ (f i : Set E)) = K.space ∧
      ∀ i : Fin n,
        IsCompact (⋃ j ∈ Iio i, convexHull ℝ (f j : Set E)) ∧
        intrinsicFrontier ℝ (convexHull ℝ (f i : Set E)) ⊆
          ⋃ j ∈ Iio i, convexHull ℝ (f j : Set E) ∧
        Disjoint (⋃ j ∈ Iio i, convexHull ℝ (f j : Set E))
          (intrinsicInterior ℝ (convexHull ℝ (f i : Set E))) := by
  classical
  let r : Finset E → Finset E → Prop := fun s t => s.card ≤ t.card
  let : Std.Total r := ⟨fun s t => le_total s.card t.card⟩
  let : IsTrans (Finset E) r := ⟨fun _ _ _ hst htu => le_trans hst htu⟩
  let l : List (Finset E) := hK.toFinset.toList.mergeSort (r · ·)
  have rmd : l.Perm hK.toFinset.toList := List.mergeSort_perm _ _
  have abP4 : l.Nodup := rmd.nodup_iff.mpr hK.toFinset.nodup_toList
  have abP5 : l.Pairwise r := List.pairwise_mergeSort' r _
  have c8P (s : Finset E) : s ∈ l ↔ s ∈ K.faces := by
    rw [rmd.mem_iff]
    simp only [Finset.mem_toList, hK.mem_toFinset]
  let f : Fin l.length → Finset E := l.get
  have hinj : Function.Injective f := abP4.injective_get
  have n8 (i : Fin l.length) : f i ∈ K.faces :=
    (c8P _).mp (List.mem_iff_get.mpr ⟨i, rfl⟩)
  have hsurj (s : Finset E) (hs : s ∈ K.faces) : ∃ i, f i = s :=
    List.mem_iff_get.mp ((c8P s).mpr hs)
  have hmono : Monotone (fun i : Fin l.length => (f i).card) := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hij
    · exact le_rfl
    · exact abP5.rel_get_of_lt hij
  refine ⟨l.length, f, hinj, ?_, hmono, ?_, ?_⟩
  · ext s
    exact ⟨fun ⟨i, hi⟩ => hi ▸ n8 i, hsurj s⟩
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
      obtain ⟨s, hs, kZ, hxs⟩ :=
        K.iUn (n8 i) hx
      obtain ⟨j, rfl⟩ := hsurj s hs
      have hji : j < i := by
        by_contra hji
        have hle := hmono (le_of_not_gt hji)
        exact (not_lt_of_ge hle) (Finset.card_lt_card kZ)
      exact mem_iUnion₂.mpr ⟨j, hji, hxs⟩
    · apply disjoint_left.mpr
      intro x hx aga
      obtain ⟨j, hji, hxj⟩ := mem_iUnion₂.mp hx
      have hne : f j ≠ f i := fun heq => (ne_of_lt hji) (hinj heq)
      have ag8 := K.rmf
        (n8 i) (n8 j) hne (hmono hji.le)
          ⟨hxj, intrinsicInterior_subset aga⟩
      rw [← intrinsicClosure_sdiff_intrinsicInterior] at ag8
      exact ag8.2 aga
end Geometry.SimplicialComplex
end
section
open Set Topology
open scoped Manifold ContDiff
namespace PoincareMT.M38
variable (L : cZ ≃L[ℝ] cZ)
noncomputable def f4T (z : aZ) : aZ :=
  aAq (L z.val)
theorem cDJ (z : aZ) : L z.val ≠ 0 := by
  intro hzero
  apply ne_zero_of_mem_unit_sphere z
  apply L.injective
  simpa only [map_zero] using hzero
theorem mz7 (z : aZ) :
    (f4T L z).val = ‖L z.val‖⁻¹ • L z.val :=
  iKC (cDJ L z)
theorem qFC :
    Function.LeftInverse (f4T L.symm) (f4T L) := by
  intro z
  change aAq (L.symm (f4T L z).val) = z
  rw [mz7, map_smul, L.symm_apply_apply]
  exact efF z
    (inv_pos.mpr (norm_pos_iff.mpr (cDJ L z)))
theorem qFD :
    Qh (𝓡 2) (𝓡 2) ∞ (f4T L) := by
  let : Fact (Module.finrank ℝ cZ = 2 + 1) :=
    ⟨by simp [cZ]⟩
  have hL : Qh (𝓡 2) (𝓡 3) ∞
      (fun z : aZ => L z.val) :=
    L.contDiff.contMDiff.comp contMDiff_coe_sphere
  exact f4U.comp_contMDiff hL
    (fun z => cDJ L z)
noncomputable def a4P :
    Qk (𝓡 2) (𝓡 2) aZ aZ ∞ where
  toFun := f4T L
  invFun := f4T L.symm
  left_inv := qFC L
  right_inv := qFC L.symm
  contMDiff_toFun := qFD L
  contMDiff_invFun := qFD L.symm
theorem iKH (z : aZ) :
    (a4P L z).val = ‖L z.val‖⁻¹ • L z.val :=
  mz7 L z
theorem z80 (z : aZ) :
    ((a4P L).symm z).val =
      ‖L.symm z.val‖⁻¹ • L.symm z.val :=
  mz7 L.symm z
theorem qFs (z : aZ) (t : ℝ) :
    L (t • z.val) = (t * ‖L z.val‖) • (a4P L z).val := by
  calc
    L (t • z.val) = t • L z.val := map_smul L t z.val
    _ = t • (‖L z.val‖ • (a4P L z).val) :=
      congrArg (fun x : cZ => t • x) (cLi (L z.val)).symm
    _ = (t * ‖L z.val‖) • (a4P L z).val :=
      smul_smul t ‖L z.val‖ (a4P L z).val
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace PoincareMT.M38
noncomputable def dHn (r : ℝ) (z : e8) : cZ :=
  (r / (1 - z.2)) • z.1.val
noncomputable def dHo (r : ℝ) (x : cZ) : e8 :=
  (aAq x, 1 - r / ‖x‖)
variable {r : ℝ} (hr : 0 < r)
include hr
theorem mAq {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    r < r / (1 - s) := by
  apply (lt_div_iff₀ (sub_pos.mpr hs.2)).mpr
  nlinarith [mul_pos hr hs.1]
theorem mzP {z : e8}
    (hz : z ∈ Set.univ ×ˢ Set.Ioo (0 : ℝ) 1) :
    ‖dHn r z‖ = r / (1 - z.2) := by
  simp only [dHn, norm_smul, Real.norm_eq_abs,
    abs_of_pos (hr.trans (mAq hr hz.2)),
    show ‖z.1.val‖ = 1 by simp, mul_one]
theorem iKx {z : e8}
    (hz : z ∈ Set.univ ×ˢ Set.Ioo (0 : ℝ) 1) :
    r < ‖dHn r z‖ := by
  rw [mzP hr hz]
  exact mAq hr hz.2
theorem mzL {x : cZ} (hx : r < ‖x‖) :
    dHo r x ∈ Set.univ ×ˢ Set.Ioo (0 : ℝ) 1 := by
  have hnorm : 0 < ‖x‖ := hr.trans hx
  refine ⟨Set.mem_univ _, ?_, ?_⟩
  · change 0 < 1 - r / ‖x‖
    exact sub_pos.mpr ((div_lt_one hnorm).mpr hx)
  · change 1 - r / ‖x‖ < 1
    linarith [div_pos hr hnorm]
theorem mzM :
    Set.LeftInvOn (dHo r) (dHn r)
      (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1) := by
  intro z hz
  apply Prod.ext
  · exact efF z.1 (hr.trans (mAq hr hz.2))
  · change 1 - r / ‖dHn r z‖ = z.2
    rw [mzP hr hz]
    field_simp [hr.ne', (sub_pos.mpr hz.2.2).ne'] <;> ring
theorem mzN :
    Set.LeftInvOn (dHn r) (dHo r) {x | r < ‖x‖} := by
  intro x hx
  have hnorm : 0 < ‖x‖ := hr.trans hx
  change (r / (1 - (1 - r / ‖x‖))) • (aAq x).val = x
  rw [sub_sub_cancel]
  have heq : r / (r / ‖x‖) = ‖x‖ := by field_simp [hr.ne', hnorm.ne']
  rw [heq, cLi]
omit hr in
theorem mzK :
    Qf ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (dHn r)
      (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1) := by
  let : Fact (Module.finrank ℝ cZ = 2 + 1) := ⟨by simp [cZ]⟩
  have hrad : ContDiffOn ℝ ∞ (fun s : ℝ => r / (1 - s)) (Set.Ioo (0 : ℝ) 1) := by
    intro s hs
    exact (contDiffAt_const.div (contDiffAt_const.sub contDiffAt_id)
      (sub_pos.mpr hs.2).ne').contDiffWithinAt
  have gwC : Qf ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun z : e8 => r / (1 - z.2)) (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1) :=
    hrad.contMDiffOn.comp contMDiff_snd.contMDiffOn (fun _ hz => hz.2)
  exact gwC.smul (contMDiff_coe_sphere.comp contMDiff_fst).contMDiffOn
theorem mzO :
    Qf (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (dHo r) {x | r < ‖x‖} := by
  apply (f4U.mono (fun x hx => norm_pos_iff.mp (hr.trans hx))).prodMk
  intro x hx
  have hnorm : 0 < ‖x‖ := hr.trans hx
  have hs : ContDiffAt ℝ ∞ (fun y : cZ => 1 - r / ‖y‖) x :=
    contDiffAt_const.sub (contDiffAt_const.div
      (contDiffAt_norm ℝ (norm_pos_iff.mp hnorm)) hnorm.ne')
  exact hs.contMDiffAt.contMDiffWithinAt
noncomputable def qE9 :
    (aZ × Set.Ioo (0 : ℝ) 1) ≃ₜ {x : cZ | r < ‖x‖} where
  toFun z := ⟨dHn r (z.1, z.2.val),
    iKx hr ⟨Set.mem_univ _, z.2.property⟩⟩
  invFun x := ((dHo r x.val).1,
    ⟨(dHo r x.val).2, (mzL hr x.property).2⟩)
  left_inv z := by
    have h := mzM hr
      (show (z.1, z.2.val) ∈ Set.univ ×ˢ Set.Ioo (0 : ℝ) 1 from
        ⟨Set.mem_univ _, z.2.property⟩)
    apply Prod.ext
    · exact congrArg (fun w : e8 => w.1) h
    · exact Subtype.ext (congrArg (fun w : e8 => w.2) h)
  right_inv x := Subtype.ext (mzN hr x.property)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (mzK (r := r)).continuousOn.comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      (fun z => ⟨Set.mem_univ _, z.2.property⟩)
  continuous_invFun := by
    have h := (mzO hr).continuousOn.domRestrict
    exact h.fst.prodMk (h.snd.subtype_mk _)
noncomputable def qGh : ae2 {x : cZ | r < ‖x‖} where
  homeomorph := qE9 hr
  coordinate := dHn r
  aLn _ := rfl
  av5 := mzK
  inverse := dHo r
  auh _ hx := mzL hr hx
  tA := mzM hr
  z7 := mzN hr
  yF := mzO hr
theorem z8f (z : aZ) {R : ℝ} (hR : r < R) :
    (qGh hr).inverse (R • z.val) = (z, 1 - r / R) := by
  have hR0 : 0 < R := hr.trans hR
  change (aAq (R • z.val), 1 - r / ‖R • z.val‖) = (z, 1 - r / R)
  rw [efF z hR0, norm_smul, Real.norm_eq_abs, abs_of_pos hR0,
    show ‖z.val‖ = 1 by simp, mul_one]
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
namespace PoincareMT.M38
def aVW : TopologicalSpace.Opens cZ :=
  ⟨{0}ᶜ, isOpen_compl_singleton⟩
variable (phi : Qk (𝓡 2) (𝓡 2) aZ aZ ∞)
theorem aacH (n : ℤ) :
    Qh (𝓡 2) (𝓡 2) ∞ (fun x => (phi.toEquiv ^ n) x) := by
  cases n with
  | ofNat n =>
      change Qh (𝓡 2) (𝓡 2) ∞ (⇑(phi.toEquiv ^ (n : ℤ)))
      rw [zpow_natCast, Equiv.Perm.coe_pow, Diffeomorph.coe_toEquiv]
      exact (phi.contMDiff).iterate n
  | negSucc n =>
      change Qh (𝓡 2) (𝓡 2) ∞ (⇑(phi.toEquiv ^ Int.negSucc n))
      rw [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow, Equiv.Perm.coe_inv,
        Diffeomorph.toEquiv_coe_symm]
      exact (phi.symm.contMDiff).iterate (n + 1)
noncomputable def bQH (n : ℤ) (x : aVW) :
    aVW :=
  ⟨(Real.exp (n : ℝ) * ‖x.val‖) •
      ((phi.toEquiv ^ (-n)) (aAq x.val)).val, by
    have hr : 0 < Real.exp (n : ℝ) * ‖x.val‖ :=
      mul_pos (Real.exp_pos _) (norm_pos_iff.mpr x.property)
    change (Real.exp (n : ℝ) * ‖x.val‖) •
      ((phi.toEquiv ^ (-n)) (aAq x.val)).val ≠ 0
    apply norm_pos_iff.mp
    simpa [norm_smul, abs_of_pos hr] using hr⟩
theorem qHI (n : ℤ) (x : aVW) :
    ‖(bQH phi n x).val‖ = Real.exp (n : ℝ) * ‖x.val‖ := by
  simp [bQH, norm_smul]
theorem mA0 (n : ℤ) (x : aVW) :
    aAq (bQH phi n x).val =
      (phi.toEquiv ^ (-n)) (aAq x.val) :=
  efF _ (mul_pos (Real.exp_pos _) (norm_pos_iff.mpr x.property))
theorem qHJ (x : aVW) :
    bQH phi 0 x = x := by
  apply Subtype.ext
  simpa only [bQH, Int.cast_zero, Real.exp_zero, one_mul, neg_zero,
    zpow_zero, Equiv.Perm.one_apply] using cLi x.val
theorem aacI (m n : ℤ) (x : aVW) :
    bQH phi m (bQH phi n x) = bQH phi (m + n) x := by
  apply Subtype.ext
  change (Real.exp (m : ℝ) * ‖(bQH phi n x).val‖) •
      ((phi.toEquiv ^ (-m)) (aAq (bQH phi n x).val)).val =
    (Real.exp ((m + n : ℤ) : ℝ) * ‖x.val‖) •
      ((phi.toEquiv ^ (-(m + n))) (aAq x.val)).val
  rw [qHI, mA0, Int.cast_add, Real.exp_add,
    neg_add, zpow_add, Equiv.Perm.mul_apply, mul_assoc]
theorem qHK :
    Qh (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x : aVW => ‖x.val‖) := by
  intro x
  apply (contMDiffAt_subtype_iff (U := aVW)).mpr
  exact (contDiffAt_norm ℝ x.property).contMDiffAt
theorem mA1 (n : ℤ) :
    Qh (𝓡 3) (𝓡 3) ∞ (bQH phi n) := by
  let : Fact (Module.finrank ℝ cZ = 2 + 1) := ⟨by simp [cZ]⟩
  apply (ContMDiff.subtypeVal_comp_iff aVW _).mp
  have hd : Qh (𝓡 3) (𝓡 2) ∞
      (fun x : aVW => aAq x.val) :=
    f4U.comp_contMDiff contMDiff_subtype_val (fun x => x.property)
  have hs : Qh (𝓡 3) (𝓡 3) ∞
      (fun x : aVW =>
        ((phi.toEquiv ^ (-n)) (aAq x.val)).val) :=
    contMDiff_coe_sphere.comp ((aacH phi (-n)).comp hd)
  exact (contMDiff_const.mul qHK).smul hs
noncomputable def a3p (x : aVW) : ℝ := Real.log ‖x.val‖
theorem f5c :
    Qh (𝓡 3) 𝓘(ℝ, ℝ) ∞ a3p := by
  intro x
  exact (Real.contDiffAt_log.mpr (norm_ne_zero_iff.mpr x.property)).contMDiffAt.comp x
    (qHK x)
theorem dHx (n : ℤ) (x : aVW) :
    a3p (bQH phi n x) = (n : ℝ) + a3p x := by
  rw [a3p, qHI,
    Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.mpr x.property), Real.log_exp]
  rfl
@[instance_reducible]
noncomputable def dHy : AddAction ℤ aVW where
  vadd := bQH phi
  zero_vadd := qHJ phi
  add_vadd := fun m n x => (aacI phi m n x).symm
end PoincareMT.M38
end
section
noncomputable section
open Set Metric
open scoped BigOperators Manifold ContDiff Topology NNReal
universe u
namespace Poincare.Topology.dfv
variable {N : Nat} {M : Type u} [Qe M]
  [ChartedSpace (Qa Real (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {e : C(M, Qa Real (Fin N))} {epsilon : NNReal}
  (G : dfv e epsilon)
def bDI : Set (Finset (Qa Real (Fin N))) :=
  {s | s ∈ G.K.faces ∧ ∃ q : M,
    e q ∈ convexHull Real (s : Set (Qa Real (Fin N)))}
instance afv4 : Fintype G.bDI :=
  (G.finite.subset (fun _ hs => hs.1)).fintype
def dHi (s : G.bDI) : Qa Real (Fin N) :=
  ccI (Set.range e) (N - 2) s.val
theorem qA4 (s : G.bDI) :
    ∃ w : Qa Real (Fin N) → Real,
      (∀ v ∈ s.val, 0 < w v) ∧ (∑ v ∈ s.val, w v) = 1 ∧
      (∑ v ∈ s.val, w v • v) = G.dHi s := by
  obtain ⟨_, w, hbound, hsum, hval⟩ := G.centers s s.property.1 s.property.2
  have jh : 0 < brC N (N - 4) /
      (2 * (N + 1 : Real) * (2 : Real) ^ (N + 1)) := by
    dsimp [brC, b2R, dWO]
    positivity
  exact ⟨w, fun v hv => jh.trans_le (hbound v hv), hsum, hval⟩
theorem qAY (s : G.bDI) :
    G.dHi s ∈ convexHull Real (s.val : Set (Qa Real (Fin N))) := by
  obtain ⟨w, hw, hsum, hval⟩ := G.qA4 s
  exact Finset.mem_convexHull'.mpr ⟨w, fun v hv => (hw v hv).le, hsum, hval⟩
def zZi :
    (aJm G.bDI).space ≃ₜ
      Set.range (a3o G.bDI G.dHi) :=
  f4k G.K Subtype.val (fun s => s.property.1)
    (fun _ _ => Iff.rfl) G.dHi G.qA4
theorem zY9 :
    Function.Injective (a3o G.bDI G.dHi) := by
  intro x y h
  exact G.zZi.injective (Subtype.ext h)
theorem qA5 (t : Finset G.bDI)
    (hchain : ∀ i ∈ t, ∀ j ∈ t, i ≤ j ∨ j ≤ i) : t.card ≤ 4 := by
  classical
  let rank (i : G.bDI) := i.val.card
  have hinj : Set.InjOn rank (t : Set G.bDI) := by
    intro i hi j hj hij
    rcases hchain i hi j hj with hle | hle
    · exact Subtype.ext (Finset.eq_of_subset_of_card_le hle (le_of_eq hij.symm))
    · exact (Subtype.ext (Finset.eq_of_subset_of_card_le hle (le_of_eq hij))).symm
  calc
    t.card = (t.image rank).card := (Finset.card_image_iff.mpr hinj).symm
    _ ≤ (Finset.Icc (N - 2) (N + 1)).card := by
      apply Finset.card_le_card
      intro n hn
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_Icc.mpr
        ⟨(G.centers i i.property.1 i.property.2).1, (G.geometry i i.property.1).1⟩
    _ ≤ 4 := by
      rw [Nat.card_Icc]
      have hN := G.j8U
      omega
theorem zYW
    (t : Finset (G.bDI → Real)) (ht : t ∈ (aJm G.bDI).faces) :
    t.card ≤ 4 := by
  obtain ⟨s, _, hchain, rfl⟩ := (c33 G.bDI t).mp ht
  exact (Finset.card_image_le).trans (G.qA5 s hchain)
def bQz (p : M) : Set (Finset (Qa Real (Fin N))) :=
  {s | s ∈ G.bDI ∧
    ∀ x ∈ convexHull Real (s : Set (Qa Real (Fin N))),
      ‖x - e p‖ ≤ 6 * (N + 1 : Real) * G.h}
instance afv5 (p : M) : Fintype (G.bQz p) :=
  (G.finite.subset (fun _ hs => hs.1.1)).fintype
def c32 (p : M) (s : G.bQz p) : Qa Real (Fin N) :=
  ccI {x | bt8 (aP3 e p) (e p) x = 0}
    (N - 2) s.val
def eAP (p : M) (s : G.bQz p) : Qa Real (Fin N) :=
  ccI (Set.range e) (N - 2) s.val
theorem gPd (p : M) (s : G.bQz p) :
    bt8 (aP3 e p) (e p) (G.c32 p s) = 0 ∧
    (∃ w : Qa Real (Fin N) → Real,
      (∀ v ∈ s.val, brC N (N - 4) /
        (4 * (N + 1 : Real) * (2 : Real) ^ (N + 1)) ≤ w v) ∧
      (∑ v ∈ s.val, w v) = 1 ∧ (∑ v ∈ s.val, w v • v) = G.c32 p s) ∧
    ‖G.eAP p s - G.c32 p s‖ ≤
      24 * (N + 1 : Real) ^ 2 * (epsilon : Real) * G.h / brC N (N - 4) :=
  (G.mxD p s s.property.1.1 s.property.2).2 s.property.1.2
theorem mxC (p : M) (s : G.bQz p) :
    ∃ w : Qa Real (Fin N) → Real,
      (∀ v ∈ s.val, 0 < w v) ∧ (∑ v ∈ s.val, w v) = 1 ∧
      (∑ v ∈ s.val, w v • v) = G.c32 p s := by
  obtain ⟨w, hbound, hsum, hval⟩ := (G.gPd p s).2.1
  have jh : 0 < brC N (N - 4) /
      (4 * (N + 1 : Real) * (2 : Real) ^ (N + 1)) := by
    dsimp [brC, b2R, dWO]
    positivity
  exact ⟨w, fun v hv => jh.trans_le (hbound v hv), hsum, hval⟩
def zZj (p : M) :
    (aJm (G.bQz p)).space ≃ₜ
      Set.range (a3o (G.bQz p) (G.c32 p)) :=
  f4k G.K Subtype.val (fun s => s.property.1.1)
    (fun _ _ => Iff.rfl) (G.c32 p) (G.mxC p)
theorem iJN (p : M) :
    Function.Injective (a3o (G.bQz p) (G.c32 p)) := by
  intro x y h
  exact (G.zZj p).injective (Subtype.ext h)
theorem zZk (p : M)
    (s : Finset (Qa Real (Fin N))) (hs : s ∈ G.bQz p)
    (t : Finset (Qa Real (Fin N))) (hts : t ⊆ s)
    (ht : ∃ x ∈ convexHull Real (t : Set (Qa Real (Fin N))),
      bt8 (aP3 e p) (e p) x = 0) :
    t ∈ G.bQz p := by
  have htne : t.Nonempty := by
    obtain ⟨x, hx, _⟩ := ht
    by_contra hn
    have ht0 := Finset.not_nonempty_iff_eq_empty.mp hn
    simp only [ht0, Finset.coe_empty, convexHull_empty, Set.mem_empty_iff_false] at hx
  have htK := G.K.down_closed hs.1.1 hts htne
  have hsize : ∀ x ∈ convexHull Real (t : Set (Qa Real (Fin N))),
      ‖x - e p‖ ≤ 6 * (N + 1 : Real) * G.h :=
    fun x hx => hs.2 x (convexHull_mono hts hx)
  exact ⟨⟨htK, (G.mxD p t htK hsize).1.mpr ht⟩, hsize⟩
theorem zZl (p : M) :
    Set.range (a3o (G.bQz p) (G.c32 p)) =
      {x | ∃ s : G.bQz p,
        x ∈ convexHull Real (s.val : Set (Qa Real (Fin N))) ∧
          bt8 (aP3 e p) (e p) x = 0} :=
  mxG (bt8 (aP3 e p) (e p))
    (G.bQz p) (G.zZk p) (G.c32 p)
    (fun s => ⟨(G.gPd p s).1, G.mxC p s⟩)
theorem zZb (p : M) (x : Qa Real (Fin N))
    (adH : bt8 (aP3 e p) (e p) x = 0)
    (hsize : ‖x - e p‖ ≤ 4 * (N + 1 : Real) * G.h) :
    x ∈ Set.range (a3o (G.bQz p) (G.c32 p)) := by
  have hLh : 0 < (N + 1 : Real) * G.h := mul_pos (by positivity) G.h_pos
  have zZm : x ∈ G.K.space := by
    apply G.cover x
    have hdist : infDist x (Set.range e) ≤ ‖x - e p‖ := by
      exact (infDist_le_dist_of_mem (x := x) (Set.mem_range_self p)).trans_eq
        (dist_eq_norm x (e p))
    exact hdist.trans (hsize.trans (by nlinarith))
  obtain ⟨s, hsK, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp zZm
  have qA6 : ∀ y ∈ convexHull Real (s : Set (Qa Real (Fin N))),
      ‖y - e p‖ ≤ 6 * (N + 1 : Real) * G.h := by
    intro y hy
    have hd : ‖y - x‖ ≤ 2 * (N + 1 : Real) * G.h := by
      rw [← dist_eq_norm]
      exact (dist_le_diam_of_mem (s.finite_toSet.isCompact_convexHull Real).isBounded
        hy hxs).trans (G.geometry s hsK).2.1
    have htri := dist_triangle y x (e p)
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at htri
    linarith
  have lxK : s ∈ G.bQz p :=
    ⟨⟨hsK, (G.mxD p s hsK qA6).1.mpr ⟨x, hxs, adH⟩⟩, qA6⟩
  rw [G.zZl p]
  exact ⟨⟨s, lxK⟩, hxs, adH⟩
theorem zZd (p : M) (t : Finset (G.bQz p))
    (hchain : ∀ i ∈ t, ∀ j ∈ t, i ≤ j ∨ j ≤ i) : t.card ≤ 4 := by
  classical
  let inc (s : G.bQz p) : G.bDI := ⟨s.val, s.property.1⟩
  have hinj : Function.Injective inc := by
    intro i j hij
    exact Subtype.ext (congrArg (fun s : G.bDI => s.val) hij)
  rw [← Finset.card_image_of_injective t hinj]
  apply G.qA5
  intro i hi j hj
  obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hj
  exact hchain i' hi' j' hj'
end Poincare.Topology.dfv
end
end
section
open Set Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace
namespace PoincareMT.Topology.Surface
private theorem adKZ
    {f : Qa ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ ∞ f)
    {p : Qa ℝ (Fin 2)} (hdf : fderiv ℝ f p ≠ 0) :
    ∃ G : Qd (Qa ℝ (Fin 2)) (ℝ × ℝ),
      p ∈ G.source ∧ G p = (f p, 0) ∧ (∀ z, (G z).1 = f z) ∧
      ContDiffOn ℝ ∞ G G.source ∧ ContDiffOn ℝ ∞ G.symm G.target := by
  have hlin : (fderiv ℝ f p).toLinearMap ≠ 0 := by
    intro h
    apply hdf
    ext z
    exact congrArg (fun L : Qa ℝ (Fin 2) →ₗ[ℝ] ℝ => L z) h
  have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero hlin
  have hpos : 0 < Module.finrank ℝ (LinearMap.ker (fderiv ℝ f p).toLinearMap) := by
    simp only [finrank_euclideanSpace, Fintype.card_fin] at hdim
    omega
  have : Nontrivial (LinearMap.ker (fderiv ℝ f p).toLinearMap) :=
    Module.finrank_pos_iff.mp hpos
  obtain ⟨v, hv⟩ := exists_ne (0 : LinearMap.ker (fderiv ℝ f p).toLinearMap)
  have aZy : (v : Qa ℝ (Fin 2)) ≠ 0 := fun h => hv (Subtype.ext h)
  let l : Qa ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (v : Qa ℝ (Fin 2))
  let g := fun z : Qa ℝ (Fin 2) => l z - l p
  have hg : ContDiff ℝ ∞ g := l.contDiff.sub contDiff_const
  have hdg : fderiv ℝ g p = l := by
    rw [fderiv_sub_const, l.fderiv]
  have hvg : fderiv ℝ g p v ≠ 0 := by
    rw [hdg]
    exact inner_self_ne_zero.mpr aZy
  obtain ⟨F, hpF, hF, _, _⟩ :=
    Poincare.Topology.Plane.Curves.kzi
      hf.contDiffAt hg.contDiffAt hdf v.property hvg
  have hFeq : (F : Qa ℝ (Fin 2) → ℝ × ℝ) = fun z => (f z, g z) := funext hF
  have bbI : ContDiff ℝ ∞ F := by
    rw [hFeq]
    exact hf.prodMk hg
  obtain ⟨A, hA⟩ :=
    Poincare.Topology.Plane.Curves.kzh hdf v.property hvg
  have hdF : HasFDerivAt F (A : Qa ℝ (Fin 2) →L[ℝ] (ℝ × ℝ)) p := by
    rw [hFeq]
    convert! ((hf.differentiable (by simp)).differentiableAt.hasFDerivAt).prodMk
      ((hg.differentiable (by simp)).differentiableAt.hasFDerivAt) using 1
    exact ContinuousLinearMap.ext hA
  obtain ⟨G, hpG, hG, _, na8, apS⟩ :=
    r2p F hpF isOpen_univ (mem_univ p)
      bbI.contDiffOn A hdF
  refine ⟨G, hpG, ?_, fun z => ?_, na8, apS⟩
  · rw [hG, hF]
    simp [g]
  · rw [hG, hF]
universe u
variable {M : Type u} [Qe M]
  [ChartedSpace (Qa ℝ (Fin 2)) M]
theorem adK0 [IsManifold (𝓡 2) ∞ M]
    (x : M) {r : ℝ} (hr : 0 < r)
    (hsub : closedBall (chartAt (Qa ℝ (Fin 2)) x x) r ⊆
      (chartAt (Qa ℝ (Fin 2)) x).target)
    {p : M} (hp : p ∈ ar0 x r) :
    ∃ C : Qd (Qa ℝ (Fin 2)) M,
      p ∈ C.target ∧ C.symm p = 0 ∧
      C.target ⊆ (chartAt (Qa ℝ (Fin 2)) x).source ∧
      Qf (𝓡 2) (𝓡 2) ∞ C C.source ∧
      Qf (𝓡 2) (𝓡 2) ∞ C.symm C.target ∧
      (∀ z ∈ C.source,
        ‖chartAt (Qa ℝ (Fin 2)) x (C z) -
          chartAt (Qa ℝ (Fin 2)) x x‖ ^ 2 - r ^ 2 = z 0) ∧
      (∀ z ∈ C.source, C z ∈ ar0 x r ↔ z 0 = 0) := by
  let e := chartAt (Qa ℝ (Fin 2)) x
  let f := fun z : Qa ℝ (Fin 2) => ‖z - e x‖ ^ 2 - r ^ 2
  have hps := eFC x hsub hp
  have hf : ContDiff ℝ ∞ f :=
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub contDiff_const
  have hdf : fderiv ℝ f (e p) ≠ 0 := by
    rw [fderiv_sub_const]
    exact (nw8 x hr hsub hp).2
  have hfp : f (e p) = 0 :=
    sub_eq_zero.mpr ((eFD x hr hsub hps).mp hp)
  obtain ⟨G, hpG, hGp, j84, hG, apS⟩ :=
    adKZ hf hdf
  let L := m8
  let H := L.toHomeomorph.toOpenPartialHomeomorph.trans G.symm
  let C := H.trans e.symm
  have hH : ContDiffOn ℝ ∞ H H.source :=
    apS.comp L.contDiff.contDiffOn (fun _ hz => hz.2)
  have aNc : ContDiffOn ℝ ∞ H.symm H.target :=
    L.symm.contDiff.comp_contDiffOn (hG.mono (fun _ hz => hz.1))
  have hC : Qf (𝓡 2) (𝓡 2) ∞ C C.source :=
    (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞) (x := x)).comp
      (hH.contMDiffOn.mono (fun _ hz => hz.1)) (fun _ hz => hz.2)
  have aHi : Qf (𝓡 2) (𝓡 2) ∞ C.symm C.target :=
    aNc.contMDiffOn.comp
      ((contMDiffOn_chart (I := 𝓡 2) (n := ∞) (x := x)).mono (fun _ hz => hz.1))
      (fun _ hz => hz.2)
  have aae (z : Qa ℝ (Fin 2)) (hz : z ∈ C.source) :
      ‖e (C z) - e x‖ ^ 2 - r ^ 2 = z 0 := by
    have h := congrArg Prod.fst (G.right_inv hz.1.2)
    rw [j84] at h
    change ‖e (e.symm (G.symm (L z))) - e x‖ ^ 2 - r ^ 2 = z 0
    rw [e.right_inv (show G.symm (L z) ∈ e.target from hz.2)]
    exact h
  refine ⟨C, ⟨hps, hpG, mem_univ _⟩, ?_, fun _ hz => hz.1, hC, aHi, aae, ?_⟩
  · change L.symm (G (e p)) = 0
    rw [hGp, hfp]
    exact map_zero L.symm
  · intro z hz
    rw [eFD x hr hsub (C.map_source hz).1]
    rw [← aae z hz, sub_eq_zero]
structure g2s (x : M) (r : ℝ) (p : M) where
  coordinates : Qd (Qa ℝ (Fin 2)) M
  width : ℝ
  anr : 0 < width
  bTh : p ∈ coordinates.target
  bfG : coordinates.symm p = 0
  cKm : coordinates.target ⊆ (chartAt (Qa ℝ (Fin 2)) x).source
  smooth : Qf (𝓡 2) (𝓡 2) ∞ coordinates coordinates.source
  ce9 : Qf (𝓡 2) (𝓡 2) ∞ coordinates.symm coordinates.target
  rectangle_subset : d1q 0 0 width ⊆ coordinates.source
  nw9 : ∀ z ∈ coordinates.source,
    ‖chartAt (Qa ℝ (Fin 2)) x (coordinates z) -
      chartAt (Qa ℝ (Fin 2)) x x‖ ^ 2 - r ^ 2 = z 0
  circle : ∀ z ∈ coordinates.source, coordinates z ∈ ar0 x r ↔ z 0 = 0
namespace g2s
variable {x p : M} {r : ℝ} (P : g2s x r p)
def bcU : Set M := P.coordinates '' ghy 0 0 P.width
def carrier : Set M := P.coordinates '' d1q 0 0 P.width
theorem dK7 : P.bcU ⊆ P.carrier :=
  image_mono (kzQ _ _ _)
theorem ghz : IsOpen P.bcU :=
  P.coordinates.isOpen_image_of_subset_source (r2q _ _ _)
    ((kzQ _ _ _).trans P.rectangle_subset)
theorem eld : p ∈ P.bcU := by
  refine ⟨P.coordinates.symm p, ?_, P.coordinates.right_inv P.bTh⟩
  rw [P.bfG]
  change m8 0 ∈ ball (0, 0) P.width
  rw [map_zero]
  exact mem_ball_self P.anr
theorem dys : P.carrier ⊆ P.coordinates.target := by
  rintro _ ⟨z, hz, rfl⟩
  exact P.coordinates.map_source (P.rectangle_subset hz)
end g2s
theorem adK1 [IsManifold (𝓡 2) ∞ M]
    (x : M) {r : ℝ} (hr : 0 < r)
    (hsub : closedBall (chartAt (Qa ℝ (Fin 2)) x x) r ⊆
      (chartAt (Qa ℝ (Fin 2)) x).target)
    {p : M} (hp : p ∈ ar0 x r) {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ P : g2s x r p, P.carrier ⊆ N := by
  obtain ⟨C, hpC, hcenter, htarget, hC, aHi, aao, agL⟩ :=
    adK0 x hr hsub hp
  have hzero : (0 : Qa ℝ (Fin 2)) ∈ C.source := by
    rw [← hcenter]
    exact C.map_target hpC
  have bWl : C 0 = p := by
    rw [← hcenter]
    exact C.right_inv hpC
  have hsource : C.source ∩ C ⁻¹' N ∈ 𝓝 (0 : Qa ℝ (Fin 2)) :=
    Filter.inter_mem (C.open_source.mem_nhds hzero)
      ((C.continuousAt hzero).preimage_mem_nhds (bWl.symm ▸ hN))
  have ad7 : m8.symm ⁻¹' (C.source ∩ C ⁻¹' N) ∈
      𝓝 (0 : ℝ × ℝ) := by
    apply m8.symm.continuous.continuousAt.preimage_mem_nhds
    simpa only [map_zero] using hsource
  obtain ⟨δ, hδ, bxD⟩ := Metric.mem_nhds_iff.mp ad7
  have bOP : d1q 0 0 (δ / 2) ⊆ C.source ∩ C ⁻¹' N := by
    intro z hz
    have hz' : m8 z ∈ ball (0 : ℝ × ℝ) δ :=
      closedBall_subset_ball (half_lt_self hδ) hz
    have h := bxD hz'
    change m8.symm (m8 z) ∈ C.source ∩ C ⁻¹' N at h
    simpa only [m8.symm_apply_apply] using h
  let P : g2s x r p := {
    coordinates := C
    width := δ / 2
    anr := half_pos hδ
    bTh := hpC
    bfG := hcenter
    cKm := htarget
    smooth := hC
    ce9 := aHi
    rectangle_subset := fun _ hz => (bOP hz).1
    nw9 := aao
    circle := agL }
  refine ⟨P, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (bOP hz).2
end PoincareMT.Topology.Surface
end
section
open Set Metric
open scoped Manifold ContDiff Topology
namespace PoincareMT.Topology.Surface
universe u v
variable {M : Type u} [Qe M]
  [ChartedSpace (Qa ℝ (Fin 2)) M]
theorem lfk (p : M) {r : ℝ} (hr : 0 < r)
    (htarget : ball (chartAt (Qa ℝ (Fin 2)) p p) r ⊆
      (chartAt (Qa ℝ (Fin 2)) p).target)
    {V : Set M} (hV : V.Finite) :
    IsPreconnected (((chartAt (Qa ℝ (Fin 2)) p).symm ''
      ball (chartAt (Qa ℝ (Fin 2)) p p) r) \ V) := by
  let c := chartAt (Qa ℝ (Fin 2)) p
  let B : Qd (Qa ℝ (Fin 2)) (Qa ℝ (Fin 2)) :=
    OpenPartialHomeomorph.univBall (c p) r
  have bBJ : B.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have eyV : B.target = ball (c p) r := OpenPartialHomeomorph.univBall_target _ hr
  have a5y (z : Qa ℝ (Fin 2)) : B z ∈ ball (c p) r := by
    rw [← eyV]
    exact B.map_source (bBJ ▸ mem_univ z)
  let g : Qa ℝ (Fin 2) → M := c.symm ∘ B
  have hg : Qj g := c.continuousOn_symm.comp_continuous
    (OpenPartialHomeomorph.continuous_univBall _ _) (fun z => htarget (a5y z))
  have hginj : Function.Injective g := by
    intro z w h
    apply B.injOn (bBJ ▸ mem_univ z) (bBJ ▸ mem_univ w)
    exact c.symm.injOn (htarget (a5y z)) (htarget (a5y w)) h
  have hpre : (g ⁻¹' V).Finite := hV.preimage hginj.injOn
  have hrank : 1 < Module.rank ℝ (Qa ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hconn := (hpre.countable.isConnected_compl_of_one_lt_rank hrank).isPreconnected.image
    g hg.continuousOn
  have himage : g '' (g ⁻¹' V)ᶜ = (c.symm '' ball (c p) r) \ V := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨B z, a5y z, rfl⟩, hz⟩
    · rintro ⟨⟨z, hz, rfl⟩, hnot⟩
      obtain ⟨w, _, hw⟩ := B.surjOn (eyV.symm ▸ hz)
      refine ⟨w, ?_, ?_⟩
      · change c.symm (B w) ∉ V
        simpa only [hw] using hnot
      · simp only [g, Function.comp_apply, hw]
  rwa [himage] at hconn
variable [IsManifold (𝓡 2) ∞ M]
theorem aVx.adNt (e : aVx M)
    (hinj : InjOn e.map (Icc (0 : ℝ) 1))
    {p : M} (hp : p ∈ e.map '' Icc (0 : ℝ) 1)
    {N : Set M} (hN : IsOpen N) (hpN : p ∈ N)
    {V : Set M} (hV : V.Finite) :
    ∃ z ∈ N, z ∈ e.map '' Icc (0 : ℝ) 1 ∧ z ∉ V := by
  have hclosure : p ∈ closure (e.map '' Ioo (0 : ℝ) 1) :=
    ((e.r2m isClosed_closure).mpr subset_closure) hp
  obtain ⟨z, hzN, t, ht, rfl⟩ := mem_closure_iff.mp hclosure N hN hpN
  have biR : Ioo (0 : ℝ) 1 ∩ e.map ⁻¹' N ∈ 𝓝 t :=
    Filter.inter_mem (isOpen_Ioo.mem_nhds ht)
      ((e.smooth.continuousOn.continuousAt (Icc_mem_nhds ht.1 ht.2)).preimage_mem_nhds
        (hN.mem_nhds hzN))
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp biR
  have hinj' : InjOn e.map (Ioo a b) := hinj.mono
    (fun u hu => Ioo_subset_Icc_self (hsub hu).1)
  have enX : (e.map '' Ioo a b).Infinite :=
    Set.Infinite.image hinj' (Ioo_infinite (hab.1.trans hab.2))
  obtain ⟨w, ⟨u, hu, rfl⟩, hw⟩ := Set.not_subset.mp (fun h => enX (hV.subset h))
  exact ⟨e.map u, (hsub hu).2, ⟨u, Ioo_subset_Icc_self (hsub hu).1, rfl⟩, hw⟩
theorem adNu [T2Space M]
    {I : Type v} [Finite I] (edge : I → aVx M)
    (hinj : ∀ i, InjOn (edge i).map (Icc (0 : ℝ) 1))
    {V : Set M} (hV : V.Finite)
    (hVK : V ⊆ ⋃ i, (edge i).map '' Icc (0 : ℝ) 1) (x : M) :
    frontier (connectedComponentIn (⋃ i, (edge i).map '' Icc (0 : ℝ) 1)ᶜ x) ⊆
      closure (frontier (connectedComponentIn
        (⋃ i, (edge i).map '' Icc (0 : ℝ) 1)ᶜ x) \ V) := by
  have : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (Qa ℝ (Fin 2)) M
  let K : Set M := ⋃ i, (edge i).map '' Icc (0 : ℝ) 1
  let U := connectedComponentIn Kᶜ x
  have aB9 : IsClosed K :=
    (isCompact_iUnion (fun i => isCompact_Icc.image_of_continuousOn
      (edge i).smooth.continuousOn)).isClosed
  have hUopen : IsOpen U := aB9.isOpen_compl.connectedComponentIn
  have hUsub : U ⊆ Kᶜ := connectedComponentIn_subset Kᶜ x
  have aHS : frontier U ⊆ K :=
    Poincare.Topology.gbx aB9 x
  intro p hp
  apply _root_.mem_closure_iff.mpr
  intro N hN hpN
  by_contra hnone
  have aXc : N ∩ frontier U ⊆ V := by
    intro y hy
    by_contra hyV
    exact hnone ⟨y, hy.1, hy.2, hyV⟩
  let c := chartAt (Qa ℝ (Fin 2)) p
  have hpc : p ∈ c.source := mem_chart_source _ p
  have biR : c.target ∩ c.symm ⁻¹' N ∈ 𝓝 (c p) := by
    refine Filter.inter_mem (c.open_target.mem_nhds (c.map_source hpc)) ?_
    apply (c.continuousAt_symm (c.map_source hpc)).preimage_mem_nhds
    simpa only [c.left_inv hpc] using hN.mem_nhds hpN
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp biR
  let D := c.symm '' ball (c p) r
  have htarget : ball (c p) r ⊆ c.target := fun _ hz => (hball hz).1
  have bLP : IsOpen D := c.isOpen_image_symm_of_subset_target isOpen_ball htarget
  have hpD : p ∈ D := ⟨c p, mem_ball_self hr, c.left_inv hpc⟩
  have hDN : D ⊆ N := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hball hz).2
  have cfZ : IsPreconnected (D \ V) :=
    lfk p hr htarget hV
  have hdisjoint : Disjoint (D \ V) (frontier U) := by
    apply disjoint_left.mpr
    intro z hz avH
    exact hz.2 (aXc ⟨hDN hz.1, avH⟩)
  obtain ⟨z, hzD, hzU⟩ :=
    mem_closure_iff.mp (frontier_subset_closure hp) D bLP hpD
  have lU : D \ V ⊆ U := by
    rw [← hUopen.interior_eq]
    apply Poincare.Topology.beV cfZ hdisjoint
    exact ⟨z, ⟨hzD, fun hzV => hUsub hzU (hVK hzV)⟩, hUopen.interior_eq.symm ▸ hzU⟩
  obtain ⟨i, hpi⟩ := mem_iUnion.mp (aHS hp)
  obtain ⟨w, hwD, hwi, hwV⟩ :=
    (edge i).adNt (hinj i) hpi bLP hpD hV
  exact hUsub (lU ⟨hwD, hwV⟩) (mem_iUnion.mpr ⟨i, hwi⟩)
theorem adNv [T2Space M]
    {I : Type v} [Finite I] (edge : I → aVx M)
    (hinj : ∀ i, InjOn (edge i).map (Icc (0 : ℝ) 1)) (x : M)
    (huniform : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1,
      (edge i).map t ∈ frontier (connectedComponentIn
        (⋃ j, (edge j).map '' Icc (0 : ℝ) 1)ᶜ x) →
      (edge i).map '' Icc (0 : ℝ) 1 ⊆ frontier (connectedComponentIn
        (⋃ j, (edge j).map '' Icc (0 : ℝ) 1)ᶜ x)) :
    frontier (connectedComponentIn (⋃ i, (edge i).map '' Icc (0 : ℝ) 1)ᶜ x) =
      ⋃ i : {i : I | (edge i).map '' Icc (0 : ℝ) 1 ⊆
        frontier (connectedComponentIn (⋃ j, (edge j).map '' Icc (0 : ℝ) 1)ᶜ x)},
        (edge i).map '' Icc (0 : ℝ) 1 := by
  have : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (Qa ℝ (Fin 2)) M
  let K : Set M := ⋃ i, (edge i).map '' Icc (0 : ℝ) 1
  let U := connectedComponentIn Kᶜ x
  let V : Set M := ⋃ i, {(edge i).map 0, (edge i).map 1}
  have hV : V.Finite := finite_iUnion (fun i => (finite_singleton ((edge i).map 1)).insert _)
  have hVK : V ⊆ K := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    rcases hi with h | h
    · exact mem_iUnion.mpr ⟨i, 0, by simp, h.symm⟩
    · exact mem_iUnion.mpr ⟨i, 1, by simp, h.symm⟩
  let J := {i : I | (edge i).map '' Icc (0 : ℝ) 1 ⊆ frontier U}
  let B : Set M := ⋃ i : J, (edge i).map '' Icc (0 : ℝ) 1
  have bGO : IsClosed B := isClosed_iUnion_of_finite (fun i =>
    (isCompact_Icc.image_of_continuousOn (edge i).smooth.continuousOn).isClosed)
  have aB9 : IsClosed K := isClosed_iUnion_of_finite (fun i =>
    (isCompact_Icc.image_of_continuousOn (edge i).smooth.continuousOn).isClosed)
  have adNw : frontier U \ V ⊆ B := by
    intro z hz
    have hzK := Poincare.Topology.gbx aB9 x hz.1
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp hzK
    have aBR : t ≠ 0 := by
      rintro rfl
      exact hz.2 (mem_iUnion.mpr ⟨i, Or.inl rfl⟩)
    have htone : t ≠ 1 := by
      rintro rfl
      exact hz.2 (mem_iUnion.mpr ⟨i, Or.inr rfl⟩)
    have htopen : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne ht.1 aBR.symm, lt_of_le_of_ne ht.2 htone⟩
    exact mem_iUnion.mpr ⟨⟨i, huniform i t htopen hz.1⟩, ⟨t, ht, rfl⟩⟩
  apply Subset.antisymm
  · intro z hz
    have hdense := adNu edge hinj hV hVK x hz
    have h := closure_mono adNw hdense
    simpa only [bGO.closure_eq] using h
  · intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    exact i.property hi
end PoincareMT.Topology.Surface
end
