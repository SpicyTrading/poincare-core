/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright (c) 2026 The PoincareLib contributors. -/
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Convex.Contractible
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.Topology.Algebra.ContinuousAffineEquiv
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Connected
import PoincareCore.Part110
import PoincareCore.Part109
import PoincareCore.Part111
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => NormedAddCommGroup
local notation:max "Qc" => EuclideanSpace
local notation:max "Qd" => NormedSpace
local notation:max "Qe" => TopologicalSpace
local notation:max "Qf" => Continuous
local notation:max "Qg" => IsCompact
local notation:max "Qh" => ContinuousOn
local notation:max "Qi" => ChartedSpace
local notation:max "Qj" => DiscreteTopology
local notation:max "Qk" => AffineIndependent
local notation:max "Ql" => IsManifold
local notation:max "Qm" => ContMDiffOn
local notation:max "Qn" => ContMDiffAt
local notation:max "Qo" => LipschitzWith
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
open Set Metric
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aiV.qNM
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)}
    {e : α → Qa (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D) (hpos : 0 < Fintype.card ι) :
    (D ∩ frontier (p7 ι κ L)).Nonempty := by
  rcases b.position with ⟨hzero,_⟩ | ⟨_,_,_,_,_,hmark⟩
  · omega
  let : Nonempty ι := Fintype.card_pos_iff.mp hpos
  obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (E := ι → ℝ) (x := 0)).mpr
    (show (0 : ℝ) ≤ 1 by norm_num)
  rw [hmark]
  refine ⟨awr ι κ L (x,0),(x,0),⟨hx,?_⟩,rfl⟩
  exact mem_closedBall_self (by norm_num)
theorem aiV.qNN
    {ι κ α ν : Type*} [Fintype ι] [Fintype κ] [Finite ν]
    {L : Submodule ℤ (κ → ℝ)}
    {e : α → Qa (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D) (hpos : 0 < Fintype.card ι)
    (Q : ν → Set (lY ι κ L))
    (hQ : ∀ i, IsClosed (Q i))
    (lU : ∀ i, Q i ⊆ interior (p7 ι κ L))
    (kO : ∀ i, Disjoint D (frontier (Q i))) :
    IsOpen (⋃ i, Q i)ᶜ ∧
      D ∪ frontier (p7 ι κ L) ⊆ (⋃ i, Q i)ᶜ := by
  have hc : IsConnected (closedBall (0 : V3) 1) :=
    (convex_closedBall _ _).isConnected ⟨0,mem_closedBall_self zero_le_one⟩
  let : ConnectedSpace (closedBall (0 : V3) 1) := isConnected_iff_connectedSpace.mp hc
  let : ConnectedSpace D := b.ball.parametrization.connectedSpace_iff.mp inferInstance
  have hD : IsConnected D := isConnected_iff_connectedSpace.mpr inferInstance
  obtain ⟨p,hpD,hpR⟩ := b.qNM hpos
  have bDS (i : ν) : D ⊆ (Q i)ᶜ := by
    apply hD.isPreconnected.aTT (hQ i).isOpen_compl
    · simpa only [frontier_compl] using (kO i).symm
    · exact ⟨p,hpD,fun hp => hpR.2 (lU i hp)⟩
  refine ⟨(isClosed_iUnion_of_finite hQ).isOpen_compl,?_⟩
  intro x hx hxi
  obtain ⟨i,hi⟩ := mem_iUnion.mp hxi
  rcases hx with hxD | hxR
  · exact bDS i hxD hi
  · exact hxR.2 (lU i hi)
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
def ciQ (l u r : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  (Icc (-r) r ×ˢ Icc (-r) r) ×ˢ Icc l u
private theorem aaKu {l u : ℝ}
    {U : Set ((ℝ × ℝ) × ℝ)} (hU : IsOpen U)
    (mJ : ∀ t ∈ Icc l u, ((0, 0), t) ∈ U) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ciQ l u r ⊆ U := by
  let C := ciQ l u 1
  let B := C \ U
  have hC : Qg C := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have hB : Qg B := hC.inter_right hU.isClosed_compl
  let w (z : (ℝ × ℝ) × ℝ) : ℝ := max |z.1.1| |z.1.2|
  have hw : Qf w :=
    (continuous_fst.fst.abs).max continuous_fst.snd.abs
  have hpos (z : (ℝ × ℝ) × ℝ) (hz : z ∈ B) : 0 < w z := by
    by_contra hn
    have eeh : max |z.1.1| |z.1.2| ≤ 0 := le_of_not_gt hn
    have hx : z.1.1 = 0 := abs_nonpos_iff.mp ((le_max_left _ _).trans eeh)
    have hy : z.1.2 = 0 := abs_nonpos_iff.mp ((le_max_right _ _).trans eeh)
    have he : z = ((0, 0), z.2) := Prod.ext (Prod.ext hx hy) rfl
    apply hz.2
    rw [he]
    exact mJ z.2 hz.1.2
  obtain ⟨m, hm, hbound⟩ := hB.exists_forall_le' hw.continuousOn hpos
  obtain ⟨r, hr, azm⟩ := exists_between (lt_min zero_lt_one hm)
  have hr1 : r < 1 := azm.trans_le (min_le_left _ _)
  have hrm : r < m := azm.trans_le (min_le_right _ _)
  have ahM : Icc (-r) r ⊆ Icc (-1 : ℝ) 1 := by
    intro x hx
    exact ⟨(neg_le_neg hr1.le).trans hx.1, hx.2.trans hr1.le⟩
  refine ⟨r, ⟨hr, hr1⟩, ?_⟩
  intro z hz
  have hzC : z ∈ C := ⟨⟨ahM hz.1.1, ahM hz.1.2⟩, hz.2⟩
  have hwr : w z ≤ r := max_le (abs_le.mpr hz.1.1) (abs_le.mpr hz.1.2)
  by_contra hnot
  exact (not_le_of_gt hrm) ((hbound z ⟨hzC, hnot⟩).trans hwr)
theorem aayK
    {S U : Set ((ℝ × ℝ) × ℝ)} (hS : IsClosed S) (hU : IsOpen U)
    (hzero : ((0, 0), (0 : ℝ)) ∉ S) (hone : ((0, 0), (1 : ℝ)) ∉ S)
    (mJ : ∀ t ∈ Ioo (0 : ℝ) 1, ((0, 0), t) ∈ U) :
    ∃ l u r : ℝ, 0 < l ∧ l < u ∧ u < 1 ∧ r ∈ Ioo (0 : ℝ) 1 ∧
      ciQ l u r ⊆ U ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ((0, 0), t) ∈ S → t ∈ Ioo l u) ∧
      Disjoint (ciQ l u r ∩ {z | z.2 = l ∨ z.2 = u}) S ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ((0, 0), t) ∈ S →
        ((0, 0), t) ∈ interior (ciQ l u r)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        ((0, 0), t) ∈ frontier (ciQ l u r) ↔ t = l ∨ t = u := by
  have hc : Qf (fun t : ℝ => (((0 : ℝ), (0 : ℝ)), t)) :=
    continuous_const.prodMk continuous_id
  have hO : IsOpen ((fun t : ℝ => (((0 : ℝ), (0 : ℝ)), t)) ⁻¹' Sᶜ) :=
    hS.isOpen_compl.preimage hc
  obtain ⟨d0, hd0, eAX⟩ := Metric.isOpen_iff.mp hO 0 hzero
  obtain ⟨d1, hd1, frY⟩ := Metric.isOpen_iff.mp hO 1 hone
  obtain ⟨l, hl, mKR⟩ :=
    exists_between (lt_min (by norm_num : (0 : ℝ) < 1 / 4) (lt_min hd0 hd1))
  have hlq : l < 1 / 4 := mKR.trans_le (min_le_left _ _)
  have hld0 : l < d0 :=
    mKR.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hld1 : l < d1 :=
    mKR.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let u : ℝ := 1 - l
  have hlu : l < u := by dsimp [u]; linarith
  have hu1 : u < 1 := by dsimp [u]; linarith
  have hl1 : l < 1 := hlq.trans (by norm_num)
  have hu0 : 0 < u := hl.trans hlu
  have axW (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (htS : ((0, 0), t) ∈ S) : t ∈ Ioo l u := by
    constructor
    · by_contra hn
      have bxE : t ∈ Metric.ball 0 d0 := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
        exact (le_of_not_gt hn).trans_lt hld0
      exact eAX bxE htS
    · by_contra hn
      have bxE : t ∈ Metric.ball 1 d1 := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]
        have eCm : u ≤ t := le_of_not_gt hn
        dsimp [u] at eCm
        linarith
      exact frY bxE htS
  have hlS : ((0, 0), l) ∉ S :=
    fun h => (lt_irrefl l) (axW l ⟨hl.le, hl1.le⟩ h).1
  have huS : ((0, 0), u) ∉ S :=
    fun h => (lt_irrefl u) (axW u ⟨hu0.le, hu1.le⟩ h).2
  let W := U \ (S ∩ {z : (ℝ × ℝ) × ℝ | z.2 = l ∨ z.2 = u})
  have hbad : IsClosed (S ∩ {z : (ℝ × ℝ) × ℝ | z.2 = l ∨ z.2 = u}) :=
    hS.inter ((isClosed_eq continuous_snd continuous_const).union
      (isClosed_eq continuous_snd continuous_const))
  have hW : IsOpen W := hU.sdiff hbad
  have lP (t : ℝ) (ht : t ∈ Icc l u) : ((0, 0), t) ∈ W := by
    refine ⟨mJ t ⟨hl.trans_le ht.1, ht.2.trans_lt hu1⟩, ?_⟩
    rintro ⟨htS, ht | ht⟩
    · exact hlS (ht ▸ htS)
    · exact huS (ht ▸ htS)
  obtain ⟨r, hr, hJW⟩ := aaKu hW lP
  have ePO : IsClosed (ciQ l u r) :=
    (isClosed_Icc.prod isClosed_Icc).prod isClosed_Icc
  have hinterior (t : ℝ) :
      ((0, 0), t) ∈ interior (ciQ l u r) ↔ t ∈ Ioo l u := by
    simp only [ciQ, interior_prod_eq, interior_Icc, mem_prod,
      mem_Ioo, neg_lt_zero, hr.1, and_self, true_and]
  have hmem (t : ℝ) :
      ((0, 0), t) ∈ ciQ l u r ↔ t ∈ Icc l u := by
    simp only [ciQ, mem_prod, mem_Icc, neg_nonpos.mpr hr.1.le, hr.1.le,
      and_self, true_and]
  refine ⟨l, u, r, hl, hlu, hu1, hr, fun z hz => (hJW hz).1,
    axW, ?_, ?_, ?_⟩
  · exact disjoint_left.mpr fun z hz hzS => (hJW hz.1).2 ⟨hzS, hz.2⟩
  · intro t ht htS
    exact (hinterior t).mpr (axW t ht htS)
  · intro t _
    rw [ePO.frontier_eq, mem_sdiff, hmem, hinterior]
    simp only [mem_Icc, mem_Ioo]
    constructor
    · rintro ⟨⟨hlt, htu⟩, hnot⟩
      by_cases htl : t = l
      · exact Or.inl htl
      · exact Or.inr (le_antisymm htu (le_of_not_gt (fun h =>
          hnot ⟨lt_of_le_of_ne hlt (Ne.symm htl), h⟩)))
    · rintro (rfl | rfl)
      · exact ⟨⟨le_rfl, hlu.le⟩, by simp⟩
      · exact ⟨⟨hlu.le, le_rfl⟩, by simp⟩
end PoincareMT.aY
end
section
open Set Metric
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem adW.aaOl
    {X E α : Type*} [Qe X] [Qe E]
    {e : α → Qa X V3} {D B : Set X}
    (b : adW e D B) {p : E → X} (hp : IsCoveringMap p)
    {C : Set E} (hC : IsPreconnected C) (hCD : MapsTo p C D) :
    InjOn p C := by
  have : ContractibleSpace (closedBall (0 : V3) 1) :=
    (convex_closedBall (0 : V3) 1).contractibleSpace
      ⟨0, mem_closedBall_self zero_le_one⟩
  have : ContractibleSpace D := b.parametrization.symm.contractibleSpace
  have : LocallyPathConnectedSpace (closedBall (0 : V3) 1) :=
    (convex_closedBall (0 : V3) 1).locallyPathConnectedSpace
  have : LocallyPathConnectedSpace D :=
    b.parametrization.symm.isOpenEmbedding.locallyPathConnectedSpace
  have : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp hC
  intro x hx y hy hxy
  obtain ⟨g, ⟨hg0, hg⟩, _⟩ := hp.existsUnique_continuousMap_lifts
    (⟨Subtype.val, continuous_subtype_val⟩ : C(D, X)) ⟨p x, hCD hx⟩ x rfl
  have heq : (fun z : C => g ⟨p z, hCD z.property⟩) =
      (Subtype.val : C → E) := by
    have cS2 := hp.continuous
    apply hp.eq_of_comp_eq (by fun_prop) continuous_subtype_val (a := ⟨x, hx⟩)
    · funext z
      exact congrFun hg ⟨p z, hCD z.property⟩
    · exact hg0
  calc
    x = g ⟨p x, hCD hx⟩ := (congrFun heq ⟨x, hx⟩).symm
    _ = g ⟨p y, hCD hy⟩ := congrArg g (Subtype.ext hxy)
    _ = y := congrFun heq ⟨y, hy⟩
theorem aiV.dIf
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [Qj L]
    {e : α → Qa (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D) (hpos : 0 < Fintype.card ι) :
    InjOn (QuotientAddGroup.mk : (κ → ℝ) → (κ → ℝ) ⧸ L.toAddSubgroup)
      (closedBall 0 (3 / 2)) := by
  rcases b.position with ⟨hzero, _⟩ | ⟨_, _, _, _, _, hmark⟩
  · omega
  let : Nonempty ι := Fintype.card_pos_iff.mp hpos
  obtain ⟨a, ha⟩ := (NormedSpace.sphere_nonempty (E := ι → ℝ) (x := 0)).mpr
    (show (0 : ℝ) ≤ 1 by norm_num)
  let p : ((ι → ℝ) × (κ → ℝ)) → lY ι κ L :=
    awr ι κ L
  have hp : IsCoveringMap p :=
    (L.toAddSubgroup.isAddQuotientCoveringMap_of_comm
      DiscreteTopology.isDiscrete).isCoveringMap.id_prod
  have hi := b.ball.aaOl hp
    ((convex_singleton a).prod (convex_closedBall (0 : κ → ℝ) (3 / 2))).isPreconnected
    (show MapsTo p ({a} ×ˢ closedBall 0 (3 / 2)) D from by
      rintro z ⟨hz, aYy⟩
      have hzD : p z ∈ aCn ι κ L (3 / 2) := by
        refine ⟨z, ⟨?_, aYy⟩, rfl⟩
        simpa only [mem_singleton_iff.mp hz] using ha
      exact (hmark.symm.subset hzD).1)
  intro x hx y hy hxy
  exact congrArg Prod.snd (hi (x₁ := (a, x)) (x₂ := (a, y))
    ⟨mem_singleton a, hx⟩ ⟨mem_singleton a, hy⟩ (Prod.ext rfl hxy))
theorem aiV.aaOj
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [Qj L]
    {e : α → Qa (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D) (hpos : 0 < Fintype.card ι) :
    InjOn (awr ι κ L)
      (sphere 0 1 ×ˢ closedBall 0 (3 / 2)) := by
  intro x hx y hy hxy
  have hfst : x.1 = y.1 :=
    congrArg (Prod.fst : lY ι κ L → ι → ℝ) hxy
  have hsnd : (QuotientAddGroup.mk x.2 : (κ → ℝ) ⧸ L.toAddSubgroup) =
      QuotientAddGroup.mk y.2 := congrArg Prod.snd hxy
  exact Prod.ext hfst (b.dIf hpos hx.2 hy.2 hsnd)
end PoincareMT.aY
end
section
open Set Geometry Filter Module
open scoped Topology
namespace Geometry.SimplicialComplex
local notation "V3" => (Fin 3 → ℝ)
private theorem qVX
    (P T : SimplicialComplex ℝ V3) (hP : P.faces.Finite) (hT : T.faces.Finite)
    (hPc : ∀ a ∈ P.faces, a.card ≤ 3) (hTc : ∀ t ∈ T.faces, t.card ≤ 3)
    {a t : Finset V3} (ha : a ∈ P.faces) (ht : t ∈ T.faces) (ht3 : t.card = 3)
    {w : V3} (hwa : w ∈ intrinsicInterior ℝ (convexHull ℝ (a : Set V3)))
    (hwt : w ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set V3)))
    (hspan : affineSpan ℝ ((a : Set V3) ∪ (t : Set V3)) = ⊤)
    (aj9 : ∃ d q : Set V3, c8 (Fin 2 → ℝ) d q ∧ d ⊆ P.space ∧
      w ∈ d \ q ∧ IsOpen ((Subtype.val : P.space → V3) ⁻¹' (d \ q))) :
    ∃ u v : V3, u ≠ w ∧ v ≠ w ∧ segment ℝ w u ∩ segment ℝ w v = {w} ∧
      ∀ᶠ x in 𝓝 w, x ∈ P.space ∩ T.space ↔
        x ∈ segment ℝ w u ∪ segment ℝ w v := by
  let V := affineSpan ℝ (t : Set V3)
  have ds6 : finrank ℝ V.direction = 2 := T.bzb ht ht3
  have hwV : w ∈ V := convexHull_subset_affineSpan _ (intrinsicInterior_subset hwt)
  have eBA : V ≠ ⊤ := by
    intro hh
    rw [hh,AffineSubspace.direction_top,finrank_top] at ds6
    norm_num at ds6
  obtain ⟨L,_,hLV⟩ := V.f5Z (by simp) ds6 ⟨w,hwV⟩
  have hnonzero : ∃ v ∈ a, L v ≠ 0 := V.kcb
    eBA L hLV (subset_affineSpan ℝ _) hspan
  obtain ⟨u,v,hu,hv,hint,acP⟩ := P.kfm
    hP hPc ha hwa L ((hLV w).mpr hwV) hnonzero aj9
  obtain ⟨U,hU,hwU,hTU⟩ := T.fta hT hTc ht ht3 hwt
  refine ⟨u,v,hu,hv,hint,?_⟩
  filter_upwards [acP,hU.mem_nhds hwU] with x hx hxU
  have hTx : x ∈ T.space ↔ L x = 0 := by
    have hh : x ∈ T.space ↔ x ∈ V :=
      ⟨fun h => (hTU.subset ⟨h,hxU⟩).1,fun h => (hTU.symm.subset ⟨h,hxU⟩).1⟩
    exact hh.trans (hLV x).symm
  simpa only [mem_inter_iff,hTx,mem_setOf_eq] using hx
theorem aaOE
    (P T G : SimplicialComplex ℝ V3)
    (hP : P.faces.Finite) (hT : T.faces.Finite) (hG : G.faces.Finite)
    (hPc : ∀ a ∈ P.faces, a.card ≤ 3) (hTc : ∀ t ∈ T.faces, t.card ≤ 3)
    (hGc : ∀ a ∈ G.faces, a.card ≤ 2) (hGs : G.space = P.space ∩ T.space)
    {Z : Set V3} (hZ : Disjoint Z T.space)
    (arx : ∀ a ∈ P.faces, convexHull ℝ (a : Set V3) ⊆ Z ∨
      ∀ t ∈ T.faces, affineSpan ℝ ((a : Set V3) ∪ (t : Set V3)) = ⊤ ∨
        Disjoint (intrinsicInterior ℝ (convexHull ℝ (a : Set V3)))
          (convexHull ℝ (t : Set V3)))
    (aaPf : ∀ w ∈ P.space ∩ T.space,
      ∃ d q : Set V3, c8 (Fin 2 → ℝ) d q ∧ d ⊆ P.space ∧
        w ∈ d \ q ∧ IsOpen ((Subtype.val : P.space → V3) ⁻¹' (d \ q)))
    (aaPg : ∀ w ∈ P.space ∩ T.space,
      ∃ d q : Set V3, c8 (Fin 2 → ℝ) d q ∧ d ⊆ T.space ∧
        w ∈ d \ q ∧ IsOpen ((Subtype.val : T.space → V3) ⁻¹' (d \ q)))
    (w : G.vertices) :
    (G.lJ.pZ.neighborSet w).ncard = 2 := by
  have hw : (w : V3) ∈ P.space ∩ T.space := hGs.subset (G.vertices_subset_space w.property)
  obtain ⟨a,ha,hwa⟩ := P.aYl hP hw.1
  obtain ⟨t,ht,hwt⟩ := T.aYl hT hw.2
  have hspan : affineSpan ℝ ((a : Set V3) ∪ (t : Set V3)) = ⊤ := by
    rcases arx a ha with hp | hp
    · exact False.elim (disjoint_left.mp hZ (hp (intrinsicInterior_subset hwa)) hw.2)
    rcases hp t ht with hp | hd
    · exact hp
    · exact False.elim (disjoint_left.mp hd hwa (intrinsicInterior_subset hwt))
  have aGy : a.card = 3 ∨ t.card = 3 := by
    by_contra hn
    have hac : a.card ≤ 2 := by have := hPc a ha; omega
    have htc : t.card ≤ 2 := by have := hTc t ht; omega
    have hjoin : affineSpan ℝ (a : Set V3) ⊔ affineSpan ℝ (t : Set V3) = ⊤ := by
      rw [←AffineSubspace.span_union]
      exact hspan
    have hrank := (affineSpan ℝ (a : Set V3)).f5w
      (affineSpan ℝ (t : Set V3))
      (convexHull_subset_affineSpan _ (intrinsicInterior_subset hwa))
      (convexHull_subset_affineSpan _ (intrinsicInterior_subset hwt)) hjoin
    have ha1 := cUY (P.nonempty_of_mem_faces ha) (d:=1) hac
    have ht1 := cUY (T.nonempty_of_mem_faces ht) (d:=1) htc
    have hdim : finrank ℝ V3 = 3 := by simp
    omega
  have acP : ∃ u v : V3, u ≠ w ∧ v ≠ w ∧
      segment ℝ (w : V3) u ∩ segment ℝ (w : V3) v = {(w : V3)} ∧
      ∀ᶠ x in 𝓝 (w : V3), x ∈ P.space ∩ T.space ↔
        x ∈ segment ℝ (w : V3) u ∪ segment ℝ (w : V3) v := by
    rcases aGy with ha3 | ht3
    · simpa only [inter_comm] using qVX T P hT hP
        hTc hPc ht ha ha3 hwt hwa (by simpa only [union_comm] using hspan) (aaPg w hw)
    · exact qVX P T hP hT hPc hTc ha ht ht3
        hwa hwt hspan (aaPf w hw)
  obtain ⟨u,v,hu,hv,hint,acP⟩ := acP
  exact G.f7q hG hGc w.property hu hv hint.subset
    (by simpa only [hGs] using acP)
end Geometry.SimplicialComplex
end
section
open Set Metric Geometry
namespace PoincareMT.aY
open dO
local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1
private theorem qSR
    {X : Type*} [Qe X] {U : Set X} {a b : X}
    (p : I01 ≃ₜ U) (h0 : (p (0 : unitInterval) : X) = a)
    (h1 : (p (1 : unitInterval) : X) = b) (t : I01) :
    (p t : X) ∈ ({a,b} : Set X) ↔ t = 0 ∨ t = 1 := by
  rw [←h0,←h1]
  simp only [mem_insert_iff,mem_singleton_iff,Subtype.coe_inj,p.injective.eq_iff]
theorem aaF9
    {X : Type*} [Qe X] [T2Space X]
    {U V : Set X} {a b : X} (hUV : U ∩ V = {a,b})
    (p : I01 ≃ₜ U) (q : I01 ≃ₜ V)
    (hp0 : (p (0 : unitInterval) : X) = a) (hp1 : (p (1 : unitInterval) : X) = b)
    (hq0 : (q (0 : unitInterval) : X) = a) (hq1 : (q (1 : unitInterval) : X) = b) :
    ∃ gamma : C(Q2,X), Function.Injective gamma ∧ range gamma = U ∪ V ∧
      (∀ t : I01, gamma (acZ (bNm false t)) = p t) ∧
      (∀ t : I01, gamma (acZ (bNm true t)) = q t) := by
  let p0 := gSd false
  let p1 := gSd true
  let e := p0.symm.trans p
  let f := p1.symm.trans q
  have adq (x : cLW false) :
      (x : V2) ∈ cLW true ↔ (e x : X) ∈ V := by
    obtain ⟨t,rfl⟩ := p0.surjective x
    have hleft : (p0 t : V2) ∈ cLW true ↔
        (p0 t : V2) ∈ ({(ajf : V2),(bQS 2 : V2)} : Set V2) := by
      rw [←mJm]
      simp only [mem_inter_iff,(p0 t).property,true_and]
    have hright : (p t : X) ∈ V ↔ (p t : X) ∈ ({a,b} : Set X) := by
      rw [←hUV]
      simp only [mem_inter_iff,(p t).property,true_and]
    simpa only [e,Homeomorph.trans_apply,p0.symm_apply_apply] using
      hleft.trans ((qSR p0 (by simp [p0]) (by simp [p0]) t).trans
        ((qSR p hp0 hp1 t).symm.trans hright.symm))
  have hagree (x : V2) (hx0 : x ∈ cLW false)
      (hx1 : x ∈ cLW true) :
      (e ⟨x,hx0⟩ : X) = f ⟨x,hx1⟩ := by
    rcases mJm.subset ⟨hx0,hx1⟩ with hx | hx
    · have h0 : (⟨x,hx0⟩ : cLW false) = p0 0 :=
        Subtype.ext (by simpa [p0] using hx)
      have h1 : (⟨x,hx1⟩ : cLW true) = p1 0 :=
        Subtype.ext (by simpa [p1] using hx)
      simp only [h0,h1,e,f,Homeomorph.trans_apply,p0.symm_apply_apply,
        p1.symm_apply_apply,hp0,hq0]
    · have h0 : (⟨x,hx0⟩ : cLW false) = p0 1 :=
        Subtype.ext (by simpa [p0] using hx)
      have h1 : (⟨x,hx1⟩ : cLW true) = p1 1 :=
        Subtype.ext (by simpa [p1] using hx)
      simp only [h0,h1,e,f,Homeomorph.trans_apply,p0.symm_apply_apply,
        p1.symm_apply_apply,hp1,hq1]
  obtain ⟨H,hH0,hH1⟩ := Homeomorph.ftN
    (isCompact_range (mJn false))
    (isCompact_range (mJn true)) e f adq hagree
  let G : Q2 ≃ₜ (U ∪ V : Set X) :=
    (Homeomorph.setCongr mJo.symm).trans H
  let gamma : C(Q2,X) := ⟨fun x => G x,continuous_subtype_val.comp G.continuous⟩
  refine ⟨gamma,fun x y h => G.injective (Subtype.ext h),?_,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact (G y).property
    · intro hx
      obtain ⟨y,hy⟩ := G.surjective ⟨x,hx⟩
      exact ⟨y,congrArg Subtype.val hy⟩
  · intro t
    have hh := hH0 (p0 t)
    change gamma (acZ (bNm false t)) = (p (p0.symm (p0 t)) : X) at hh
    simpa only [p0.symm_apply_apply] using hh
  · intro t
    have hh := hH1 (p1 t)
    change gamma (acZ (bNm true t)) = (q (p1.symm (p1 t)) : X) at hh
    simpa only [p1.symm_apply_apply] using hh
theorem qSN
    {X : Type*} [Qe X] [T2Space X]
    {U V : Set (ℝ × ℝ)} {a b c d : ℝ × ℝ}
    (hU : c8 ℝ U {a,b}) (hV : c8 ℝ V {c,d})
    (hab : a ≠ b) (hcd : c ≠ d) {f g : (ℝ × ℝ) → X}
    (hf : Qh f U) (hg : Qh g V)
    (hfi : InjOn f U) (hgi : InjOn g V)
    (h0 : f a = g c) (h1 : f b = g d)
    (hinter : f '' U ∩ g '' V = {f a,f b}) :
    ∃ gamma : C(Q2,X), Function.Injective gamma ∧ range gamma = f '' U ∪ g '' V := by
  obtain ⟨p,_,hp0,hp1⟩ := hU.aDH hab
  obtain ⟨q,_,hq0,hq1⟩ := hV.aDH hcd
  let := p.compactSpace
  let := q.compactSpace
  have hfemb : Topology.IsEmbedding (fun x : U => f x) :=
    (hf.domRestrict.isClosedEmbedding (fun x y h => Subtype.ext (hfi x.property y.property h))).isEmbedding
  have bDG : Topology.IsEmbedding (fun x : V => g x) :=
    (hg.domRestrict.isClosedEmbedding (fun x y h => Subtype.ext (hgi x.property y.property h))).isEmbedding
  have aaGa : range (fun x : U => f x) = f '' U := by ext x; simp
  have aaGb : range (fun x : V => g x) = g '' V := by ext x; simp
  let pf := p.trans (hfemb.toHomeomorph.trans (Homeomorph.setCongr aaGa))
  let qg := q.trans (bDG.toHomeomorph.trans (Homeomorph.setCongr aaGb))
  have hpf0 : (pf (0 : unitInterval) : X) = f a := congrArg f hp0
  have hpf1 : (pf (1 : unitInterval) : X) = f b := congrArg f hp1
  have hqg0 : (qg (0 : unitInterval) : X) = f a := (congrArg g hq0).trans h0.symm
  have hqg1 : (qg (1 : unitInterval) : X) = f b := (congrArg g hq1).trans h1.symm
  obtain ⟨gamma,kN,hrange,_,_⟩ := aaF9 hinter pf qg hpf0 hpf1 hqg0 hqg1
  exact ⟨gamma,kN,hrange⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aaW6
    (K : SimplicialComplex ℝ V3) (hK : K.faces.Finite) {R : Set V3}
    (abp : ∀ x ∈ K.space, ∃ Q : Qa V3 V3,
      x ∈ Q.source ∧ k7 Q Q.source ∧
      (Q.source ⊆ interior R ∨
        ∃ (ell : V3 →ᴬ[ℝ] ℝ), ell.toAffineMap.linear ≠ 0 ∧
          ∀ y ∈ Q.source, y ∈ R ↔ 0 ≤ ell (Q y))) :
    ∃ P B : SimplicialComplex ℝ V3, P.faces.Finite ∧ B.faces.Finite ∧
      P.space = K.space ∩ R ∧ B.space = K.space ∩ frontier R := by
  classical
  have hlocal (x : K.space) :
      ∃ (N P B : SimplicialComplex ℝ V3) (W : Set K.space),
        N.space ⊆ K.space ∧ IsOpen W ∧ x ∈ W ∧ Subtype.val '' W ⊆ N.space ∧
        P.faces.Finite ∧ B.faces.Finite ∧
        P.space = N.space ∩ R ∧ B.space = N.space ∩ frontier R := by
    obtain ⟨Q, hxQ, hQ, ayi⟩ := abp x x.property
    obtain ⟨N, W, hN, hNK, hW, hxW, hWN, hNQ⟩ :=
      K.a7f hK x
        (Q.open_source.preimage continuous_subtype_val) hxQ
    have blh : N.space ⊆ Q.source := by
      intro y hy
      exact hNQ (show (⟨y, hNK hy⟩ : K.space) ∈ Subtype.val ⁻¹' N.space from hy)
    have aae : fF Q N.space :=
      hQ.afH
        ((N.wY (ContinuousAffineMap.id ℝ V3)).afb hN)
        blh
    have hbot : (⊥ : SimplicialComplex ℝ V3).faces.Finite := by
      rw [SimplicialComplex.faces_bot]
      exact finite_empty
    rcases ayi with hin | ⟨ell, hlin, kF⟩
    · refine ⟨N, N, ⊥, W, hNK, hW, hxW, hWN, hN, hbot, ?_, ?_⟩
      · exact (inter_eq_left.mpr (fun y hy => interior_subset (hin (blh hy)))).symm
      · rw [SimplicialComplex.space_bot]
        exact (eq_empty_iff_forall_notMem.mpr (fun y hy =>
          disjoint_left.mp disjoint_interior_frontier (hin (blh hy.1)) hy.2)).symm
    · let a : V3 →ᵃ[ℝ] ℝ := ell.toAffineMap
      obtain ⟨P, hP, hPs⟩ := aae.f73 {-a}
      obtain ⟨B, hB, hBs⟩ := aae.f73 {a, -a}
      have cW := Q.aN7 ell hlin kF
      refine ⟨N, P, B, W, hNK, hW, hxW, hWN, hP, hB, ?_, ?_⟩
      · rw [hPs]
        ext y
        simp only [mem_inter_iff, mem_ofPred_eq, Finset.mem_singleton, forall_eq]
        change (y ∈ N.space ∧ -ell (Q y) ≤ 0) ↔ (y ∈ N.space ∧ y ∈ R)
        exact and_congr_right fun hy => by rw [neg_nonpos, kF _ (blh hy)]
      · rw [hBs]
        ext y
        simp only [mem_inter_iff, mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton,
          forall_eq_or_imp, forall_eq]
        change (y ∈ N.space ∧ ell (Q y) ≤ 0 ∧ -ell (Q y) ≤ 0) ↔
          (y ∈ N.space ∧ y ∈ frontier R)
        apply and_congr_right
        intro hy
        rw [neg_nonpos, ← cW.apply_mem_iff (blh hy)]
        exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩
  choose N P B W hNK hW hxW hWN hP hB hPs hBs using hlocal
  let : CompactSpace K.space := isCompact_iff_compactSpace.mp (K.adC hK)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W hW
    (fun x _ => mem_iUnion.mpr ⟨x, hxW x⟩)
  obtain ⟨P0, hP0, bgh, _⟩ :=
    SimplicialComplex.bcW (fun x : t => P x) (fun x => hP x)
  obtain ⟨B0, hB0, bQJ, _⟩ :=
    SimplicialComplex.bcW (fun x : t => B x) (fun x => hB x)
  have hunion (L : K.space → SimplicialComplex ℝ V3) (Z : Set V3)
      (hL : ∀ x, (L x).space = (N x).space ∩ Z) :
      (⋃ x : t, (L x).space) = K.space ∩ Z := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx⟩ := mem_iUnion.mp hy
      rw [hL x] at hx
      exact ⟨hNK x hx.1, hx.2⟩
    · intro hy
      obtain ⟨x, hxt, hx⟩ := mem_iUnion₂.mp (ht (mem_univ (⟨y, hy.1⟩ : K.space)))
      refine mem_iUnion.mpr ⟨⟨x, hxt⟩, ?_⟩
      rw [hL x]
      exact ⟨hWN x (mem_image_of_mem Subtype.val hx), hy.2⟩
  exact ⟨P0, B0, hP0, hB0, bgh.trans (hunion P R hPs),
    bQJ.trans (hunion B (frontier R) hBs)⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
theorem aaoU
    {E X : Type*} [Qb E] [Qd ℝ E]
    [Qe X] [T2Space X]
    {K M : SimplicialComplex ℝ E} (hK : K.faces.Finite) (hMK : M ≤ K)
    (g : E → X) (hgc : Qh g K.space) (hgi : InjOn g K.space)
    {Z : Set X} (hZ : IsClosed Z)
    (hmark : ∀ x ∈ K.space, g x ∈ Z ↔ x ∈ M.space)
    {s a : Finset E} (hs : s ∈ K.faces) (ha : a ∈ K.faces)
    (hs3 : s.card = 3) (ha2 : a.card = 2) (has : a ⊆ s)
    {u : E} (hu : u ∈ intrinsicInterior ℝ (convexHull ℝ (a : Set E)))
    (huZ : g u ∉ Z) :
    ∃ U : Set X, IsOpen U ∧
      g '' (intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ∪
        intrinsicInterior ℝ (convexHull ℝ (a : Set E))) ⊆ U ∧
      Disjoint U Z ∧ Disjoint U (g '' K.vertices) ∧
      ∀ t ∈ K.faces, t.card ≤ 2 → t ≠ a →
        Disjoint U (g '' convexHull ℝ (t : Set E)) := by
  classical
  have hua : u ∈ K.space := K.convexHull_subset_space ha (intrinsicInterior_subset hu)
  have haM : a ∉ M.faces := by
    intro h
    exact huZ ((hmark u hua).mpr (M.convexHull_subset_space h (intrinsicInterior_subset hu)))
  have hsM : s ∉ M.faces := fun h => haM
    (M.down_closed h has (K.nonempty_of_mem_faces ha))
  let B : Set (Finset E) := {t ∈ K.faces | t.card ≤ 2 ∧ t ≠ a}
  let C := intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ∪
    intrinsicInterior ℝ (convexHull ℝ (a : Set E))
  let bad : Set X := Z ∪ ⋃ t ∈ B, g '' convexHull ℝ (t : Set E)
  have hB : B.Finite := hK.subset (fun _ ht => ht.1)
  have hbad : IsClosed bad := hZ.union (hB.isClosed_biUnion fun t ht =>
    (t.finite_toSet.isCompact_convexHull ℝ).image_of_continuousOn
      (hgc.mono (K.convexHull_subset_space ht.1)) |>.isClosed)
  have hCK : C ⊆ K.space := by
    rintro x (hx | hx)
    · exact K.convexHull_subset_space hs (intrinsicInterior_subset hx)
    · exact K.convexHull_subset_space ha (intrinsicInterior_subset hx)
  have hCZ (x : E) (hx : x ∈ C) : g x ∉ Z := by
    intro hxZ
    have hxM := (hmark x (hCK hx)).mp hxZ
    rcases hx with hx | hx
    · exact hsM ((mGM hMK hs hx).mp hxM)
    · exact haM ((mGM hMK ha hx).mp hxM)
  have hCU : g '' C ⊆ badᶜ := by
    rintro _ ⟨x, hx, rfl⟩ (hxZ | hxB)
    · exact hCZ x hx hxZ
    · obtain ⟨t, ht, y, hyt, heq⟩ := mem_iUnion₂.mp hxB
      have hyx : y = x := hgi (K.convexHull_subset_space ht.1 hyt) (hCK hx) heq
      have hxt := hyx ▸ hyt
      rcases hx with hx | hx
      · have hsub := K.aIr hs ht.1 hx hxt
        have hcard := Finset.card_le_card hsub
        have htc := ht.2.1
        omega
      · have hsub := K.aIr ha ht.1 hx hxt
        have htc := ht.2.1
        exact ht.2.2 (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hdis (t : Finset E) (ht : t ∈ K.faces) (ht2 : t.card ≤ 2) (hta : t ≠ a) :
      Disjoint badᶜ (g '' convexHull ℝ (t : Set E)) := by
    apply disjoint_left.mpr
    intro x hx hxt
    exact hx (Or.inr (mem_iUnion₂.mpr ⟨t, ⟨ht, ht2, hta⟩, hxt⟩))
  refine ⟨badᶜ, hbad.isOpen_compl, hCU,
    disjoint_left.mpr (fun _ hx hz => hx (Or.inl hz)), ?_, hdis⟩
  apply disjoint_left.mpr
  rintro x hx ⟨v, hv, rfl⟩
  have hne : ({v} : Finset E) ≠ a := by
    intro heq
    have hc := congrArg Finset.card heq
    simp only [Finset.card_singleton, ha2] at hc
    omega
  exact disjoint_left.mp (hdis {v} hv (by simp) hne) hx
    (mem_image_of_mem g (by simp))
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
theorem aaxE
    (K P N : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hPK : P ≤ K) (hNP : N ≤ P)
    {s : Finset E} (hs : s ∈ N.faces) {p : E} (hps : p ∈ s)
    {f : E → (Fin 3 → ℝ)}
    (hf : (K.jZ p).n9 f)
    (hfi : InjOn f (K.jZ p).space)
    (hint : f p ∈ interior (f '' (K.jZ p).space))
    (kH : (P.jZ p).space = (K.jZ p).space ∩ {x | 0 ≤ f x 0})
    (hzero : ∀ x ∈ (K.jZ p).space, x ∈ N.space ↔ f x 0 = 0) :
    IsConnected (P.aaQ s).space := by
  classical
  let Q := P.jZ p
  have hQK : Q ≤ K.jZ p := fun _ ht => ⟨hPK ht.1, hPK ht.2⟩
  have hQs : Q.space ⊆ (K.jZ p).space := zV hQK
  have hQ : Q.faces.Finite := bnr (hK.subset hPK) p
  have hsQ : s ∈ Q.faces := ⟨hNP hs, by
    simpa only [Finset.insert_eq_of_mem hps] using hNP hs⟩
  have hfQ : Q.n9 f := fun t ht => hf t (hQK ht)
  have hiQ : InjOn f Q.space := hfi.mono hQs
  let J := hfQ.afc hiQ
  have hJ : J.faces.Finite := hfQ.apx hiQ hQ
  have hJs : J.space = f '' Q.space := hfQ.akX hiQ
  have hsJ : s.image f ∈ J.faces :=
    (hfQ.aNm hiQ (Q.subset_space hsQ)).mpr hsQ
  let ell : (Fin 3 → ℝ) →ᴬ[ℝ] ℝ := (ContinuousLinearMap.proj 0).toContinuousAffineMap
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro h
    have he := congrArg (fun A : (Fin 3 → ℝ) →ₗ[ℝ] ℝ => A (fun _ => 1)) h
    change (1 : ℝ) = 0 at he
    exact one_ne_zero he
  have f6D : J.space ⊆ {x | 0 ≤ ell x} := by
    rw [hJs]
    rintro y ⟨x, hx, rfl⟩
    exact (kH.subset hx).2
  have adH : ∀ y ∈ affineSpan ℝ (s.image f : Set (Fin 3 → ℝ)), ell y = 0 := by
    have hv : EqOn ell.toAffineMap (AffineMap.const ℝ (Fin 3 → ℝ) 0)
        (s.image f : Set (Fin 3 → ℝ)) := by
      rintro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact (hzero x (hQs (Q.subset_space hsQ hx))).mp (N.subset_space hs hx)
    exact fun y hy => AffineMap.eqOn_affineSpan hv hy
  have ace : IsConnected (J.aaQ (s.image f)).space := by
    apply J.mG1 hJ hsJ ell hell
      (V := interior (f '' (K.jZ p).space)) f6D adH isOpen_interior
    · rintro y ⟨hy, hy0⟩
      obtain ⟨x, hx, rfl⟩ := interior_subset hy
      rw [hJs]
      exact ⟨x, kH.symm.subset ⟨hx, hy0⟩, rfl⟩
    · exact ⟨f p, subset_convexHull ℝ _ (Finset.mem_image.mpr ⟨p, hps, rfl⟩), hint⟩
  have hsource := hfQ.iN0 hiQ hQ hsQ ace
  have hQl : Q.aaQ s = P.aaQ s := by
    change (P.jZ p).aaQ s = P.aaQ s
    rw [← P.bUL]
    exact P.coZ (Finset.singleton_subset_iff.mpr hps)
  rwa [hQl] at hsource
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
theorem kgg
    {E : Type*} [Qe E] {M L : Set E}
    (G : Square ≃ₜ M) (d : I ≃ₜ L) (k : I)
    (kH : ∀ t : I, (G ⟨(k, t), k.property, t.property⟩ : E) = d t) :
    ∀ p, (G p : E) ∈ L ↔ (p : ℝ × ℝ).1 = k := by
  intro p
  constructor
  · intro hp
    obtain ⟨t, ht⟩ := d.surjective ⟨G p, hp⟩
    have he := G.injective (Subtype.ext ((kH t).trans (congrArg Subtype.val ht)))
    exact (congrArg (fun x : Square => (x : ℝ × ℝ).1) he).symm
  · intro hp
    have he : p = ⟨(k, (p : ℝ × ℝ).2), k.property, p.property.2⟩ :=
      Subtype.ext (Prod.ext hp rfl)
    rw [he]
    exact (kH ⟨_, p.property.2⟩).symm ▸ (d ⟨_, p.property.2⟩).property
theorem qXH
    {E : Type*} [Qe E] {M W : Set E}
    (G : Square ≃ₜ M) (d : I ≃ₜ W) (k : I)
    (kH : ∀ t : I, (G ⟨(t, k), t.property, k.property⟩ : E) = d t) :
    ∀ p, (G p : E) ∈ W ↔ (p : ℝ × ℝ).2 = k := by
  intro p
  constructor
  · intro hp
    obtain ⟨t, ht⟩ := d.surjective ⟨G p, hp⟩
    have he := G.injective (Subtype.ext ((kH t).trans (congrArg Subtype.val ht)))
    exact (congrArg (fun x : Square => (x : ℝ × ℝ).2) he).symm
  · intro hp
    have he : p = ⟨((p : ℝ × ℝ).1, k), p.property.1, k.property⟩ :=
      Subtype.ext (Prod.ext rfl hp)
    rw [he]
    exact (kH ⟨_, p.property.1⟩).symm ▸ (d ⟨_, p.property.1⟩).property
theorem aaTA
    {E : Type*} [Qb E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {M W Z L R : Set E} {p₀ p₁ q₀ q₁ : E}
    (hM : c8 (ℝ × ℝ) M ((W ∪ Z) ∪ (L ∪ R)))
    (hW : c8 ℝ W {p₀, p₁})
    (hZ : c8 ℝ Z {q₀, q₁})
    (hp : p₀ ≠ p₁) (hq : q₀ ≠ q₁)
    (d₀ : I ≃ₜ L) (d₁ : I ≃ₜ R) (hd₀ : d₀.f8) (hd₁ : d₁.f8)
    (ezT : (d₀ 0 : E) = p₀) (fud : (d₀ 1 : E) = q₀)
    (eeT : (d₁ 0 : E) = p₁) (fue : (d₁ 1 : E) = q₁)
    (hWZ : Disjoint W Z) (hLR : Disjoint L R)
    (hWL : W ∩ L = {p₀}) (hWR : W ∩ R = {p₁})
    (hZL : Z ∩ L = {q₀}) (hZR : Z ∩ R = {q₁}) :
    ∃ C : Square ≃ₜ M, C.f8 ∧
      (∀ t : I, (C ⟨(0, t), ⟨le_rfl, zero_le_one⟩, t.property⟩ : E) = d₀ t) ∧
      (∀ t : I, (C ⟨(1, t), ⟨zero_le_one, le_rfl⟩, t.property⟩ : E) = d₁ t) ∧
      (∀ x, (C x : E) ∈ W ↔ (x : ℝ × ℝ).2 = 0) ∧
      (∀ x, (C x : E) ∈ Z ↔ (x : ℝ × ℝ).2 = 1) ∧
      (∀ x, (C x : E) ∈ L ↔ (x : ℝ × ℝ).1 = 0) ∧
      (∀ x, (C x : E) ∈ R ↔ (x : ℝ × ℝ).1 = 1) := by
  classical
  obtain ⟨e₀, he₀, f7C, f7D⟩ := hW.aDH hp
  obtain ⟨e₁, he₁, f7E, f7F⟩ := hZ.aDH hq
  let A : E → ℝ := fun x => if x ∈ W then 0 else if x ∈ Z then 1 else
    if hx : x ∈ L then (d₀.symm ⟨x, hx⟩ : ℝ) else
    if hx : x ∈ R then (d₁.symm ⟨x, hx⟩ : ℝ) else 0
  have hA₀ (x : I) : A (e₀ x) = 0 := by simp only [A, (e₀ x).property, if_true]
  have hA₁ (x : I) : A (e₁ x) = 1 := by
    have hn : (e₁ x : E) ∉ W := fun h => disjoint_left.mp hWZ h (e₁ x).property
    simp only [A, hn, if_false, (e₁ x).property, if_true]
  have hAl (x : I) : A (d₀ x) = (x : ℝ) := by
    by_cases hw : (d₀ x : E) ∈ W
    · have he : d₀ x = d₀ 0 := Subtype.ext ((hWL.subset ⟨hw, (d₀ x).property⟩).trans ezT.symm)
      have hx := d₀.injective he
      simp only [A, hw, if_true]
      exact (congrArg Subtype.val hx).symm
    · by_cases hz : (d₀ x : E) ∈ Z
      · have he : d₀ x = d₀ 1 := Subtype.ext ((hZL.subset ⟨hz, (d₀ x).property⟩).trans fud.symm)
        have hx := d₀.injective he
        simp only [A, hw, if_false, hz, if_true]
        exact (congrArg Subtype.val hx).symm
      · simp only [A, hw, hz, if_false, (d₀ x).property, dite_true, d₀.symm_apply_apply]
  have hAr (x : I) : A (d₁ x) = (x : ℝ) := by
    by_cases hw : (d₁ x : E) ∈ W
    · have he : d₁ x = d₁ 0 := Subtype.ext ((hWR.subset ⟨hw, (d₁ x).property⟩).trans eeT.symm)
      have hx := d₁.injective he
      simp only [A, hw, if_true]
      exact (congrArg Subtype.val hx).symm
    · by_cases hz : (d₁ x : E) ∈ Z
      · have he : d₁ x = d₁ 1 := Subtype.ext ((hZR.subset ⟨hz, (d₁ x).property⟩).trans fue.symm)
        have hx := d₁.injective he
        simp only [A, hw, if_false, hz, if_true]
        exact (congrArg Subtype.val hx).symm
      · have hn : (d₁ x : E) ∉ L := fun h => disjoint_left.mp hLR h (d₁ x).property
        simp only [A, hw, hz, if_false, hn, dite_false, (d₁ x).property, dite_true, d₁.symm_apply_apply]
  obtain ⟨H, hH, _, hHW, hHZ, hHL, hHR⟩ :=
    Homeomorph.iPC zero_lt_one e₀ e₁ d₀ d₁
      he₀ he₁ hd₀ hd₁ A hA₀ hA₁ hAl hAr hLR
      (f7C.trans ezT.symm) (f7D.trans eeT.symm)
      (f7E.trans fud.symm) (f7F.trans fue.symm)
  let B : Set (ℝ × ℝ) := ((I ×ˢ {0}) ∪ (I ×ˢ {1})) ∪ (({0} ×ˢ I) ∪ ({1} ×ˢ I))
  have bPh : c8 (ℝ × ℝ) Square B := by
    have h := (aa2 (show (0 : ℝ) < 1 from zero_lt_one)).prod
      (aa2 (show (0 : ℝ) < 1 from zero_lt_one))
    convert h using 1
    ext x
    simp only [B, mem_union, mem_prod, mem_insert_iff, mem_singleton_iff]
    tauto
  obtain ⟨C, hC, hCH, _⟩ := bPh.exists_extension hM H hH
  have hw (t : I) : (C ⟨(t, 0), t.property, ⟨le_rfl, zero_le_one⟩⟩ : E) = e₀ t :=
    (congrArg Subtype.val (hCH ⟨(t, 0), Or.inl (Or.inl ⟨t.property, rfl⟩)⟩)).trans (hHW t)
  have hz (t : I) : (C ⟨(t, 1), t.property, ⟨zero_le_one, le_rfl⟩⟩ : E) = e₁ t :=
    (congrArg Subtype.val (hCH ⟨(t, 1), Or.inl (Or.inr ⟨t.property, rfl⟩)⟩)).trans (hHZ t)
  have hl (t : I) : (C ⟨(0, t), ⟨le_rfl, zero_le_one⟩, t.property⟩ : E) = d₀ t :=
    (congrArg Subtype.val (hCH ⟨(0, t), Or.inr (Or.inl ⟨rfl, t.property⟩)⟩)).trans (hHL t)
  have hr (t : I) : (C ⟨(1, t), ⟨zero_le_one, le_rfl⟩, t.property⟩ : E) = d₁ t :=
    (congrArg Subtype.val (hCH ⟨(1, t), Or.inr (Or.inr ⟨rfl, t.property⟩)⟩)).trans (hHR t)
  exact ⟨C, hC, hl, hr, qXH C e₀ 0 hw,
    qXH C e₁ 1 hz, kgg C d₀ 0 hl,
    kgg C d₁ 1 hr⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
theorem qXz
    {E : Type*} [Qb E] [Qd ℝ E]
    {C : Set E} (hC : Convex ℝ C) (hne : (interior C).Nonempty)
    (A : E →ᵃ[ℝ] ℝ) {p q : E} (hp : p ∈ C) (hq : q ∈ C)
    (hpA : A p < 0) (hqA : 0 < A q) :
    ∃ w ∈ interior C, A w = 0 := by
  obtain ⟨w,hw⟩ := hne
  rcases lt_trichotomy (A w) 0 with hn | hz | hpos
  · let t := -A w / (A q - A w)
    have hden : 0 < A q - A w := by linarith
    have ht : t ∈ Ioo (0 : ℝ) 1 := by
      constructor
      · exact div_pos (neg_pos.mpr hn) hden
      · exact (div_lt_one hden).mpr (by linarith)
    refine ⟨AffineMap.lineMap w q t,
      hC.openSegment_interior_self_subset_interior hw hq
        (by rw [openSegment_eq_image_lineMap]; exact mem_image_of_mem _ ht),?_⟩
    rw [AffineMap.apply_lineMap,AffineMap.lineMap_apply_ring]
    dsimp [t]
    field_simp
    ring
  · exact ⟨w,hw,hz⟩
  · let t := A w / (A w - A p)
    have hden : 0 < A w - A p := by linarith
    have ht : t ∈ Ioo (0 : ℝ) 1 := by
      constructor
      · exact div_pos hpos hden
      · exact (div_lt_one hden).mpr (by linarith)
    refine ⟨AffineMap.lineMap w p t,
      hC.openSegment_interior_self_subset_interior hw hp
        (by rw [openSegment_eq_image_lineMap]; exact mem_image_of_mem _ ht),?_⟩
    rw [AffineMap.apply_lineMap,AffineMap.lineMap_apply_ring]
    dsimp [t]
    field_simp
    ring
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
variable {X Y ι κ : Type*} [Qe X] [Qe Y]
  {R : Set X} {T : Set Y} {U V : Set R}
theorem aIT.congr_mono
    {e : ι → Qa X (Fin 3 → ℝ)}
    {d : κ → Qa Y (Fin 3 → ℝ)}
    {f g : C(R, T)} (hf : aIT e d f U)
    (hV : IsOpen V) (hVU : V ⊆ U) (hfg : EqOn f g V) :
    aIT e d g V := by
  classical
  refine ⟨hf.bh2, hf.ciT, hV, ?_⟩
  intro x hx
  obtain ⟨i, j, K, W, F, hK, hW, hxW, _, hWi, hWK, hKt, hKU, hF, aos⟩ :=
    hf.coordinates x (hVU hx)
  let q : (Fin 3 → ℝ) → R := fun z =>
    if hz : (e i).symm z ∈ R then ⟨(e i).symm z, hz⟩ else x
  have abR (z : Fin 3 → ℝ) (hz : z ∈ K.space) : (q z : X) = (e i).symm z := by
    obtain ⟨y, _, hy⟩ := hKU hz
    have hzR : (e i).symm z ∈ R := hy ▸ y.property
    simp only [q, dif_pos hzR]
  have hqi (z : Fin 3 → ℝ) (hz : z ∈ K.space) : (q z : X) ∈ (e i).source := by
    rw [abR z hz]
    exact (e i).map_target (hKt hz)
  have heq (z : Fin 3 → ℝ) (hz : z ∈ K.space) : e i (q z) = z := by
    rw [abR z hz, (e i).right_inv (hKt hz)]
  have bZr (y : R) (hy : (y : X) ∈ (e i).source)
      (hyK : e i y ∈ K.space) : q (e i y) = y := by
    apply Subtype.ext
    rw [abR _ hyK, (e i).left_inv hy]
  have hqc : Qh q K.space :=
    Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
      (((e i).symm.continuousOn.mono hKt).congr abR)
  have hxK : e i x ∈ K.space := hWK (mem_image_of_mem _ hxW)
  let xK : K.space := ⟨e i x, hxK⟩
  let O : Set K.space := (fun z => q z) ⁻¹' V
  have hO : IsOpen O := hV.preimage
    (hqc.comp_continuous continuous_subtype_val (fun z => z.property))
  have xQ : xK ∈ O := by
    change q (e i x) ∈ V
    rwa [bZr x (hWi hxW) hxK]
  obtain ⟨N, V', hN, hNK, hV', hxV', iV6, hNO⟩ :=
    K.a7f hK xK hO xQ
  have hqV (z : Fin 3 → ℝ) (hz : z ∈ N.space) : q z ∈ V :=
    hNO (show (⟨z, hNK hz⟩ : K.space) ∈ Subtype.val ⁻¹' N.space from hz)
  obtain ⟨O', hO', iV7⟩ := isOpen_induced_iff.mp hV'
  let W' : Set R := W ∩ (fun y : R => e i y) ⁻¹' O'
  have hW' : IsOpen W' :=
    ((e i).continuousOn.comp continuous_subtype_val.continuousOn hWi).isOpen_inter_preimage
      hW hO'
  have iV8 (y : R) (hy : y ∈ W') : e i y ∈ N.space := by
    apply iV6
    refine ⟨⟨e i y, hWK (mem_image_of_mem _ hy.1)⟩, ?_, rfl⟩
    rw [← iV7]
    exact hy.2
  refine ⟨i, j, N, W', F, hN, hW', ?_, ?_,
    fun y hy => hWi hy.1, ?_, fun z hz => hKt (hNK hz), ?_,
    hF.restrict N hN hNK, ?_⟩
  · refine ⟨hxW, ?_⟩
    have hx' := hxV'
    rw [← iV7] at hx'
    exact hx'
  · intro y hy
    have h := hqV (e i y) (iV8 y hy)
    rwa [bZr y (hWi hy.1) (hNK (iV8 y hy))] at h
  · rintro z ⟨y, hy, rfl⟩
    exact iV8 y hy
  · intro z hz
    exact ⟨q z, hqV z hz, abR z (hNK hz)⟩
  · intro y hy hyN
    have hyV : y ∈ V := by
      have h := hqV (e i y) hyN
      rwa [bZr y hy (hNK hyN)] at h
    simpa only [hfg hyV] using aos y hy (hNK hyN)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
theorem ab9C
    {E V X ι σ : Type*} [Qb E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qb V] [Qd ℝ V]
    [Qe X] [Finite σ]
    {e : ι → Qa X V}
    (L : SimplicialComplex ℝ E) (hL : L.faces.Finite)
    {S : Set X} (HB : L.space ≃ₜ S)
    (M : σ → Set X) (hclosed : ∀ i, IsClosed (M i))
    (hdisjoint : Pairwise fun i j => Disjoint (M i) (M j))
    (hunion : (⋃ i, M i) = S) (c : E × ℝ → X)
    {r : ℝ} (hr : 0 < r)
    (hc : e5 e c (L.space ×ˢ Icc (-r) r))
    (hi : Topology.IsEmbedding (fun z : (L.space ×ˢ Icc (-r) r : Set (E × ℝ)) => c z))
    (hbase : ∀ z : L.space, c ((z : E), 0) = HB z)
    (hopen : IsOpen (c '' (L.space ×ˢ Ioo (-r) r))) (i : σ) :
    ∃ (J : SimplicialComplex ℝ E) (H : J.space ≃ₜ M i),
      J.faces.Finite ∧ J ≤ L ∧
      J.space = {x | x ∈ L.space ∧ c (x, 0) ∈ M i} ∧
      (∀ x : J.space, c ((x : E), 0) = H x) ∧
      e5 e c (J.space ×ˢ Icc (-r) r) ∧
      Topology.IsEmbedding (fun z : (J.space ×ˢ Icc (-r) r : Set (E × ℝ)) => c z) ∧
      IsOpen (c '' (J.space ×ˢ Ioo (-r) r)) := by
  have hMS : M i ⊆ S := (subset_iUnion M i).trans_eq hunion
  have hclopen : IsClopen ((Subtype.val : S → X) ⁻¹' M i) := by
    subst S
    exact Poincare.Topology.i09 M hclosed hdisjoint i
  obtain ⟨J, H, hJ, hJL, hJs, hH, ab9D⟩ :=
    L.rpJ hL HB hMS hclopen (fun x => c (x, 0)) hbase
  have hsub : J.space ⊆ L.space := SimplicialComplex.zV hJL
  have hprod : J.space ×ˢ Icc (-r) r ⊆ L.space ×ˢ Icc (-r) r :=
    prod_mono hsub Subset.rfl
  obtain ⟨K, hK, hKs⟩ := J.bJ0 hJ (show -r < r by linarith)
  have hPL : e5 e c (J.space ×ˢ Icc (-r) r) :=
    hKs ▸ hc.restrict_finite K hK (hKs.subset.trans hprod)
  refine ⟨J, H, hJ, hJL, hJs, fun x => (hH x).symm, hPL,
    hi.comp (Topology.IsEmbedding.inclusion hprod), ?_⟩
  let P : Set (E × ℝ) := L.space ×ˢ Icc (-r) r
  let base : P → L.space := fun z => ⟨z.1.1, z.property.1⟩
  let time : P → ℝ := fun z => z.1.2
  have nbz : Qf base :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have eOZ : Qf time := continuous_snd.comp continuous_subtype_val
  let A : Set P := base ⁻¹' ((Subtype.val : L.space → E) ⁻¹'
    ((fun x => c (x, 0)) ⁻¹' M i)) ∩ time ⁻¹' Ioo (-r) r
  have hA : IsOpen A :=
    (ab9D.2.preimage nbz).inter (isOpen_Ioo.preimage eOZ)
  let f : P → X := fun z => c z
  have hAW : f '' A ⊆ c '' (L.space ×ˢ Ioo (-r) r) := by
    rintro y ⟨z, hz, rfl⟩
    exact ⟨z, ⟨z.property.1, hz.2⟩, rfl⟩
  have hWf : c '' (L.space ×ˢ Ioo (-r) r) ⊆ range f := by
    rintro y ⟨z, hz, rfl⟩
    exact ⟨⟨z, hz.1, hz.2.1.le, hz.2.2.le⟩, rfl⟩
  have himage : f '' A = c '' (J.space ×ˢ Ioo (-r) r) := by
    apply Subset.antisymm
    · rintro y ⟨z, hz, rfl⟩
      exact ⟨z, ⟨hJs.symm.subset ⟨z.property.1, hz.1⟩, hz.2⟩, rfl⟩
    · rintro y ⟨z, hz, rfl⟩
      refine ⟨⟨z, hsub hz.1, hz.2.1.le, hz.2.2.le⟩, ?_, rfl⟩
      exact ⟨(hJs.subset hz.1).2, hz.2⟩
  rw [← himage]
  exact hi.isInducing.df1 hA hopen hAW hWf
end PoincareMT.aY
end
section
open Set Geometry
namespace aH4
variable {E F : Type*} [Qb E] [Qd ℝ E]
  [FiniteDimensional ℝ E]
  [Qb F] [Qd ℝ F]
theorem ab91 {t : E → ℝ}
    {S : Set E} (ht : fF t S) (r ε : ℝ) :
    fF
      (fun x => ε * displacement r (t x)) S := by
  have hd := i0e ht r
  exact (hd.postcomp (ε • ContinuousAffineMap.id ℝ ℝ)).congr
    (fun _ _ => rfl)
end aH4
end
section
open Set
namespace Geometry.SimplicialComplex
theorem acar
    {E V X Y ι : Type*} [Qb E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qb V] [Qd ℝ V]
    [Qe X] [Qe Y] [T1Space Y]
    {e : ι → Qa X V}
    (L : SimplicialComplex ℝ E) (hL : L.faces.Finite)
    {S : Set X} (HB : L.space ≃ₜ S) (q : C(X, Y))
    {D : Set Y} (hD : D.Finite) (hS : S = q ⁻¹' D)
    {c : E × ℝ → X}
    (hc : e5 e c (L.space ×ˢ Icc (-1 : ℝ) 1))
    (hi : Topology.IsEmbedding
      (fun z : (L.space ×ˢ Icc (-1 : ℝ) 1 : Set (E × ℝ)) => c z))
    (hbase : ∀ x : L.space, c ((x : E), 0) = (HB x : X))
    {delta : ℝ} (b9Q : delta ≤ 1)
    (hopen : ∀ eps : ℝ, 0 < eps → eps ≤ delta →
      IsOpen (c '' (L.space ×ˢ Ioo (-eps) eps)))
    {v : Y} (hv : v ∈ D) :
    ∃ (J : SimplicialComplex ℝ E) (H : J.space ≃ₜ (q ⁻¹' {v} : Set X)),
      J.faces.Finite ∧ J ≤ L ∧
      J.space = L.space ∩ (fun x => q (c (x, 0))) ⁻¹' {v} ∧
      (∀ x : J.space, (H x : X) = c ((x : E), 0)) ∧
      e5 e (fun x => c (x, 0)) J.space ∧
      (∀ rho : ℝ, 0 < rho → rho ≤ delta →
        ∃ K : SimplicialComplex ℝ (E × ℝ),
          K.faces.Finite ∧ K.space = J.space ×ˢ Icc (-rho) rho ∧
          e5 e c K.space ∧
          Topology.IsEmbedding (fun z : K.space => c z)) ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ delta →
        IsOpen (c '' (J.space ×ˢ Ioo (-eps) eps)) := by
  obtain ⟨J, H, hJ, hJL, hJs, hH, hclopen⟩ :=
    L.abZ0 hL HB q hD hS (fun x => c (x, 0)) hbase hv
  have hsub : J.space ⊆ L.space := SimplicialComplex.zV hJL
  have gdt : e5 e (fun x => c (x, 0)) J.space := by
    let a : E →ᴬ[ℝ] (E × ℝ) :=
      (ContinuousAffineMap.id ℝ E).prod (ContinuousAffineMap.const ℝ E 0)
    have ha : fF (fun x : E => (x, (0 : ℝ))) J.space :=
      (J.wY a).afb hJ
    have hmap : MapsTo (fun x : E => (x, (0 : ℝ)))
        J.space (L.space ×ˢ Icc (-1 : ℝ) 1) := by
      intro x hx
      exact ⟨hsub hx, by norm_num⟩
    exact hc.afH J hJ ha hmap
  refine ⟨J, H, hJ, hJL, hJs, hH, gdt, ?_, ?_⟩
  · intro rho jD afAL
    obtain ⟨K, hK, hKs⟩ := J.bJ0 hJ
      (show -rho < rho by linarith)
    have hKL : K.space ⊆ L.space ×ˢ Icc (-1 : ℝ) 1 := by
      intro z hz
      have hz' := hKs.subset hz
      exact ⟨hsub hz'.1, by linarith [hz'.2.1], by linarith [hz'.2.2]⟩
    exact ⟨K, hK, hKs, hc.restrict_finite K hK hKL,
      hi.comp (Topology.IsEmbedding.inclusion hKL)⟩
  · intro eps oQ gYs
    let P : Set (E × ℝ) := L.space ×ˢ Icc (-1 : ℝ) 1
    let base : P → L.space := fun z => ⟨z.val.1, z.property.1⟩
    let time : P → ℝ := fun z => z.val.2
    have nbz : Qf base :=
      (continuous_fst.comp continuous_subtype_val).subtype_mk _
    have eOZ : Qf time := continuous_snd.comp continuous_subtype_val
    let A : Set P :=
      base ⁻¹' {x : L.space | q (c ((x : E), 0)) = v} ∩ time ⁻¹' Ioo (-eps) eps
    have hA : IsOpen A :=
      (hclopen.2.preimage nbz).inter (isOpen_Ioo.preimage eOZ)
    let f : P → X := fun z => c z
    have hf : Topology.IsEmbedding f := hi
    let W : Set X := c '' (L.space ×ˢ Ioo (-eps) eps)
    have hW : IsOpen W := hopen eps oQ gYs
    have hAW : f '' A ⊆ W := by
      rintro y ⟨z, hz, rfl⟩
      exact ⟨z, ⟨z.property.1, hz.2⟩, rfl⟩
    have hWf : W ⊆ range f := by
      rintro y ⟨z, hz, rfl⟩
      have hzP : z ∈ P :=
        ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
      exact ⟨⟨z, hzP⟩, rfl⟩
    have himage : f '' A = c '' (J.space ×ˢ Ioo (-eps) eps) := by
      apply Subset.antisymm
      · rintro y ⟨z, hz, rfl⟩
        have hzJ : z.val.1 ∈ J.space :=
          hJs.symm.subset ⟨z.property.1, hz.1⟩
        exact ⟨z, ⟨hzJ, hz.2⟩, rfl⟩
      · rintro y ⟨z, hz, rfl⟩
        have hzP : z ∈ P :=
          ⟨hsub hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
        refine ⟨⟨z, hzP⟩, ?_, rfl⟩
        exact ⟨(hJs.subset hz.1).2, hz.2⟩
    rw [← himage]
    exact hf.isInducing.df1 hA hW hAW hWf
end Geometry.SimplicialComplex
end
section
open Set Metric
namespace PoincareMT.aY
theorem achI
    {ι ι' κ κ' : Type*} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
    (τ : ι ≃ ι') (σ : κ ≃ κ')
    (L : Submodule ℤ (κ → ℝ)) (L' : Submodule ℤ (κ' → ℝ))
    [Qj L] [IsZLattice ℝ L]
    [Qj L'] [IsZLattice ℝ L'] :
    ∃ (A : (κ → ℝ) ≃L[ℝ] (κ' → ℝ))
      (q : ((κ → ℝ) ⧸ L.toAddSubgroup) ≃ₜ ((κ' → ℝ) ⧸ L'.toAddSubgroup))
      (h : lY ι κ L ≃ₜ lY ι' κ' L')
      (g : abh ι κ L ≃ₜ abh ι' κ' L'),
      L.map (A.toLinearEquiv.restrictScalars ℤ).toLinearMap = L' ∧
      (∀ x : κ → ℝ, q (QuotientAddGroup.mk x) = QuotientAddGroup.mk (A x)) ∧
      (∀ x, h x = (fun i => x.1 (τ.symm i), q x.2)) ∧
      h ⁻¹' p7 ι' κ' L' = p7 ι κ L ∧
      (∀ x, ((g x).1.val, (g x).2) = h (x.1.val, x.2)) ∧
      g ⁻¹' agD ι' κ' L' = agD ι κ L := by
  obtain ⟨A, hA, q, hq⟩ := rqb σ L L'
  let E : (ι → ℝ) ≃ᵢ (ι' → ℝ) := IsometryEquiv.piCongrLeft' τ
  have hE0 : E 0 = 0 := rfl
  have hnorm (x : ι → ℝ) : ‖E x‖ = ‖x‖ := by
    simpa only [hE0, dist_zero_right] using E.isometry.dist_eq x 0
  let ED : closedBall (0 : ι → ℝ) 1 ≃ₜ closedBall (0 : ι' → ℝ) 1 :=
    E.toHomeomorph.subtype (fun x => by
      change x ∈ closedBall 0 1 ↔ E x ∈ closedBall 0 1
      simp only [mem_closedBall, dist_zero_right, hnorm])
  refine ⟨A, q, E.toHomeomorph.prodCongr q, ED.prodCongr q,
    hA, hq, fun _ => rfl, ?_, fun _ => rfl, ?_⟩
  · ext x
    change (E x.1 ∈ closedBall 0 1 ∧ q x.2 ∈ univ) ↔
      (x.1 ∈ closedBall 0 1 ∧ x.2 ∈ univ)
    simp only [mem_univ, and_true, mem_closedBall, dist_zero_right, hnorm]
  · ext x
    change (‖E x.1.val‖ = 1 ∧ q x.2 ∈ univ) ↔
      (‖x.1.val‖ = 1 ∧ x.2 ∈ univ)
    simp only [hnorm, mem_univ, and_true]
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
theorem aa8.i1T
    {ι ι' κ κ' α β : Type*} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
    {L : Submodule ℤ (κ → ℝ)} {L' : Submodule ℤ (κ' → ℝ)}
    {e : α → Qa (lY ι' κ' L') (Fin 3 → ℝ)}
    {d : β → Qa (lY ι' κ' L') (Fin 3 → ℝ)}
    {phi : C(abh ι' κ' L', abh ι' κ' L')}
    (jw : aa8 e d (acD ι' κ' L' phi))
    (h : lY ι κ L ≃ₜ lY ι' κ' L')
    (g : abh ι κ L ≃ₜ abh ι' κ' L')
    (hR : h ⁻¹' p7 ι' κ' L' = p7 ι κ L)
    (hg : ∀ x, ((g x).1.val, (g x).2) = h (x.1.val, x.2))
    (psi : C(abh ι κ L, abh ι κ L))
    (hconj : ∀ x, g (psi x) = phi (g x)) :
    aa8 (fun i => h.transOpenPartialHomeomorph (e i))
      (fun i => h.transOpenPartialHomeomorph (d i)) (acD ι κ L psi) := by
  apply jw.achs h h hR.symm hR.symm
    (acD ι κ L psi)
  intro x
  let q := aoO ι κ L
  let q' := aoO ι' κ' L'
  have hx : h x ∈ p7 ι' κ' L' := by
    change x.val ∈ h ⁻¹' p7 ι' κ' L'
    rw [hR]
    exact x.property
  have hqx : g (q x) = q' ⟨h x, hx⟩ := by
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst (hg (q x))
    · have hy := congrArg Prod.snd (hg (q x))
      exact hy
  change h ((psi (q x)).1.val, (psi (q x)).2) =
    ((phi (q' ⟨h x, hx⟩)).1.val, (phi (q' ⟨h x, hx⟩)).2)
  rw [← hg, hconj, hqx]
theorem bbz.i1T
    {ι ι' κ κ' α β : Type*} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
    {L : Submodule ℤ (κ → ℝ)} {L' : Submodule ℤ (κ' → ℝ)}
    {e : α → Qa (lY ι' κ' L') (Fin 3 → ℝ)}
    {d : β → Qa (lY ι' κ' L') (Fin 3 → ℝ)}
    {f : abh ι' κ' L' ≃ₜ abh ι' κ' L'}
    (hf : bbz e d (bjS ι' κ' L' f))
    (h : lY ι κ L ≃ₜ lY ι' κ' L')
    (g : abh ι κ L ≃ₜ abh ι' κ' L')
    (hR : h ⁻¹' p7 ι' κ' L' = p7 ι κ L)
    (hg : ∀ x, ((g x).1.val, (g x).2) = h (x.1.val, x.2))
    (f' : abh ι κ L ≃ₜ abh ι κ L)
    (hconj : ∀ x, g (f' x) = f (g x)) :
    bbz (fun i => h.transOpenPartialHomeomorph (e i))
      (fun i => h.transOpenPartialHomeomorph (d i)) (bjS ι κ L f') := by
  refine ⟨aa8.i1T
      (phi := ⟨f, f.continuous⟩) hf.1 h g hR hg ⟨f', f'.continuous⟩ hconj,
    aa8.i1T
      (phi := ⟨f.symm, f.symm.continuous⟩) hf.2 h g hR hg
      ⟨f'.symm, f'.symm.continuous⟩ ?_⟩
  intro x
  change g (f'.symm x) = f.symm (g x)
  apply f.injective
  rw [f.apply_symm_apply, ← hconj, f'.apply_symm_apply]
end PoincareMT.aY
end
section
open Set Geometry
open scoped Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {E X Y ι κ : Type*}
  [Qb E] [Qd ℝ E] [FiniteDimensional ℝ E]
  [Qe X] [Qe Y] {R : Set X} {T : Set Y}
theorem ejj
    (e : ι → Qa X V3)
    (d : κ → Qa Y V3) (f : C(R, T))
    {U : Set R} (hU : aIT e d f U)
    (biy : ∀ x : R, x ∉ U →
      ∃ (K : SimplicialComplex ℝ E) (q : E → R) (z : K.space),
        K.faces.Finite ∧ Qh q K.space ∧
        Topology.IsEmbedding (fun u : K.space => q u) ∧ q z = x ∧
        range (fun u : K.space => q u) ∈ 𝓝 x ∧
        e5 e (fun u => (q u : X)) K.space ∧
        e5 d (fun u => (f (q u) : Y)) K.space) :
    aa8 e d f := by
  classical
  refine ⟨hU.bh2, hU.ciT, isOpen_univ, ?_⟩
  intro x _
  by_cases hx : x ∈ U
  · obtain ⟨i, j, P, W, F, hP, hW, hxW, _, hWi, hWP, hPt, hPU, hF, hval⟩ :=
      hU.coordinates x hx
    refine ⟨i, j, P, W, F, hP, hW, hxW, subset_univ _, hWi, hWP, hPt, ?_, hF, hval⟩
    intro z hz
    obtain ⟨y, _, hy⟩ := hPU hz
    exact ⟨y, mem_univ _, hy⟩
  · obtain ⟨K, q, z, hK, _, hQ, hqz, hrange, akv, gcW⟩ := biy x hx
    rcases hqz with rfl
    obtain ⟨i, J, V, _, hJK, hV, hzV, hVJ, hqJ, hsource⟩ := akv.coordinates z
    obtain ⟨j, L, U, _, hLK, hU, hzU, hUL, gYw, htarget⟩ := gcW.coordinates z
    obtain ⟨N, Z, hN, hNK, hZ, hzZ, hZN, hNZ⟩ :=
      K.a7f hK z (hV.inter hU) ⟨hzV, hzU⟩
    have hNJ : N.space ⊆ J.space := by
      intro u hu
      exact hVJ ⟨⟨u, hNK hu⟩,
        (hNZ (show (⟨u, hNK hu⟩ : K.space) ∈ Subtype.val ⁻¹' N.space from hu)).1, rfl⟩
    have hNL : N.space ⊆ L.space := by
      intro u hu
      exact hUL ⟨⟨u, hNK hu⟩,
        (hNZ (show (⟨u, hNK hu⟩ : K.space) ∈ Subtype.val ⁻¹' N.space from hu)).2, rfl⟩
    have hqi (u : E) (hu : u ∈ N.space) : (q u : X) ∈ (e i).source := hqJ (hNJ hu)
    have ndb (u : E) (hu : u ∈ N.space) : (f (q u) : Y) ∈ (d j).source :=
      gYw (hNL hu)
    let A : E → V3 := fun u => e i (q u)
    let e5i : E → V3 := fun u => d j (f (q u))
    have hA : fF A N.space := hsource.restrict N hN hNJ
    have hC : fF e5i N.space := htarget.restrict N hN hNL
    have hAi : InjOn A N.space := by
      intro u hu v hv huv
      have hqu : q u = q v := Subtype.ext ((e i).injOn (hqi u hu) (hqi v hv) huv)
      have heq : (⟨u, hNK hu⟩ : K.space) = ⟨v, hNK hv⟩ := hQ.injective hqu
      exact congrArg Subtype.val heq
    obtain ⟨b, hb, atC⟩ := hA.akI hAi
    obtain ⟨G, hG, axV⟩ := hb.symm
    have hGA (u : E) (hu : u ∈ N.space) : G (A u) = u := by
      have h := axV (b ⟨u, hu⟩)
      rw [b.symm_apply_apply] at h
      simpa only [atC] using h.symm
    obtain ⟨P, hP, aZv, ndc⟩ := hG
    have hGP : MapsTo G P.space N.space := by
      intro y hy
      obtain ⟨u, hu, rfl⟩ := aZv.subset hy
      rwa [hGA u hu]
    have oA : fF (e5i ∘ G) P.space :=
      hC.comp (ndc.afb hP) hGP
    obtain ⟨O, hO, i1R⟩ := hQ.isInducing.image_eq_isOpen_inter_range hZ
    let W : Set R := O ∩ interior (range (fun u : K.space => q u))
    have hW : IsOpen W := hO.inter isOpen_interior
    have hxW : q z ∈ W :=
      ⟨(i1R.subset ⟨z, hzZ, rfl⟩).1, mem_interior_iff_mem_nhds.mpr hrange⟩
    have i1S (y : R) (hy : y ∈ W) : ∃ u : E, u ∈ N.space ∧ q u = y := by
      obtain ⟨u, hu, hqu⟩ := i1R.symm.subset ⟨hy.1, interior_subset hy.2⟩
      exact ⟨u, hZN ⟨u, hu, rfl⟩, hqu⟩
    refine ⟨i, j, P, W, e5i ∘ G, hP, hW, hxW, subset_univ _, ?_, ?_, ?_, ?_,
      oA, ?_⟩
    · intro y hy
      obtain ⟨u, hu, rfl⟩ := i1S y hy
      exact hqi u hu
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨u, hu, rfl⟩ := i1S y hy
      exact aZv.symm.subset ⟨u, hu, rfl⟩
    · intro y hy
      obtain ⟨u, hu, rfl⟩ := aZv.subset hy
      exact (e i).map_source (hqi u hu)
    · intro y hy
      obtain ⟨u, hu, rfl⟩ := aZv.subset hy
      exact ⟨q u, mem_univ _, ((e i).left_inv (hqi u hu)).symm⟩
    · intro y hyi hyP
      obtain ⟨u, hu, hue⟩ := aZv.subset hyP
      have hqu : q u = y := Subtype.ext ((e i).injOn (hqi u hu) hyi hue)
      refine ⟨hqu ▸ ndb u hu, ?_⟩
      change e5i (G (e i y)) = d j (f y)
      rw [← hue, hGA u hu]
      change d j (f (q u)) = d j (f y)
      rw [hqu]
end PoincareMT.aY
end
section
open Set
namespace Geometry
variable {E V W X ι : Type*}
  [Qb E] [Qd ℝ E] [FiniteDimensional ℝ E]
  [Qb V] [Qd ℝ V] [FiniteDimensional ℝ V]
  [Qb W] [Qd ℝ W]
  [Qe X] {e : ι → Qa X V}
theorem e5.ndh
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → X} (hf : e5 e f K.space)
    (G : Qa X W)
    (lV : ∀ i, k7
      ((e i).symm.trans G) ((e i).symm.trans G).source)
    (x : K.space) (hxG : f x ∈ G.source) :
    ∃ (N : SimplicialComplex ℝ E) (U : Set K.space),
      N.faces.Finite ∧ N.space ⊆ K.space ∧ IsOpen U ∧ x ∈ U ∧
      Subtype.val '' U ⊆ N.space ∧ MapsTo f N.space G.source ∧
      fF (G ∘ f) N.space := by
  obtain ⟨i, J, U, _, _, hU, hxU, hUJ, hfi, aae⟩ := hf.coordinates x
  let O : Set K.space := U ∩ (fun y => f y) ⁻¹' G.source
  have hO : IsOpen O := hU.inter (G.open_source.preimage hf.continuousOn.domRestrict)
  obtain ⟨N, U', hN, hNK, hU', hxU', hUN, hNO⟩ :=
    K.a7f hK x hO ⟨hxU, hxG⟩
  have hNJ : N.space ⊆ J.space := by
    intro y hy
    exact hUJ ⟨⟨y, hNK hy⟩,
      (hNO (show (⟨y, hNK hy⟩ : K.space) ∈ Subtype.val ⁻¹' N.space from hy)).1,
      rfl⟩
  have hNG : MapsTo f N.space G.source := by
    intro y hy
    exact (hNO (show (⟨y, hNK hy⟩ : K.space) ∈ Subtype.val ⁻¹' N.space from hy)).2
  have akj := (lV i).afH
    (aae.restrict N hN hNJ) (by
      intro y hy
      change e i (f y) ∈ (e i).target ∧ (e i).symm (e i (f y)) ∈ G.source
      refine ⟨(e i).map_source (hfi (hNJ hy)), ?_⟩
      rw [(e i).left_inv (hfi (hNJ hy))]
      exact hNG hy)
  refine ⟨N, U', hN, hNK, hU', hxU', hUN, hNG, akj.congr ?_⟩
  intro y hy
  change G ((e i).symm (e i (f y))) = G (f y)
  rw [(e i).left_inv (hfi (hNJ hy))]
end Geometry
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qb E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  [Qb F] [Qd ℝ F] [FiniteDimensional ℝ F]
theorem m0E
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (h3 : Module.finrank ℝ F = 3) {s : Finset E}
    (hs : s ∈ K.faces) (hscard : s.card = 2) {p : E} (hps : p ∈ s)
    (f : E → F) (hf : (K.jZ p).n9 f)
    (hi : InjOn f (K.jZ p).space)
    (hint : f p ∈ interior (f '' (K.jZ p).space)) :
    ∃ (n : ℕ) (P : Polygon E (n + 3)), Function.Injective P ∧
      P.vH ∧ P.boundary ℝ = (K.aaQ s).space := by
  classical
  let N := K.jZ p
  have hsN : s ∈ N.faces :=
    ⟨hs, by simpa only [Finset.insert_eq_of_mem hps] using hs⟩
  let J := hf.afc hi
  have hJ : J.faces.Finite := hf.apx hi
    (hK.subset (fun _ ht => ht.1))
  have hsJ : s.image f ∈ J.faces :=
    (hf.aNm hi (N.subset_space hsN)).mpr hsN
  have dtr : (s.image f).card = 2 :=
    (Finset.card_image_iff.mpr (hi.mono (N.subset_space hsN))).trans hscard
  have cEc : f p ∈ interior J.space := by
    rw [hf.akX hi]
    exact hint
  obtain ⟨n, P, hPi, hP, hPs⟩ := J.rqe
    hJ h3 hsJ dtr
    ⟨f p, subset_convexHull ℝ _ (Finset.mem_image.mpr ⟨p, hps, rfl⟩), cEc⟩
  let q := Function.invFunOn f N.space
  have hq : fF q J.space :=
    (hf.f70 hi).afb hJ
  have hqi : InjOn q J.space := by
    change InjOn (Function.invFunOn f N.space) J.space
    rw [hf.akX hi]
    exact Function.invFunOn_injOn_image f N.space
  have aFO : P.boundary ℝ ⊆ J.space := by
    rw [hPs]
    exact zV (show J.aaQ (s.image f) ≤ J from fun _ ht => ht.1)
  obtain ⟨m, Q, hQi, hQ, hQb⟩ := P.brO
    hP hPi hq aFO (hqi.mono aFO)
  have ab1l : (N.aaQ s).space ⊆ N.space :=
    zV (show N.aaQ s ≤ N from fun _ ht => ht.1)
  have hNl : N.aaQ s = K.aaQ s := by
    change (K.jZ p).aaQ s = K.aaQ s
    rw [← K.bUL]
    exact K.coZ (Finset.singleton_subset_iff.mpr hps)
  refine ⟨m, Q, hQi, hQ, ?_⟩
  rw [hQb, hPs, (hf.gVo hi hsN).1]
  change Function.invFunOn f N.space '' (f '' (N.aaQ s).space) = _
  rw [hi.invFunOn_image ab1l, hNl]
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
local notation "V2" => (Fin 2 → ℝ)
variable {E : Type*} [Qb E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
theorem ab7E
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (ac6 : ∀ p ∈ K.vertices, ∃ (a : E → V2) (V : Set V2),
      (K.jZ p).n9 a ∧ InjOn a (K.jZ p).space ∧
      IsOpen V ∧ a p ∈ V ∧
      (V ⊆ a '' (K.jZ p).space ∨
        ∃ (ell : V2 →ᴬ[ℝ] ℝ) (v : V2), ell.contLinear v = 1 ∧
          V ∩ {z | 0 ≤ ell z} ⊆ a '' (K.jZ p).space ∧
          a '' (K.jZ p).space ⊆ {z | 0 ≤ ell z})) :
    ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3 := by
  classical
  intro s hs
  obtain ⟨p, hps⟩ := K.nonempty_of_mem_faces hs
  have hp : p ∈ K.vertices :=
    K.down_closed hs (Finset.singleton_subset_iff.mpr hps) (Finset.singleton_nonempty p)
  obtain ⟨a, V, hf, hinj, hV, hpV, hcase⟩ := ac6 p hp
  let S := K.jZ p
  have hS : S.faces.Finite := bnr hK p
  have hsS : s ∈ S.faces := ⟨hs, by simpa only [Finset.insert_eq_of_mem hps] using hs⟩
  let J := hf.afc hinj
  have hJ : J.faces.Finite := hf.apx hinj hS
  have hJs : J.space = a '' S.space := hf.akX hinj
  have hsJ : s.image a ∈ J.faces :=
    (hf.aNm hinj (S.subset_space hsS)).mpr hsS
  obtain ⟨z, hzs, hzV⟩ :=
    (convex_convexHull ℝ (s.image a : Set V2)).cwx
      hV ⟨a p, subset_convexHull ℝ _ (Finset.mem_image.mpr ⟨p, hps, rfl⟩), hpV⟩
  have hzJ : z ∈ J.space := J.convexHull_subset_space hsJ (intrinsicInterior_subset hzs)
  have bxJ : z ∈ closure (interior J.space) := by
    rw [hJs]
    rcases hcase with lU | ⟨ell, v, hv, amm, kF⟩
    · exact subset_closure (interior_maximal lU hV hzV)
    · exact PoincareMT.aY.qMw
        hV ell v hv amm hzV (kF (hJs.subset hzJ))
  obtain ⟨t, ht, htcard, hzt⟩ := J.ftb hJ bxJ
  have hst := J.aIr hsJ ht hzs hzt
  rw [hf.aq0 hinj] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  refine ⟨u, hu.1, ?_, ?_⟩
  · intro v hvs
    obtain ⟨w, hwu, hwv⟩ := Finset.mem_image.mp
      (hst (Finset.mem_image.mpr ⟨v, hvs, rfl⟩))
    have iN4 := hinj (S.subset_space hu hwu) (S.subset_space hsS hvs) hwv
    exact iN4 ▸ hwu
  · have hcard := (Finset.card_image_iff.mpr (hinj.mono (S.subset_space hu))).symm.trans htcard
    simpa using hcard
open Classical in
theorem kfL
    (K B : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hBK : B ≤ K)
    (kL : ∀ s ∈ K.faces, (∀ p ∈ s, p ∈ B.vertices) → s ∈ B.faces)
    (ac6 : ∀ p ∈ K.vertices, ∃ (a : E → V2) (V : Set V2),
      (K.jZ p).n9 a ∧ InjOn a (K.jZ p).space ∧
      IsOpen V ∧ a p ∈ V ∧
      ((V ⊆ a '' (K.jZ p).space ∧ Disjoint (K.jZ p).space B.space) ∨
        ∃ (ell : V2 →ᴬ[ℝ] ℝ) (v : V2), ell.contLinear v = 1 ∧
          V ∩ {z | 0 ≤ ell z} ⊆ a '' (K.jZ p).space ∧
          a '' (K.jZ p).space ⊆ {z | 0 ≤ ell z} ∧
          ∀ x ∈ (K.jZ p).space, x ∈ B.space ↔ ell (a x) = 0)) :
    (∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3) ∧
      (∀ s ∈ K.faces, s.card = 2 →
        (K.aaQ s).vertices.ncard = if s ∈ B.faces then 1 else 2) ∧
      ∀ p ∈ K.vertices, IsConnected (K.aaQ {p}).space := by
  classical
  have hpure := K.ab7E hK (by
    intro p hp
    obtain ⟨a, V, hf, hi, hV, hpV, hcase⟩ := ac6 p hp
    refine ⟨a, V, hf, hi, hV, hpV, ?_⟩
    rcases hcase with h | ⟨ell, v, hv, amm, kF, _⟩
    · exact Or.inl h.1
    · exact Or.inr ⟨ell, v, hv, amm, kF⟩)
  refine ⟨hpure, ?_, ?_⟩
  · intro s hs hscard
    obtain ⟨p, hps, jF2⟩ : ∃ p ∈ s, (p ∈ B.vertices ↔ s ∈ B.faces) := by
      by_cases hsB : s ∈ B.faces
      · obtain ⟨p, hp⟩ := K.nonempty_of_mem_faces hs
        exact ⟨p, hp, iff_of_true (B.ala hsB hp) hsB⟩
      · obtain ⟨p, hp, hpB⟩ := gRA hBK kL hs hsB
        exact ⟨p, hp, iff_of_false (fun hv => hpB (B.vertices_subset_space hv)) hsB⟩
    have hp : p ∈ K.vertices := K.ala hs hps
    obtain ⟨a, V, hf, hinj, hV, hpV, hcase⟩ := ac6 p hp
    let S := K.jZ p
    have hS : S.faces.Finite := bnr hK p
    have hsS : s ∈ S.faces := ⟨hs, by simpa only [Finset.insert_eq_of_mem hps] using hs⟩
    have hpS : p ∈ S.space := S.subset_space hsS hps
    let J := hf.afc hinj
    have hJ : J.faces.Finite := hf.apx hinj hS
    have hJs : J.space = a '' S.space := hf.akX hinj
    have hsJ : s.image a ∈ J.faces :=
      (hf.aNm hinj (S.subset_space hsS)).mpr hsS
    have dtr : (s.image a).card = Module.finrank ℝ V2 := by
      rw [Finset.card_image_iff.mpr (hinj.mono (S.subset_space hsS)), hscard]
      simp
    have hSl : S.aaQ s = K.aaQ s := by
      rw [show S = K.ags {p} from (K.bUL p).symm]
      exact K.coZ (Finset.singleton_subset_iff.mpr hps)
    have htwo (hint : a p ∈ interior J.space) : (K.aaQ s).vertices.ncard = 2 := by
      have h := J.coY hJ hsJ dtr
        ⟨a p, subset_convexHull ℝ _ (Finset.mem_image.mpr ⟨p, hps, rfl⟩), hint⟩
      rwa [hf.bYK hinj hsS, hSl] at h
    rcases hcase with ⟨lU, hdis⟩ | ⟨ell, v, hv, amm, kF, hmark⟩
    · have hsB : s ∉ B.faces := fun hsB =>
        disjoint_left.mp hdis hpS (B.vertices_subset_space (jF2.mpr hsB))
      rw [if_neg hsB]
      apply htwo
      rw [hJs]
      exact interior_maximal lU hV hpV
    · by_cases hsB : s ∈ B.faces
      · rw [if_pos hsB]
        obtain ⟨t, ht, hst, htcard⟩ := hpure s hs
        have hpt : p ∈ t := hst hps
        have htS : t ∈ S.faces := ⟨ht, by simpa only [Finset.insert_eq_of_mem hpt] using ht⟩
        have htJ : t.image a ∈ J.faces :=
          (hf.aNm hinj (S.subset_space htS)).mpr htS
        have mHi : (t.image a).card = Module.finrank ℝ V2 + 1 := by
          rw [Finset.card_image_iff.mpr (hinj.mono (S.subset_space htS)), htcard]
          simp
        have hzero : ∀ z ∈ convexHull ℝ (s.image a : Set V2), ell z = 0 := by
          have crn : EqOn ell.toAffineMap (AffineMap.const ℝ V2 0) (s.image a : Set V2) := by
            rintro z hz
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
            exact (hmark x (S.subset_space hsS hx)).mp (B.subset_space hsB hx)
          exact fun z hz => AffineMap.eqOn_affineSpan crn (convexHull_subset_affineSpan _ hz)
        have hcount := J.kdy hsJ dtr htJ
          (Finset.image_subset_image hst) mHi ell v hv
          (by rw [hJs]; exact kF) hzero
        rwa [hf.bYK hinj hsS, hSl] at hcount
      · rw [if_neg hsB]
        have hpB : p ∉ B.space := fun hpB => hsB (jF2.mp (by
          exact (fux hBK hp).mp hpB))
        have hpos : 0 < ell (a p) := lt_of_le_of_ne
          (kF (mem_image_of_mem a hpS)) (Ne.symm (fun hz => hpB ((hmark p hpS).mpr hz)))
        apply htwo
        rw [hJs]
        exact interior_maximal
          (fun z hz => amm ⟨hz.1, (show 0 < ell z from hz.2).le⟩)
          (hV.inter (isOpen_lt continuous_const ell.continuous)) ⟨hpV, hpos⟩
  · intro p hp
    obtain ⟨a, V, hf, hinj, hV, hpV, hcase⟩ := ac6 p hp
    let S := K.jZ p
    have hS : S.faces.Finite := bnr hK p
    have a7e : {p} ∈ K.faces := hp
    have hsS : {p} ∈ S.faces := ⟨a7e, by simpa using a7e⟩
    have hpS : p ∈ S.space := S.subset_space hsS (Finset.mem_singleton_self p)
    let J := hf.afc hinj
    have hJ : J.faces.Finite := hf.apx hinj hS
    have hJs : J.space = a '' S.space := hf.akX hinj
    have hsJ : ({p} : Finset E).image a ∈ J.faces :=
      (hf.aNm hinj (S.subset_space hsS)).mpr hsS
    have hSl : S.aaQ {p} = K.aaQ {p} := by
      rw [show S = K.ags {p} from (K.bUL p).symm]
      exact K.coZ (Finset.Subset.refl _)
    have hconn (hint : a p ∈ interior J.space) :
        IsConnected (J.aaQ (({p} : Finset E).image a)).space := by
      apply J.kkr hJ hsJ
      · rw [J.bzb hsJ (n := 0) (by simp)]
        simp
      · exact ⟨a p, by simp, hint⟩
    have fvO : IsConnected (J.aaQ (({p} : Finset E).image a)).space := by
      rcases hcase with ⟨lU, _⟩ | ⟨ell, v, hv, amm, kF, _⟩
      · apply hconn
        rw [hJs]
        exact interior_maximal lU hV hpV
      · by_cases hz : ell (a p) = 0
        · have hell : ell.toAffineMap.linear ≠ 0 := by
            intro h
            have he : ell.toAffineMap.linear v = 1 := hv
            rw [h, LinearMap.zero_apply] at he
            exact zero_ne_one he
          refine J.mG1 hJ hsJ ell hell
            (by rw [hJs]; exact kF) ?_ hV (by rw [hJs]; exact amm) ?_
          · have crn : EqOn ell.toAffineMap (AffineMap.const ℝ V2 0)
                (({p} : Finset E).image a : Set V2) := by
              intro z hz'
              have hzp : z = a p := by simpa using hz'
              subst z
              exact hz
            exact fun z hz' => AffineMap.eqOn_affineSpan crn hz'
          · exact ⟨a p, by simp, hpV⟩
        · have hpos := lt_of_le_of_ne (kF (mem_image_of_mem a hpS)) (Ne.symm hz)
          apply hconn
          rw [hJs]
          exact interior_maximal
            (fun z hz => amm ⟨hz.1, (show 0 < ell z from hz.2).le⟩)
            (hV.inter (isOpen_lt continuous_const ell.continuous)) ⟨hpV, hpos⟩
    have hc := hf.iN0 hinj hS hsS fvO
    rwa [hSl] at hc
end Geometry.SimplicialComplex
end
section
open Set Geometry Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {X Y ι κ : Type*} [Qe X] [Qe Y]
  {e : ι → Qa X V3}
  {d : κ → Qa Y V3}
private theorem aa8.rsS
    {P : Set X} {f : C(P, (univ : Set Y))} (hf : aa8 e d f) (x : P) :
    ∃ (i : ι) (j : κ) (U : Set V3) (G : V3 → V3),
      IsOpen U ∧ (x : X) ∈ (e i).source ∧ e i x ∈ U ∧ U ⊆ (e i).target ∧
      MapsTo G U (d j).target ∧ k7 G U ∧
      ∀ z ∈ U, ∀ hz : (e i).symm z ∈ P,
        (f ⟨(e i).symm z, hz⟩ : Y) ∈ (d j).source ∧
        G z = d j (f ⟨(e i).symm z, hz⟩) := by
  obtain ⟨i, j, K, V, F, hK, hV, hxV, _, hVi, hVK, _, _, hF, hvalue⟩ :=
    hf.coordinates x (mem_univ _)
  obtain ⟨G, W, hW, hKW, hG, hGF⟩ := hF.dYf
  obtain ⟨O, hO, hOV⟩ := isOpen_induced_iff.mp hV
  let A : Set V3 := (e i).target ∩ (e i).symm ⁻¹' O
  have hA : IsOpen A := (e i).symm.continuousOn.isOpen_inter_preimage
    (e i).open_target hO
  let U : Set V3 := A ∩ (W ∩ G ⁻¹' (d j).target)
  have hU : IsOpen U := hA.inter
    (hG.continuousOn.isOpen_inter_preimage hW (d j).open_target)
  have hxi := hVi hxV
  have hxK : e i x ∈ K.space := hVK ⟨x, hxV, rfl⟩
  have d6t := hvalue x hxi hxK
  have hxG : G (e i x) = d j (f x) := (hGF hxK).trans d6t.2
  refine ⟨i, j, U, G, hU, hxi, ?_, fun _ hz => hz.1.1,
    fun _ hz => hz.2.2, hG.mono hU (fun _ hz => hz.2.1), ?_⟩
  · refine ⟨⟨(e i).map_source hxi, ?_⟩, hKW hxK, ?_⟩
    · change (e i).symm (e i x) ∈ O
      rw [(e i).left_inv hxi]
      change x ∈ Subtype.val ⁻¹' O
      rwa [hOV]
    · change G (e i x) ∈ (d j).target
      rw [hxG]
      exact (d j).map_source d6t.1
  · intro z hz hp
    have hlocal : (⟨(e i).symm z, hp⟩ : P) ∈ V := by
      rw [← hOV]
      exact hz.1.2
    have hzK : z ∈ K.space := by
      have h := hVK ⟨⟨(e i).symm z, hp⟩, hlocal, rfl⟩
      change e i ((e i).symm z) ∈ K.space at h
      rwa [(e i).right_inv hz.1.1] at h
    have h := hvalue ⟨(e i).symm z, hp⟩ ((e i).map_target hz.1.1) (by
      rwa [(e i).right_inv hz.1.1])
    refine ⟨h.1, (hGF hzK).trans ?_⟩
    simpa only [(e i).right_inv hz.1.1] using h.2
theorem aa8.ab5J [T2Space Y]
    {P : Set X} (hP : IsClosed P)
    {old g : C((univ : Set X), (univ : Set Y))}
    (hold : aa8 e d old)
    {f : C(P, (univ : Set Y))} (hf : aa8 e d f)
    (aEK : ∀ x : P, g ⟨x, mem_univ _⟩ = f x)
    (cpx : ∀ x : (univ : Set X), (x : X) ∉ P → g x = old x) :
    aa8 e d g := by
  classical
  apply gXQ (E := V3) e d
    hold.bh2 hold.ciT g
  intro x
  have hex : ∃ (i : ι) (j : κ) (U : Set V3) (G : V3 → V3),
      IsOpen U ∧ (x : X) ∈ (e i).source ∧ e i x ∈ U ∧ U ⊆ (e i).target ∧
      MapsTo G U (d j).target ∧ k7 G U ∧
      ∀ z ∈ U, (g ⟨(e i).symm z, mem_univ _⟩ : Y) =
        old ⟨(e i).symm z, mem_univ _⟩ ∨
        (g ⟨(e i).symm z, mem_univ _⟩ : Y) = (d j).symm (G z) := by
    by_cases hx : (x : X) ∈ P
    · obtain ⟨i, j, U, G, hU, hxi, hxU, hUt, hGt, hG, hvalue⟩ :=
        hf.rsS ⟨x, hx⟩
      refine ⟨i, j, U, G, hU, hxi, hxU, hUt, hGt, hG, ?_⟩
      intro z hz
      by_cases hp : (e i).symm z ∈ P
      · right
        rw [aEK ⟨(e i).symm z, hp⟩, (hvalue z hz hp).2,
          (d j).left_inv (hvalue z hz hp).1]
      · exact Or.inl (congrArg Subtype.val (cpx _ hp))
    · obtain ⟨i, j, U, G, hU, hxi, hxU, hUt, hGt, hG, _⟩ :=
        hold.rsS x
      let W := U ∩ ((e i).target ∩ (e i).symm ⁻¹' Pᶜ)
      have hW : IsOpen W := hU.inter
        ((e i).symm.continuousOn.isOpen_inter_preimage (e i).open_target hP.isOpen_compl)
      refine ⟨i, j, W, G, hW, hxi, ?_, fun _ hz => hUt hz.1,
        fun _ hz => hGt hz.1, hG.mono hW inter_subset_left, ?_⟩
      · refine ⟨hxU, (e i).map_source hxi, ?_⟩
        change (e i).symm (e i x) ∉ P
        rwa [(e i).left_inv hxi]
      · intro z hz
        exact Or.inl (congrArg Subtype.val (cpx _ hz.2.2))
  obtain ⟨i, j, U, G, _, hxi, hxU, hUt, hGt, hG, ao3⟩ := hex
  obtain ⟨K, hK, hxK, hKU, hGK⟩ := hG (e i x) hxU
  let q (z : V3) : (univ : Set X) := ⟨(e i).symm z, mem_univ _⟩
  have hKt : K.space ⊆ (e i).target := hKU.trans hUt
  have hqc : Qh q K.space :=
    IsEmbedding.subtypeVal.continuousOn_iff.mpr ((e i).symm.continuousOn.mono hKt)
  have hqi : IsEmbedding (fun z : K.space => q z) :=
    ((e i).symm.isEmbedding_restrict.comp (IsEmbedding.inclusion hKt)).codRestrict _ _
  have akv : e5 e (fun z => (q z : X)) K.space :=
    cwN K hK
      ((K.wY (ContinuousAffineMap.id ℝ V3)).afb hK) i hKt
  have iQN := hold.duM K hK q hqc akv (mapsTo_univ _ _)
  have bwL : e5 d ((d j).symm ∘ G) K.space :=
    cwN K hK (hGK.afb hK) j
      (hGt.mono_left hKU)
  have abw : e5 d (fun z => (g (q z) : Y)) K.space :=
    iQN.ejv hold.ciT.cover hold.ciT.compatible K hK
      bwL ((continuous_subtype_val.comp g.continuous).comp_continuousOn hqc)
      (fun z hz => ao3 z (hKU hz))
  have hO : IsOpen ((e i).source ∩ (e i) ⁻¹' interior K.space) :=
    (e i).continuousOn.isOpen_inter_preimage (e i).open_source isOpen_interior
  have hrange : range (fun z : K.space => q z) ∈ 𝓝 x := by
    apply Filter.mem_of_superset ((hO.preimage continuous_subtype_val).mem_nhds ⟨hxi, hxK⟩)
    intro y hy
    exact ⟨⟨e i y, interior_subset hy.2⟩, Subtype.ext ((e i).left_inv hy.1)⟩
  exact ⟨K, q, ⟨e i x, interior_subset hxK⟩, hK, hqc, hqi,
    Subtype.ext ((e i).left_inv hxi), hrange, akv, abw⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.acr
theorem abWT
    {V : Type*} [Qb V] [Qd ℝ V] [FiniteDimensional ℝ V]
    {S : Set V} {t : V → ℝ} (ht : fF t S)
    {a b : ℝ} (_hab : a ≤ b) :
    ∃ J : Set (SimplicialComplex ℝ V), J.Finite ∧
      (∀ K ∈ J, K.faces.Finite ∧ K.space ⊆ S ∧
        (MapsTo t K.space (Iic a) ∨ MapsTo t K.space (Icc a b) ∨ MapsTo t K.space (Ici b))) ∧
      S ⊆ ⋃ K ∈ J, K.space := by
  classical
  obtain ⟨K, hK, hKS, htK⟩ := ht
  let : Finite K.faces := hK.to_subtype
  have n8 (s : K.faces) : ∃ C : SimplicialComplex ℝ V,
      C.faces.Finite ∧ C.space = convexHull ℝ (s.val : Set V) := by
    obtain ⟨C, hC, hCs, _⟩ := SimplicialComplex.dtt
      (fun _ : Unit => s.val) (fun _ => K.indep s.property)
    exact ⟨C, hC, hCs.trans (by simp only [iUnion_const])⟩
  choose C hC hCs using n8
  choose ell hell using fun s : K.faces => htK s.val s.property
  let ca : V →ᵃ[ℝ] ℝ := AffineMap.const ℝ V a
  let cb : V →ᵃ[ℝ] ℝ := AffineMap.const ℝ V b
  let halfspaces (s : K.faces) (i : Fin 3) : Finset (V →ᵃ[ℝ] ℝ) :=
    if i = 0 then {ell s - ca} else if i = 1 then {ca - ell s, ell s - cb}
      else {cb - ell s}
  have aiE (s : K.faces) (i : Fin 3) : ∃ P : SimplicialComplex ℝ V,
      P.faces.Finite ∧ P.space = (C s).space ∩ {x | ∀ A ∈ halfspaces s i, A x ≤ 0} :=
    (C s).bKa (hC s) (halfspaces s i)
  choose P hP hPs using aiE
  have hsubset (s : K.faces) (i : Fin 3) : (P s i).space ⊆ S := by
    intro x hx
    exact hKS.subset (K.convexHull_subset_space s.property
      ((hCs s).subset ((hPs s i).subset hx).1))
  have oW (s : K.faces) (i : Fin 3) (x : V) : x ∈ (P s i).space ↔
      x ∈ convexHull ℝ (s.val : Set V) ∧
        (if i = 0 then t x ≤ a else if i = 1 then a ≤ t x ∧ t x ≤ b else b ≤ t x) := by
    rw [hPs, hCs]
    constructor
    · rintro ⟨hx, hh⟩
      have hv : ell s x = t x := (hell s hx).symm
      refine ⟨hx, ?_⟩
      fin_cases i <;> simpa [halfspaces, ca, cb, hv, sub_nonpos] using hh
    · rintro ⟨hx, hh⟩
      have hv : ell s x = t x := (hell s hx).symm
      refine ⟨hx, ?_⟩
      fin_cases i <;> simpa [halfspaces, ca, cb, hv, sub_nonpos] using hh
  let J := range (fun si : K.faces × Fin 3 => P si.1 si.2)
  refine ⟨J, finite_range _, ?_, ?_⟩
  · rintro L ⟨⟨s, i⟩, rfl⟩
    refine ⟨hP s i, hsubset s i, ?_⟩
    fin_cases i
    · left
      intro x hx
      exact (oW s 0 x).mp hx |>.2
    · right; left
      intro x hx
      exact (oW s 1 x).mp hx |>.2
    · right; right
      intro x hx
      exact (oW s 2 x).mp hx |>.2
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp (hKS.symm.subset hx)
    let s' : K.faces := ⟨s, hs⟩
    have hchoose : ∃ i : Fin 3, x ∈ (P s' i).space := by
      by_cases nW : t x ≤ a
      · exact ⟨0, (oW s' 0 x).mpr ⟨hxs, nW⟩⟩
      · by_cases tW : b ≤ t x
        · exact ⟨2, (oW s' 2 x).mpr ⟨hxs, tW⟩⟩
        · exact ⟨1, (oW s' 1 x).mpr ⟨hxs, (not_le.mp nW).le, (not_le.mp tW).le⟩⟩
    obtain ⟨i, hi⟩ := hchoose
    exact mem_iUnion.mpr ⟨P s' i, mem_iUnion.mpr ⟨⟨(s', i), rfl⟩, hi⟩⟩
end PoincareMT.aY.acr
end
section
open Set Geometry
namespace PoincareMT.aY.acr
variable {E X : Type*} [Qb E] [Qd ℝ E]
  [DecidableEq E] [Qe X]
theorem iZ9
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (D : K.lJ.pZ.ConnectedComponent)
    {x : E} (hx : x ∈ (K.abX D).space) :
    connectedComponentIn K.space x = (K.abX D).space := by
  have hsub := SimplicialComplex.zV (K.aqj D)
  obtain ⟨D', hD'⟩ := K.fvN hK
    (isConnected_connectedComponentIn_iff.mpr (hsub hx)) (connectedComponentIn_subset _ _)
  have hDD : D' = D := by
    by_contra hne
    exact disjoint_left.mp (K.c4W hne)
      (hD' (mem_connectedComponentIn (hsub hx))) hx
  subst D'
  exact hD'.antisymm ((K.bD4 D).isConnected.isPreconnected.subset_connectedComponentIn hx hsub)
theorem m9e
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) {S : Set X}
    (H : K.space ≃ₜ S) (F : X → E) (hF : Qf F)
    (hHF : ∀ x : S, (H.symm x : E) = F x)
    (D : K.lJ.pZ.ConnectedComponent) :
    ∃ (T : Set X) (G : (K.abX D).space ≃ₜ T),
      T ⊆ S ∧ (∀ x ∈ T, connectedComponentIn S x = T) ∧
      (∀ z, (G z : X) = (H (Set.inclusion
        (SimplicialComplex.zV (K.aqj D)) z) : X)) ∧
      ∀ x : T, (G.symm x : E) = F x := by
  let P := K.abX D
  have hPK : P.space ⊆ K.space := SimplicialComplex.zV (K.aqj D)
  let T : Set X := S ∩ F ⁻¹' P.space
  let G : P.space ≃ₜ T :=
    { toFun := fun z => ⟨H (Set.inclusion hPK z), (H (Set.inclusion hPK z)).property, by
        change F (H (Set.inclusion hPK z)) ∈ P.space
        rw [← hHF, H.symm_apply_apply]
        exact z.property⟩
      invFun := fun x => ⟨F x, x.property.2⟩
      left_inv := fun z => by
        apply Subtype.ext
        change F (H (Set.inclusion hPK z)) = z
        rw [← hHF, H.symm_apply_apply]
      right_inv := fun x => by
        apply Subtype.ext
        have hx : Set.inclusion hPK (⟨F x, x.property.2⟩ : P.space) =
            H.symm ⟨x, x.property.1⟩ := Subtype.ext (hHF ⟨x, x.property.1⟩).symm
        change (H (Set.inclusion hPK ⟨F x, x.property.2⟩) : X) = x
        rw [hx, H.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := (hF.comp continuous_subtype_val).subtype_mk _ }
  have j9s : IsPreconnected T := by
    let : PathConnectedSpace P.space :=
      isPathConnected_iff_pathConnectedSpace.mp (K.bD4 D)
    have hr : range (fun z : P.space => (G z : X)) = T := by
      ext x
      constructor
      · rintro ⟨z, rfl⟩
        exact (G z).property
      · intro hx
        exact ⟨G.symm ⟨x, hx⟩, congrArg Subtype.val (G.apply_symm_apply ⟨x, hx⟩)⟩
    rw [← hr]
    exact isPreconnected_range (continuous_subtype_val.comp G.continuous)
  have hFS : F '' S = K.space := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hHF ⟨x, hx⟩]
      exact (H.symm ⟨x, hx⟩).property
    · intro hz
      exact ⟨H ⟨z, hz⟩, (H ⟨z, hz⟩).property, by rw [← hHF, H.symm_apply_apply]⟩
  refine ⟨T, G, inter_subset_left, ?_, fun _ => rfl, fun _ => rfl⟩
  intro x hx
  apply Subset.antisymm
  · intro y hy
    refine ⟨connectedComponentIn_subset S x hy, ?_⟩
    have hmap := hF.continuousOn.image_connectedComponentIn_subset hx.1
    rw [hFS, iZ9 K hK D hx.2] at hmap
    exact hmap (mem_image_of_mem F hy)
  · exact j9s.subset_connectedComponentIn hx inter_subset_left
end PoincareMT.aY.acr
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "I" => unitInterval
theorem actQ
    {E : Type*} [Qb E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {K L : SimplicialComplex ℝ E} (hK : K.faces.Finite) (hL : L.faces.Finite)
    (hLK : L.space ⊆ K.space)
    (hclopen : IsClopen ((Subtype.val : K.space → E) ⁻¹' L.space))
    (G : I → L.space ≃ₜ L.space)
    (hG : Qf (fun z : I × L.space => G z.1 z.2))
    (hGi : Qf (fun z : I × L.space => (G z.1).symm z.2))
    (hG0 : G 0 = Homeomorph.refl L.space)
    (track : ℝ × E → E)
    (bnK : fF track (Icc (0 : ℝ) 1 ×ˢ L.space))
    (hvalue : ∀ t : I, ∀ x : L.space, track ((t : ℝ), x) = (G t x : E)) :
    ∃ (H : I → K.space ≃ₜ K.space) (ej5 : ℝ × E → E),
      Qf (fun z : I × K.space => H z.1 z.2) ∧
      Qf (fun z : I × K.space => (H z.1).symm z.2) ∧
      H 0 = Homeomorph.refl K.space ∧
      fF ej5 (Icc (0 : ℝ) 1 ×ˢ K.space) ∧
      (∀ t : I, ∀ x : K.space, ej5 ((t : ℝ), x) = (H t x : E)) ∧
      (∀ t : I, ∀ x : L.space, (H t ⟨x, hLK x.property⟩ : E) = G t x) ∧
      (∀ t : I, ∀ x : K.space, (x : E) ∉ L.space → H t x = x) := by
  classical
  let S : Set K.space := (Subtype.val : K.space → E) ⁻¹' L.space
  let B : L.space ≃ₜ S :=
    { toFun := fun x => ⟨⟨x, hLK x.property⟩, x.property⟩
      invFun := fun x => ⟨x.val.val, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let G' (t : I) : S ≃ₜ S := (B.symm.trans (G t)).trans B
  have hG' : Qf (fun z : I × S => G' z.1 z.2) :=
    B.continuous.comp (hG.comp
      (continuous_fst.prodMk (B.symm.continuous.comp continuous_snd)))
  have hGi' : Qf (fun z : I × S => (G' z.1).symm z.2) :=
    B.continuous.comp (hGi.comp
      (continuous_fst.prodMk (B.symm.continuous.comp continuous_snd)))
  have hG0' : G' 0 = Homeomorph.refl S := by
    apply Homeomorph.ext
    intro x
    change B (G 0 (B.symm x)) = x
    rw [hG0]
    exact B.apply_symm_apply x
  obtain ⟨H, hH, hHi, hH0, dIs, cAH⟩ :=
    rAz.actT hclopen G' hG' hGi' 0 hG0'
  have hin (t : I) (x : L.space) :
      (H t ⟨x, hLK x.property⟩ : E) = G t x := by
    exact congrArg Subtype.val (dIs t (B x))
  let C : Set (ℝ × E) := Icc (0 : ℝ) 1 ×ˢ K.space
  let ej5 (z : ℝ × E) : E :=
    if hz : z ∈ C then H ⟨z.1, hz.1⟩ ⟨z.2, hz.2⟩ else 0
  have hnew (t : I) (x : K.space) : ej5 ((t : ℝ), x) = (H t x : E) := by
    simp only [ej5, show ((t : ℝ), (x : E)) ∈ C from ⟨t.property, x.property⟩,
      dite_true]
  have hc : Qh ej5 C := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hp : Qf (fun z : C =>
        ((⟨z.val.1, z.property.1⟩ : I), (⟨z.val.2, z.property.2⟩ : K.space))) :=
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    apply (continuous_subtype_val.comp (hH.comp hp)).congr
    intro z
    exact (hnew ⟨z.val.1, z.property.1⟩ ⟨z.val.2, z.property.2⟩).symm
  have bwL : fF ej5 C := by
    apply br8.ncp K hK
      (L.adC hL).isClosed bnK hc
    · intro t ht x hx
      rw [hnew ⟨t, ht⟩ ⟨x, hx.1⟩, hvalue ⟨t, ht⟩ ⟨x, hx.2⟩]
      exact hin ⟨t, ht⟩ ⟨x, hx.2⟩
    · intro t ht x hx
      rw [hnew ⟨t, ht⟩ ⟨x, hx.1⟩]
      exact congrArg Subtype.val (cAH ⟨t, ht⟩ ⟨x, hx.1⟩ hx.2)
  exact ⟨H, ej5, hH, hHi, hH0, bwL, hnew, hin, cAH⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.bh9
local notation "E" => ((ℝ × ℝ) × ℝ)
theorem acsO
    {D κ : Type*} [Qb D] [Qd ℝ D] [FiniteDimensional ℝ D]
    (K : SimplicialComplex ℝ D) (hK : K.faces.Finite)
    (s : Finset κ) (J : κ → SimplicialComplex ℝ D)
    (hJ : ∀ i ∈ s, (J i).faces.Finite) (hJK : ∀ i ∈ s, (J i).aqi K) :
    ∃ N : SimplicialComplex ℝ D,
      N.faces.Finite ∧ N.aqi K ∧ ∀ i ∈ s, N.aqi (J i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨K, hK, SimplicialComplex.aqi.refl K, by simp⟩
  | @insert k s hks ih =>
    obtain ⟨N, hN, hNK, hNJ⟩ := ih
      (fun i hi => hJ i (Finset.mem_insert_of_mem hi))
      (fun i hi => hJK i (Finset.mem_insert_of_mem hi))
    have hk : k ∈ insert k s := Finset.mem_insert_self _ _
    obtain ⟨M, hM, hMN, hMk⟩ := N.dgp (J k) hN (hJ k hk)
      (hNK.aaN.trans (hJK k hk).aaN.symm)
    refine ⟨M, hM, hMN.trans hNK, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hMk
    · exact hMN.trans (hNJ i hi)
end PoincareMT.aY.bh9
end
section
open Set Metric Geometry Topology Filter
open scoped Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
theorem acrj
    {E X ι : Type*} [Qb E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qe X] [T2Space X]
    {e : ι → Qa X V3}
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {g : E → X} (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (B : Qa X V3)
    (hB : ∀ i, (e i).symm.trans B ∈ jz V3)
    (H : Qa V3 C3) (hH : k7 H H.source)
    {S : Set X}
    (hS : ∀ z ∈ H.source, B.symm z ∈ S ↔ (H z).2 = 0)
    (oL : ∀ z ∈ H.source, B.symm z ∈ g '' K.space ↔ (H z).1.1 = 0)
    (x : K.space) (hxB : g x ∈ B.source) (hxH : B (g x) ∈ H.source)
    (hzero : H (B (g x)) = 0) :
    ∃ d rim : Set E, c8 ℝ d rim ∧ (x : E) ∈ d \ rim ∧
      d ⊆ {z | z ∈ K.space ∧ g z ∈ S} ∧
      ∀ᶠ z in 𝓝 (x : E), (z ∈ K.space ∧ g z ∈ S) ↔ z ∈ d := by
  obtain ⟨N, U, hN, hNK, hU, hxU, hUN, lC, aae, J, hJ, cU0, aPL, ne9⟩ :=
    hg.rzZ K hK hgi B hB H hH x hxB hxH
  let : CompactSpace K.space := isCompact_iff_compactSpace.mp (K.adC hK)
  have hge : IsEmbedding (fun z : K.space => g z) :=
    (hg.continuousOn.domRestrict.isClosedEmbedding
      (fun a b hab => Subtype.ext (hgi a.property b.property hab))).isEmbedding
  obtain ⟨W, hW, hWU⟩ := hge.isInducing.isOpen_iff.mp hU
  have hxW : g x ∈ W := hWU.symm.subset hxU
  let O := H.target ∩ H.symm ⁻¹' (B.target ∩ B.symm ⁻¹' W)
  have hO : IsOpen O := H.symm.isOpen_inter_preimage (B.symm.isOpen_inter_preimage hW)
  have hH0 : H.symm 0 = B (g x) := by rw [← hzero, H.left_inv hxH]
  have dgP : (0 : C3) ∈ O := by
    refine ⟨hzero ▸ H.map_source hxH, ?_⟩
    change H.symm 0 ∈ B.target ∩ B.symm ⁻¹' W
    rw [hH0]
    exact ⟨B.map_source hxB, by simpa only [mem_preimage, B.left_inv hxB] using hxW⟩
  let axis : ℝ →ᴬ[ℝ] C3 :=
    ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)).prod
      (0 : ℝ →L[ℝ] ℝ) |>.toContinuousAffineMap
  have mJ (t : ℝ) : axis t = ((0, t), 0) := rfl
  have hai : Function.Injective axis := fun u v h => congrArg (fun z : C3 => z.1.2) h
  obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.mp (hO.preimage axis.continuous) 0
    (show axis 0 ∈ O from dgP)
  let ε := δ / 2
  have hε : 0 < ε := half_pos hδ
  have huO {u : ℝ} (hu : u ∈ Icc (-ε) ε) : axis u ∈ O := by
    apply hδO
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> dsimp only [ε] at * <;> linarith [hu.1, hu.2]
  have bpE {u : ℝ} (hu : u ∈ Icc (-ε) ε) :
      axis u ∈ (H ∘ B ∘ g) '' N.space := by
    have hwo := huO hu
    have hwH : H.symm (axis u) ∈ H.source := H.map_target hwo.1
    have hwK : B.symm (H.symm (axis u)) ∈ g '' K.space :=
      (oL _ hwH).mpr (by rw [H.right_inv hwo.1]; rfl)
    obtain ⟨z, hzK, heq⟩ := hwK
    have hzB : g z ∈ B.source := heq.symm ▸ B.map_target hwo.2.1
    have bwr : H (B (g z)) = axis u := by
      rw [heq, B.right_inv hwo.2.1, H.right_inv hwo.1]
    have hzU : (⟨z, hzK⟩ : K.space) ∈ U := hWU.subset
      (show g z ∈ W from heq.symm ▸ hwo.2.2)
    exact ⟨z, hUN ⟨⟨z, hzK⟩, hzU, rfl⟩, bwr⟩
  obtain ⟨q, hq, abR⟩ := cU0
  have hqi : InjOn q ((H ∘ B ∘ g) '' N.space) := by
    intro u hu v hv heq
    exact congrArg Subtype.val (J.symm.injective (Subtype.ext
      ((abR ⟨u, hu⟩).trans (heq.trans (abR ⟨v, hv⟩).symm))))
  have hqN {z : C3} (hz : z ∈ (H ∘ B ∘ g) '' N.space) : q z ∈ N.space := by
    rw [← abR ⟨z, hz⟩]
    exact (J.symm ⟨z, hz⟩).property
  have dJk {z : C3} (hz : z ∈ (H ∘ B ∘ g) '' N.space) : H (B (g (q z))) = z := by
    rw [← abR ⟨z, hz⟩]
    exact ne9 ⟨z, hz⟩
  have h0 : (0 : ℝ) ∈ Icc (-ε) ε := ⟨by linarith, hε.le⟩
  have hxN : (x : E) ∈ N.space := hUN ⟨x, hxU, rfl⟩
  have ajO : q (axis 0) = x := by
    have heq : (⟨axis 0, bpE h0⟩ : (H ∘ B ∘ g) '' N.space) = J ⟨x, hxN⟩ :=
      Subtype.ext (hzero.symm.trans (aPL ⟨x, hxN⟩).symm)
    rw [← abR ⟨axis 0, bpE h0⟩, heq, J.symm_apply_apply]
  let segment := axis '' Icc (-ε) ε
  have nfa : segment ⊆ (H ∘ B ∘ g) '' N.space := by
    rintro _ ⟨u, hu, rfl⟩
    exact bpE hu
  have hball := (bNe (by linarith : -ε < ε)
    axis hai.injOn).aqT hq nfa hqi
  have hsubset : q '' segment ⊆ {z | z ∈ K.space ∧ g z ∈ S} := by
    rintro z ⟨w, ⟨u, hu, rfl⟩, rfl⟩
    have hzN := hqN (bpE hu)
    have hc := lC _ hzN
    refine ⟨hNK hzN, ?_⟩
    have hh := (hS _ hc.2).mpr (by rw [dJk (bpE hu)]; rfl)
    rwa [B.left_inv hc.1] at hh
  have hcenter : (x : E) ∈ q '' segment \ q '' {axis (-ε), axis ε} := by
    refine ⟨⟨axis 0, ⟨0, h0, rfl⟩, ajO⟩, ?_⟩
    rintro ⟨w, hw, heq⟩
    rcases hw with rfl | rfl
    · have hh := hai (hqi (bpE ⟨le_rfl, by linarith⟩) (bpE h0)
        (heq.trans ajO.symm))
      linarith
    · have hh := hai (hqi (bpE ⟨by linarith, le_rfl⟩) (bpE h0)
        (heq.trans ajO.symm))
      linarith
  let Near : Set K.space := (fun z => g z) ⁻¹'
    (B.source ∩ B ⁻¹' (H.source ∩ H ⁻¹' {z : C3 | |z.1.2| < ε}))
  have nfb : IsOpen Near := (B.isOpen_inter_preimage (H.isOpen_inter_preimage
    (isOpen_lt (by fun_prop) continuous_const))).preimage hg.continuousOn.domRestrict
  have nfc : x ∈ Near := by
    refine ⟨hxB, hxH, ?_⟩
    change |(H (B (g x))).1.2| < ε
    rw [hzero]
    simpa using hε
  obtain ⟨T, hT, i2D⟩ := isOpen_induced_iff.mp nfb
  have hxT : (x : E) ∈ T := i2D.symm.subset nfc
  refine ⟨q '' segment, q '' {axis (-ε), axis ε}, hball, hcenter, hsubset, ?_⟩
  filter_upwards [hT.mem_nhds hxT] with z hzT
  constructor
  · rintro ⟨hzK, hzS⟩
    have hc := i2D.subset (show (⟨z, hzK⟩ : K.space) ∈ Subtype.val ⁻¹' T from hzT)
    have fO : (H (B (g z))).1.1 = 0 := (oL _ hc.2.1).mp (by
      rw [B.left_inv hc.1]
      exact mem_image_of_mem g hzK)
    have hlast : (H (B (g z))).2 = 0 := (hS _ hc.2.1).mp (by
      rwa [B.left_inv hc.1])
    let u := (H (B (g z))).1.2
    have hu : u ∈ Icc (-ε) ε := by
      have hh := abs_lt.mp (show |u| < ε from hc.2.2)
      exact ⟨hh.1.le, hh.2.le⟩
    have dZb : axis u = H (B (g z)) :=
      Prod.ext (Prod.ext fO.symm rfl) hlast.symm
    have gef := lC _ (hqN (bpE hu))
    refine ⟨axis u, ⟨u, hu, rfl⟩, ?_⟩
    apply hgi (hNK (hqN (bpE hu))) hzK
    exact B.injOn gef.1 hc.1 (H.injOn gef.2 hc.2.1
      ((dJk (bpE hu)).trans dZb))
  · exact fun hz => hsubset hz
end PoincareMT.aY
end
section
open Set Geometry Topology
namespace PoincareMT.aY.dO
open Classical in
theorem acqX
    {E : Type*} [Qb E] [Qd ℝ E]
    [FiniteDimensional ℝ E]
    (G : SimplicialComplex ℝ E) (Q : Set E)
    (hG : G.faces.Finite) (hcard : ∀ a ∈ G.faces, a.card ≤ 2)
    (hdegree : ∀ v : G.vertices,
      (G.lJ.pZ.neighborSet v).ncard =
        if (v : E) ∈ Q then 1 else 2)
    (lW : G.space ∩ Q = Subtype.val '' {v : G.vertices |
      (G.lJ.pZ.neighborSet v).ncard = 1}) :
    ∃ pieces : G.lJ.pZ.ConnectedComponent → Set E,
      Finite G.lJ.pZ.ConnectedComponent ∧
      (∀ A, pieces A = A.toSimpleGraph.akK (fun v => (v.val : E))) ∧
      G.space = ⋃ A, pieces A ∧
      Pairwise (fun A B => Disjoint (pieces A) (pieces B)) ∧
      (∀ A, Qg (pieces A) ∧ IsConnected (pieces A) ∧
        IsClopen ((Subtype.val : G.space → E) ⁻¹' pieces A)) ∧
      (∀ A, c8 ℝ (pieces A) (pieces A ∩ Q) ∨
        ∃ (n : ℕ) (P : Polygon E (n + 3)), Function.Injective P ∧
          P.vH ∧ P.boundary ℝ = pieces A ∧ Disjoint (pieces A) Q) ∧
      (∃ c : ConnectedComponents G.space ≃ G.lJ.pZ.ConnectedComponent,
        ∀ (x : G.space) A, c (ConnectedComponents.mk x) = A ↔ (x : E) ∈ pieces A) ∧
      (ConnectedComponents.mk '' ((Subtype.val : G.space → E) ⁻¹' Q)).ncard =
        {A | (pieces A ∩ Q).Nonempty}.ncard ∧
      (ConnectedComponents.mk '' ((Subtype.val : G.space → E) ⁻¹' Q))ᶜ.ncard =
        {A | Disjoint (pieces A) Q}.ncard := by
  classical
  let : Finite G.vertices := (G.asy hG).to_subtype
  let Γ := G.lJ.pZ
  let pieces := fun A : Γ.ConnectedComponent =>
    A.toSimpleGraph.akK (fun v => (v.val : E))
  have u6 {v w : G.vertices} (hvw : Γ.Adj v w) :
      ({(v : E), (w : E)} : Finset E) ∈ G.faces := by
    have h := hvw.2
    change ({v, w} : Finset G.vertices).map (Function.Embedding.subtype _) ∈ G.faces at h
    simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype]
      using h
  have hinter {v w a b : G.vertices} (hvw : Γ.Adj v w) (hab : Γ.Adj a b) :
      segment ℝ (v : E) (w : E) ∩ segment ℝ (a : E) (b : E) ⊆
        convexHull ℝ (({(v : E), (w : E)} : Set E) ∩ {(a : E), (b : E)}) := by
    simpa only [Finset.coe_pair, convexHull_pair] using
      G.inter_subset_convexHull (u6 hvw) (u6 hab)
  have mo (v : G.vertices) : 0 < (Γ.neighborSet v).ncard := by
    change 0 < (G.lJ.pZ.neighborSet v).ncard
    rw [hdegree]
    split_ifs <;> norm_num
  have fwu (v : G.vertices) : (Γ.neighborSet v).ncard ≤ 2 := by
    change (G.lJ.pZ.neighborSet v).ncard ≤ 2
    rw [hdegree]
    split_ifs <;> norm_num
  have agu (A : Γ.ConnectedComponent) (v : A) : (v.val : E) ∈ pieces A := by
    obtain ⟨w, hvw⟩ := (Set.ncard_pos (Set.toFinite (Γ.neighborSet v.val))).mp
      (mo v.val)
    have hw : w ∈ A.supp := A.mem_supp_of_adj_mem_supp v.property hvw
    exact ⟨v, ⟨w, hw⟩, hvw, left_mem_segment ℝ _ _⟩
  have o7 : Γ.akK (Subtype.val : G.vertices → E) = G.space := by
    apply subset_antisymm
    · rintro x ⟨v, w, hvw, hx⟩
      exact G.convexHull_subset_space (u6 hvw)
        (by simpa only [Finset.coe_pair, convexHull_pair] using hx)
    · intro x hx
      obtain ⟨face, hf, hxf⟩ := SimplicialComplex.mem_space_iff.mp hx
      have hpos := Finset.card_pos.mpr (G.nonempty_of_mem_faces hf)
      rcases (show face.card = 1 ∨ face.card = 2 by have := hcard face hf; omega) with h1 | h2
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
        have hxv : x = v := by
          simpa only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] using hxf
        subst x
        obtain ⟨w, hvw⟩ := (Set.ncard_pos (Set.toFinite (Γ.neighborSet ⟨v, hf⟩))).mp
          (mo ⟨v, hf⟩)
        exact ⟨⟨v, hf⟩, w, hvw, left_mem_segment ℝ _ _⟩
      · obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.mp h2
        have hv := G.ala hf (Finset.mem_insert_self _ _)
        have hw := G.ala hf (Finset.mem_insert_of_mem
          (Finset.mem_singleton_self _))
        have hadj : Γ.Adj ⟨v, hv⟩ ⟨w, hw⟩ := by
          refine ⟨fun h => hvw (congrArg Subtype.val h), ?_⟩
          change ({(⟨v, hv⟩ : G.vertices), ⟨w, hw⟩} : Finset G.vertices).map
            (Function.Embedding.subtype _) ∈ G.faces
          simpa only [Finset.map_insert, Finset.map_singleton,
            Function.Embedding.coe_subtype] using hf
        exact ⟨⟨v, hv⟩, ⟨w, hw⟩, hadj,
          by simpa only [Finset.coe_pair, convexHull_pair] using hxf⟩
  have hcover : G.space = ⋃ A, pieces A :=
    o7.symm.trans (Γ.f7o _)
  have hsub (A : Γ.ConnectedComponent) : pieces A ⊆ G.space :=
    fun _ hx => hcover.symm.subset (mem_iUnion.mpr ⟨A, hx⟩)
  have hdisj : Pairwise (fun A B => Disjoint (pieces A) (pieces B)) :=
    Γ.e04 _ Subtype.val_injective
      (fun {_ _ _ _} h h' => hinter h h')
  have aap {A B : Γ.ConnectedComponent} {x : E}
      (hx : x ∈ pieces A) (hy : x ∈ pieces B) : A = B := by
    by_contra h
    exact disjoint_left.mp (hdisj h) hx hy
  have fq (A : Γ.ConnectedComponent) : pieces A ∩ Q =
      (fun v : A => (v.val : E)) ''
        {v | (A.toSimpleGraph.neighborSet v).ncard = 1} := by
    ext x
    constructor
    · intro hx
      obtain ⟨v, hv, hvx⟩ := lW.subset ⟨hsub A hx.1, hx.2⟩
      let B := Γ.connectedComponentMk v
      have hvB : v ∈ B.supp := rfl
      have hBA : B = A := aap (agu B ⟨v, hvB⟩) (hvx.symm ▸ hx.1)
      have hvA : v ∈ A.supp := hBA ▸ hvB
      exact ⟨⟨v, hvA⟩, (A.co0 Γ ⟨v, hvA⟩).trans hv, hvx⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨agu A v, ?_⟩
      exact (lW.symm.subset ⟨v.val,
        (A.co0 Γ v).symm.trans hv, rfl⟩).2
  have ayf (A : Γ.ConnectedComponent) :
      c8 ℝ (pieces A) (pieces A ∩ Q) ∨
        ∃ (n : ℕ) (P : Polygon E (n + 3)), Function.Injective P ∧
          P.vH ∧ P.boundary ℝ = pieces A ∧ Disjoint (pieces A) Q := by
    by_cases aSm : ∃ v : A, (A.toSimpleGraph.neighborSet v).ncard = 1
    · left
      rw [fq]
      exact A.toSimpleGraph.kdC
        (fun v => (v.val : E)) A.connected_toSimpleGraph
        (fun v => (A.co0 Γ v).le.trans (fwu v.val)) aSm
        (Subtype.val_injective.comp Subtype.val_injective)
        (fun {_ _ _ _} h h' => hinter h h')
    · have htwo (v : A) : (A.toSimpleGraph.neighborSet v).ncard = 2 := by
        have hpv := mo v.val
        have hb := fwu v.val
        have heq := A.co0 Γ v
        have hn : (A.toSimpleGraph.neighborSet v).ncard ≠ 1 :=
          fun h => aSm ⟨v, h⟩
        omega
      obtain ⟨n, P, hPi, hP, hPs⟩ := A.toSimpleGraph.f7p
        (fun v => (v.val : E)) A.connected_toSimpleGraph htwo
        (Subtype.val_injective.comp Subtype.val_injective)
        (fun {_ _ _ _} h h' => hinter h h')
      refine Or.inr ⟨n, P, hPi, hP, hPs, disjoint_iff_inter_eq_empty.mpr ?_⟩
      rw [fq]
      apply eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨v, hv, _⟩
      exact aSm ⟨v, hv⟩
  have htop (A : Γ.ConnectedComponent) : Qg (pieces A) ∧ IsConnected (pieces A) := by
    rcases ayf A with hball | ⟨n, P, hPi, hP, hPs, _⟩
    · exact ⟨hball.isCompact, hball.isConnected⟩
    · obtain ⟨eP⟩ := P.blL hP hPi
      have hc : IsConnected (P.boundary ℝ) := isConnected_iff_connectedSpace.mpr
        (eP.connectedSpace_iff.mpr inferInstance)
      exact ⟨hPs ▸ P.bJ6, hPs ▸ hc⟩
  have hclopen (A : Γ.ConnectedComponent) :
      IsClopen ((Subtype.val : G.space → E) ⁻¹' pieces A) := by
    have hc : IsClosed ((Subtype.val : G.space → E) ⁻¹' pieces A) :=
      (htop A).1.isClosed.preimage continuous_subtype_val
    have hcompl : ((Subtype.val : G.space → E) ⁻¹' pieces A)ᶜ =
        ⋃ B : {B : Γ.ConnectedComponent // B ≠ A},
          (Subtype.val : G.space → E) ⁻¹' pieces B.val := by
      ext x
      constructor
      · intro hx
        obtain ⟨B, hxB⟩ := mem_iUnion.mp (hcover.subset x.property)
        exact mem_iUnion.mpr ⟨⟨B, fun h => hx (h ▸ hxB)⟩, hxB⟩
      · rintro hx hxA
        obtain ⟨B, hxB⟩ := mem_iUnion.mp hx
        exact B.property (aap hxB hxA)
    refine ⟨hc, isClosed_compl_iff.mp ?_⟩
    rw [hcompl]
    exact isClosed_iUnion_of_finite fun B =>
      (htop B.val).1.isClosed.preimage continuous_subtype_val
  let U (A : Γ.ConnectedComponent) : Set G.space :=
    (Subtype.val : G.space → E) ⁻¹' pieces A
  have mxi : ⋃ A, U A = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    change ∃ A, (x : E) ∈ pieces A
    exact mem_iUnion.mp (hcover.subset x.property)
  have acq1 (A : Γ.ConnectedComponent) : IsConnected (U A) := by
    let : ConnectedSpace (pieces A) := isConnected_iff_connectedSpace.mp (htop A).2
    let j : pieces A → G.space := fun x => ⟨x, hsub A x.property⟩
    have hj : Qf j := continuous_subtype_val.subtype_mk _
    have hr : range j = U A := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact y.property
      · intro hx
        exact ⟨⟨x, hx⟩, rfl⟩
    exact hr ▸ isConnected_range hj
  obtain ⟨c, hc⟩ := q72 U
    (fun A => (hclopen A).1) (fun _ _ h => (hdisj h).preimage _) mxi acq1
  have aKZ := fvD pieces
    (fun A => (htop A).1.isClosed) hdisj hcover.symm (fun A => (htop A).2) Q
  exact ⟨pieces, inferInstance, fun _ => rfl, hcover, hdisj,
    fun A => ⟨(htop A).1, (htop A).2, hclopen A⟩, ayf, ⟨c, hc⟩, aKZ⟩
end PoincareMT.aY.dO
end
section
open Set
namespace Geometry
theorem e5.acq0
    {E F V X ι : Type*} [Qb E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qb F] [Qd ℝ F]
    [FiniteDimensional ℝ F] [Qb V] [Qd ℝ V]
    [FiniteDimensional ℝ V] [Qe X]
    {e : ι → Qa X V}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V)
    (K : SimplicialComplex ℝ E) (L : SimplicialComplex ℝ F)
    (hK : K.faces.Finite) (hL : L.faces.Finite)
    {f : E → X} {g : F → X}
    (hf : e5 e f K.space) (hg : e5 e g L.space)
    (x : K.space) (y : L.space) (hxy : f x = g y) :
    ∃ (P : SimplicialComplex ℝ (E × F)) (W : Set (K.space × L.space)),
      P.faces.Finite ∧ IsOpen W ∧ (x, y) ∈ W ∧
      P.space ⊆ {z | z.1 ∈ K.space ∧ z.2 ∈ L.space ∧ f z.1 = g z.2} ∧
      ∀ z ∈ W, f z.1 = g z.2 → ((z.1 : E), (z.2 : F)) ∈ P.space := by
  obtain ⟨i, N, V₀, _, _, _, hxV, hVN, hNi, _⟩ := hf.coordinates x
  have hxi : f x ∈ (e i).source := hNi (hVN (mem_image_of_mem Subtype.val hxV))
  have hyi : g y ∈ (e i).source := hxy ▸ hxi
  let O₀ : Set K.space := (fun z => f z) ⁻¹' (e i).source
  let O₁ : Set L.space := (fun z => g z) ⁻¹' (e i).source
  have hO₀ : IsOpen O₀ := (e i).open_source.preimage hf.continuousOn.domRestrict
  have hO₁ : IsOpen O₁ := (e i).open_source.preimage hg.continuousOn.domRestrict
  obtain ⟨A, W₀, hA, hAK, hW₀, hxW, hWA, hAO⟩ :=
    K.a7f hK x hO₀ hxi
  obtain ⟨B, W₁, hB, hBL, hW₁, hyW, hWB, hBO⟩ :=
    L.a7f hL y hO₁ hyi
  have bo3 {z : E} (hz : z ∈ A.space) : f z ∈ (e i).source :=
    hAO (show (⟨z, hAK hz⟩ : K.space) ∈ Subtype.val ⁻¹' A.space from hz)
  have bBJ {z : F} (hz : z ∈ B.space) : g z ∈ (e i).source :=
    hBO (show (⟨z, hBL hz⟩ : L.space) ∈ Subtype.val ⁻¹' B.space from hz)
  have hfA := (hf.restrict_finite A hA hAK).c4F
    A hA (e i) (fun k => he k i) (fun _ hz => bo3 hz)
  have hgB := (hg.restrict_finite B hB hBL).c4F
    B hB (e i) (fun k => he k i) (fun _ hz => bBJ hz)
  obtain ⟨P, hP, hPs⟩ := hfA.q09 hgB
  refine ⟨P, W₀ ×ˢ W₁, hP, hW₀.prod hW₁, ⟨hxW, hyW⟩, ?_, ?_⟩
  · intro z hz
    rw [hPs] at hz
    exact ⟨hAK hz.1, hBL hz.2.1,
      (e i).injOn (bo3 hz.1) (bBJ hz.2.1) hz.2.2⟩
  · intro z hz heq
    rw [hPs]
    exact ⟨hWA (mem_image_of_mem Subtype.val hz.1),
      hWB (mem_image_of_mem Subtype.val hz.2), congrArg (e i) heq⟩
end Geometry
end
section
open Set Geometry
namespace PoincareMT.aY.ash
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
theorem acBJ
    {E : Type*} [Qb E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {M W Z L R : Set E} {p₀ p₁ q₀ q₁ : E}
    (hM : c8 (ℝ × ℝ) M ((W ∪ Z) ∪ (L ∪ R)))
    (e₀ : I ≃ₜ W) (e₁ : I ≃ₜ Z) (d₀ : I ≃ₜ L) (d₁ : I ≃ₜ R)
    (he₀ : e₀.f8) (he₁ : e₁.f8)
    (hd₀ : d₀.f8) (hd₁ : d₁.f8)
    (f7C : (e₀ 0 : E) = p₀) (f7D : (e₀ 1 : E) = p₁)
    (f7E : (e₁ 0 : E) = q₀) (f7F : (e₁ 1 : E) = q₁)
    (ezT : (d₀ 0 : E) = p₀) (fud : (d₀ 1 : E) = q₀)
    (eeT : (d₁ 0 : E) = p₁) (fue : (d₁ 1 : E) = q₁)
    (hWZ : Disjoint W Z) (hLR : Disjoint L R)
    (hWL : W ∩ L = {p₀}) (hWR : W ∩ R = {p₁})
    (hZL : Z ∩ L = {q₀}) (hZR : Z ∩ R = {q₁}) :
    ∃ C : Square ≃ₜ M, C.f8 ∧
      (∀ t : I, (C ⟨(t, 0), t.property, by norm_num⟩ : E) = e₀ t) ∧
      (∀ t : I, (C ⟨(t, 1), t.property, by norm_num⟩ : E) = e₁ t) ∧
      (∀ t : I, (C ⟨(0, t), by norm_num, t.property⟩ : E) = d₀ t) ∧
      (∀ t : I, (C ⟨(1, t), by norm_num, t.property⟩ : E) = d₁ t) := by
  classical
  let A : E → ℝ := fun x ↦ if x ∈ W then 0 else if x ∈ Z then 1 else
    if hx : x ∈ L then (d₀.symm ⟨x, hx⟩ : ℝ) else
    if hx : x ∈ R then (d₁.symm ⟨x, hx⟩ : ℝ) else 0
  have hA₀ (x : I) : A (e₀ x) = 0 := by simp only [A, (e₀ x).property, if_true]
  have hA₁ (x : I) : A (e₁ x) = 1 := by
    have hn : (e₁ x : E) ∉ W := fun h ↦ disjoint_left.mp hWZ h (e₁ x).property
    simp only [A, hn, if_false, (e₁ x).property, if_true]
  have hAl (x : I) : A (d₀ x) = (x : ℝ) := by
    by_cases hw : (d₀ x : E) ∈ W
    · have he : d₀ x = d₀ 0 := Subtype.ext ((hWL.subset ⟨hw, (d₀ x).property⟩).trans ezT.symm)
      have hx : x = 0 := d₀.injective he
      simp only [A, hw, if_true]
      exact (congrArg Subtype.val hx).symm
    · by_cases hz : (d₀ x : E) ∈ Z
      · have he : d₀ x = d₀ 1 := Subtype.ext ((hZL.subset ⟨hz, (d₀ x).property⟩).trans fud.symm)
        have hx : x = 1 := d₀.injective he
        simp only [A, hw, if_false, hz, if_true]
        exact (congrArg Subtype.val hx).symm
      · simp only [A, hw, hz, if_false, (d₀ x).property, dite_true,
          d₀.symm_apply_apply]
  have hAr (x : I) : A (d₁ x) = (x : ℝ) := by
    by_cases hw : (d₁ x : E) ∈ W
    · have he : d₁ x = d₁ 0 := Subtype.ext ((hWR.subset ⟨hw, (d₁ x).property⟩).trans eeT.symm)
      have hx : x = 0 := d₁.injective he
      simp only [A, hw, if_true]
      exact (congrArg Subtype.val hx).symm
    · by_cases hz : (d₁ x : E) ∈ Z
      · have he : d₁ x = d₁ 1 := Subtype.ext ((hZR.subset ⟨hz, (d₁ x).property⟩).trans fue.symm)
        have hx : x = 1 := d₁.injective he
        simp only [A, hw, if_false, hz, if_true]
        exact (congrArg Subtype.val hx).symm
      · have hn : (d₁ x : E) ∉ L := fun h ↦ disjoint_left.mp hLR h (d₁ x).property
        simp only [A, hw, hz, if_false, hn, dite_false, (d₁ x).property,
          dite_true, d₁.symm_apply_apply]
  obtain ⟨H, hH, _, hHW, hHZ, hHL, hHR⟩ :=
    Homeomorph.iPC zero_lt_one
      e₀ e₁ d₀ d₁ he₀ he₁ hd₀ hd₁ A hA₀ hA₁ hAl hAr hLR
      (f7C.trans ezT.symm) (f7D.trans eeT.symm)
      (f7E.trans fud.symm) (f7F.trans fue.symm)
  let B : Set (ℝ × ℝ) := ((I ×ˢ {0}) ∪ (I ×ˢ {1})) ∪ (({0} ×ˢ I) ∪ ({1} ×ˢ I))
  have bPh : c8 (ℝ × ℝ) Square B := by
    have h := (aa2 zero_lt_one).prod (aa2 zero_lt_one)
    convert h using 1
    ext x
    simp only [B, mem_union, mem_prod, mem_insert_iff, mem_singleton_iff]
    tauto
  obtain ⟨C, hC, hCH, _⟩ := bPh.exists_extension hM H hH
  refine ⟨C, hC, ?_, ?_, ?_, ?_⟩
  · intro t
    exact (congrArg Subtype.val (hCH ⟨(t, 0), Or.inl (Or.inl ⟨t.property, rfl⟩)⟩)).trans (hHW t)
  · intro t
    exact (congrArg Subtype.val (hCH ⟨(t, 1), Or.inl (Or.inr ⟨t.property, rfl⟩)⟩)).trans (hHZ t)
  · intro t
    exact (congrArg Subtype.val (hCH ⟨(0, t), Or.inr (Or.inl ⟨rfl, t.property⟩)⟩)).trans (hHL t)
  · intro t
    exact (congrArg Subtype.val (hCH ⟨(1, t), Or.inr (Or.inr ⟨rfl, t.property⟩)⟩)).trans (hHR t)
theorem acBK
    {E : Type*} [Qb E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {M W Z L R : Set E} {p₀ p₁ q₀ q₁ : E}
    (hM : c8 (ℝ × ℝ) M ((W ∪ Z) ∪ (L ∪ R)))
    (hW : c8 ℝ W {p₀, p₁})
    (hL : c8 ℝ L {p₀, q₀})
    (hp : p₀ ≠ p₁) (h₀ : p₀ ≠ q₀)
    (i26 : W ≃ₜ Z) (i27 : L ≃ₜ R)
    (hpW : i26.f8) (hpL : i27.f8)
    (hW0 : (i26 ⟨p₀, hW.1 (by simp)⟩ : E) = q₀)
    (hW1 : (i26 ⟨p₁, hW.1 (by simp)⟩ : E) = q₁)
    (hL0 : (i27 ⟨p₀, hL.1 (by simp)⟩ : E) = p₁)
    (hL1 : (i27 ⟨q₀, hL.1 (by simp)⟩ : E) = q₁)
    (hWZ : Disjoint W Z) (hLR : Disjoint L R)
    (hWL : W ∩ L = {p₀}) (hWR : W ∩ R = {p₁})
    (hZL : Z ∩ L = {q₀}) (hZR : Z ∩ R = {q₁}) :
    ∃ (C : Square ≃ₜ M) (e : I ≃ₜ W) (d : I ≃ₜ L),
      C.f8 ∧ e.f8 ∧ d.f8 ∧
      (∀ t : I, (C ⟨(t, 0), t.property, by norm_num⟩ : E) = e t) ∧
      (∀ t : I, (C ⟨(t, 1), t.property, by norm_num⟩ : E) = i26 (e t)) ∧
      (∀ t : I, (C ⟨(0, t), by norm_num, t.property⟩ : E) = d t) ∧
      (∀ t : I, (C ⟨(1, t), by norm_num, t.property⟩ : E) = i27 (d t)) := by
  obtain ⟨e, he, he0, he1⟩ := hW.aDH hp
  obtain ⟨d, hd, hd0, hd1⟩ := hL.aDH h₀
  have dbo : e 0 = ⟨p₀, hW.1 (by simp)⟩ := Subtype.ext he0
  have eXU : e 1 = ⟨p₁, hW.1 (by simp)⟩ := Subtype.ext he1
  have cGw : d 0 = ⟨p₀, hL.1 (by simp)⟩ := Subtype.ext hd0
  have hd1' : d 1 = ⟨q₀, hL.1 (by simp)⟩ := Subtype.ext hd1
  obtain ⟨C, hC, hw, hz, hl, hr⟩ := acBJ hM
    e (e.trans i26) d (d.trans i27) he (he.trans hpW) hd (hd.trans hpL)
    he0 he1 (by simpa only [Homeomorph.trans_apply, dbo] using hW0)
    (by simpa only [Homeomorph.trans_apply, eXU] using hW1) hd0 hd1
    (by simpa only [Homeomorph.trans_apply, cGw] using hL0)
    (by simpa only [Homeomorph.trans_apply, hd1'] using hL1)
    hWZ hLR hWL hWR hZL hZR
  exact ⟨C, e, d, hC, he, hd, hw, hz, hl, hr⟩
end PoincareMT.aY.ash
end
section
open Set
namespace PoincareMT.aY
variable {E X : Type*} [Qe E] [Zero E]
  [Qe X] [T2Space X]
theorem rnO
    {R : Set X} (hR : IsClosed R) {B : Set E} (hB : Qg B)
    (HB : B ≃ₜ frontier R) (c : E × ℝ → X)
    (hc : Qh c (B ×ˢ Icc (-1 : ℝ) 1))
    (hi : Topology.IsEmbedding
      (fun z : (B ×ˢ Icc (-1 : ℝ) 1 : Set (E × ℝ)) => c z))
    (hbase : ∀ x : B, c ((x : E), 0) = HB x)
    (hmarks : ∀ z : (B ×ˢ Icc (-1 : ℝ) 1 : Set (E × ℝ)),
      (c z ∈ frontier R ↔ (z : E × ℝ).2 = 0) ∧
      (c z ∈ R ↔ 0 ≤ (z : E × ℝ).2) ∧
      (c z ∈ (interior R)ᶜ ↔ (z : E × ℝ).2 ≤ 0))
    {delta : ℝ} (hdelta : 0 < delta) (b9Q : delta ≤ 1)
    (hopen : ∀ eps : ℝ, 0 < eps → eps ≤ delta →
      IsOpen (c '' (B ×ˢ Ioo (-eps) eps))) :
    Nonempty (dvf R) := by
  let r := delta / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have oT : 2 * r < delta := by dsimp [r]; linarith
  have hsub : B ×ˢ Icc (-delta) delta ⊆ B ×ˢ Icc (-1 : ℝ) 1 := by
    rintro z ⟨hz, ht⟩
    exact ⟨hz, (neg_le_neg b9Q).trans ht.1, ht.2.trans b9Q⟩
  obtain ⟨D, hzero, hvalue, nT, afA5, rP, hinner⟩ :=
    aH4.rtS hB hr oT c (hc.mono hsub)
      (hi.comp (Topology.IsEmbedding.inclusion hsub)) (hopen delta hdelta le_rfl)
  let W := c '' (B ×ˢ Ioo (-r) r)
  have hWo : IsOpen W := hopen r hr (by linarith)
  have hBW : frontier R ⊆ W := by
    intro x hx
    let z := HB.symm ⟨x, hx⟩
    refine ⟨((z : E), 0), ⟨z.property, by constructor <;> linarith⟩, ?_⟩
    exact (hbase z).trans (congrArg Subtype.val (HB.apply_symm_apply ⟨x, hx⟩))
  have aJ4 : R ⊆ interior R ∪ W := by
    intro x hx
    by_cases hi : x ∈ interior R
    · exact Or.inl hi
    · exact Or.inr (hBW ⟨hR.closure_eq.symm ▸ hx, hi⟩)
  have bfc : (interior R)ᶜ ⊆ Rᶜ ∪ W := by
    intro x hx
    by_cases hxR : x ∈ R
    · exact Or.inr (hBW ⟨hR.closure_eq.symm ▸ hxR, hx⟩)
    · exact Or.inl hxR
  have hpos : interior R ∪ W = R ∪ W := by
    apply Subset.antisymm
    · exact union_subset_union interior_subset subset_rfl
    · exact union_subset aJ4 subset_union_right
  have hneg : Rᶜ ∪ W = (interior R)ᶜ ∪ W := by
    apply Subset.antisymm
    · exact union_subset_union (compl_subset_compl.mpr interior_subset) subset_rfl
    · exact union_subset bfc subset_union_right
  have acgG (t : unitInterval) : MapsTo (fun x => D (t, x)) W W := by
    rintro y ⟨z, hz, rfl⟩
    have kq7 : z ∈ B ×ˢ Icc (-delta) delta :=
      ⟨hz.1, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
    change D (t, c z) ∈ W
    rw [hvalue t z kq7]
    refine ⟨(z.1, aH4.move r t z.2), ⟨hz.1, ?_⟩, rfl⟩
    exact abs_lt.mp ((aH4.rtY hr.le t.property z.2).trans_lt
      (abs_lt.mpr hz.2))
  have rwc (T : Set X)
      (hsign : ∀ (t : unitInterval) z, z ∈ B ×ˢ Icc (-1 : ℝ) 1 →
        c z ∈ T → c (z.1, aH4.move r t z.2) ∈ T)
      (t : unitInterval) : MapsTo (fun x => D (t, x)) T T := by
    intro y hy
    by_cases hyc : y ∈ c '' (B ×ˢ Ioo (-(2 * r)) (2 * r))
    · obtain ⟨z, hz, rfl⟩ := hyc
      have kq7 : z ∈ B ×ˢ Icc (-delta) delta :=
        ⟨hz.1, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
      change D (t, c z) ∈ T
      rw [hvalue t z kq7]
      exact hsign t z (hsub kq7) hy
    · simpa only [nT t y hyc] using hy
  have mo (t : unitInterval) : MapsTo (fun x => D (t, x)) R R := by
    apply rwc R
    intro s z hz hzR
    have hm := aH4.gYr hr.le s.property hz.2
    apply ((hmarks ⟨(z.1, aH4.move r s z.2), hz.1, hm⟩).2.1).mpr
    exact (aH4.kqs hr.le s.property
      (((hmarks ⟨z, hz⟩).2.1).mp hzR)).1
  have abH (t : unitInterval) :
      MapsTo (fun x => D (t, x)) (interior R)ᶜ (interior R)ᶜ := by
    apply rwc (interior R)ᶜ
    intro s z hz hzR
    have hm := aH4.gYr hr.le s.property hz.2
    apply ((hmarks ⟨(z.1, aH4.move r s z.2), hz.1, hm⟩).2.2).mpr
    exact (aH4.kqt hr.le s.property
      (((hmarks ⟨z, hz⟩).2.2).mp hzR)).1
  refine ⟨{
    overlap := W
    positive := interior R ∪ W
    negative := Rᶜ ∪ W
    gYP := hWo
    dZI := isOpen_interior.union hWo
    eDS := hR.isOpen_compl.union hWo
    efB := hpos
    eAW := hneg
    inter_eq := ?_
    cover := ?_
    frontier_subset := hBW
    motion := D
    gXV := hzero
    iZ4 := acgG
    gc3 := mo
    kpx := abH
    gc4 := ?_ }⟩
  · ext x
    constructor
    · rintro ⟨hi | hW, hc | hW'⟩
      · exact False.elim (hc (interior_subset hi))
      · exact hW'
      · exact hW
      · exact hW
    · intro hx
      exact ⟨Or.inr hx, Or.inr hx⟩
  · apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ R
    · exact Or.inl (aJ4 hx)
    · exact Or.inr (Or.inl hx)
  · rintro y ⟨z, hz, rfl⟩
    change D (1, c z) ∈ frontier R
    rw [hinner z ⟨hz.1, hz.2.1.le, hz.2.2.le⟩]
    exact (hbase ⟨z.1, hz.1⟩) ▸ (HB ⟨z.1, hz.1⟩).property
end PoincareMT.aY
end
section
open Set Geometry Topology unitInterval
namespace PoincareMT.aY.br8
variable {E : Type*} [Qb E] [Qd ℝ E]
  [FiniteDimensional ℝ E]
noncomputable def gYJ (A : Set E) {eps : ℝ} (oQ : 0 < eps) :
    (A ×ˢ Icc (0 : ℝ) eps) ≃ₜ (Icc (0 : ℝ) 1 ×ˢ A) where
  toFun z := ⟨((z : E × ℝ).2 / eps, (z : E × ℝ).1),
    ⟨⟨div_nonneg z.property.2.1 oQ.le, (div_le_one oQ).mpr z.property.2.2⟩,
      z.property.1⟩⟩
  invFun z := ⟨((z : ℝ × E).2, eps * (z : ℝ × E).1),
    ⟨z.property.2, ⟨mul_nonneg oQ.le z.property.1.1,
      (mul_le_mul_of_nonneg_left z.property.1.2 oQ.le).trans_eq (mul_one eps)⟩⟩⟩
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change eps * ((z : E × ℝ).2 / eps) = (z : E × ℝ).2
      field_simp
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · change eps * (z : ℝ × E).1 / eps = (z : ℝ × E).1
      field_simp
    · rfl
  continuous_toFun := (((continuous_snd.comp continuous_subtype_val).div_const eps).prodMk
    (continuous_fst.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := ((continuous_snd.comp continuous_subtype_val).prodMk
    (continuous_const.mul (continuous_fst.comp continuous_subtype_val))).subtype_mk _
theorem aceo
    {A : Set E} {eps : ℝ} (oQ : 0 < eps)
    {track : (ℝ × E) → E}
    (bnK : fF track (Icc (0 : ℝ) 1 ×ˢ A)) :
    (gYJ A oQ).f8 := by
  obtain ⟨J, hJ, hJs, _⟩ := bnK
  let L : (ℝ × E) →L[ℝ] (E × ℝ) :=
    (ContinuousLinearMap.snd ℝ ℝ E).prod
      (eps • ContinuousLinearMap.fst ℝ ℝ E)
  have hInv : (gYJ A oQ).symm.f8 :=
    ⟨L, ⟨J, hJ, hJs, J.wY L.toContinuousAffineMap⟩,
      fun _ => rfl⟩
  exact hInv.symm
noncomputable def cM4 {A : Set E} {eps : ℝ} (oQ : 0 < eps)
    (H : I → A ≃ₜ A)
    (hc : Qf (fun z : I × A => H z.1 z.2))
    (hci : Qf (fun z : I × A => (H z.1).symm z.2)) (t : I) :
    (A ×ˢ Icc (0 : ℝ) eps) ≃ₜ (A ×ˢ Icc (0 : ℝ) eps) :=
  (gYJ A oQ).trans
    ((rvi H hc hci t).trans
      (gYJ A oQ).symm)
theorem rvd
    {A : Set E} {eps : ℝ} (oQ : 0 < eps)
    (H : I → A ≃ₜ A)
    (hc : Qf (fun z : I × A => H z.1 z.2))
    (hci : Qf (fun z : I × A => (H z.1).symm z.2))
    (track : (ℝ × E) → E)
    (bnK : fF track (Icc (0 : ℝ) 1 ×ˢ A))
    (hvalue : ∀ t : I, ∀ x : A, track ((t : ℝ), x) = (H t x : E)) (t : I) :
    (cM4 oQ H hc hci t).f8 := by
  have hN := aceo oQ bnK
  exact hN.trans ((acd7 H hc hci track bnK hvalue t).trans
    hN.symm)
omit [Qd ℝ E] [FiniteDimensional ℝ E] in
theorem ncB
    {A : Set E} {eps : ℝ} (oQ : 0 < eps)
    (H : I → A ≃ₜ A)
    (hc : Qf (fun z : I × A => H z.1 z.2))
    (hci : Qf (fun z : I × A => (H z.1).symm z.2))
    (t : I) (x : A) (r : ℝ) (hr : r ∈ Icc 0 eps) :
    (cM4 oQ H hc hci t ⟨(x, r), x.property, hr⟩ : E × ℝ) =
      ((H (cutoff t ⟨r / eps, div_nonneg hr.1 oQ.le,
        (div_le_one oQ).mpr hr.2⟩) x : E), r) := by
  apply Prod.ext
  · rfl
  · change eps * (r / eps) = r
    field_simp
omit [Qd ℝ E] [FiniteDimensional ℝ E] in
theorem rvk
    {A : Set E} {eps : ℝ} (oQ : 0 < eps)
    (H : I → A ≃ₜ A)
    (hc : Qf (fun z : I × A => H z.1 z.2))
    (hci : Qf (fun z : I × A => (H z.1).symm z.2)) (t : I) (x : A) :
    cM4 oQ H hc hci t ⟨(x, 0), x.property, le_rfl, oQ.le⟩ =
      ⟨(H t x, 0), (H t x).property, le_rfl, oQ.le⟩ := by
  apply Subtype.ext
  rw [ncB oQ H hc hci t x 0 ⟨le_rfl, oQ.le⟩]
  have hz : (⟨0 / eps, div_nonneg le_rfl oQ.le,
      (div_le_one oQ).mpr oQ.le⟩ : I) = 0 := Subtype.ext (zero_div eps)
  rw [hz, rvl]
omit [Qd ℝ E] [FiniteDimensional ℝ E] in
theorem rvm
    {A : Set E} {eps : ℝ} (oQ : 0 < eps)
    (H : I → A ≃ₜ A)
    (hc : Qf (fun z : I × A => H z.1 z.2))
    (hci : Qf (fun z : I × A => (H z.1).symm z.2))
    (hzero : ∀ x, H 0 x = x) (t : I) (x : A) :
    cM4 oQ H hc hci t ⟨(x, eps), x.property, oQ.le, le_rfl⟩ =
      ⟨(x, eps), x.property, oQ.le, le_rfl⟩ := by
  apply Subtype.ext
  rw [ncB oQ H hc hci t x eps ⟨oQ.le, le_rfl⟩]
  have hz : (⟨eps / eps, div_nonneg oQ.le oQ.le,
      (div_le_one oQ).mpr le_rfl⟩ : I) = 1 := Subtype.ext (div_self oQ.ne')
  rw [hz, acep, hzero]
omit [Qd ℝ E] [FiniteDimensional ℝ E] in
theorem aceq
    {A : Set E} {eps : ℝ} (oQ : 0 < eps)
    (H : I → A ≃ₜ A)
    (hc : Qf (fun z : I × A => H z.1 z.2))
    (hci : Qf (fun z : I × A => (H z.1).symm z.2))
    (hzero : ∀ x, H 0 x = x) :
    cM4 oQ H hc hci 0 = Homeomorph.refl _ := by
  apply Homeomorph.ext
  intro z
  apply Subtype.ext
  rw [ncB oQ H hc hci 0
    ⟨(z : E × ℝ).1, z.property.1⟩ (z : E × ℝ).2 z.property.2,
    ph3, hzero]
  rfl
omit [Qd ℝ E] [FiniteDimensional ℝ E] in
theorem acer
    {A : Set E} {eps : ℝ} (oQ : 0 < eps)
    (H : I → A ≃ₜ A)
    (hc : Qf (fun z : I × A => H z.1 z.2))
    (hci : Qf (fun z : I × A => (H z.1).symm z.2)) :
    Qf (fun z : I × (A ×ˢ Icc (0 : ℝ) eps) =>
      cM4 oQ H hc hci z.1 z.2) := by
  let N := gYJ A oQ
  let P := Homeomorph.Set.prod (Icc (0 : ℝ) 1) A
  exact N.symm.continuous.comp (P.symm.continuous.comp
    ((aces H hc hci).comp
      (continuous_fst.prodMk (P.continuous.comp (N.continuous.comp continuous_snd)))))
omit [Qd ℝ E] [FiniteDimensional ℝ E] in
theorem acet
    {A : Set E} {eps : ℝ} (oQ : 0 < eps)
    (H : I → A ≃ₜ A)
    (hc : Qf (fun z : I × A => H z.1 z.2))
    (hci : Qf (fun z : I × A => (H z.1).symm z.2)) :
    Qf (fun z : I × (A ×ˢ Icc (0 : ℝ) eps) =>
      (cM4 oQ H hc hci z.1).symm z.2) := by
  let N := gYJ A oQ
  let P := Homeomorph.Set.prod (Icc (0 : ℝ) 1) A
  exact N.symm.continuous.comp (P.symm.continuous.comp
    ((aceu H hc hci).comp
      (continuous_fst.prodMk (P.continuous.comp (N.continuous.comp continuous_snd)))))
end PoincareMT.aY.br8
end
section
open Set Geometry
namespace Homeomorph
variable {E : Type*} [Qb E] [Qd ℝ E]
  [FiniteDimensional ℝ E]
theorem f8.ruP
    {C : Set E} {e : C ≃ₜ C} (he : e.f8)
    (hfix : ∀ x : C, (x : E) ∈ frontier C → e x = x)
    {ι : Type*} [Finite ι] (L : ι → E →ₗ[ℝ] ℝ) (hL : ∀ i, L i ≠ 0)
    (hrep : C = {x | ∀ i, L i x ≤ 1}) :
    ∃ (H : unitInterval → C ≃ₜ C) (F Fi : (ℝ × E) → E),
      H 0 = Homeomorph.refl C ∧ H 1 = e ∧
      (∀ t : unitInterval, ∀ x : C, (x : E) ∈ frontier C → H t x = x) ∧
      fF F (Icc (0 : ℝ) 1 ×ˢ C) ∧
      fF Fi (Icc (0 : ℝ) 1 ×ˢ C) ∧
      (∀ t : unitInterval, ∀ x : C, F (t, x) = (H t x : E)) ∧
      (∀ t : unitInterval, ∀ x : C, Fi (t, x) = ((H t).symm x : E)) := by
  classical
  have hcompact : Qg C := by obtain ⟨f, hf, _⟩ := he; exact hf.isCompact
  have hC := hcompact.isClosed
  let g := e.aY7 hC hfix
  have ab8 : StarConvex ℝ (0 : E) C := by
    intro y hy a b ha hb hab
    rw [hrep] at hy ⊢
    intro i
    simp only [smul_zero, zero_add, map_smul, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (hy i) hb).trans (by nlinarith)
  have nT (t : unitInterval) (x : E) (hx : x ∉ C) :
      g.buC (t : ℝ) x = x :=
    g.ruQ ab8
      (fun _ h => e.b7E hC hfix h) t.property hx
  have hmem (t : unitInterval) (x : E) :
      x ∈ C ↔ g.buC (t : ℝ) x ∈ C := by
    constructor
    · intro hx
      by_contra hout
      have h := nT t _ hout
      have heq := (g.buC (t : ℝ)).injective h
      exact hout (heq.symm ▸ hx)
    · intro hx
      by_contra hout
      rw [nT t x hout] at hx
      exact hout hx
  let H : unitInterval → C ≃ₜ C := fun t =>
    (g.buC (t : ℝ)).sets (Set.ext (hmem t))
  have anh (t : unitInterval) (x : C) :
      (H t x : E) = g.buC (t : ℝ) x := rfl
  have afAU (t : unitInterval) (x : C) :
      ((H t).symm x : E) = (g.buC (t : ℝ)).symm x := rfl
  have hPL := he.acdg hC hfix L hL hrep
  refine ⟨H, (fun p => g.buC p.1 p.2),
    (fun p => (g.buC p.1).symm p.2), ?_, ?_, ?_, hPL.1, hPL.2,
    fun _ _ => rfl, fun _ _ => rfl⟩
  · ext x
    rw [anh]
    simp
  · ext x
    rw [anh]
    change g.buC 1 x = (e x : E)
    simpa only [acdh] using
      e.bBo hC hfix x.property
  · intro t x hx
    apply Subtype.ext
    exact g.ruR ab8
      (fun _ h => e.b7E hC hfix h) t.property (Or.inr hx)
end Homeomorph
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qd ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem i1u (K : SimplicialComplex ℝ E) (s : K.faces) :
    (K.bD0 {s}).space = convexHull ℝ (s.val : Set E) := by
  classical
  simp [bD0, gXB]
theorem ruj
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hL : L.faces.Finite)
    (hdim : ∀ s ∈ K.faces, s.card ≤ 3) (oD : K.space = L.space)
    (alI : ∀ s ∈ K.faces, ∃ D : SimplicialComplex ℝ E,
      D ≤ L ∧ D.space = convexHull ℝ (s : Set E)) :
    K.aiu = L.aiu := by
  classical
  let : Fintype K.faces := hK.fintype
  let C (s : K.faces) := K.bD0 {s}
  choose D hDL hDs using fun s : K.faces => alI s.val s.property
  have hCs (s : K.faces) : (C s).space = convexHull ℝ (s.val : Set E) :=
    K.i1u s
  have hCD (s : K.faces) : (C s).space = (D s).space := (hCs s).trans (hDs s).symm
  have hcover : K.space = ⋃ s : K.faces, (C s).space := by
    ext x
    simp only [mem_space_iff, mem_iUnion, hCs]
    exact ⟨fun ⟨s, hs, hx⟩ => ⟨⟨s, hs⟩, hx⟩, fun ⟨s, hx⟩ => ⟨s.val, s.property, hx⟩⟩
  have btb : K.space = ⋃ s ∈ (Finset.univ : Finset K.faces), (C s).space := by
    simpa using hcover
  have cft : L.space = ⋃ s ∈ (Finset.univ : Finset K.faces), (D s).space := by
    rw [← oD, btb]
    simp only [hCD]
  let P (s : K.faces) := affineSpan ℝ (s.val : Set E)
  have hP (s : K.faces) : Module.finrank ℝ (P s).direction ≤ 2 := by
    let : Nonempty s.val := (K.nonempty_of_mem_faces s.property).to_subtype
    have h := finrank_vectorSpan_range_add_one_le ℝ ((↑) : s.val → E)
    have hrange : range ((↑) : s.val → E) = (s.val : Set E) := by ext; simp
    rw [hrange, Fintype.card_coe] at h
    change Module.finrank ℝ (affineSpan ℝ (s.val : Set E)).direction ≤ 2
    rw [direction_affineSpan]
    have hc := hdim s.val s.property
    omega
  exact acbL K L hK hL C D
    (fun s => K.dJE {s}) hDL hCD
    (fun s => hCs s ▸ convex_convexHull ℝ _) P
    (fun s => by rw [hCs]; exact convexHull_subset_affineSpan _) hP Finset.univ
    (K.kmH C (fun s => K.dJE {s}) _ btb)
    (L.kmH D hDL _ cft)
theorem gS9
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hL : L.faces.Finite)
    (e1U : ∀ s ∈ K.faces, s.card ≤ 3) (dw5 : ∀ s ∈ L.faces, s.card ≤ 3)
    (oD : K.space = L.space) : K.aiu = L.aiu := by
  classical
  let : Finite K.faces := hK.to_subtype
  let : Finite L.faces := hL.to_subtype
  let J : K.faces ⊕ L.faces → SimplicialComplex ℝ E :=
    Sum.elim (fun s => K.bD0 {s}) (fun s => L.bD0 {s})
  have hJ : ∀ i, (J i).faces.Finite := by
    intro i
    cases i with
    | inl s => exact K.egU {s}
    | inr s => exact L.egU {s}
  have hJK : ∀ i, (J i).space ⊆ K.space := by
    intro i
    cases i with
    | inl s =>
      rw [show J (.inl s) = K.bD0 {s} from rfl, K.i1u]
      exact K.convexHull_subset_space s.property
    | inr s =>
      rw [show J (.inr s) = L.bD0 {s} from rfl, L.i1u, oD]
      exact L.convexHull_subset_space s.property
  obtain ⟨R, D, hR, hRK, hD⟩ := K.f6B hK J hJ hJK
  have acbM : K.aiu = R.aiu :=
    K.ruj R hK hR e1U hRK.aaN.symm (by
      intro s hs
      exact ⟨D (.inl ⟨s, hs⟩), (hD _).1,
        (hD _).2.trans (K.i1u ⟨s, hs⟩)⟩)
  have acbN : L.aiu = R.aiu :=
    L.ruj R hL hR dw5
      (oD.symm.trans hRK.aaN.symm) (by
        intro s hs
        exact ⟨D (.inr ⟨s, hs⟩), (hD _).1,
          (hD _).2.trans (L.i1u ⟨s, hs⟩)⟩)
  exact acbM.trans acbN.symm
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY.Smoothing
variable {E : Type*} [Qb E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
theorem abSU (K : SimplicialComplex ℝ E)
    (hK : Qk ℝ ((↑) : K.vertices → E)) (hfinite : K.faces.Finite)
    (hbound : ∀ t ∈ K.faces, t.card ≤ 4)
    (alO : ∀ t ∈ K.faces, t.card = 2 → IsConnected (K.aaQ t).space)
    (b3D : ∀ t ∈ K.faces, t.card = 3 → (K.aaQ t).vertices.ncard = 2)
    {s : Finset E} (hs : s ∈ K.faces) (mo : 2 ≤ s.card) :
    ContractibleSpace (c5T 3 (K.ags s).space) := by
  have hle := hbound s hs
  have hcases : s.card = 2 ∨ s.card = 3 ∨ s.card = 4 := by omega
  rcases hcases with htwo | aGy | aCV
  · have hdim : ∀ t ∈ (K.aaQ s).faces, t.card ≤ 2 := by
      intro t ht
      have h := K.gU0 hbound s ht
      omega
    have abz : ∀ u : (K.aaQ s).vertices,
        (K.aaQ (s ∪ {u.val})).vertices.ncard = 2 := by
      intro u
      apply b3D (s ∪ {u.val}) u.property.2.2
      rw [Finset.card_union_of_disjoint u.property.2.1, Finset.card_singleton, htwo]
    have h := abS9 K hK hfinite hs
      (alO s hs htwo) hdim abz
    rwa [K.bzb hs (n := 1) htwo] at h
  · have hdim : ∀ t ∈ (K.aaQ s).faces, t.card ≤ 1 := by
      intro t ht
      have h := K.gU0 hbound s ht
      omega
    obtain ⟨u, v, huv, ace⟩ := (K.aaQ s).abTt hdim
      (b3D s hs aGy)
    have h := abTo K hK hs huv ace
    rwa [K.bzb hs (n := 2) aGy] at h
  · have ace := K.abTu hbound aCV
    have h := abTr K hK hs ace
    rwa [K.bzb hs (n := 3) aCV] at h
end PoincareMT.aY.Smoothing
end
section
open Set Metric Geometry
namespace PoincareMT.aY
variable (ι κ : Type*) [Fintype ι] [Fintype κ]
  (L : Submodule ℤ (κ → ℝ)) {β : Type*}
local notation "X" => lY ι κ L
local notation "R" => p7 ι κ L
local notation "V3" => (Fin 3 → ℝ)
omit [Fintype κ] in
theorem aex.rjd
    (d : β → Qa X V3) (hd : aex ι κ L d)
    (charts : Set (Qa X V3))
    (he : j3 (fun c : charts => (c : Qa X V3)) R)
    {O : Set X} (hO : IsOpen O)
    (hmem : ∀ j, (d j).restrOpen O hO ∈ charts) :
    aIT (fun c : charts => (c : Qa X V3)) d
      (ContinuousMap.id R) ((Subtype.val : R → X) ⁻¹' O) := by
  classical
  refine ⟨he, hd.domain, hO.preimage continuous_subtype_val, ?_⟩
  intro x hx
  obtain ⟨j, hxj⟩ := hd.domain.cover (x : X)
  let i : charts := ⟨(d j).restrOpen O hO, hmem j⟩
  obtain ⟨a, ha⟩ := hd.cMT j
  have hdomain (z : V3) (hz : z ∈ (d j).target) :
      (d j).symm z ∈ R ↔ (a z).1 ∈ closedBall (0 : ι → ℝ) 1 := by
    rw [ha z hz]
    simp only [p7, mem_prod, mem_univ, and_true]
  let T : Set V3 := (d j).target ∩ (d j).symm ⁻¹' O
  have hT : IsOpen T :=
    (d j).continuousOn_invFun.isOpen_inter_preimage (d j).open_target hO
  have hxT : d j x ∈ T := by
    refine ⟨(d j).map_source hxj, ?_⟩
    change (d j).symm (d j x) ∈ O
    rw [(d j).left_inv hxj]
    exact hx
  obtain ⟨K, hK, hxK, hKT⟩ := SimplicialComplex.a3s
    (isCompact_singleton : Qg ({d j x} : Set V3)) hT
    (singleton_subset_iff.mpr hxT)
  let f : V3 →ᴬ[ℝ] (ι → ℝ) :=
    (ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → ℝ)).toContinuousAffineMap.comp
      a.toContinuousAffineMap
  let A : (ι ⊕ ι) → V3 →ᵃ[ℝ] ℝ := fun k =>
    (bwR k).toAffineMap.comp f.toAffineMap - AffineMap.const ℝ V3 1
  let H : Finset (V3 →ᵃ[ℝ] ℝ) := Finset.univ.image A
  have kF (z : V3) : (∀ b ∈ H, b z ≤ 0) ↔
      (a z).1 ∈ closedBall (0 : ι → ℝ) 1 := by
    rw [gb5]
    simp only [H, Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, A, AffineMap.coe_sub, Pi.sub_apply,
      AffineMap.comp_apply, AffineMap.const_apply, sub_nonpos]
    rfl
  obtain ⟨J, hJ, a1w⟩ := K.bKa hK H
  have hJK : J.space ⊆ K.space := a1w.subset.trans inter_subset_left
  have hJR (z : V3) (hz : z ∈ J.space) : (d j).symm z ∈ R :=
    (hdomain z (hKT (hJK hz)).1).mpr ((kF z).mp (a1w.subset hz).2)
  let V0 : Set R := (Subtype.val : R → X) ⁻¹' ((d j).source ∩ O)
  have hV0 : IsOpen V0 := ((d j).open_source.inter hO).preimage continuous_subtype_val
  let V : Set R := V0 ∩ (fun y : R => d j y) ⁻¹' interior K.space
  have hV : IsOpen V := by
    have hc : Qh (fun y : R => d j y) V0 :=
      (d j).continuousOn.comp continuous_subtype_val.continuousOn (fun _ hy => hy.1)
    exact hc.isOpen_inter_preimage hV0 isOpen_interior
  have hxV : x ∈ V := ⟨⟨hxj, hx⟩, hxK (mem_singleton _)⟩
  have hVJ (y : R) (hy : y ∈ V) : d j y ∈ J.space := by
    apply a1w.symm.subset
    refine ⟨interior_subset hy.2, (kF _).mpr ?_⟩
    apply (hdomain _ ((d j).map_source hy.1.1)).mp
    rw [(d j).left_inv hy.1.1]
    exact y.property
  refine ⟨i, j, J, V, id, hJ, hV, hxV, fun _ hy => hy.1.2,
    fun _ hy => hy.1, ?_, ?_, ?_, ?_, ?_⟩
  · rintro z ⟨y, hy, rfl⟩
    exact hVJ y hy
  · intro z hz
    exact hKT (hJK hz)
  · intro z hz
    exact ⟨⟨(d j).symm z, hJR z hz⟩, (hKT (hJK hz)).2, rfl⟩
  · exact ⟨J, hJ, rfl, J.wY (ContinuousAffineMap.id ℝ V3)⟩
  · intro y hy _
    exact ⟨hy.1, rfl⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {L : Submodule ℤ (κ → ℝ)} [Qj L]
  {α E : Type*} [Qb E] [Qd ℝ E]
  [FiniteDimensional ℝ E]
local notation "V" => ((ι → ℝ) × (κ → ℝ))
local notation "W" => lY ι κ L
theorem aex.a4T
    {d : α → Qa W (Fin 3 → ℝ)}
    (hd : aex ι κ L d)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (f : E → W) (hf : e5 d f K.space)
    (g : E → V) (hg : Qh g K.space)
    (r8 : ∀ x ∈ K.space, ((g x).1, QuotientAddGroup.mk (g x).2) = f x) :
    fF g K.space := by
  let p : V →+ W :=
    (AddMonoidHom.id (ι → ℝ)).prodMap (QuotientAddGroup.mk' L.toAddSubgroup)
  have hq : IsCoveringMap
      (QuotientAddGroup.mk : (κ → ℝ) → ((κ → ℝ) ⧸ L.toAddSubgroup)) :=
    (L.toAddSubgroup.isAddQuotientCoveringMap_of_comm
      DiscreteTopology.isDiscrete).isCoveringMap
  have hp : IsLocalHomeomorph p := hq.id_prod.isLocalHomeomorph
  have hfp : Qf (fun x : K.space => f x) :=
    hf.continuousOn.comp_continuous continuous_subtype_val (fun x => x.property)
  have hgp : Qf (fun x : K.space => g x) :=
    hg.comp_continuous continuous_subtype_val (fun x => x.property)
  apply K.duf hK
  intro x
  obtain ⟨i, J, O, hJ, hJK, hO, xQ, hOJ, hfJ, aae⟩ := hf.coordinates x
  have hxJ : (x : E) ∈ J.space := hOJ (mem_image_of_mem Subtype.val xQ)
  have hfx : f x ∈ (d i).source := hfJ hxJ
  obtain ⟨a0, ha0⟩ := hd.cMT i
  let z0 := d i (f x)
  have hz0 : z0 ∈ (d i).target := (d i).mapsTo hfx
  have hcenter : p (a0 z0) = f x :=
    (ha0 z0 hz0).symm.trans ((d i).left_inv hfx)
  let delta : V := g x - a0 z0
  have hdelta : p delta = 0 := by
    change p (g x - a0 z0) = 0
    rw [map_sub, show p (g x) = f x from r8 x x.property, hcenter, sub_self]
  let a := a0.trans (ContinuousAffineEquiv.constVAdd ℝ V delta)
  have haz : a z0 = g x := by
    change (g x - a0 z0) + a0 z0 = g x
    exact sub_add_cancel _ _
  have ha (z : Fin 3 → ℝ) (hz : z ∈ (d i).target) :
      p (a z) = (d i).symm z := by
    change p (delta + a0 z) = (d i).symm z
    rw [map_add, hdelta, zero_add]
    exact (ha0 z hz).symm
  obtain ⟨U, hU, hxU, hinj⟩ := hp.isLocallyInjective (g x)
  let T : Set W := (d i).source ∩ (d i) ⁻¹' (a ⁻¹' U)
  have hT : IsOpen T := (d i).isOpen_inter_preimage (hU.preimage a.continuous)
  let O' : Set K.space := O ∩ (fun y : K.space => g y) ⁻¹' U ∩
    (fun y : K.space => f y) ⁻¹' T
  have hO' : IsOpen O' := (hO.inter (hU.preimage hgp)).inter (hT.preimage hfp)
  have hxO' : x ∈ O' := by
    refine ⟨⟨xQ, hxU⟩, hfx, ?_⟩
    change a z0 ∈ U
    rwa [haz]
  obtain ⟨N, O'', hN, hNK, m7p, abSI, hON, hNO⟩ :=
    K.a7f hK x hO' hxO'
  have hyO (y : E) (hy : y ∈ N.space) : (⟨y, hNK hy⟩ : K.space) ∈ O' := hNO hy
  have hNJ : N.space ⊆ J.space := by
    intro y hy
    exact hOJ (mem_image_of_mem Subtype.val (hyO y hy).1.1)
  have hlocal : fF g N.space := by
    apply ((aae.restrict N hN hNJ).postcomp a.toContinuousAffineMap).congr
    intro y hy
    have hys : f y ∈ (d i).source := (hyO y hy).2.1
    apply hinj (hyO y hy).2.2 (hyO y hy).1.2
    rw [ha _ ((d i).mapsTo hys), (d i).left_inv hys]
    exact (r8 y (hNK hy)).symm
  obtain ⟨P, hP, hPN, hPL⟩ := hlocal
  refine ⟨P, O'', hP, m7p, abSI, ?_, hPL⟩
  rw [hPN]
  exact hON
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "V" => (V2 × ℝ)
local notation "Cube" => closedBall (0 : V2) 1
variable {E : Type*} [Qb E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  {R D : Set E} {b : Cube ≃ₜ D}
private theorem abGm
    (T : aqk R D b) (p : T.disk.vertices)
    (c : E ≃ᴬ[ℝ] V) {u : Finset E} (hu : u ∈ T.ambient.faces)
    (hcard : u.card = 4) (hpu : (p : E) ∈ u) :
    ∃ A : V ≃ᵃ[ℝ] V, ∀ x ∈ convexHull ℝ (u : Set E),
      A (c x) = bVc ((T.aB3 p).chart x) := by
  classical
  let H := (T.aB3 p).chart
  have eDr : u ∈ (T.ambient.jZ p).faces :=
    ⟨hu, by simpa only [Finset.insert_eq_of_mem hpu] using hu⟩
  obtain ⟨a0, ha0⟩ := T.bBx p u eDr
  let a : V →ᴬ[ℝ] V := bVc.toContinuousAffineMap.comp
    (a0.comp c.symm.toContinuousAffineMap)
  let f : V → V := fun x => bVc (H (c.symm x))
  have hc : T.ambient.n9 (c : E → V) :=
    T.ambient.wY c.toContinuousAffineMap
  let J := hc.afc c.injective.injOn
  let t : Finset V := u.image c
  have ht : t ∈ J.faces := by
    change t ∈ (hc.afc c.injective.injOn).faces
    rw [hc.aq0]
    exact ⟨u, hu, rfl⟩
  have htcard : t.card = Module.finrank ℝ V + 1 := by
    have htc : t.card = u.card := Finset.card_image_iff.mpr c.injective.injOn
    simpa [hcard, Module.finrank_prod] using htc
  have hts : convexHull ℝ (t : Set V) = c '' convexHull ℝ (u : Set E) := by
    simpa only [t, Finset.coe_image] using (hc.image_convexHull hu).symm
  have ha : EqOn a f (convexHull ℝ (t : Set V)) := by
    rintro x hx
    obtain ⟨y, hy, rfl⟩ := hts.subset hx
    change bVc (a0 (c.symm (c y))) =
      bVc (H (c.symm (c y)))
    rw [c.symm_apply_apply, ← ha0 hy]
  have hinj : InjOn a.toAffineMap (convexHull ℝ (t : Set V)) := by
    intro x hx y hy hxy
    obtain ⟨x0, hx0, rfl⟩ := hts.subset hx
    obtain ⟨y0, hy0, rfl⟩ := hts.subset hy
    have hval : H x0 = H y0 := by
      apply bVc.injective
      simpa only [f, c.symm_apply_apply] using
        (ha (hts.symm.subset (mem_image_of_mem c hx0))).symm.trans
          (hxy.trans (ha (hts.symm.subset (mem_image_of_mem c hy0))))
    exact congrArg c (H.injOn
      (T.bKr p ((T.ambient.jZ p).convexHull_subset_space eDr hx0))
      (T.bKr p ((T.ambient.jZ p).convexHull_subset_space eDr hy0)) hval)
  obtain ⟨A, hAa⟩ := riF J ht htcard a.toAffineMap hinj
  refine ⟨A, fun x hx => ?_⟩
  have h := ha (hts.symm.subset (mem_image_of_mem c hx))
  change a.toAffineMap (c x) = f (c x) at h
  rw [← hAa] at h
  simpa only [f, H, AffineEquiv.coe_toAffineMap, c.symm_apply_apply] using h
theorem aqk.m3J
    (T : aqk R D b) (p : T.disk.vertices)
    (c : E ≃ᴬ[ℝ] V) {s u : Finset E} (hs : s ∈ T.disk.faces)
    (hscard : s.card = 3) (hps : (p : E) ∈ s)
    (hu : u ∈ T.ambient.faces) (hucard : u.card = 4) (hsu : s ⊆ u)
    (P : V2 →ᴬ[ℝ] E) (hPi : Function.Injective P)
    (hP : ∀ x ∈ convexHull ℝ (s : Set E), P (T.inverse x) = x) :
    ∃ (A : V ≃ᵃ[ℝ] V) (B : V2 ≃ᵃ[ℝ] V2),
      (∀ x ∈ convexHull ℝ (u : Set E),
        A (c x) = bVc ((T.aB3 p).chart x)) ∧
      ∀ x : V2, A (c (P x)) = (B x, 0) := by
  classical
  let H := (T.aB3 p).chart
  obtain ⟨A, hA⟩ := abGm T p c hu hucard (hsu hps)
  have hcomp : P.toAffineMap ∘ (T.inverse ∘ ((↑) : s → E)) = ((↑) : s → E) := by
    funext x
    exact hP x (subset_convexHull ℝ _ x.property)
  have hind : Qk ℝ (T.inverse ∘ ((↑) : s → E)) :=
    AffineIndependent.of_comp P.toAffineMap (by rw [hcomp]; exact T.disk.indep hs)
  have hspan : affineSpan ℝ (range (T.inverse ∘ ((↑) : s → E))) = ⊤ :=
    hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [hscard])
  let a : V2 →ᵃ[ℝ] V := A.toAffineMap.comp (c.toAffineEquiv.toAffineMap.comp P.toAffineMap)
  let normal : V2 →ᵃ[ℝ] ℝ := (LinearMap.snd ℝ V2 ℝ).toAffineMap.comp a
  have hz : EqOn normal (AffineMap.const ℝ V2 (0 : ℝ))
      (range (T.inverse ∘ ((↑) : s → E))) := by
    rintro _ ⟨x, rfl⟩
    change (A (c (P (T.inverse x)))).2 = 0
    rw [hP x (subset_convexHull ℝ _ x.property),
      hA x (subset_convexHull ℝ _ (hsu x.property))]
    change (H x).2 = 0
    have ax7 : (x : E) ∈ H.source := T.bKr p
      ((T.ambient.jZ p).subset_space
        ⟨hu, by simpa only [Finset.insert_eq_of_mem (hsu hps)] using hu⟩ (hsu x.property))
    have hxD : (x : E) ∈ D := T.beI.subset (T.disk.subset_space hs x.property)
    rcases (T.aB3 p).model with ⟨_, adH⟩ | ⟨_, adH⟩
    · exact (adH x ax7).mp hxD
    · exact ((adH x ax7).mp hxD).2
  have hnormal : normal = AffineMap.const ℝ V2 (0 : ℝ) := AffineMap.ext_on hspan hz
  have hzero (x : V2) : (A (c (P x))).2 = 0 :=
    congrArg (fun f : V2 →ᵃ[ℝ] ℝ => f x) hnormal
  let tangent : V2 →ᵃ[ℝ] V2 := (LinearMap.fst ℝ V2 ℝ).toAffineMap.comp a
  have hti : Function.Injective tangent := by
    intro x y hxy
    apply hPi
    apply c.injective
    apply A.injective
    apply Prod.ext
    · exact hxy
    · rw [hzero x, hzero y]
  have hlin : Function.Injective tangent.linear := tangent.linear_injective_iff.mpr hti
  have hbi : Function.Bijective tangent := tangent.linear_bijective_iff.mp
    ⟨hlin, LinearMap.injective_iff_surjective.mp hlin⟩
  let B : V2 ≃ᵃ[ℝ] V2 := AffineEquiv.ofBijective hbi
  refine ⟨A, B, hA, fun x => ?_⟩
  apply Prod.ext
  · rfl
  · exact hzero x
end PoincareMT.aY.afP
end
section
open Set Geometry
namespace PoincareMT.aY.a3B
variable {E : Type*} [Qb E] [Qd ℝ E]
  [FiniteDimensional ℝ E]
theorem abD1
    {N : Set E} (hN : Qg N) (hconn : IsConnected (interior N))
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon) (H : ℝ → E → E)
    (abf : ∀ x ∈ N, Qh (fun t => H t x) (Icc 0 epsilon))
    (hPL : ∀ t ∈ Icc 0 epsilon, fF (H t) N)
    (hinj : ∀ t ∈ Icc 0 epsilon, InjOn (H t) N)
    (hfix : ∀ t ∈ Icc 0 epsilon, EqOn (H t) id (frontier N))
    (hzero : EqOn (H 0) id N) :
    ∀ t ∈ Icc 0 epsilon, H t '' N = N := by
  have m3i : (0 : ℝ) ∈ Icc 0 epsilon := ⟨le_rfl, hepsilon⟩
  have lU (t : ℝ) (ht : t ∈ Icc 0 epsilon)
      (x : E) (hx : x ∈ interior N) : H t x ∈ interior N := by
    let P := (fun s => H s x) '' Icc 0 epsilon
    have hP : IsPreconnected P :=
      isPreconnected_Icc.image _ (abf x (interior_subset hx))
    have kO : Disjoint (frontier (interior N)) P := by
      apply disjoint_left.mpr
      rintro y hy ⟨s, hs, rfl⟩
      have auv : H s x ∈ frontier N := frontier_interior_subset hy
      have hyN : H s x ∈ N := hN.isClosed.frontier_subset auv
      have aap : H s (H s x) = H s x := hfix s hs auv
      have hpoint : H s x = x := hinj s hs hyN (interior_subset hx) aap
      exact auv.2 (hpoint.symm ▸ hx)
    have hstart : x ∈ P := ⟨0, m3i, hzero (interior_subset hx)⟩
    exact (hP.aTT isOpen_interior kO
      ⟨x, hstart, hx⟩) (mem_image_of_mem _ ht)
  intro t ht
  have abD2 : IsClosed (H t '' N) :=
    (hN.image_of_continuousOn (hPL t ht).continuousOn).isClosed
  have abD3 (y : E) (hy : y ∈ H t '' N) (hyN : y ∈ interior N) :
      y ∈ interior (H t '' N) := by
    obtain ⟨x, hx, rfl⟩ := hy
    have aga : x ∈ interior N := by
      by_contra atQ
      have ag8 : x ∈ frontier N := ⟨subset_closure hx, atQ⟩
      have htx : H t x = x := hfix t ht ag8
      exact atQ (htx ▸ hyN)
    exact (hPL t ht).ciM rfl (hinj t ht) aga
  have abD4 : interior N ⊆ interior (H t '' N) := by
    apply hconn.isPreconnected.subset_of_closure_inter_subset isOpen_interior
    · obtain ⟨x, hx⟩ := hconn.nonempty
      exact ⟨H t x, lU t ht x hx,
        (hPL t ht).ciM rfl (hinj t ht) hx⟩
    · intro y hy
      have caD : y ∈ H t '' N :=
        (closure_minimal interior_subset abD2) hy.1
      exact abD3 y caD hy.2
  apply Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    by_cases aga : x ∈ interior N
    · exact interior_subset (lU t ht x aga)
    · have htx : H t x = x := hfix t ht ⟨subset_closure hx, aga⟩
      exact htx.symm ▸ hx
  · intro y hy
    by_cases aB5 : y ∈ interior N
    · exact interior_subset (abD4 aB5)
    · exact ⟨y, hy, hfix t ht ⟨subset_closure hy, aB5⟩⟩
end PoincareMT.aY.a3B
end
section
open Set Geometry
namespace PoincareMT.aY.a3B
variable {E V : Type*} [Qb E] [Qd ℝ E]
  [Qb V] [Qd ℝ V]
noncomputable def gWT
    (F : V × (ℝ × ℝ) → E × ℝ) (j : E → V × ℝ) (R epsilon : ℝ)
    (p : E × ℝ) : E :=
  (F ((j p.1).1, (c5N R epsilon p.2 (j p.1).2, (j p.1).2))).1
theorem abEN
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    {F : V × (ℝ × ℝ) → E × ℝ} {j : E → V × ℝ}
    {B : Set V} {N : Set E} {J : Set ℝ} {r R epsilon : ℝ}
    (hF : fF F (B ×ˢ (Icc (-r) r ×ˢ J)))
    (hj : fF j N) (bXT : MapsTo j N (B ×ˢ J))
    (hR : 0 < R) (hepsilon : 0 < epsilon) (bxZ : epsilon ≤ r) :
    fF (gWT F j R epsilon)
      (N ×ˢ Icc (-epsilon) epsilon) := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKI, _⟩, _⟩, _⟩ :=
    aa2 (show -epsilon < epsilon by linarith)
  have hid : fF (id : ℝ → ℝ) (Icc (-epsilon) epsilon) :=
    ⟨K, hK, hKI, K.wY (ContinuousAffineMap.id ℝ ℝ)⟩
  have hpair := hj.prodMap hid
  have hp : fF (fun p : E × ℝ => (j p.1).1)
      (N ×ˢ Icc (-epsilon) epsilon) :=
    hpair.postcomp ((ContinuousLinearMap.fst ℝ V ℝ).comp
      (ContinuousLinearMap.fst ℝ (V × ℝ) ℝ)).toContinuousAffineMap
  have hz : fF (fun p : E × ℝ => (j p.1).2)
      (N ×ˢ Icc (-epsilon) epsilon) :=
    hpair.postcomp ((ContinuousLinearMap.snd ℝ V ℝ).comp
      (ContinuousLinearMap.fst ℝ (V × ℝ) ℝ)).toContinuousAffineMap
  have ht : fF (fun p : E × ℝ => p.2)
      (N ×ˢ Icc (-epsilon) epsilon) :=
    hpair.postcomp (ContinuousLinearMap.snd ℝ (V × ℝ) ℝ).toContinuousAffineMap
  have hg := abEO ht hz R epsilon
  have anc := hp.prod_mk (hg.prod_mk hz)
  have hmaps : MapsTo
      (fun p : E × ℝ => ((j p.1).1,
        (c5N R epsilon p.2 (j p.1).2, (j p.1).2)))
      (N ×ˢ Icc (-epsilon) epsilon) (B ×ˢ (Icc (-r) r ×ˢ J)) := by
    intro p hpN
    have hx := bXT hpN.1
    have htime := rhN hR hepsilon.le p.2 (j p.1).2
    exact ⟨hx.1, ⟨⟨(neg_le_neg bxZ).trans htime.1,
      htime.2.trans bxZ⟩, hx.2⟩⟩
  exact (hF.comp anc hmaps).postcomp
    (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap
omit [Qb E] [Qd ℝ E]
  [Qb V] [Qd ℝ V] in
theorem abEP
    {F : V × (ℝ × ℝ) → E × ℝ} {j : E → V × ℝ}
    {N : Set E} {R epsilon : ℝ} (hR : 0 < R) (hepsilon : 0 ≤ epsilon)
    (hzero : ∀ x ∈ N, (F ((j x).1, (0, (j x).2))).1 = x)
    {x : E} (hx : x ∈ N) : gWT F j R epsilon (x, 0) = x := by
  change (F ((j x).1, (c5N R epsilon 0 (j x).2, (j x).2))).1 = x
  rw [abEQ hR hepsilon]
  exact hzero x hx
omit [Qb E] [Qd ℝ E]
  [Qb V] [Qd ℝ V] in
theorem abER
    {F : V × (ℝ × ℝ) → E × ℝ} {j : E → V × ℝ}
    {N : Set E} {R epsilon : ℝ} (hR : 0 < R) (hepsilon : 0 ≤ epsilon)
    (hzero : ∀ x ∈ N, (F ((j x).1, (0, (j x).2))).1 = x)
    {x : E} (hx : x ∈ N) (hz : R ≤ |(j x).2|) (t : ℝ) :
    gWT F j R epsilon (x, t) = x := by
  change (F ((j x).1, (c5N R epsilon t (j x).2, (j x).2))).1 = x
  rw [abES hR hepsilon t _ hz]
  exact hzero x hx
omit [Qb V] [Qd ℝ V] in
theorem abET
    {F : V × (ℝ × ℝ) → E × ℝ} {j : E → V × ℝ}
    {B : Set V} {N : Set E} {J : Set ℝ} {r R epsilon L : ℝ}
    (hF : InjOn F (B ×ˢ (Icc (-r) r ×ˢ J)))
    (hj : InjOn j N) (bXT : MapsTo j N (B ×ˢ J))
    (ju : ∀ p ∈ B ×ˢ (Icc (-r) r ×ˢ J), (F p).2 = p.2.1)
    (hL : 0 ≤ L)
    (adx : ∀ x ∈ B ×ˢ (Icc (-r) r ×ˢ J),
      ∀ y ∈ B ×ˢ (Icc (-r) r ×ˢ J), |x.2.2 - y.2.2| ≤ L * ‖F x - F y‖)
    (hR : 0 < R) (hepsilon : 0 ≤ epsilon) (bxZ : epsilon ≤ r)
    (cQ : L * ‖((0 : E), (1 : ℝ))‖ * (epsilon / R) < 1) (t : ℝ) :
    InjOn (fun x => gWT F j R epsilon (x, t)) N := by
  let g : ℝ → ℝ := c5N R epsilon t
  have hg : MapsTo g J (Icc (-r) r) := by
    intro z _
    have hz := rhN hR hepsilon t z
    exact ⟨(neg_le_neg bxZ).trans hz.1, hz.2.trans bxZ⟩
  have hginj := abEU F B (Icc (-r) r) J
    ((0 : E), (1 : ℝ)) g hF (L := L) (k := epsilon / R) hL adx hg
    (fun z _ w _ => abEV hR hepsilon t z w) cQ
  intro x hx y hy hxy
  apply hj hx hy
  apply hginj (bXT hx) (bXT hy)
  have hsource (x : E) (hx : x ∈ N) :
      ((j x).1, (g (j x).2, (j x).2)) ∈ B ×ˢ (Icc (-r) r ×ˢ J) :=
    ⟨(bXT hx).1, hg (bXT hx).2, (bXT hx).2⟩
  apply Prod.ext
  · change (F ((j x).1, (g (j x).2, (j x).2))).1 - g (j x).2 • (0 : E) =
      (F ((j y).1, (g (j y).2, (j y).2))).1 - g (j y).2 • (0 : E)
    simpa only [gWT, g, smul_zero, sub_zero] using hxy
  · change (F ((j x).1, (g (j x).2, (j x).2))).2 - g (j x).2 * 1 =
      (F ((j y).1, (g (j y).2, (j y).2))).2 - g (j y).2 * 1
    rw [ju _ (hsource x hx), ju _ (hsource y hy)]
    simp only [mul_one, sub_self]
end PoincareMT.aY.a3B
end
section
open Set Metric Geometry
namespace PoincareMT.aY
def e4x (J : Finset (Fin 3)) : Set (Fin 3 → ℝ) :=
  {x | ∀ i, i ∉ J → |x i| < 1}
theorem rkB (J : Finset (Fin 3)) :
    IsOpen (e4x J) := by
  have hrep : e4x J =
      ⋂ i : Fin 3, ⋂ (_ : i ∉ J), {x : Fin 3 → ℝ | |x i| < 1} := by
    ext x
    simp [e4x]
  rw [hrep]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply i).abs continuous_const
theorem abNb
    {E : Type*} [Qb E] [Qd ℝ E]
    (J : Finset (Fin 3)) {f g : (Fin 3 → ℝ) → E} {N : Set (Fin 3 → ℝ)}
    (hf : k7 f N)
    (hg : fF g (closedBall (0 : Fin 3 → ℝ) 1))
    (nT : EqOn g f ((ap1 J)ᶜ ∪ frontier (ap1 J))) :
    k7 g (N ∩ e4x J) := by
  classical
  let L : J × Bool → (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    fun j => if j.2 then LinearMap.proj j.1.val else -(LinearMap.proj j.1.val)
  have hL (j : J × Bool) : L j ≠ 0 := by
    intro h
    have hv := congrArg (fun l : (Fin 3 → ℝ) →ₗ[ℝ] ℝ =>
      l (Function.update (0 : Fin 3 → ℝ) j.1 1)) h
    rcases j with ⟨i, b⟩
    cases b <;> simp [L] at hv
  have hrep : ap1 J = {x | ∀ j : J × Bool, L j x ≤ 1} := by
    ext x
    constructor
    · intro hx j
      rcases j with ⟨i, b⟩
      have hi := abs_le.mp (hx i i.property)
      cases b
      · change -(x i) ≤ 1
        linarith [hi.1]
      · exact hi.2
    · intro hx i hi
      have hp := hx (⟨i, hi⟩, true)
      have hn := hx (⟨i, hi⟩, false)
      change x i ≤ 1 at hp
      change -(x i) ≤ 1 at hn
      exact abs_le.mpr ⟨by linarith, hp⟩
  apply abNz
    (hf.mono (hf.isOpen.inter (rkB J)) inter_subset_left)
    hg L hL hrep
  · rintro x ⟨⟨_, biw⟩, ejc⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs]
    by_cases hi : i ∈ J
    · exact ejc i hi
    · exact (biw i hi).le
  · intro x hx
    apply nT
    by_cases ejc : x ∈ ap1 J
    · exact Or.inr ⟨subset_closure ejc, hx.2⟩
    · exact Or.inl ejc
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
variable (ι κ : Type*) [Fintype ι] [Fintype κ]
  (L : Submodule ℤ (κ → ℝ))
local notation "V" => ((ι ⊕ κ) → ℝ)
local notation "J" => Finset.univ.map (Function.Embedding.inl : ι ↪ ι ⊕ κ)
local notation "D" => ap1 J
local notation "C" => closedBall (0 : V) 1
local notation "R" => p7 ι κ L
def aU8 (x : V) : lY ι κ L :=
  (fun i => x (Sum.inl i), QuotientAddGroup.mk (fun j => x (Sum.inr j)))
noncomputable def dhL (x : D) : R :=
  (aoO ι κ L).symm
    ((bgs ι κ x).1,
      QuotientAddGroup.mk (bgs ι κ x).2)
variable {E α β : Type*} [Qb E] [Qd ℝ E]
structure m5i
    (h : V → E)
    (e : α → Qa (lY ι κ L) (Fin 3 → ℝ))
    (d : β → Qa (lY ι κ L) (Fin 3 → ℝ))
    (p : Qa V V) (A : V ≃ₜ V) where
  ei8 : Set V
  eio : EqOn p id ei8
  knS : ei8 ⊆ D
  bfP : α
  knT : (Fin 3 → ℝ) →ᴬ[ℝ] E
  rko : ∀ y ∈ ei8,
    aU8 ι κ L y ∈ (e bfP).source
  rkp : ∀ y ∈ ei8,
    h y = knT (e bfP (aU8 ι κ L y))
  normalization : V ≃ₜ V
  rkq : fF normalization C
  rkr : ∀ x, 2 ≤ ‖x‖ → normalization x = x
  rks : ∀ x ∈ Dᶜ ∪ frontier D, normalization x = x
  placement : MapsTo normalization C (A '' ei8)
  quotient : V → R
  m5t : Qh quotient C
  rkt : ∀ x ∈ C,
    (quotient x : lY ι κ L) =
      aU8 ι κ L (p.symm (normalization x))
  rku : e5 d
    (fun x => (quotient x : lY ι κ L)) C
end PoincareMT.aY
end
section
open Set Metric
namespace PoincareMT.aY
variable (ι κ : Type*) [Fintype ι] [Fintype κ]
  (L : Submodule ℤ (κ → ℝ))
theorem bDR [Qj L] [IsZLattice ℝ L] :
    Qg (p7 ι κ L) := by
  have hquot : Qg (univ : Set ((κ → ℝ) ⧸ L.toAddSubgroup)) := by
    have h := IsZLattice.isCompact_range_of_periodic L
      (QuotientAddGroup.mk : (κ → ℝ) → ((κ → ℝ) ⧸ L.toAddSubgroup))
      QuotientAddGroup.continuous_mk (by
        intro x z hz
        change QuotientAddGroup.mk' L.toAddSubgroup (x + z) =
          QuotientAddGroup.mk' L.toAddSubgroup x
        rw [map_add]
        have hz0 : (QuotientAddGroup.mk z : (κ → ℝ) ⧸ L.toAddSubgroup) = 0 :=
          (QuotientAddGroup.eq_zero_iff z).mpr hz
        change QuotientAddGroup.mk x + QuotientAddGroup.mk z = QuotientAddGroup.mk x
        rw [hz0, add_zero])
    rwa [Set.range_eq_univ.mpr QuotientAddGroup.mk_surjective] at h
  exact (isCompact_closedBall (0 : ι → ℝ) 1).prod hquot
omit [Fintype κ] in
theorem eja :
    (aoO ι κ L) ⁻¹' agD ι κ L =
      (Subtype.val : p7 ι κ L → lY ι κ L) ⁻¹'
        frontier (p7 ι κ L) := by
  have cW : frontier (p7 ι κ L) =
      sphere (0 : ι → ℝ) 1 ×ˢ (univ : Set ((κ → ℝ) ⧸ L.toAddSubgroup)) := by
    rw [p7, frontier_prod_univ_eq,
      frontier_closedBall _ (by norm_num : (1 : ℝ) ≠ 0)]
  ext x
  rw [mem_preimage, mem_preimage, cW]
  change (‖x.val.1‖ = 1 ∧ True) ↔ x.val.1 ∈ sphere (0 : ι → ℝ) 1 ∧ True
  simp only [mem_sphere, dist_zero_right]
theorem abK7
    [Qj L] [IsZLattice ℝ L]
    {α β : Type*}
    (e : α → Qa (lY ι κ L) (Fin 3 → ℝ))
    (d : β → Qa (lY ι κ L) (Fin 3 → ℝ))
    (approximation : dhz e d
      (p7 ι κ L))
    (he : j3 e (p7 ι κ L))
    (hd : aex ι κ L d)
    (U : Set (p7 ι κ L)) (hU : IsOpen U)
    (hBU : (Subtype.val : p7 ι κ L → lY ι κ L) ⁻¹'
      frontier (p7 ι κ L) ⊆ U)
    (aro : aIT e d (ContinuousMap.id (p7 ι κ L)) U) :
    ∃ phi : C(abh ι κ L, abh ι κ L),
      aa8 e d (acD ι κ L phi) ∧
      phi ⁻¹' agD ι κ L = agD ι κ L ∧
      Nonempty ((ContinuousMap.id (abh ι κ L)).HomotopyRel phi
        (agD ι κ L)) := by
  obtain ⟨gXq, abLi, kZ, ⟨HR⟩⟩ := approximation
    (bDR ι κ L) he hd.domain U hU hBU aro
  let q := aoO ι κ L
  let phi : C(abh ι κ L, abh ι κ L) :=
    ⟨fun x => q (gXq (q.symm x)), q.continuous.comp (gXq.continuous.comp q.symm.continuous)⟩
  have jw : acD ι κ L phi = gXq := by
    apply ContinuousMap.ext
    intro x
    change q.symm (q (gXq (q.symm (q x)))) = gXq x
    rw [q.symm_apply_apply, q.symm_apply_apply]
  have hb (x : p7 ι κ L) :
      q x ∈ agD ι κ L ↔
        (x : lY ι κ L) ∈ frontier (p7 ι κ L) :=
    Set.ext_iff.mp (eja ι κ L) x
  have fVE (x : abh ι κ L) :
      (q.symm x : lY ι κ L) ∈ frontier (p7 ι κ L) ↔
        x ∈ agD ι κ L := by
    simpa only [q.apply_symm_apply] using (hb (q.symm x)).symm
  refine ⟨phi, jw ▸ abLi, ?_, ?_⟩
  · ext x
    change q (gXq (q.symm x)) ∈ agD ι κ L ↔
      x ∈ agD ι κ L
    rw [hb]
    have h := Set.ext_iff.mp kZ (q.symm x)
    exact h.trans (fVE x)
  · refine ⟨{
      toFun := fun z => q (HR (z.1, q.symm z.2))
      continuous_toFun := q.continuous.comp
        (HR.continuous.comp (continuous_fst.prodMk (q.symm.continuous.comp continuous_snd)))
      map_zero_left := ?_
      map_one_left := ?_
      prop' := ?_
    }⟩
    · intro x
      rw [HR.apply_zero]
      exact q.apply_symm_apply x
    · intro x
      rw [HR.apply_one]
      rfl
    · intro t x hx
      change q (HR (t, q.symm x)) = x
      rw [HR.eq_fst t ((fVE x).mpr hx)]
      exact q.apply_symm_apply x
end PoincareMT.aY
end
section
open Set Metric Geometry
open scoped NNReal
namespace PoincareMT.aY
private noncomputable def dZ4 (x : ℝ) : ℝ := max 0 (2 - ‖x‖)
private noncomputable def gcn (x : ℝ) : ℝ :=
  max (-dZ4 x) (min x (dZ4 x))
private theorem abMC : Qo 1 gcn := by
  have hm : Qo 1 dZ4 := by
    have h : Qo 1 (fun x : ℝ => 2 - ‖x‖) := by
      simpa using (LipschitzWith.const (2 : ℝ)).sub
        (lipschitzWith_one_norm : Qo 1 (norm : ℝ → ℝ))
    exact h.const_max 0
  change Qo 1 (fun x : ℝ =>
    max (-dZ4 x) (min x (dZ4 x)))
  simpa only [Pi.neg_apply, id_eq, max_self] using
    hm.neg.max ((LipschitzWith.id).min hm)
private theorem abMD (x : ℝ) (hx : |x| ≤ 1) : gcn x = x := by
  have hm : |x| ≤ dZ4 x := by
    apply le_trans _ (le_max_right _ _)
    simp only [Real.norm_eq_abs]
    linarith
  rw [gcn, min_eq_left ((le_abs_self x).trans hm),
    max_eq_right ((neg_le_neg hm).trans (neg_abs_le x))]
private theorem abME (x : ℝ) (hx : 2 ≤ |x|) : gcn x = 0 := by
  have hm : dZ4 x = 0 := by
    apply max_eq_left
    simpa only [Real.norm_eq_abs] using sub_nonpos.mpr hx
  simp only [gcn, hm, neg_zero]
  exact max_eq_left (min_le_right _ _)
private theorem du8 {f : ℝ → ℝ}
    (hf : k7 f univ) :
    k7 (fun x => -f x) univ := by
  intro x hx
  obtain ⟨K, hK, hxK, hKU, hfK⟩ := hf x hx
  refine ⟨K, hK, hxK, hKU, fun s hs => ?_⟩
  obtain ⟨a, ha⟩ := hfK s hs
  exact ⟨-a, fun y hy => congrArg Neg.neg (ha hy)⟩
private theorem abMF : k7 gcn univ := by
  have hid := adV (ContinuousAffineMap.id ℝ ℝ) isOpen_univ
  have jAi := du8 hid
  have hn : k7 (norm : ℝ → ℝ) univ := by
    apply (hid.max jAi).congr
    intro x _
    change max x (-x) = ‖x‖
    rw [Real.norm_eq_abs]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, max_eq_left (by linarith)]
    · rw [abs_of_nonpos hx, max_eq_right (by linarith)]
  have hdiff : k7 (fun x : ℝ => 2 - ‖x‖) univ := by
    intro x hx
    obtain ⟨K, hK, hxK, hKU, hnK⟩ := hn x hx
    refine ⟨K, hK, hxK, hKU, fun s hs => ?_⟩
    obtain ⟨a, ha⟩ := hnK s hs
    exact ⟨ContinuousAffineMap.const ℝ ℝ 2 - a,
      fun y hy => congrArg (fun t : ℝ => 2 - t) (ha hy)⟩
  have hm : k7 dZ4 univ :=
    (adV (0 : ℝ →ᴬ[ℝ] ℝ) isOpen_univ).max hdiff
  have hmin : k7 (fun x : ℝ => min x (dZ4 x)) univ := by
    apply (du8 (jAi.max (du8 hm))).congr
    intro x _
    change -max (-x) (-dZ4 x) = min x (dZ4 x)
    rcases le_total x (dZ4 x) with hx | hx
    · rw [max_eq_left (neg_le_neg hx), min_eq_left hx, neg_neg]
    · rw [max_eq_right (neg_le_neg hx), min_eq_right hx, neg_neg]
  exact (du8 hm).max hmin
private theorem abMG {r : ℝ} (hr : 1 < r) (hr2 : r < 2) :
    ∃ q : ℝ ≃ₜ ℝ, q.toOpenPartialHomeomorph ∈ jz ℝ ∧
      (∀ x, |x| ≤ 1 → q x = r * x) ∧
      (∀ x, 2 ≤ |x| → q x = x) ∧
      (∀ x, |q x| < 2 ↔ |x| < 2) ∧
      (∀ x, |q x - x| ≤ 4) ∧
      ∀ x, |x| ≤ r → |q.symm x| ≤ 1 := by
  let ell : ℝ≥0 := ⟨r - 1, by linarith⟩
  have hu : Qo ell (fun x => (r - 1) * gcn x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [dist_eq_norm, ← mul_sub, norm_mul, Real.norm_eq_abs,
      abs_of_pos (show 0 < r - 1 by linarith)]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [NNReal.coe_one, one_mul, Real.norm_eq_abs] using
        abMC.norm_sub_le x y) (by linarith)
  obtain ⟨q, hq⟩ := hu.iY9 (by change r - 1 < 1; linarith)
  have dq9 (x : ℝ) (hx : |x| ≤ 1) : q x = r * x := by
    rw [hq x, abMD x hx]
    ring
  have bDc (x : ℝ) (hx : 2 ≤ |x|) : q x = x := by
    rw [hq x, abME x hx, mul_zero, add_zero]
  have akv : k7 q univ := by
    intro x hx
    obtain ⟨K, hK, hxK, hKU, hv⟩ := abMF x hx
    refine ⟨K, hK, hxK, hKU, fun s hs => ?_⟩
    obtain ⟨a, ha⟩ := hv s hs
    refine ⟨ContinuousAffineMap.id ℝ ℝ + (r - 1) • a, fun y hy => ?_⟩
    change q y = y + (r - 1) * a y
    rw [hq y, ha hy]
  have aV6 (x : ℝ) : |q x| < 2 ↔ |x| < 2 := by
    constructor
    · intro hx
      by_contra hn
      rw [bDc x (le_of_not_gt hn)] at hx
      exact hn hx
    · intro hx
      by_contra hn
      have heq : q x = x := q.injective (bDc (q x) (le_of_not_gt hn))
      rw [heq] at hn
      exact hn hx
  refine ⟨q, ⟨akv, q.toOpenPartialHomeomorph.ftI akv⟩,
    dq9, bDc, aV6, ?_, ?_⟩
  · intro x
    by_cases hx : 2 ≤ |x|
    · simp only [bDc x hx, sub_self, abs_zero]
      norm_num
    · have hx2 : |x| < 2 := lt_of_not_ge hx
      have hqx := (aV6 x).mpr hx2
      exact (abs_sub (q x) x).trans (by linarith)
  · intro x hx
    have hr0 : 0 < r := by linarith
    have hdiv : |x / r| ≤ 1 := by
      rw [abs_div, abs_of_pos hr0]
      exact (div_le_one₀ hr0).mpr hx
    have heq : q (x / r) = x := by
      rw [dq9 _ hdiv]
      field_simp
    rw [← heq, q.symm_apply_apply]
    exact hdiv
theorem abKv (ι : Type*) [Fintype ι]
    (J : Finset ι) {r : ℝ} (hr : 1 < r) (hr2 : r < 2) :
    ∃ F : (ι → ℝ) ≃ₜ (ι → ℝ),
      F.toOpenPartialHomeomorph ∈ jz (ι → ℝ) ∧
      (∀ x i, i ∈ J → F x i = x i) ∧
      (∀ x, ‖F x‖ < 2 ↔ ‖x‖ < 2) ∧
      (∀ x, ‖F x - x‖ ≤ 4) ∧
      ∀ x ∈ ap1 J, ‖x‖ ≤ r → ‖F.symm x‖ ≤ 1 := by
  classical
  obtain ⟨q, akv, _, _, aV6, bj8, dq9⟩ := abMG hr hr2
  let e : ι → ℝ ≃ₜ ℝ := fun i => if i ∈ J then Homeomorph.refl ℝ else q
  let F := Homeomorph.piCongrRight e
  have cdb (i : ι) : (e i).toOpenPartialHomeomorph ∈ jz ℝ := by
    by_cases hi : i ∈ J
    · simp only [e, if_pos hi]
      exact ⟨adV (ContinuousAffineMap.id ℝ ℝ) isOpen_univ,
        adV (ContinuousAffineMap.id ℝ ℝ) isOpen_univ⟩
    · simpa only [e, if_neg hi] using akv
  have akw : k7 F univ := by
    change k7 (fun (x : ι → ℝ) (i : ι) => e i (x i)) univ
    have he (i : ι) : k7 (e i : ℝ → ℝ) univ := (cdb i).1
    simpa only [Set.pi_univ] using k7.piMap he
  refine ⟨F, ⟨akw, F.toOpenPartialHomeomorph.ftI akw⟩,
    ?_, ?_, ?_, ?_⟩
  · intro x i hi
    change e i (x i) = x i
    simp only [e, if_pos hi, Homeomorph.refl_apply, id_eq]
  · intro x
    rw [pi_norm_lt_iff (by norm_num : (0 : ℝ) < 2),
      pi_norm_lt_iff (by norm_num : (0 : ℝ) < 2)]
    apply forall_congr'
    intro i
    change ‖e i (x i)‖ < 2 ↔ ‖x i‖ < 2
    by_cases hi : i ∈ J
    · simp only [e, if_pos hi, Homeomorph.refl_apply, id_eq]
    · simpa only [e, if_neg hi, Real.norm_eq_abs] using aV6 (x i)
  · intro x
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)).mpr
    intro i
    change ‖e i (x i) - x i‖ ≤ 4
    by_cases hi : i ∈ J
    · simp only [e, if_pos hi, Homeomorph.refl_apply, id_eq, sub_self, norm_zero]
      norm_num
    · simpa only [e, if_neg hi, Real.norm_eq_abs] using bj8 (x i)
  · intro x hx hxr
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    change ‖(e i).symm (x i)‖ ≤ 1
    by_cases hi : i ∈ J
    · simpa only [e, if_pos hi, Homeomorph.refl_symm, Homeomorph.refl_apply, id_eq,
        Real.norm_eq_abs] using hx i hi
    · simp only [e, if_neg hi, Real.norm_eq_abs]
      exact dq9 _ ((show |x i| ≤ ‖x‖ by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i).trans hxr)
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
private theorem abLN
    {E : Type*} [Qb E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} (hS : Qg S) (hcv : Convex ℝ S)
    (h0 : (0 : E) ∈ interior S) {z : E} (hz : z ∈ interior S)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hKs : K.space = S) :
    ∃ H : S ≃ₜ S, H.f8 ∧
      (H ⟨0, interior_subset h0⟩ : E) = z ∧
      ∀ x : S, (x : E) ∈ frontier S → H x = x := by
  classical
  let B := K.aVZ S
  have hB : B.faces.Finite := K.a8i S hK
  have hBs : B.space = frontier S :=
    K.a8j hS.isClosed hcv ⟨0, h0⟩ hKs
  let a : E ≃ᴬ[ℝ] E := ContinuousAffineEquiv.constVAdd ℝ E (-z)
  have ha0 : a z = 0 := by change -z + z = 0; exact neg_add_cancel z
  have hT : Qg (a '' S) := hS.image a.continuous
  have bun : Convex ℝ (a '' S) := hcv.affine_image a.toAffineEquiv.toAffineMap
  have hT0 : (0 : E) ∈ interior (a '' S) := by
    change (0 : E) ∈ interior (a.toHomeomorph '' S)
    rw [← a.toHomeomorph.image_interior]
    exact ⟨z, hz, ha0⟩
  let hf := B.wY a.toContinuousAffineMap
  let L := hf.afc a.injective.injOn
  have hLs : L.space = frontier (a '' S) := by
    rw [show L.space = a '' B.space by
      exact hf.akX a.injective.injOn]
    rw [hBs]
    exact a.toHomeomorph.image_frontier S
  have m5G := B.cLu hcv h0 hBs.subset
  have hH7 : InjOn (NormedSpace.normalize : E → E) B.space := by
    rw [hBs]
    exact hcv.bNb h0
  have a51 := L.cLu bun hT0 hLs.subset
  have bGU : InjOn (NormedSpace.normalize : E → E) L.space := by
    rw [hLs]
    exact bun.bNb hT0
  have h9p := B.ei6 m5G hH7 hS hcv h0 hBs
  have cU1 := L.ei6 a51 bGU hT bun hT0 hLs
  obtain ⟨f, H, asx, hf0, bo8, hH⟩ :=
    hf.fsz a.injective.injOn hB m5G hH7 a51 bGU
  let G : S ≃ₜ S := (Homeomorph.setCongr h9p.symm).trans
    (H.trans ((Homeomorph.setCongr cU1).trans (a.toHomeomorph.image S).symm))
  have hG (x : S) : (G x : E) = a.symm (f x) := by
    change a.symm (H ⟨x, h9p.symm ▸ x.property⟩) = a.symm (f x)
    rw [hH]
  have hGPl : G.f8 := by
    refine ⟨a.symm ∘ f, ?_, hG⟩
    have h := (asx.afb
      (SimplicialComplex.cU2 hB m5G hH7)).postcomp
        a.symm.toContinuousAffineMap
    rwa [h9p] at h
  refine ⟨G, hGPl, ?_, ?_⟩
  · rw [hG, hf0, ← ha0, a.symm_apply_apply]
  · intro x hx
    apply Subtype.ext
    rw [hG, bo8 (hBs.symm ▸ hx)]
    change a.symm (a (x : E)) = x
    rw [a.symm_apply_apply]
private theorem abLP {ι : Type*} [Fintype ι] :
    ∃ K : SimplicialComplex ℝ (ι → ℝ), K.faces.Finite ∧
      K.space = closedBall (0 : ι → ℝ) 2 := by
  classical
  let A : ι ⊕ ι → (ι → ℝ) →ᵃ[ℝ] ℝ := fun i =>
    (bwR i).toAffineMap - AffineMap.const ℝ (ι → ℝ) 2
  let H := Finset.univ.image A
  have hrep : closedBall (0 : ι → ℝ) 2 = {x | ∀ a ∈ H, a x ≤ 0} := by
    ext x
    rw [mem_closedBall_zero_iff]
    constructor
    · intro hx a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      change bwR i x - 2 ≤ 0
      exact sub_nonpos.mpr ((eg8 i x).trans hx)
    · intro hx
      have hb (i : ι ⊕ ι) : bwR i x ≤ 2 := by
        have h := hx (A i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
        exact sub_nonpos.mp h
      apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)).mpr
      intro i
      rw [Real.norm_eq_abs]
      have hp : x i ≤ 2 := hb (.inl i)
      have hn : -x i ≤ 2 := hb (.inr i)
      exact abs_le.mpr ⟨by linarith, hp⟩
  exact (isCompact_closedBall _ _).b3f H hrep
theorem qNG {ι : Type*} [Fintype ι]
    (z : ι → ℝ) (hz : ‖z‖ < 2) :
    ∃ M : (ι → ℝ) ≃ₜ (ι → ℝ),
      fF M (closedBall (0 : ι → ℝ) 2) ∧ M 0 = z ∧
      ∀ x, 2 ≤ ‖x‖ → M x = x := by
  obtain ⟨K, hK, hKs⟩ := abLP (ι := ι)
  have h0 : (0 : ι → ℝ) ∈ interior (closedBall (0 : ι → ℝ) 2) :=
    ball_subset_interior_closedBall (mem_ball_self (by norm_num))
  have hz' : z ∈ interior (closedBall (0 : ι → ℝ) 2) :=
    ball_subset_interior_closedBall (mem_ball_zero_iff.mpr hz)
  obtain ⟨H, ⟨f, hf, hHf⟩, hH0, bDZ⟩ :=
    abLN (isCompact_closedBall _ _) (convex_closedBall _ _)
      h0 hz' K hK hKs
  have hfix (x : closedBall (0 : ι → ℝ) 2) (hx : ‖(x : ι → ℝ)‖ = 2) : H x = x := by
    apply bDZ
    rw [frontier_closedBall _ (by norm_num : (2 : ℝ) ≠ 0)]
    simpa only [mem_sphere, dist_zero_right] using hx
  let M := H.fxL hfix
  refine ⟨M, hf.congr ?_, ?_, H.m5H hfix⟩
  · intro x hx
    exact (hHf ⟨x, hx⟩).symm.trans (H.kn1 hfix hx).symm
  · change H.fxL hfix 0 = z
    rw [H.kn1 hfix (interior_subset h0)]
    exact hH0
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
theorem abQo
    (s : Finset (Fin 3 → ℝ)) (hs : s.Nonempty)
    (hindep : Qk ℝ ((↑) : s → (Fin 3 → ℝ))) :
    ∃ (J : Finset (Fin 3))
      (dQ : ((J → ℝ) × ({i : Fin 3 // i ∉ J} → ℝ)) ≃ᴬ[ℝ] (Fin 3 → ℝ))
      (D : Set (J → ℝ)) (h : closedBall (0 : J → ℝ) 1 ≃ₜ D),
      J.card + 1 = s.card ∧
      Qg D ∧ Convex ℝ D ∧ (interior D).Nonempty ∧ h.f8 ∧
      dQ '' (D ×ˢ ({0} : Set ({i : Fin 3 // i ∉ J} → ℝ))) =
        convexHull ℝ (s : Set (Fin 3 → ℝ)) ∧
      (∀ x : J → ℝ, dQ (x, 0) ∈
        intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin 3 → ℝ))) ↔ x ∈ interior D) ∧
      ∀ x : closedBall (0 : J → ℝ) 1,
        dQ ((h x : J → ℝ), 0) ∈
          intrinsicFrontier ℝ (convexHull ℝ (s : Set (Fin 3 → ℝ))) ↔ ‖(x : J → ℝ)‖ = 1 := by
  classical
  let : Nonempty s := hs.to_subtype
  let A := affineSpan ℝ (s : Set (Fin 3 → ℝ))
  let L := A.direction
  have aIs : Module.finrank ℝ L + 1 = s.card := by
    change Module.finrank ℝ (affineSpan ℝ (s : Set (Fin 3 → ℝ))).direction + 1 = s.card
    rw [direction_affineSpan]
    have h := hindep.finrank_vectorSpan_add_one
    have hrange : range ((↑) : s → (Fin 3 → ℝ)) = (s : Set (Fin 3 → ℝ)) := by
      ext x
      simp
    rw [hrange, Fintype.card_coe] at h
    exact h
  have g7k : Module.finrank ℝ L ≤ 3 := by
    simpa using (Submodule.finrank_le L)
  obtain ⟨J, _, hJ⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin 3))) (by simpa using g7k)
  let T := J → ℝ
  let N := {i : Fin 3 // i ∉ J} → ℝ
  obtain ⟨W, hLW⟩ := Submodule.exists_isCompl L
  have hW : Module.finrank ℝ W = 3 - J.card := by
    have h := Submodule.finrank_add_eq_of_isCompl hLW
    have hdim : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
    omega
  let eL : T ≃ₗ[ℝ] L := LinearEquiv.ofFinrankEq _ _ (by simp [T, hJ])
  let eW : N ≃ₗ[ℝ] W := LinearEquiv.ofFinrankEq _ _ (by
    simp [N, Fintype.card_subtype_compl, hW])
  let e := (eL.prodCongr eW).trans (L.prodEquivOfIsCompl W hLW)
  obtain ⟨p, hp⟩ := hs
  have hpA : p ∈ A := subset_affineSpan ℝ _ hp
  let dQ : (T × N) ≃ᴬ[ℝ] (Fin 3 → ℝ) :=
    e.toContinuousLinearEquiv.toContinuousAffineEquiv.trans
      (ContinuousAffineEquiv.constVAdd ℝ (Fin 3 → ℝ) p)
  have aaV (x : T × N) : dQ x = e x + p := add_comm _ _
  have adH (x : T × N) : dQ x ∈ A ↔ x.2 = 0 := by
    have he : e x ∈ L ↔ x.2 = 0 := by
      have h := (Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero L W hLW
        (x := e x)).symm
      simpa only [e, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
        LinearEquiv.prodCongr_apply, eW.map_eq_zero_iff] using h
    rw [aaV]
    change e x +ᵥ p ∈ A ↔ x.2 = 0
    rw [A.vadd_mem_iff_mem_direction _ hpA]
    exact he
  let a : T →ᵃ[ℝ] (Fin 3 → ℝ) :=
    dQ.toAffineMap.comp (LinearMap.inl ℝ T N).toAffineMap
  let v : s → T := fun y => (dQ.symm y).1
  have rmm (y : s) : a (v y) = y := by
    have hy : (dQ.symm y).2 = 0 := (adH _).mp (by
      rw [dQ.apply_symm_apply]
      exact subset_affineSpan ℝ _ y.property)
    have heq : (v y, (0 : N)) = dQ.symm y := Prod.ext rfl hy.symm
    change dQ (v y, 0) = y
    rw [heq, dQ.apply_symm_apply]
  have cLA : Qk ℝ v := by
    apply AffineIndependent.of_comp a
    have heq : a ∘ v = ((↑) : s → (Fin 3 → ℝ)) := funext rmm
    rwa [heq]
  have ha : Function.Injective a := by
    intro x y hxy
    exact congrArg Prod.fst (dQ.injective hxy)
  let D : Set T := convexHull ℝ (range v)
  have hD : Qg D := (finite_range v).isCompact_convexHull ℝ
  have brQ : Convex ℝ D := convex_convexHull ℝ _
  have rmn : affineSpan ℝ (range v) = ⊤ :=
    cLA.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by
      simp only [Fintype.card_coe]
      simpa [T, hJ] using aIs.symm)
  have a90 : (interior D).Nonempty :=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr rmn
  let basis : AffineBasis s ℝ T := ⟨v, cLA, rmn⟩
  have blO : intrinsicInterior ℝ D = interior D := by
    apply Subset.antisymm
    · intro x hx
      exact basis.eBW hx
    · exact interior_subset_intrinsicInterior
  have m6R : intrinsicClosure ℝ D = D :=
    (hD.isClosed.preimage continuous_subtype_val).intrinsicClosure
  have bbm : intrinsicFrontier ℝ D = frontier D := by
    rw [← intrinsicClosure_sdiff_intrinsicInterior (𝕜 := ℝ) D,
      m6R, blO, hD.isClosed.frontier_eq]
  have aM5 : a '' D = convexHull ℝ (s : Set (Fin 3 → ℝ)) := by
    rw [show D = convexHull ℝ (range v) from rfl, a.image_convexHull]
    congr 1
    rw [← range_comp, show a ∘ v = ((↑) : s → (Fin 3 → ℝ)) from funext rmm,
      Subtype.range_coe]
  have o7 : dQ '' (D ×ˢ ({0} : Set N)) =
      convexHull ℝ (s : Set (Fin 3 → ℝ)) := by
    rw [← aM5]
    ext y
    constructor
    · rintro ⟨⟨x, z⟩, ⟨hx, hz⟩, rfl⟩
      simp only [mem_singleton_iff] at hz
      subst z
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(x, 0), ⟨hx, rfl⟩, rfl⟩
  have hinterior (x : T) : dQ (x, 0) ∈
      intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin 3 → ℝ))) ↔ x ∈ interior D := by
    rw [← o7, dQ.intrinsicInterior_image, intrinsicInterior_prod_eq,
      blO, intrinsicInterior_singleton]
    simpa only [mem_prod, mem_singleton_iff, and_true] using
      (dQ.injective.mem_set_image (s := interior D ×ˢ ({0} : Set N))
        (a := (x, 0)))
  have afW (x : T) : dQ (x, 0) ∈
      intrinsicFrontier ℝ (convexHull ℝ (s : Set (Fin 3 → ℝ))) ↔ x ∈ frontier D := by
    rw [← aM5, a.dtp D ha.injOn, bbm]
    exact ha.mem_set_image
  let sv : Finset T := Finset.univ.image v
  have hsv : (sv : Set T) = range v := by simp [sv]
  have abQC : Qk ℝ ((↑) : sv → T) := by
    change Qk ℝ ((↑) : ↥(sv : Set T) → T)
    rw [hsv]
    exact cLA.range
  obtain ⟨K, hK, hKD, _⟩ :=
    SimplicialComplex.dtt
      (fun _ : Unit => sv) (fun _ => abQC)
  have koz : K.space = D := by simpa only [iUnion_const, hsv] using hKD
  obtain ⟨h, hh, abQD⟩ :
      ∃ h : closedBall (0 : T) 1 ≃ₜ D, h.f8 ∧
        ∀ x : closedBall (0 : T) 1, (h x : T) ∈ frontier D ↔ ‖(x : T)‖ = 1 := by
    rcases isEmpty_or_nonempty J with afAj | afAk
    · have hzero (x : T) : x = 0 := Subsingleton.elim _ _
      have rmo : D = univ := by
        obtain ⟨x, hx⟩ := a90
        exact eq_univ_of_forall fun y => (Subsingleton.elim x y) ▸ interior_subset hx
      have hball : closedBall (0 : T) 1 = D := by
        ext x
        simp only [rmo, mem_univ, iff_true, mem_closedBall_zero_iff, hzero x, norm_zero]
        norm_num
      let h : closedBall (0 : T) 1 ≃ₜ D := Homeomorph.setCongr hball
      refine ⟨h, Homeomorph.cD4 hball K hK (koz.trans hball.symm), ?_⟩
      intro x
      simp only [rmo, frontier_univ, mem_empty_iff_false, hzero (x : T), norm_zero]
      norm_num
    · obtain ⟨g, hg, blU⟩ := hD.rmp brQ a90
        K hK koz (ContinuousLinearEquiv.refl ℝ T)
      refine ⟨g.symm, hg.symm, fun x => ?_⟩
      have hx := blU (g.symm x)
      rw [g.apply_symm_apply, frontier_closedBall _ one_ne_zero,
        mem_sphere_zero_iff_norm] at hx
      exact hx
  refine ⟨J, dQ, D, h, by omega, hD, brQ, a90, hh, o7, hinterior, ?_⟩
  intro x
  exact (afW (h x)).trans (abQD x)
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M38
theorem aahk
    {M : Type u} [Qe M]
    [Qi (Qc ℝ (Fin 3)) M]
    [Ql (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
    {g₀ : k5} {K : agd}
    {I : aPV K g} (R : aCQ g₀ I)
    {r : ℝ} (hr : 0 < r)
    (hball : g₀.metric.ball 0 (g₀.s9.radius + 4) = Metric.ball 0 r) :
    ∃ c : ℝ, 0 < c ∧ c < r ∧
      Metric.ball 0 (r + c) ⊆ g₀.metric.ball 0 (g₀.s9.radius + 5) ∧
      {x : cZ | r - c < ‖x‖ ∧ ‖x‖ < r + c} ⊆
        g₀.metric.ball 0 (g₀.s9.radius + 5) ∩
          R.at6 ⁻¹' (R.collapse '' I.b9.region (-I.b9.epsilon⁻¹) 1) := by
  have hclosed := gQm g₀ hr hball
  obtain ⟨b, hb, hbr, c9M⟩ := ka9 hr (kaP _ _) hclosed
  obtain ⟨d, hd, _, aain⟩ := aaap hr
    (qHF R hr hball hclosed).1
    (qHF R hr hball hclosed).2
  obtain ⟨c, hc, hcm⟩ := exists_between (lt_min hb hd)
  have hcb : c ≤ b := (hcm.trans_le (min_le_left b d)).le
  have hcd : c ≤ d := (hcm.trans_le (min_le_right b d)).le
  refine ⟨c, hc, hcb.trans_lt hbr,
    (Metric.ball_subset_ball (by linarith : r + c ≤ r + b)).trans c9M, ?_⟩
  intro x hx
  exact aain ⟨by linarith [hx.1], by linarith [hx.2]⟩
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (i : Fin (F.event T hT).w6)
noncomputable def cUW (r c : ℝ) :
    e8 → (F.slice (F.event T hT).kQ).carrier :=
  (F.event T hT).aaA.inverse ∘ cwe ((F.event T hT).ah7 i) r c
noncomputable def iLE (r c : ℝ) :
    (F.slice (F.event T hT).kQ).carrier → e8 :=
  kaQ ((F.event T hT).ah7 i) r c ∘
    (F.event T hT).aaA.map
variable {r c : ℝ} (hc : 0 < c) (hcr : c < r)
  (hdom : {x : cZ | r - c < ‖x‖ ∧ ‖x‖ < r + c} ⊆
    F.n5.metric.ball 0 (F.n5.s9.radius + 5) ∩
      ((F.event T hT).ah7 i).at6 ⁻¹'
        (((F.event T hT).ah7 i).collapse ''
          ((F.event T hT).vP i).b9.region (-((F.event T hT).vP i).b9.epsilon⁻¹) 1))
include hc hcr hdom
theorem fr5 :
    Qm ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (cUW F T hT i r c)
      (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) :=
  (contMDiffOn_univ.mp (F.event T hT).aaA.yF).comp_contMDiffOn
    (aacD _ hc hcr hdom)
theorem mB5 :
    Set.LeftInvOn (iLE F T hT i r c) (cUW F T hT i r c)
      (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) := by
  intro z hz
  change kaQ _ r c ((F.event T hT).aaA.map
    ((F.event T hT).aaA.inverse (cwe _ r c z))) = z
  rw [(F.event T hT).aaA.z7 (Set.mem_univ _)]
  exact aacE _ hc hcr hdom hz
theorem aahm :
    Set.LeftInvOn (cUW F T hT i r c) (iLE F T hT i r c)
      (cUW F T hT i r c '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1)) := by
  rintro x ⟨z, hz, rfl⟩
  exact congrArg (cUW F T hT i r c)
    (mB5 F T hT i hc hcr hdom hz)
theorem iKy :
    Qm (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (iLE F T hT i r c)
      (cUW F T hT i r c '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1)) := by
  have l7 : cUW F T hT i r c ''
      (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) ⊆ (F.event T hT).aBF := by
    rintro x ⟨z, _, rfl⟩
    exact qJT F T hT _
  apply (aacF _ hc hcr hdom).comp
    ((F.event T hT).aaA.agA.mono l7)
  rintro x ⟨z, hz, rfl⟩
  exact ⟨z, hz, ((F.event T hT).aaA.z7 (Set.mem_univ _)).symm⟩
theorem aahn :
    IsOpen (cUW F T hT i r c '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1)) := by
  change IsOpen (((F.event T hT).aaA.inverse ∘
    cwe _ r c) '' _)
  rw [Set.image_comp]
  exact (qJV F T hT).isOpenMap _
    (aacG _ hc hcr hdom)
theorem qJ2 {z : aZ} {s : ℝ}
    (hs : s ∈ Set.Ioo (-1 : ℝ) 0)
    (hball : F.n5.metric.ball 0
      (F.n5.s9.radius + 4) = Metric.ball 0 r) :
    cUW F T hT i r c (z, s) ∈ (F.event T hT).acu := by
  have hneg := mAZ ((F.event T hT).ah7 i) hc hcr hdom
    (z := z) hs
    hball (gQm _ (hc.trans hcr) hball)
  obtain ⟨x, hx, heq⟩ := (F.event T hT).cSM i hneg
  change (F.event T hT).aaA.inverse (cwe _ r c (z, s)) ∈ _
  rw [← heq, (F.event T hT).aaA.tA
    ((F.event T hT).bjp hx)]
  exact hx
theorem aahp
    (hball : F.n5.metric.ball 0
      (F.n5.s9.radius + 4) = Metric.ball 0 r)
    (aaio : Metric.ball (0 : cZ) (r + c) ⊆
      F.n5.metric.ball 0 (F.n5.s9.radius + 5))
    (z : aZ) (s : ℝ) (hs : s ∈ Set.Ioo (-1 : ℝ) 0) :
    cUW F T hT i r c (z, s) = (F.event T hT).abT.inverse
      ((iLy F T hT i r c hc hcr aaio).map ((1 - s) • z.val)) := by
  have hz : (z, s) ∈ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1 :=
    ⟨Set.mem_univ _, hs.1, hs.2.trans zero_lt_one⟩
  have hneg := mAZ ((F.event T hT).ah7 i) hc hcr hdom
    (z := z) hs
    hball (gQm _ (hc.trans hcr) hball)
  have hret := (F.event T hT).cJr i _ hneg
  rw [kaR _ hc hcr hdom hz] at hret
  have hrad : bni r c hc hcr ((1 - s) • z.val) =
      bM8 r c (z, s) := by
    rw [gPV hc hcr z (1 - s) (by linarith [hs.2])]
    congr 1
    dsimp [bM8]
    ring
  rw [qJo, hrad, hret]
  exact ((F.event T hT).abT.tA
    (qJ2 F T hT i hc hcr hdom hs hball)).symm
end PoincareMT.M38
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M38
variable {M : Type u} [Qe M]
  [Qi (Qc ℝ (Fin 3)) M]
theorem aaiq {p : akp} {U : Set M}
    (C : aRl .bcw p U) : IsConnected U := by
  let := C.az6
  let e : U ≃ₜ byA p :=
    ((kbp C).trans C.aXi).trans Homeomorph.ulift
  let : ConnectedSpace (byA p) :=
    isConnected_iff_connectedSpace.mp (mBd p)
  let : ConnectedSpace U := e.connectedSpace_iff.mpr inferInstance
  exact isConnected_iff_connectedSpace.mpr inferInstance
theorem aair {p : akp} {U : Set M}
    (C : aRl .bcw p U) : ¬ Qg U := by
  intro hU
  let := C.az6
  let e : U ≃ₜ byA p :=
    ((kbp C).trans C.aXi).trans Homeomorph.ulift
  let : CompactSpace U := isCompact_iff_compactSpace.mp hU
  have oq : CompactSpace (byA p) := e.compactSpace
  exact aad3 p
    (isCompact_iff_compactSpace.mpr oq)
variable [Ql (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
omit [T2Space M] in
theorem aais (C : nJ g) : IsConnected C.carrier := by
  cases ayi : C.aqJ with
  | euclidean => exact aaif (ayi ▸ C.aIN)
  | bcw => exact aaiq (ayi ▸ C.aIN)
omit [T2Space M] in
theorem qKm (C : nJ g) : ¬ Qg C.carrier := by
  cases ayi : C.aqJ with
  | euclidean => exact aaig (ayi ▸ C.aIN)
  | bcw => exact aair (ayi ▸ C.aIN)
theorem aadC
    (x : M) (hx : Qg (connectedComponent x)) (C : nJ g) :
    ¬ connectedComponent x ⊆ C.carrier := by
  intro hsub
  have heq : C.carrier = connectedComponent x :=
    Set.Subset.antisymm
      ((aais C).subset_connectedComponent (hsub mem_connectedComponent)) hsub
  exact qKm C (heq.symm ▸ hx)
theorem aadD
    (x : M) (hx : Qg (connectedComponent x)) (C : aKh g) :
    ¬ connectedComponent x ⊆ C.carrier :=
  aaaM x hx C (qKm C.cap)
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
namespace PoincareMT.M38
private instance cDL :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
noncomputable def eZQ : akp → vG :=
  Function.surjInv Quotient.mk_surjective
theorem ka4 (p : akp) :
    Quotient.mk' (eZQ p) = p :=
  Function.surjInv_eq Quotient.mk_surjective p
noncomputable def gQa :
    Qi (Qc ℝ (Fin 3)) akp :=
  bJX.chartedSpaceOfRightInverse
    ka4
theorem aaeR (a b : vG) :
    let e := (bJX.localInverseAt a).trans
      (chartAt (EuclideanSpace ℝ (Fin 3)) a)
    let e' := (bJX.localInverseAt b).trans
      (chartAt (EuclideanSpace ℝ (Fin 3)) b)
    ContDiffOn ℝ ∞ (e.symm.trans e') (e.symm.trans e').source := by
  let sa := bJX.localInverseAt a
  let sb := bJX.localInverseAt b
  let ca := chartAt (EuclideanSpace ℝ (Fin 3)) a
  let cb := chartAt (EuclideanSpace ℝ (Fin 3)) b
  let e := sa.trans ca
  let e' := sb.trans cb
  change ContDiffOn ℝ ∞ (e.symm.trans e') (e.symm.trans e').source
  apply ContMDiffOn.contDiffOn
  intro z hz
  have hz' : z ∈ ca.target ∧ ca.symm z ∈ sa.target ∧
      Quotient.mk' (ca.symm z) ∈ sb.source ∧
      sb (Quotient.mk' (ca.symm z)) ∈ cb.source := by
    simpa only [e, e', OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.trans_target,
      OpenPartialHomeomorph.coe_trans_symm, sa, sb,
      bJX.localInverseAt_symm,
      Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply, and_assoc] using hz
  have hca : ContMDiffAt (𝓡 3) (𝓡 3) ∞ ca.symm z :=
    contMDiffOn_chart_symm.contMDiffAt (ca.open_target.mem_nhds hz'.1)
  have aer : ContMDiffAt (𝓡 3) (𝓡 3) ∞
      (sb ∘ (Quotient.mk' : vG → akp)) (ca.symm z) :=
    (mBl b).contMDiffAt
      ((sb.open_source.preimage continuous_quotient_mk').mem_nhds hz'.2.2.1)
  have hcb : ContMDiffAt (𝓡 3) (𝓡 3) ∞ cb
      (sb (Quotient.mk' (ca.symm z))) :=
    contMDiffOn_chart.contMDiffAt (cb.open_source.mem_nhds hz'.2.2.2)
  have hcomp := (hcb.comp z (aer.comp z hca)).contMDiffWithinAt
    (s := (e.symm.trans e').source)
  simpa only [e, e', OpenPartialHomeomorph.coe_trans,
    OpenPartialHomeomorph.coe_trans_symm, sa, sb,
    bJX.localInverseAt_symm, Function.comp_assoc]
    using hcomp
theorem ka2 :
    letI := gQa
    IsManifold (𝓡 3) ∞ akp := by
  letI := gQa
  apply isManifold_of_contDiffOn (𝓡 3) ∞ akp
  intro e e' he he'
  obtain ⟨p, rfl⟩ := he
  obtain ⟨p', rfl⟩ := he'
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, Function.id_comp, Set.preimage_id, Set.range_id,
    Set.inter_univ] using
    aaeR (eZQ p)
      (eZQ p')
attribute [local instance] gQa ka2
theorem qIi :
    ContMDiff (𝓡 3) (𝓡 3) ∞
      (Quotient.mk' : vG → akp) := by
  intro x
  apply contMDiffAt_iff_target.mpr
  refine ⟨continuous_quotient_mk'.continuousAt, ?_⟩
  let p : akp := Quotient.mk' x
  let a := eZQ p
  let s := bJX.localInverseAt a
  let c := chartAt (Qc ℝ (Fin 3)) a
  have hp : p ∈ s.source ∧ s p ∈ c.source :=
    mem_chart_source (Qc ℝ (Fin 3)) p
  have hs : Qn (𝓡 3) (𝓡 3) ∞
      (s ∘ (Quotient.mk' : vG → akp)) x :=
    (mBl a).contMDiffAt
      ((s.open_source.preimage continuous_quotient_mk').mem_nhds hp.1)
  have hc : Qn (𝓡 3) (𝓡 3) ∞ c (s p) :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hp.2)
  change Qn (𝓡 3) (𝓡 3) ∞
    (c ∘ (s ∘ (Quotient.mk' : vG → akp))) x
  exact hc.comp x hs
theorem aaeS (p : akp) :
    Qn (𝓡 3) (𝓡 3) ∞
      (bJX.localInverseAt (eZQ p)) p := by
  let a := eZQ p
  let s := bJX.localInverseAt a
  let c := chartAt (Qc ℝ (Fin 3)) a
  let e := chartAt (Qc ℝ (Fin 3)) p
  have hp : p ∈ e.source := mem_chart_source _ p
  have hc : s p ∈ c.source := hp.2
  have hcs : Qn (𝓡 3) (𝓡 3) ∞ c.symm (e p) :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source hc))
  have he : Qn (𝓡 3) (𝓡 3) ∞ e p :=
    contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds hp)
  apply (hcs.comp p he).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hp] with y hy
  exact (c.left_inv hy.2).symm
theorem qIh (a : vG) :
    Qm (𝓡 3) (𝓡 3) ∞
      (bJX.localInverseAt a)
      (bJX.localInverseAt a).source := by
  let b := bJX.localInverseAt a
  intro p hp
  let s := bJX.localInverseAt (eZQ p)
  have hs : p ∈ s.source := by
    rw [← ka4 p]
    exact bJX.apply_self_mem_localInverseAt_source
  have heq : (Quotient.mk' (s p) : akp) = p :=
    bJX.apply_localInverseAt_of_mem hs
  have hb : Qn (𝓡 3) (𝓡 3) ∞
      (b ∘ (Quotient.mk' : vG → akp)) (s p) :=
    (mBl a).contMDiffAt
      ((b.open_source.preimage continuous_quotient_mk').mem_nhds (by
        change Quotient.mk' (s p) ∈ b.source
        rw [heq]
        exact hp))
  have hcomp := hb.comp p (aaeS p)
  apply ContMDiffAt.contMDiffWithinAt
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [s.open_source.mem_nhds hs] with y hy
  exact congrArg b
    (bJX.apply_localInverseAt_of_mem hy).symm
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
namespace PoincareMT.M38
variable {Q : Type*} [Qe Q]
  [Qi (Qc ℝ (Fin 3)) Q]
  {p : akp} {U : Set Q}
theorem aael :
    IsQuotientMap ({q : akp | q ≠ p}.restrictPreimage
      (Quotient.mk' : vG → akp)) := by
  let : T2Space akp := gQb
  exact iLn.isQuotientMap.restrictPreimage_isOpen
    (isOpen_ne_fun continuous_id continuous_const)
theorem aaem
    (C : ata Q p U) :
    IsQuotientMap (fun x : {x : vG // Quotient.mk' x ≠ p} =>
      (⟨C.cover x.1, C.image_eq.subset (Set.mem_image_of_mem C.cover x.2)⟩ : U)) := by
  let V : Set vG := {x | Quotient.mk' x ≠ p}
  have hV : IsOpen V := by
    let : T2Space akp := gQb
    exact (isOpen_ne_fun continuous_id continuous_const).preimage continuous_quotient_mk'
  have hlocal := C.aHq.isLocalHomeomorphOn
  have hopen : IsOpenMap (fun x : V => C.cover x.1) := by
    apply IsOpenMap.of_nhds_le
    intro x
    rw [show (fun x : V => C.cover x.1) = C.cover ∘ Subtype.val from rfl,
      ← Filter.map_map, hV.isOpenEmbedding_subtypeVal.map_nhds_eq,
      hlocal.map_nhds_eq x.2]
  apply (hopen.codRestrict _).isQuotientMap
    (C.aHq.contMDiffOn.continuousOn.domRestrict.subtype_mk _)
  intro y
  obtain ⟨x, hx, he⟩ := C.image_eq.symm.subset y.2
  exact ⟨⟨x, hx⟩, Subtype.ext he⟩
theorem qIz
    (C : ata Q p U) :
    ∃ e : byA p ≃ₜ U,
      ∀ (x : vG) (hx : Quotient.mk' x ≠ p),
        (e ⟨Quotient.mk' x, hx⟩).1 = C.cover x := by
  let V := {x : vG // Quotient.mk' x ≠ p}
  let q : V → byA p :=
    fun x => ⟨Quotient.mk' x.1, x.2⟩
  let c : V → U := fun x =>
    ⟨C.cover x.1, C.image_eq.subset (Set.mem_image_of_mem C.cover x.2)⟩
  have hq : IsQuotientMap q := aael
  have hc : IsQuotientMap c := aaem C
  have abD (x y : V) : c x = c y ↔ q x = q y := by
    change (Subtype.mk (C.cover x.1) _ = Subtype.mk (C.cover y.1) _) ↔
      (Subtype.mk (Quotient.mk' x.1) _ = Subtype.mk (Quotient.mk' y.1) _)
    rw [Subtype.mk.injEq, Subtype.mk.injEq, C.fibers x.1 y.1 x.2 y.2]
    exact (Quotient.eq : (Quotient.mk' x.1 : akp) = Quotient.mk' y.1 ↔
      x.1 = y.1 ∨ x.1 = -y.1).symm
  let f : byA p → U := c ∘ Function.surjInv hq.surjective
  have hcomp (x : V) : f (q x) = c x := by
    exact (abD _ x).mpr (Function.surjInv_eq hq.surjective (q x))
  have hfinj : Function.Injective f := by
    intro x y hxy
    have hh := (abD (Function.surjInv hq.surjective x)
      (Function.surjInv hq.surjective y)).mp hxy
    simpa only [Function.surjInv_eq] using hh
  have hfsurj : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := hc.surjective y
    exact ⟨q x, hcomp x⟩
  have qIA : IsQuotientMap f := by
    apply hq.of_comp_isQuotientMap
    simpa only [show f ∘ q = c from funext hcomp] using hc
  let e := (Equiv.ofBijective f ⟨hfinj, hfsurj⟩).toHomeomorphOfContinuousOpen
    qIA.continuous ((isHomeomorph_iff_isQuotientMap_injective.mpr
      ⟨qIA, hfinj⟩).isOpenMap)
  exact ⟨e, fun x hx => congrArg Subtype.val (hcomp ⟨x, hx⟩)⟩
noncomputable def f5h
    (C : ata Q p U) :
    byA p ≃ₜ U :=
  Classical.choose (qIz C)
theorem qIB
    (C : ata Q p U)
    (x : vG) (hx : Quotient.mk' x ≠ p) :
    (f5h C ⟨Quotient.mk' x, hx⟩).1 = C.cover x :=
  Classical.choose_spec (qIz C) x hx
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
namespace PoincareMT.M38
private instance aaei : Nonempty e8 := by
  let : Nonempty aZ :=
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp))
      (0 : Qc ℝ (Fin 3)) (zero_le_one : (0 : ℝ) ≤ 1)).nonempty.to_subtype
  infer_instance
variable {Q : Type*} [Qe Q]
  [Qi (Qc ℝ (Fin 3)) Q]
  (C : bhy Q)
noncomputable def iLp : Q → e8 :=
  Function.invFunOn C.collar (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1)
theorem aaej :
    Set.LeftInvOn (iLp C) C.collar
      (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) :=
  C.dck.leftInvOn_invFunOn
theorem qIx {y : Q}
    (hy : y ∈ C.collar '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1)) :
    iLp C y ∈ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1 :=
  Function.invFunOn_mem hy
theorem qIy :
    Set.LeftInvOn C.collar (iLp C)
      (C.collar '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1)) :=
  fun _ hy => Function.invFunOn_eq hy
theorem aaek :
    Qm (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (iLp C)
      (C.collar '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1)) := by
  rintro y ⟨x, hx, hxy⟩
  let hlocal := C.dSY ⟨x, hx⟩
  let s := hlocal.localInverse
  have hy : y ∈ s.source := hxy ▸ hlocal.localInverse_mem_source
  have hsy : s y = x := by
    rw [← hxy]
    exact hlocal.localInverse_left_inv hlocal.localInverse_mem_target
  have hs : Qn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ s y :=
    hlocal.contmdiffOn_localInverse.contMDiffAt (s.open_source.mem_nhds hy)
  have hD : IsOpen ((Set.univ : Set aZ) ×ˢ Set.Ioo (-1 : ℝ) 1) :=
    isOpen_univ.prod isOpen_Ioo
  have hsd : s y ∈ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1 := hsy ▸ hx
  have hn : ∀ᶠ z in 𝓝 y, s z ∈ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1 :=
    hs.continuousAt.preimage_mem_nhds (hD.mem_nhds hsd)
  apply (hs.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [s.open_source.mem_nhds hy, hn] with z hz hsz
  have bIw : z ∈ C.collar '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) :=
    ⟨s z, hsz, hlocal.localInverse_right_inv hz⟩
  apply C.dck (qIx C bIw) hsz
  rw [qIy C bIw, hlocal.localInverse_right_inv hz]
noncomputable def gQd :
    PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e8 Q ∞ where
  toFun := C.collar
  invFun := iLp C
  source := Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1
  target := C.collar '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1)
  map_source' := fun _ hx => Set.mem_image_of_mem C.collar hx
  map_target' := fun {_} hy => qIx C hy
  left_inv' := aaej C
  right_inv' := qIy C
  open_source := isOpen_univ.prod isOpen_Ioo
  open_target := C.bMk
  contMDiffOn_toFun := C.dSY.contMDiffOn
  contMDiffOn_invFun := aaek C
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
private noncomputable def cLm :
    Diffeomorph (𝓡 3) (𝓡 3) cZ cZ ∞ :=
  f47.trans
    ((LinearEquiv.smulOfNeZero ℝ cZ (3 / 2 : ℝ)
      (by norm_num)).toContinuousLinearEquiv.toDiffeomorph)
private theorem qGP (x : cZ) :
    cLm x = (3 / 2 : ℝ) • f47 x := rfl
private theorem aabb (x : cZ) :
    ‖cLm x‖ = (3 / 2) * coH ‖x‖ := by
  rw [qGP, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), qGF]
private theorem aabc :
    coH (7 / 8) = 17 / 18 := by
  have h := kaz (s := 1 / 8) (by norm_num)
  norm_num at h
  exact h
private theorem iK0 {a : ℝ} (ha8 : a ≤ 1 / 8) : a < 1 := by
  linarith
private theorem qGQ {a : ℝ} (ha : 0 < a) (ha8 : a ≤ 1 / 8)
    {z : e8} (hz : z ∈ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) :
    17 / 12 < ‖cLm (bM8 1 a z)‖ ∧
      ‖cLm (bM8 1 a z)‖ < 45 / 28 := by
  have h := dXc ha (iK0 ha8) hz
  have hlo : 7 / 8 < ‖bM8 1 a z‖ := by linarith [h.1]
  have hhi : ‖bM8 1 a z‖ < 9 / 8 := by linarith [h.2]
  have hl := coH.strictMono hlo
  have hu := coH.strictMono hhi
  rw [aabc] at hl
  rw [qGD] at hu
  rw [aabb]
  constructor <;> linarith
variable {A : l5.{u}}
noncomputable def cLn (C : ahm A) (a : ℝ)
    (z : e8) : A.carrier :=
  C.map (cLm (bM8 1 a z))
noncomputable def mAA (C : ahm A) (a : ℝ)
    (y : A.carrier) : e8 :=
  eZG 1 a (cLm.symm (C.inverse y))
variable (C : ahm A) {a : ℝ} (ha : 0 < a) (ha8 : a ≤ 1 / 8)
include ha ha8
theorem iK1 {z : e8}
    (hz : z ∈ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) :
    cLm (bM8 1 a z) ∈ Metric.ball 0 2 := by
  rw [Metric.mem_ball, dist_zero_right]
  have h := (qGQ ha ha8 hz).2
  linarith
theorem iK2 {z : e8}
    (hz : z ∈ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) :
    C.inverse (cLn C a z) =
      cLm (bM8 1 a z) :=
  C.tA (iK1 ha ha8 hz)
theorem aabd {z : e8}
    (hz : z ∈ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) :
    17 / 12 < ‖C.inverse (cLn C a z)‖ ∧
      ‖C.inverse (cLn C a z)‖ < 45 / 28 := by
  rw [iK2 C ha ha8 hz]
  exact qGQ ha ha8 hz
theorem mAB :
    Set.LeftInvOn (mAA C a) (cLn C a)
      (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) := by
  intro z hz
  change eZG 1 a (cLm.symm
    (C.inverse (cLn C a z))) = z
  rw [iK2 C ha ha8 hz,
    cLm.symm_apply_apply]
  exact qGl ha (iK0 ha8) hz
theorem aabe :
    Qm ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (cLn C a)
      (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) :=
  C.agA.comp
    (cLm.contMDiff.comp (qGj 1 a)).contMDiffOn
      (fun _ hz => iK1 ha ha8 hz)
theorem aabf :
    Qm (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (mAA C a)
      (cLn C a '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1)) := by
  have hsub : cLn C a '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) ⊆
      C.map '' Metric.ball 0 2 := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, iK1 ha ha8 hz, rfl⟩
  apply (qGk 1 a).comp
    (cLm.symm.contMDiff.comp_contMDiffOn
      (C.yF.mono hsub))
  rintro _ ⟨z, hz, rfl⟩
  change cLm.symm
    (C.inverse (cLn C a z)) ≠ 0
  rw [iK2 C ha ha8 hz,
    cLm.symm_apply_apply]
  apply norm_pos_iff.mp
  have h := (dXc ha (iK0 ha8) hz).1
  linarith
theorem aabg :
    IsOpen (cLn C a '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1)) := by
  let S : Set cZ := {x | 1 - a < ‖x‖ ∧ ‖x‖ < 1 + a}
  have hS : IsOpen S := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hV : IsOpen (cLm '' S) :=
    cLm.toHomeomorph.isOpenMap S hS
  have hsub : cLm '' S ⊆ Metric.ball 0 2 := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ bM8 1 a '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) := by
      rw [mAs ha (iK0 ha8)]
      exact hx
    obtain ⟨z, hz, rfl⟩ := hx'
    exact iK1 ha ha8 hz
  change IsOpen ((C.map ∘ cLm ∘ bM8 1 a) '' _)
  rw [Set.image_comp, Set.image_comp, mAs ha (iK0 ha8)]
  exact iKK Metric.isOpen_ball C.agA C.yF
    C.tA hV hsub
noncomputable def cLo :
    PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e8 A.carrier ∞ where
  toFun := cLn C a
  invFun := mAA C a
  source := Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1
  target := cLn C a '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1)
  map_source' := fun z hz => ⟨z, hz, rfl⟩
  map_target' := by
    rintro y ⟨z, hz, rfl⟩
    rw [mAB C ha ha8 hz]
    exact hz
  left_inv' := mAB C ha ha8
  right_inv' := by
    rintro y ⟨z, hz, rfl⟩
    exact congrArg (cLn C a)
      (mAB C ha ha8 hz)
  open_source := isOpen_univ.prod isOpen_Ioo
  open_target := aabg C ha ha8
  contMDiffOn_toFun := aabe C ha ha8
  contMDiffOn_invFun := aabf C ha ha8
theorem aabh :
    (cLo C ha ha8).source = Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1 := rfl
theorem mAC (z : e8) :
    cLo C ha ha8 z = cLn C a z := rfl
theorem qGR {z : e8}
    (hz : z ∈ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) :
    C.inverse (cLn C a z) =
      ((3 / 2) * ((1 + a * z.2 / 2) / (1 + a * z.2))) • z.1.val := by
  have hrad : 0 < 1 - a * z.2 := by
    have h := mul_lt_mul_of_pos_left hz.2.2 ha
    linarith
  have cQ : |a * z.2| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_pos ha]
    have h := mul_lt_mul_of_pos_left (abs_lt.mpr hz.2) ha
    linarith
  rw [iK2 C ha ha8 hz,
    qGP]
  change (3 / 2 : ℝ) • f47 ((1 - a * z.2) • z.1.val) = _
  rw [qGH z.1 hrad, kaz cQ, smul_smul]
theorem qGS {z : e8}
    (hz : z ∈ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) :
    cLn C a z =
      C.map (((3 / 2) * ((1 + a * z.2 / 2) / (1 + a * z.2))) • z.1.val) := by
  have h := qGR C ha ha8 hz
  rw [iK2 C ha ha8 hz] at h
  exact congrArg C.map h
theorem aabi (z : aZ) {s : ℝ}
    (hs : s ∈ Set.Ioo (-1 : ℝ) 0) :
    cLo C ha ha8 (z, s) =
      (eZK C ha ha8).map ((1 - s) • z.val) := by
  rw [mAC,
    qGS C ha ha8
      (show (z, s) ∈ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1 from
        ⟨Set.mem_univ _, hs.1, by linarith [hs.2]⟩),
    aabj C ha ha8 z hs]
theorem aabk (p : aqG.{u}.carrier)
    (z : aZ) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    (bBj p).map
      (C.inverse (cLo C ha ha8 (z, s))) =
        (cDK p ha ha8).map
          ((1 + s) • ((dHu p).symm z).val) := by
  rw [mAC,
    qGR C ha ha8
      (show (z, s) ∈ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1 from
        ⟨Set.mem_univ _, by linarith [hs.1], hs.2⟩),
    qGT p ha ha8 z hs]
theorem qGU (z : aZ) :
    cLo C ha ha8 (z, 0) = C.map ((3 / 2 : ℝ) • z.val) := by
  rw [mAC]
  simpa using qGS C ha ha8
    (show (z, 0) ∈ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1 by constructor <;> simp)
theorem kaB :
    cLo C ha ha8 '' (Set.univ ×ˢ ({0} : Set ℝ)) =
      C.map '' Metric.sphere 0 (3 / 2) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨z, s⟩, hz, rfl⟩
    have hs : s = 0 := hz.2
    rw [hs, qGU C ha ha8 z]
    refine ⟨(3 / 2 : ℝ) • z.val, ?_, rfl⟩
    simp [norm_smul]
  · rintro _ ⟨x, hx, rfl⟩
    have hnorm : ‖x‖ = 3 / 2 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hx
    refine ⟨(aAq x, 0), ⟨Set.mem_univ _, rfl⟩, ?_⟩
    rw [qGU C ha ha8, ← hnorm, cLi]
theorem aabl :
    Disjoint (cLo C ha ha8 '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1))
      (C.map '' Metric.ball 0 1) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨z, hz, rfl⟩ ⟨x, hx, heq⟩
  have heq' := congrArg C.inverse heq
  rw [C.tA (Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2) hx)] at heq'
  have hnorm : ‖x‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
  have hbound := (aabd C ha ha8 hz).1
  change x = C.inverse (cLn C a z) at heq'
  rw [← heq'] at hbound
  linarith
theorem qGV :
    Disjoint (cLo C ha ha8 '' (Set.univ ×ˢ ({0} : Set ℝ)))
      ((C.map '' Metric.ball 0 (3 / 2)) ∪ (eZK C ha ha8).closedBallᶜ) := by
  rw [kaB]
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, hx, rfl⟩ (hinner | o9)
  · obtain ⟨y, hy, heq⟩ := hinner
    have hxnorm : ‖x‖ = 3 / 2 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hx
    have apn : x ∈ Metric.ball 0 2 := by
      simp only [Metric.mem_ball, dist_zero_right, hxnorm]
      norm_num
    have azk : y ∈ Metric.ball 0 2 := Metric.ball_subset_ball (by norm_num) hy
    have hyx : y = x := C.tA.injOn azk apn heq
    have cRs : ‖y‖ < 3 / 2 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hy
    rw [hyx, hxnorm] at cRs
    exact (lt_irrefl _ cRs)
  · apply o9
    rw [kaC]
    refine ⟨x, ?_, rfl⟩
    have hxnorm : ‖x‖ = 3 / 2 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hx
    simpa only [Metric.mem_closedBall, dist_zero_right, hxnorm] using
      (le_rfl : (3 / 2 : ℝ) ≤ 3 / 2)
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
namespace PoincareMT.M38
theorem qHQ
    (Q : l5) [CompactSpace Q.carrier] (B : aYj Q)
    (D : Diffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e8
      (c4g Q B.projection B.a12).carrier ∞)
    (a : (c4g Q B.projection B.a12).carrier) :
    let q := dsK Q B.projection B.a12
    IsCompact (closure (connectedComponentIn
      (q ⁻¹' (range (fun z : aZ => q (D (z, 0))))ᶜ) a)) := by
  let A := c4g Q B.projection B.a12
  let q := dsK Q B.projection B.a12
  let h := fr8 Q B.projection B.a12
  let : AddAction ℤ A.carrier := inferInstanceAs (AddAction ℤ (a03 B.projection))
  let : ContinuousConstVAdd ℤ A.carrier :=
    inferInstanceAs (ContinuousConstVAdd ℤ (a03 B.projection))
  let : ConnectedSpace aZ := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (E := cZ)
      (Module.one_lt_rank_of_one_lt_finrank (by simp)) _ zero_le_one)
  obtain ⟨T, hT⟩ := mA5 Q B
  apply qEC T.toHomeomorph D.toHomeomorph h
    (a03.qFB B.projection B.cSw) hT
    (fun n => Homeomorph.vadd n) (fun n x => a03.z8P B.projection n x)
    isPreconnected_connectedComponentIn
  intro n
  apply disjoint_left.mpr
  rintro y hy ⟨z, rfl⟩
  have hout := connectedComponentIn_subset
    (q ⁻¹' (range (fun z : aZ => q (D (z, 0))))ᶜ) a hy
  apply hout
  exact ⟨z, (a03.qFv B.projection n (D (z, 0))).symm⟩
theorem aacY
    (Q : l5) [CompactSpace Q.carrier] (B : aYj Q)
    (D : Diffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e8
      (c4g Q B.projection B.a12).carrier ∞)
    (a : (c4g Q B.projection B.a12).carrier) :
    let q := dsK Q B.projection B.a12
    InjOn q (connectedComponentIn
      (q ⁻¹' (range (fun z : aZ => q (D (z, 0))))ᶜ) a) :=
  a03.z8L
    B.projection B.cSw _ a (qHQ Q B D a)
end PoincareMT.M38
end
section
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT
variable {M : Type u} [Qe M] [MeasurableSpace M] [BorelSpace M]
  [Qi (Qc ℝ (Fin 3)) M]
  [Ql (𝓡 3) ∞ M] [T2Space M] [T3Space M]
  [SecondCountableTopology M]
  {N : aPs (M := M)}
theorem z4k
    (I : bf9 N) (L : bGE I)
    (e : bpg I L) :
    Nonempty (c4a (f4C I L e)
      (I.global.certificate.flow.slice (a13 I L e).blz)) := by
  classical
  refine (wellFounded_gt (α := bpg I L)).induction
    (C := fun e => Nonempty (c4a (f4C I L e)
      (I.global.certificate.flow.slice (a13 I L e).blz))) e ?_
  intro e ih
  by_cases heH : e.1 = I.b2J.bWV
  · let R := c4a.z4v (a13 I L e).conclusion.reconstruction
    exact ⟨R.reindex (qC4 I L e heH)
      (z4w I L e heH)⟩
  · have z4x : e.1 < I.b2J.bWV :=
      lt_of_le_of_ne (f2B I L e) heH
    obtain ⟨e', horder, aFM⟩ := qC5 I L e z4x
    obtain ⟨R⟩ := ih e' horder
    have hpred : (a13 I L e').predecessor = e.1 :=
      qC6 (a13 I L e') (eX8 I L e)
        horder aFM
    let d : Diffeomorph (𝓡 3) (𝓡 3)
        (I.global.certificate.flow.slice (a13 I L e').blz).carrier
        (I.global.certificate.flow.slice e.1).carrier ∞ := by
      rw [← hpred]
      exact (a13 I L e').iGC.symm
    let z4y := R.cUj d
    let z4z := (a13 I L e).conclusion.substitute z4y
      (fun j => z4A I L j.1)
    exact ⟨z4z.reindex (qC7 I L e e' horder aFM)
      (z4B I L e e' horder aFM)⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology Manifold
open Poincare.Topology.Plane.Curves
namespace PoincareMT.Topology.Surface
private theorem adN8
    {f : ℝ → Qc ℝ (Fin 2)}
    (L : Qc ℝ (Fin 2) ≃L[ℝ] (ℝ × ℝ))
    (G : Qa ℝ ℝ) {h : ℝ → ℝ}
    (hG : ContDiffOn ℝ ∞ G G.source) (hh : ContDiffOn ℝ ∞ h G.target)
    (r7 : ∀ t ∈ G.source, L (f t) = (G t, h (G t)))
    {t : ℝ} (ht : t ∈ G.source) (hf : DifferentiableAt ℝ f t) :
    L (deriv f t) = deriv G t • ((1 : ℝ), deriv h (G t)) := by
  have hdG := ((hG t ht).contDiffAt (G.open_source.mem_nhds ht)).differentiableAt (by simp)
  have hdh := ((hh (G t) (G.map_source ht)).contDiffAt
    (G.open_target.mem_nhds (G.map_source ht))).differentiableAt (by simp)
  have cNY := L.hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt
  have cqI := hdG.hasDerivAt.prodMk (hdh.hasDerivAt.comp t hdG.hasDerivAt)
  have heq : (L ∘ f) =ᶠ[𝓝 t] (fun u => (G u, h (G u))) :=
    Filter.mem_of_superset (G.open_source.mem_nhds ht) (r7 ·)
  have hderiv := cNY.unique (cqI.congr_of_eventuallyEq heq)
  change L (deriv f t) = (deriv G t, deriv h (G t) * deriv G t) at hderiv
  rw [hderiv]
  ext <;> simp [smul_eq_mul, mul_comm]
private theorem adN9
    {f : ℝ → Qc ℝ (Fin 2)}
    (L : Qc ℝ (Fin 2) ≃L[ℝ] (ℝ × ℝ))
    (G : Qa ℝ ℝ) {h : ℝ → ℝ}
    (hG : ContDiffOn ℝ ∞ G G.source) (hh : ContDiffOn ℝ ∞ h G.target)
    (r7 : ∀ t ∈ G.source, L (f t) = (G t, h (G t)))
    {t : ℝ} (ht : t ∈ G.source) (hf : DifferentiableAt ℝ f t)
    (aAx : 0 < (L (deriv f t)).1)
    (ℓ : Qc ℝ (Fin 2) →L[ℝ] ℝ) (terminal : Bool)
    (hsign : if terminal then ℓ (deriv f t) < 0 else 0 < ℓ (deriv f t)) :
    if terminal then (ℓ.comp L.symm.toContinuousLinearMap) (1, deriv h (G t)) < 0
    else 0 < (ℓ.comp L.symm.toContinuousLinearMap) (1, deriv h (G t)) := by
  have hd := adN8 L G hG hh r7 ht hf
  have hdG : 0 < deriv G t := by
    have h := congrArg Prod.fst hd
    simp only [Prod.smul_mk, smul_eq_mul, mul_one] at h
    exact h ▸ aAx
  have heq : ℓ (deriv f t) =
      deriv G t * (ℓ.comp L.symm.toContinuousLinearMap) (1, deriv h (G t)) := by
    have h := congrArg (fun z => ℓ (L.symm z)) hd
    simpa only [L.symm_apply_apply, map_smul, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] using h
  rw [heq] at hsign
  cases terminal
  · exact (mul_pos_iff_of_pos_left hdG).mp hsign
  · exact neg_of_mul_neg_right hsign hdG.le
private theorem adOa
    {C : Set (ℝ × ℝ)} (hC : IsClosed C) {h : ℝ → ℝ} {x u w : ℝ}
    (hx : (x, h x) ∉ C) (adx : 0 < w - deriv h x * u) (terminal : Bool) :
    ∃ (ℓ : (ℝ × ℝ) →L[ℝ] ℝ) (W : Set (ℝ × ℝ)),
      IsOpen W ∧ (x, h x) ∈ W ∧ ℓ (u, w) = 0 ∧
      (if terminal then ℓ (1, deriv h x) < 0 else 0 < ℓ (1, deriv h x)) ∧
      ∀ q ∈ C ∩ W, ℓ (q - (x, h x)) ≤ 0 := by
  let N : (ℝ × ℝ) →L[ℝ] ℝ :=
    w • ContinuousLinearMap.fst ℝ ℝ ℝ - u • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hN (q : ℝ × ℝ) : N q = w * q.1 - u * q.2 := rfl
  have hzero : N (u, w) = 0 := by rw [hN]; ring
  have hpos : 0 < N (1, deriv h x) := by
    rw [hN]
    nlinarith only [adx]
  refine ⟨if terminal then -N else N, Cᶜ, hC.isOpen_compl, hx, ?_, ?_, ?_⟩
  · cases terminal <;> simp [hzero]
  · cases terminal <;> simp [hpos]
  · rintro q ⟨hq, hq'⟩
    exact False.elim (hq' hq)
namespace afO
universe u
variable {M : Type u} [Qe M] [T2Space M]
  [Qi (Qc ℝ (Fin 2)) M] [Ql (𝓡 2) ∞ M]
variable (D : afO (M := M))
section nxL
variable
    {P : ∀ p : D.vertices, aeO D.radius (p : M)}
    (region : D.vertices → Bool × Bool → D.regions) (chart : D.regions → M)
    (B : ∀ p, aeO.aqm (P p)
      (fun s => chart (region p s))) (R : D.regions)
    (L : Qc ℝ (Fin 2) ≃L[ℝ] (ℝ × ℝ))
def cjP : Set (ℝ × ℝ) :=
  L '' ((chartAt (Qc ℝ (Fin 2)) (chart R)) '' D.aYG B region R)
omit [T2Space M] in
theorem r31 : IsClosed (D.cjP region chart B R L) :=
  L.toHomeomorph.isClosedMap _ (D.adOb region chart B R)
omit [T2Space M] in
theorem adOc (a : D.ajr)
    (cut : D.ajr → Bool → ℝ)
    (kO : Disjoint (⋃ p, ⋃ s, ((B p).face s).carrier)
      ((D.edge a.1 a.2).map '' Ioo (cut a false) (1 - cut a true)))
    {α β : ℝ} (hα : cut a false ≤ α) (hβ : β ≤ 1 - cut a true)
    (G : Qa ℝ ℝ) {h : ℝ → ℝ}
    (hI : Icc α β ⊆ G.source)
    (hsource : G.source ⊆ (D.edge a.1 a.2).map ⁻¹'
      (chartAt (Qc ℝ (Fin 2)) (chart R)).source)
    (himage : G '' Icc α β = Icc (G α) (G β))
    (r7 : ∀ t ∈ G.source,
      L (chartAt (Qc ℝ (Fin 2)) (chart R) ((D.edge a.1 a.2).map t)) =
        (G t, h (G t))) :
    ∀ x ∈ Ioo (G α) (G β), (x, h x) ∉ D.cjP region chart B R L := by
  intro x hx hmem
  have hxI : x ∈ G '' Icc α β := himage.symm ▸ Ioo_subset_Icc_self hx
  obtain ⟨t, ht, htx⟩ := hxI
  have hta : t ≠ α := fun he => (ne_of_gt hx.1) (htx.symm.trans (congrArg G he))
  have htb : t ≠ β := fun he => (ne_of_lt hx.2) (htx.symm.trans (congrArg G he))
  have htopen : t ∈ Ioo (cut a false) (1 - cut a true) :=
    ⟨hα.trans_lt (lt_of_le_of_ne ht.1 (Ne.symm hta)),
      (lt_of_le_of_ne ht.2 htb).trans_le hβ⟩
  obtain ⟨z, ⟨q, hq, rfl⟩, nxM⟩ := hmem
  have r33 := r7 t (hI ht)
  rw [htx] at r33
  have hqe : q = (D.edge a.1 a.2).map t :=
    (chartAt (Qc ℝ (Fin 2)) (chart R)).injOn
      (D.kAh region chart B R hq) (hsource (hI ht))
      (L.injective (nxM.trans r33.symm))
  exact disjoint_left.mp kO
    (D.nxN B region R hq) ⟨t, htopen, hqe.symm⟩
omit [T2Space M] in
theorem adOd (a : D.ajr)
    (cut : D.ajr → Bool → ℝ)
    (kO : Disjoint (⋃ p, ⋃ s, ((B p).face s).carrier)
      ((D.edge a.1 a.2).map '' Ioo (cut a false) (1 - cut a true)))
    (G : Qa ℝ ℝ) {h : ℝ → ℝ}
    (hsource : G.source ⊆ (D.edge a.1 a.2).map ⁻¹'
      (chartAt (Qc ℝ (Fin 2)) (chart R)).source)
    (r7 : ∀ t ∈ G.source,
      L (chartAt (Qc ℝ (Fin 2)) (chart R) ((D.edge a.1 a.2).map t)) =
        (G t, h (G t)))
    {t : ℝ} (ht : t ∈ G.source) (civ : t ∈ Ioo (cut a false) (1 - cut a true)) :
    (G t, h (G t)) ∉ D.cjP region chart B R L := by
  rintro ⟨z, ⟨q, hq, rfl⟩, nxM⟩
  have hqe : q = (D.edge a.1 a.2).map t :=
    (chartAt (Qc ℝ (Fin 2)) (chart R)).injOn
      (D.kAh region chart B R hq) (hsource ht)
      (L.injective (nxM.trans (r7 t ht).symm))
  exact disjoint_left.mp kO
    (D.nxN B region R hq) ⟨t, civ, hqe.symm⟩
omit [T2Space M] in
theorem r34 (a : D.ajr)
    (cut : D.ajr → Bool → ℝ)
    (kO : Disjoint (⋃ p, ⋃ s, ((B p).face s).carrier)
      ((D.edge a.1 a.2).map '' Ioo (cut a false) (1 - cut a true)))
    (G : Qa ℝ ℝ) {h : ℝ → ℝ}
    (hsource : G.source ⊆ (D.edge a.1 a.2).map ⁻¹'
      (chartAt (Qc ℝ (Fin 2)) (chart R)).source)
    (r7 : ∀ t ∈ G.source,
      L (chartAt (Qc ℝ (Fin 2)) (chart R) ((D.edge a.1 a.2).map t)) =
        (G t, h (G t)))
    {t u w : ℝ} (ht : t ∈ G.source) (civ : t ∈ Ioo (cut a false) (1 - cut a true))
    (adx : 0 < w - deriv h (G t) * u) (terminal : Bool) :
    ∃ (ℓ : (ℝ × ℝ) →L[ℝ] ℝ) (W : Set (ℝ × ℝ)),
      IsOpen W ∧ (G t, h (G t)) ∈ W ∧ ℓ (u, w) = 0 ∧
      (if terminal then ℓ (1, deriv h (G t)) < 0 else 0 < ℓ (1, deriv h (G t))) ∧
      ∀ q ∈ D.cjP region chart B R L ∩ W,
        ℓ (q - (G t, h (G t))) ≤ 0 :=
  adOa (D.r31 region chart B R L)
    (D.adOd region chart B R L a cut kO G hsource r7 ht civ)
    adx terminal
theorem adOe
    (hdisjoint : ∀ p q, p ≠ q → Disjoint (P p).carrier (P q).carrier)
    (aus : ∀ p i, (P p).ab0 i ⊆ connectedComponentIn
      (acU D.centers D.radius)ᶜ (region p i))
    (hclosed : ∀ p i, (P p).a3F i ⊆ closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ (region p i)))
    (p : D.vertices) (a : D.ajr) (terminal : Bool) {cut : ℝ}
    (j8 : cut ∈ Ioo (0 : ℝ) 1) {i j : Bool × Bool} (hij : i ≠ j)
    (k : Fin 3) (hk : k = 1 ∨ k = 2)
    (j6 : ∀ s, s = i ∨ s = j →
      (((B p).face s).boundary k).map 1 = D.ahk a terminal cut)
    (biy : ∀ s, s = i ∨ s = j → ∃ A : OpenPartialHomeomorph ℝ ℝ,
      A (B p).scale = cut ∧ Icc 0 (B p).scale ⊆ A.source ∧
      StrictMonoOn A A.source ∧ ContDiffOn ℝ ∞ A A.source ∧
      ∀ u ∈ Icc 0 (B p).scale, D.ahk a terminal (A u) =
        (P p).aBb s (if k = 1 then (0, u) else (u, 0)))
    (hR : R = D.biG a ∨ R = D.biH a)
    (G : OpenPartialHomeomorph ℝ ℝ) {h : ℝ → ℝ}
    (hG : ContDiffOn ℝ ∞ G G.source) (hh : ContDiffOn ℝ ∞ h G.target)
    (hsource : G.source ⊆ (D.edge a.1 a.2).map ⁻¹'
      (chartAt (EuclideanSpace ℝ (Fin 2)) (chart R)).source)
    (r7 : ∀ t ∈ G.source,
      L (chartAt (EuclideanSpace ℝ (Fin 2)) (chart R) ((D.edge a.1 a.2).map t)) =
        (G t, h (G t)))
    (ht : (if terminal then 1 - cut else cut) ∈ G.source)
    (aAx : 0 < (L (deriv
      (chartAt (EuclideanSpace ℝ (Fin 2)) (chart R) ∘ (D.edge a.1 a.2).map)
        (if terminal then 1 - cut else cut))).1) :
    let t := if terminal then 1 - cut else cut
    ∃ (s : Bool × Bool) (ℓ : (ℝ × ℝ) →L[ℝ] ℝ) (W : Set (ℝ × ℝ)),
      (s = i ∨ s = j) ∧ region p s = R ∧ IsOpen W ∧ (G t, h (G t)) ∈ W ∧
      (if terminal then ℓ (1, deriv h (G t)) < 0 else 0 < ℓ (1, deriv h (G t))) ∧
      ℓ (L ((B p).aC0 s (0, (B p).scale) -
        (B p).aC0 s ((B p).scale, 0))) = 0 ∧
      (∀ r : ℝ, ℓ (L ((1 - r) • (B p).aC0 s ((B p).scale, 0) +
        r • (B p).aC0 s (0, (B p).scale)) - (G t, h (G t))) = 0) ∧
      ∀ z ∈ D.cjP region chart B R L ∩ W,
        ℓ (z - (G t, h (G t))) ≤ 0 := by
  let c := chartAt (EuclideanSpace ℝ (Fin 2)) (chart R)
  let t := if terminal then 1 - cut else cut
  obtain ⟨s, ℓ, W, hs, hsR, hW, hqW, _, hsign, ahd, hsep⟩ :=
    D.adOf P region chart B hdisjoint aus hclosed
      p a terminal j8 hij k hk j6 biy R hR
  let m := ℓ.comp L.symm.toContinuousLinearMap
  have hm (z : EuclideanSpace ℝ (Fin 2)) : m (L z) = ℓ z := by
    simp only [m, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      L.symm_apply_apply]
  have hbase : L (c (D.ahk a terminal cut)) = (G t, h (G t)) := by
    cases terminal <;> exact r7 _ ht
  have hf : DifferentiableAt ℝ (c ∘ (D.edge a.1 a.2).map) t := by
    have hc : ContDiffOn ℝ ∞ (c ∘ (D.edge a.1 a.2).map)
        ((D.edge a.1 a.2).map ⁻¹' c.source) :=
      ((contMDiffOn_chart (I := 𝓡 2) (n := ∞) (x := chart R)).comp
        (D.c8n a).contMDiffOn (fun _ ht => ht)).contDiffOn
    exact ((hc t (hsource ht)).contDiffAt
      ((c.open_source.preimage (D.c8n a).continuous).mem_nhds
        (hsource ht))).differentiableAt (by simp)
  have d4C : if terminal then ℓ (deriv (c ∘ (D.edge a.1 a.2).map) t) < 0
      else 0 < ℓ (deriv (c ∘ (D.edge a.1 a.2).map) t) := by
    cases terminal <;> exact hsign
  have adOg := adN9 L G hG hh r7 ht hf aAx ℓ terminal d4C
  refine ⟨s, m, L '' W, hs, hsR, L.toHomeomorph.isOpenMap W hW,
    ⟨c (D.ahk a terminal cut), hqW, hbase⟩, adOg, ?_, ?_, ?_⟩
  · rw [hm]
    have h0 := ahd 0
    have h1 := ahd 1
    simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add] at h0 h1
    have he : (B p).aC0 s (0, (B p).scale) -
        (B p).aC0 s ((B p).scale, 0) =
        ((B p).aC0 s (0, (B p).scale) - c (D.ahk a terminal cut)) -
        ((B p).aC0 s ((B p).scale, 0) - c (D.ahk a terminal cut)) := by
      module
    rw [he, map_sub, h0, h1, sub_self]
  · intro r
    rw [← hbase, ← map_sub, hm]
    exact ahd r
  · rintro z ⟨⟨v, hv, rfl⟩, w, hw, hwv⟩
    have hvW : v ∈ W := L.injective hwv ▸ hw
    rw [← hbase, ← map_sub, hm]
    exact hsep v ⟨hv, hvW⟩
theorem adOh
    (hdisjoint : ∀ p q, p ≠ q → Disjoint (P p).carrier (P q).carrier)
    (hlocal : ∀ p q, q ∈ (P p).carrier →
      (q ∈ acU D.centers D.radius ↔ q ∈ (P p).circles))
    (cut : D.ajr → Bool → ℝ)
    (j8 : ∀ a b, cut a b ∈ Ioo (0 : ℝ) (1 / 3))
    (hmatch : ∀ a b, ∃ d : Bool × Bool,
      (P (D.afi a b)).bKy d (B (D.afi a b)).scale =
        D.ahk a b '' Icc 0 (cut a b))
    (a : D.ajr) {α β : ℝ}
    (hα : cut a false ≤ α) (hβ : β ≤ 1 - cut a true)
    (G : Qa ℝ ℝ) {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ ∞ h G.target)
    (hI : Icc α β ⊆ G.source)
    (hsource : G.source ⊆ (D.edge a.1 a.2).map ⁻¹'
      (chartAt (Qc ℝ (Fin 2)) (chart R)).source)
    (himage : G '' Icc α β = Icc (G α) (G β))
    (r7 : ∀ t ∈ G.source,
      L (chartAt (Qc ℝ (Fin 2)) (chart R) ((D.edge a.1 a.2).map t)) =
        (G t, h (G t)))
    (hab : G α < G β) {ua wa ub wb : ℝ}
    (Q : aF9 h (G α) (G β) ua wa ub wb)
    (ℓa ℓb : (ℝ × ℝ) →L[ℝ] ℝ)
    (dAD : ℓa (ua, wa) = 0) (bkA : ℓb (ub, wb) = 0)
    (d6T : 0 < ℓa (1, deriv h (G α))) (d6U : ℓb (1, deriv h (G β)) < 0)
    {Wa Wb : Set (ℝ × ℝ)} (hWa : IsOpen Wa) (hWb : IsOpen Wb)
    (haW : (G α, h (G α)) ∈ Wa) (hbW : (G β, h (G β)) ∈ Wb)
    (eNx : ∀ q ∈ D.cjP region chart B R L ∩ Wa,
      ℓa (q - (G α, h (G α))) ≤ 0)
    (cQJ : ∀ q ∈ D.cjP region chart B R L ∩ Wb,
      ℓb (q - (G β, h (G β))) ≤ 0) :
    ∃ δ > 0, δ ≤ Q.radius ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℝ, |z| < δ →
        (t, z) ∈ (Q.coordinates G.open_target hh).source) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, ∀ z : ℝ, |z| < δ →
        Q.coordinates G.open_target hh (t, z) ∉ D.cjP region chart B R L) ∧
      (∀ z : ℝ, |z| < δ →
        Q.coordinates G.open_target hh (0, z) =
          (G α + Q.left.parameter.symm z * ua, h (G α) + Q.left.parameter.symm z * wa) ∧
        Q.coordinates G.open_target hh (1, z) =
          (G β + Q.right.parameter.symm z * ub, h (G β) + Q.right.parameter.symm z * wb)) := by
  have hGI : Icc (G α) (G β) ⊆ G.target := by
    rw [← himage]
    rintro x ⟨t, ht, rfl⟩
    exact G.map_source (hI ht)
  have kO := D.adOc region chart B R L a cut
    (D.kAi P B hdisjoint hlocal cut j8 hmatch a)
    hα hβ G hI hsource himage r7
  exact Q.oEC G.open_target hh hab hGI
    (D.r31 region chart B R L) kO
    ℓa ℓb dAD bkA d6T d6U hWa hWb haW hbW eNx cQJ
end nxL
end afO
end PoincareMT.Topology.Surface
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology Manifold ContDiff
open Poincare.Topology.Plane.Curves
namespace PoincareMT.Topology.Surface.afO.aE6
universe u
variable {M : Type u} [Qe M] [T2Space M]
  [Qi (Qc ℝ (Fin 2)) M] [Ql (𝓡 2) ∞ M]
  {D : afO (M := M)} {e : D.ajr} {R : D.regions}
  {C : Qa (Qc ℝ (Fin 2)) M} {a b : ℝ}
  (G : D.aE6 e R C a b)
  {ua wa ub wb : ℝ}
  (P : aF9 G.lower (G.parameter a) (G.parameter b) ua wa ub wb)
structure azF (δ ra rb : ℝ) where
  faces : ajc (cy1 C G.frame) G.lower
    (G.parameter a) (G.parameter b) ua wa ub wb ra rb
  nx1 : faces.cuts.left = P.left
  nx2 : faces.cuts.right = P.right
  euZ : faces.cuts.radius ≤ δ
  bLe : ∀ q : ℝ × ℝ,
    faces.coordinates (m8.symm q) = G.strip P q
  ayI : ∀ q ∈ faces.coordinates.source,
    m8 q ∈ (G.strip P).source
namespace azF
variable {G P} {δ ra rb : ℝ} (B : G.azF P δ ra rb)
omit [T2Space M] in
theorem cxD {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < B.faces.height t ∧ B.faces.height t < δ := by
  refine ⟨B.faces.height_pos ht, ?_⟩
  rw [← B.faces.dkT] at ht
  obtain ⟨i, hi⟩ := mem_iUnion.mp ht
  rw [B.faces.ce4 hi]
  exact ((B.faces.interface.aKJ B.faces.acq
    B.faces.ajT i).c8z hi).2.trans_le B.euZ
omit [T2Space M] in
theorem c8p : B.faces.height 0 = P.left.parameter ra := by
  rw [B.faces.c8p, B.nx1]
omit [T2Space M] in
theorem crF : B.faces.height 1 = P.right.parameter rb := by
  rw [B.faces.crF, B.nx2]
include B in
omit [T2Space M] in
theorem ce3 : ra ∈ P.left.parameter.source := by
  rw [← B.nx1]
  exact B.faces.interface.ce3
include B in
omit [T2Space M] in
theorem ce2 : rb ∈ P.right.parameter.source := by
  rw [← B.nx2]
  exact B.faces.interface.ce2
omit [T2Space M] in
theorem hp6 :
    {q : ℝ × ℝ | q.1 ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ B.faces.height q.1} ⊆
      (G.strip P).source := by
  intro q hq
  have sW : m8.symm q ∈ B.faces.rE := by
    rw [B.faces.a7A]
    simpa only [mem_ofPred_eq, m8.apply_symm_apply] using hq
  simpa only [m8.apply_symm_apply] using
    B.ayI _ (B.faces.a2C sW)
omit [T2Space M] in
theorem c8o : B.faces.carrier =
    G.strip P '' {q : ℝ × ℝ | q.1 ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ B.faces.height q.1} := by
  rw [B.faces.bOw]
  ext y
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [B.faces.a7A] at hq
    refine ⟨m8 q, hq, ?_⟩
    simpa only [m8.symm_apply_apply] using
      (B.bLe (m8 q)).symm
  · rintro ⟨q, hq, rfl⟩
    refine ⟨m8.symm q, ?_, B.bLe q⟩
    rw [B.faces.a7A]
    simpa only [mem_ofPred_eq, m8.apply_symm_apply] using hq
omit [T2Space M] in
theorem adOR :
    B.faces.carrier ⊆ G.strip P '' (Icc (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) δ) := by
  rw [B.c8o]
  apply image_mono
  intro q hq
  exact ⟨hq.1, hq.2.1, hq.2.2.trans_lt (B.cxD hq.1).2⟩
end azF
theorem adJv
    (hC : Qm (𝓡 2) (𝓡 2) ∞ C C.source)
    (aHi : Qm (𝓡 2) (𝓡 2) ∞ C.symm C.target) (hab : a < b)
    {δ : ℝ} (hδ : 0 < δ) (hδP : δ ≤ P.radius)
    (p : M) (lC : C.target ⊆ (chartAt (Qc ℝ (Fin 2)) p).source) :
    ∃ ε > 0, ∀ ra ∈ Ioo (0 : ℝ) ε, ∀ rb ∈ Ioo (0 : ℝ) ε,
      Nonempty (G.azF P δ ra rb) := by
  classical
  let F := cy1 C G.frame
  have hF := bH0 C G.frame hC aHi
  let U := G.parameter.target ∩ Ioo G.d1t G.d1u
  have hU : IsOpen U := G.parameter.open_target.inter isOpen_Ioo
  have hUG : U ⊆ G.parameter.target := inter_subset_left
  have fAp : ContDiffOn ℝ ∞ G.lower U := G.a9X.mono hUG
  have hIU : Icc (G.parameter a) (G.parameter b) ⊆ U :=
    fun x hx => ⟨G.ghI hx,
      ⟨G.iG_left_lt.trans_le hx.1, hx.2.trans_lt G.iG_right_lt⟩⟩
  let r := min δ (G.fAn / 2)
  have hr : 0 < r := lt_min hδ (half_pos G.iG_width_pos)
  have hrδ : r ≤ δ := min_le_left _ _
  have hrP : r ≤ P.radius := hrδ.trans hδP
  have hrG : r < G.fAn :=
    (min_le_right _ _).trans_lt (half_lt_self G.iG_width_pos)
  let Q := P.ecT hr hrP
  have hsource : ∀ x ∈ U, ∀ z : ℝ, 0 ≤ z → z < Q.radius →
      m8.symm (x, G.lower x + z) ∈ F.source := by
    intro x hx z hz hzr
    refine ⟨mem_univ _, ?_⟩
    change G.frame.symm (m8
      (m8.symm (x, G.lower x + z))) ∈ C.source
    rw [m8.apply_symm_apply]
    apply (G.iG x hx.2 z ?_).1
    rw [abs_of_nonneg hz]
    exact hzr.trans hrG
  obtain ⟨ε, hε, fq⟩ := oE4 Q (G.dyo hab) hU fAp hIU
  refine ⟨ε, hε, fun ra hra rb hrb => ?_⟩
  obtain ⟨interface⟩ := fq ra hra rb hrb
  have cbN : F.target ⊆ (chartAt (Qc ℝ (Fin 2)) p).source := by
    rw [adOu]
    exact lC
  let B := oE5 F hF.1 hF.2 hU fAp hIU Q hra.1 hrb.1
    interface hsource p cbN
  refine ⟨{
    faces := B
    nx1 := rfl
    nx2 := rfl
    euZ := hrδ
    bLe := ?_
    ayI := ?_
  }⟩
  · intro q
    rw [B.eJ7, d4B, m8.apply_symm_apply]
    change C (G.frame.symm (Q.coordinates hU fAp q)) =
      C (G.frame.symm (P.coordinates G.parameter.open_target G.a9X q))
    rw [P.rZ3 hr hrP hU fAp
      G.parameter.open_target G.a9X]
  · intro q hq
    change q ∈ (e62 F Q hU fAp).source at hq
    refine ⟨⟨?_, mem_univ _⟩, ?_⟩
    · exact P.adEE hr hrP hU fAp
        G.parameter.open_target G.a9X hUG hq.1.1.2
    · change G.frame.symm (P.coordinates G.parameter.open_target G.a9X
        (m8 q)) ∈ C.source
      have hs := hq.2.2
      change G.frame.symm (m8 (m8.symm
        (Q.coordinates hU fAp (m8 q)))) ∈ C.source at hs
      rw [m8.apply_symm_apply,
        P.rZ3 hr hrP hU fAp
          G.parameter.open_target G.a9X] at hs
      exact hs
end PoincareMT.Topology.Surface.afO.aE6
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology Manifold ContDiff
open Poincare.Topology.Plane.Curves
namespace PoincareMT.Topology.Surface.afO.aGE
universe u
variable {M : Type u} [Qe M] [T2Space M]
  [Qi (Qc ℝ (Fin 2)) M] [Ql (𝓡 2) ∞ M]
  {D : afO (M := M)} {e : D.ajr} {R : D.regions}
  {C : Qa (Qc ℝ (Fin 2)) M} {a b : ℝ}
  {S : D.aGE e R C a b}
  {aWZ aVw : Qc ℝ (Fin 2)} (K : S.aPD aWZ aVw)
noncomputable def aPD.atz (i : Fin S.count) :
    aF9 (S.piece i).lower
      ((S.piece i).parameter (S.cut i.castSucc)) ((S.piece i).parameter (S.cut i.succ))
      ((S.piece i).frame (K.direction i.castSucc)).1
      ((S.piece i).frame (K.direction i.castSucc)).2
      ((S.piece i).frame (K.direction i.succ)).1
      ((S.piece i).frame (K.direction i.succ)).2 :=
  Classical.choice (oDv
    (S.piece i).parameter.open_target (S.piece i).a9X
    (S.piece i).parameter.open_target (S.piece i).a9X
    ((S.piece i).dyo (S.aAR i))
    ((S.piece i).ghI ⟨le_rfl, ((S.piece i).dyo (S.aAR i)).le⟩)
    ((S.piece i).ghI ⟨((S.piece i).dyo (S.aAR i)).le, le_rfl⟩)
    (K.jmu i) (K.nxS i))
omit [T2Space M] in
theorem aPD.adOS (i j : Fin S.count) (hij : i.succ = j.castSucc) :
    ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ z w : ℝ, |z| < δ → |w| < δ →
        (t, z) ∈ ((S.piece i).strip (K.atz i)).source ∧
        (s, w) ∈ ((S.piece j).strip (K.atz j)).source ∧
        ((S.piece i).strip (K.atz i) (t, z) =
          (S.piece j).strip (K.atz j) (s, w) → t = 1 ∧ s = 0) := by
  let g := S.piece i
  let h := S.piece j
  have agh : g.frame.symm (g.parameter (S.cut i.succ), g.lower (g.parameter (S.cut i.succ))) =
      h.frame.symm (h.parameter (S.cut j.castSucc), h.lower (h.parameter (S.cut j.castSucc))) := by
    have hi := congrArg g.frame.symm (g.cYV (S.cut i.succ)
      (g.bEW ⟨(S.aAR i).le, le_rfl⟩))
    have hj := congrArg h.frame.symm (h.cYV (S.cut j.castSucc)
      (h.bEW ⟨le_rfl, (S.aAR j).le⟩))
    simp only [ContinuousLinearEquiv.symm_apply_apply, hij] at hi hj
    simpa only [hij] using hi.symm.trans hj
  have hbase : ∀ x ∈ Icc (g.parameter (S.cut i.castSucc)) (g.parameter (S.cut i.succ)),
      ∀ y ∈ Icc (h.parameter (S.cut j.castSucc)) (h.parameter (S.cut j.succ)),
        g.frame.symm (x, g.lower x) = h.frame.symm (y, h.lower y) →
          x = g.parameter (S.cut i.succ) ∧ y = h.parameter (S.cut j.castSucc) := by
    intro x hx y hy heq
    obtain ⟨u, hu, rfl⟩ := g.kAn.symm ▸ hx
    obtain ⟨v, hv, rfl⟩ := h.kAn.symm ▸ hy
    have u6 : (D.edge e.1 e.2).map u = (D.edge e.1 e.2).map v :=
      (g.fFQ u (g.bEW hu)).trans
        ((congrArg C heq).trans (h.fFQ v (h.bEW hv)).symm)
    have huv := D.bzX e.1 e.2 (Ioo_subset_Icc_self (S.eJM i hu))
      (Ioo_subset_Icc_self (S.eJM j hv)) u6
    have hui : u = S.cut i.succ := le_antisymm hu.2 (by simpa only [huv, hij] using hv.1)
    have hvj : v = S.cut j.castSucc := by rw [← huv, hui, hij]
    exact ⟨congrArg g.parameter hui, congrArg h.parameter hvj⟩
  obtain ⟨r, hr, aDB⟩ := lb0
    (K.atz i) (K.atz j) g.frame.symm h.frame.symm
    g.parameter.open_target g.a9X h.parameter.open_target h.a9X
    (g.dyo (S.aAR i)) g.ghI
    (h.dyo (S.aAR j)) h.ghI agh
    (by simp [g, h, hij]) hbase
    (K.separator i j hij)
    (by simpa [g] using K.kR8 i j hij)
    (K.kR9 i j hij)
    (by simpa only [hij] using K.kSa i j hij)
  obtain ⟨r₁, hr₁, _, adOT⟩ := g.nxV (K.atz i) (S.aAR i)
  obtain ⟨r₂, hr₂, _, adOU⟩ := h.nxV (K.atz j) (S.aAR j)
  let δ := min r (min r₁ r₂)
  have hδ : 0 < δ := lt_min hr (lt_min hr₁ hr₂)
  refine ⟨δ, hδ, fun t ht s hs z w hz hw => ?_⟩
  have hz₁ := hz.trans_le ((min_le_right r (min r₁ r₂)).trans (min_le_left r₁ r₂))
  have hw₂ := hw.trans_le ((min_le_right r (min r₁ r₂)).trans (min_le_right r₁ r₂))
  have htC := (adOT t ht z hz₁).1
  have hsC := (adOU s hs w hw₂).1
  refine ⟨htC, hsC, fun heq => ?_⟩
  apply (aDB t ht s hs z w (hz.trans_le (min_le_left _ _))
    (hw.trans_le (min_le_left _ _))).2.2
  exact C.injOn htC.2 hsC.2 heq
omit [T2Space M] in
theorem aPD.adOV
    (bound : Fin S.count → ℝ) (hbound : ∀ i, 0 < bound i) :
    ∃ δ > 0,
      (∀ i, δ ≤ bound i ∧ δ ≤ (K.atz i).radius ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℝ, |z| < δ →
          (t, z) ∈ ((S.piece i).strip (K.atz i)).source ∧
          ((S.piece i).strip (K.atz i) (t, z) ∈
            acU D.centers D.radius ↔ z = 0) ∧
          ((S.piece i).strip (K.atz i) (t, z) ∈ connectedComponentIn
            (acU D.centers D.radius)ᶜ R ↔ 0 < z) ∧
          (0 ≤ z → (S.piece i).strip (K.atz i) (t, z) ∈ closure (connectedComponentIn
            (acU D.centers D.radius)ᶜ R))) ∧
      ∀ (i j : Fin S.count), i.succ = j.castSucc →
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
          ∀ z w : ℝ, |z| < δ → |w| < δ →
            (S.piece i).strip (K.atz i) (t, z) =
              (S.piece j).strip (K.atz j) (s, w) → t = 1 ∧ s = 0 := by
  classical
  have oT := fun i => (S.piece i).nxV (K.atz i) (S.aAR i)
  choose width hpos aao wD using oT
  let Adjacent := {p : Fin S.count × Fin S.count // p.1.succ = p.2.castSucc}
  have aqI := fun p : Adjacent => K.adOS p.1.1 p.1.2 p.2
  choose r4l adOW hpair using aqI
  let bounds : Fin S.count ⊕ Adjacent → ℝ :=
    Sum.elim (fun i => min (bound i) (width i)) r4l
  have hbounds : ∀ i, 0 < bounds i := by
    rintro (i | p)
    · exact lt_min (hbound i) (hpos i)
    · exact adOW p
  obtain ⟨δ, hδ, hle⟩ := d6M bounds hbounds
  refine ⟨δ, hδ, ?_, ?_⟩
  · intro i
    have hδi : δ ≤ width i := (hle (Sum.inl i)).trans (min_le_right _ _)
    refine ⟨(hle (Sum.inl i)).trans (min_le_left _ _), hδi.trans (aao i), ?_⟩
    exact fun t ht z hz => wD i t ht z (hz.trans_le hδi)
  · intro i j hij t ht s hs z w hz hw heq
    let p : Adjacent := ⟨(i, j), hij⟩
    have hδp : δ ≤ r4l p := hle (Sum.inr p)
    exact (hpair p t ht s hs z w (hz.trans_le hδp) (hw.trans_le hδp)).2.2 heq
end PoincareMT.Topology.Surface.afO.aGE
end
section
open Set
open scoped Topology Manifold ContDiff
namespace PoincareMT.Topology.Surface
namespace aeO.aqm
universe u
variable {M : Type u} [Qe M] [T2Space M]
  [Qi (Qc ℝ (Fin 2)) M] [Ql (𝓡 2) ∞ M]
  {r : M → ℝ} {p : M} {P : aeO r p}
  {x : Bool × Bool → M} (B : aqm P x)
omit [T2Space M] in
theorem nyc (i : Bool × Bool) (k : Fin 3) (hk : k = 1 ∨ k = 2)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((B.face i).boundary k).map t =
      P.dK8 (if k = 1 then (false, i.2) else (true, i.1)) (t * B.scale) := by
  rcases hk with rfl | rfl
  · rw [B.dkV i t ht]
    change P.bxL (aey P.center i (0, t * B.scale)) =
      P.bxL (aey P.center (i.2, i.2) (0, t * B.scale))
    simp only [awP, neg_zero, ite_self]
  · rw [B.c8l i t ht]
    change P.bxL (aey P.center i (t * B.scale, 0)) =
      P.bxL (aey P.center (i.1, i.1) (t * B.scale, 0))
    simp only [awP, neg_zero, ite_self]
omit [T2Space M] in
theorem r41 (i : Bool × Bool) (k : Fin 3) (hk : k = 1 ∨ k = 2) :
    ((B.face i).boundary k).map 1 ≠ p := by
  rw [B.nyc i k hk (by norm_num), one_mul]
  exact fun h => B.iO.ne' ((P.r2A _
    ⟨B.iO.le, B.c8r.le⟩).mp h)
omit [T2Space M] in
theorem r42 (i : Bool × Bool) (k : Fin 3) (hk : k = 1 ∨ k = 2) :
    ((B.face i).boundary k).map '' Icc (0 : ℝ) 1 =
      P.bKy (if k = 1 then (false, i.2) else (true, i.1)) B.scale := by
  rcases hk with rfl | rfl
  · simpa only [ite_true] using (B.dkX i).trans (P.kzT i B.scale)
  · simpa using (B.c8t i).trans (P.kzS i B.scale)
omit [T2Space M] in
theorem jlB (i : Bool × Bool) {k l : Fin 3}
    (hk : k = 1 ∨ k = 2) (hl : l = 1 ∨ l = 2)
    (heq : ((B.face i).boundary k).map 1 = ((B.face i).boundary l).map 1) : k = l := by
  have hne := B.r41 i k hk
  have hmem (j : Fin 3) (hj : j = 1 ∨ j = 2) :
      ((B.face i).boundary j).map 1 ∈
        P.bKy (if j = 1 then (false, i.2) else (true, i.1)) B.scale := by
    rw [← B.r42 i j hj]
    exact mem_image_of_mem _ (by norm_num)
  have hdir : (if k = 1 then (false, i.2) else (true, i.1)) =
      (if l = 1 then (false, i.2) else (true, i.1)) := by
    by_contra h
    exact hne (P.nxc h B.c8r.le
      ⟨hmem k hk, heq.symm ▸ hmem l hl⟩)
  rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> simp_all
theorem r4d (i : Bool × Bool) (terminal : Bool) :
    ((B.face i).boundary 0).map (if terminal then 1 else 0) =
      ((B.face i).boundary (if terminal then 1 else 2)).map 1 := by
  have hsource (k : Fin 3) : ((B.face i).boundary k).map 1 ∈
      (chartAt (Qc ℝ (Fin 2)) (x i)).source :=
    B.cGO i ((B.face i).aoL.frontier_subset
      ((B.face i).aPE k ⟨1, by norm_num, rfl⟩))
  cases terminal
  · rw [B.ckL]
    simp only [Bool.false_eq_true, ite_false, sub_zero, one_smul, zero_smul, add_zero]
    have htip := B.c8l i 1 (by norm_num)
    simp only [one_mul] at htip
    rw [← htip]
    exact (chartAt (Qc ℝ (Fin 2)) (x i)).left_inv (hsource 2)
  · rw [B.ckL]
    simp only [ite_true, sub_self, zero_smul, one_smul, zero_add]
    have htip := B.dkV i 1 (by norm_num)
    simp only [one_mul] at htip
    rw [← htip]
    exact (chartAt (Qc ℝ (Fin 2)) (x i)).left_inv (hsource 1)
end aeO.aqm
namespace afO
universe u
variable {M : Type u} [Qe M] [T2Space M]
  [Qi (Qc ℝ (Fin 2)) M] [Ql (𝓡 2) ∞ M]
  (D : afO (M := M))
theorem adPT
    (P : ∀ p : D.vertices, aeO D.radius (p : M))
    {x : D.vertices → Bool × Bool → M}
    (B : ∀ p, aeO.aqm (P p) (x p))
    (region : D.vertices → Bool × Bool → D.regions)
    (hdisjoint : ∀ p q, p ≠ q → Disjoint (P p).carrier (P q).carrier)
    (hlocal : ∀ p q, q ∈ (P p).carrier →
      (q ∈ acU D.centers D.radius ↔ q ∈ (P p).circles))
    (aus : ∀ p i, (P p).ab0 i ⊆ connectedComponentIn
      (acU D.centers D.radius)ᶜ (region p i))
    (hclosed : ∀ p i, (P p).a3F i ⊆ closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ (region p i)))
    (cut : D.ajr → Bool → ℝ)
    (j8 : ∀ a b, cut a b ∈ Ioo (0 : ℝ) 1)
    (hmatch : ∀ a b, ∃ (i j : Bool × Bool) (k : Fin 3), i ≠ j ∧ (k = 1 ∨ k = 2) ∧
      (((B (D.afi a b)).face i).boundary k).map '' Icc (0 : ℝ) 1 =
        D.ahk a b '' Icc 0 (cut a b) ∧
      ∀ s, s = i ∨ s = j → (((B (D.afi a b)).face s).boundary k).map 1 =
        D.ahk a b (cut a b))
    (p : D.vertices) (s : Bool × Bool) (k : Fin 3) (hk : k = 1 ∨ k = 2)
    (htip : (((B p).face s).boundary k).map 1 ∈ acU D.centers D.radius) :
    ∃ (a : D.ajr) (terminal : Bool), D.afi a terminal = p ∧
      (((B p).face s).boundary k).map 1 = D.ahk a terminal (cut a terminal) ∧
      (region p s = D.biG a ∨ region p s = D.biH a) ∧
      ∀ v j, D.ahk a terminal (cut a terminal) ∈ ((B v).face j).carrier →
        region v j = region p s → v = p ∧ j = s := by
  let q := (((B p).face s).boundary k).map 1
  let d := if k = 1 then (false, s.2) else (true, s.1)
  have c7b : q = (P p).dK8 d (B p).scale := by
    simpa only [one_mul] using (B p).nyc s k hk (t := 1) (by norm_num)
  have cHJ : q ∈ (P p).bKy d (B p).scale :=
    ⟨(B p).scale, ⟨(B p).iO.le, le_rfl⟩, c7b.symm⟩
  have a7I : q ≠ (p : M) := (B p).r41 s k hk
  rw [← D.cGI] at htip
  obtain ⟨a, hqa⟩ := mem_iUnion.mp htip
  have ads (b : Bool) (hb : D.afi a b = p) : ∃ e : Bool × Bool,
      (P p).bKy e (B p).scale = D.ahk a b '' Icc 0 (cut a b) := by
    subst p
    obtain ⟨i, j, l, _, hl, hi, _⟩ := hmatch a b
    exact (B (D.afi a b)).nwU i l hl hi
  obtain ⟨b, hb, adQy⟩ := D.r43
    P hdisjoint hlocal p a d (B p).iO (B p).c8r.le
      (cut a) (j8 a) ads cHJ a7I hqa
  subst p
  obtain ⟨i, j, l, hij, hl, hi, j6⟩ := hmatch a b
  let e := if l = 1 then (false, i.2) else (true, i.1)
  have caG : (P (D.afi a b)).bKy e (B (D.afi a b)).scale =
      D.ahk a b '' Icc 0 (cut a b) :=
    ((B (D.afi a b)).r42 i l hl).symm.trans hi
  have hde : d = e := by
    by_contra h
    exact a7I ((P (D.afi a b)).nxc h
      (B (D.afi a b)).c8r.le ⟨cHJ, caG.symm ▸ adQy⟩)
  have g2F : q = D.ahk a b (cut a b) := by
    calc
      q = (P (D.afi a b)).dK8 e (B (D.afi a b)).scale := hde ▸ c7b
      _ = (((B (D.afi a b)).face i).boundary l).map 1 := by
        simpa only [one_mul] using
          ((B (D.afi a b)).nyc i l hl (t := 1) (by norm_num)).symm
      _ = D.ahk a b (cut a b) := j6 i (Or.inl rfl)
  obtain ⟨hne, a2U, hcap⟩ := D.nx3 P B region hdisjoint
    aus hclosed (D.afi a b) a b (j8 a b) hij l hl j6
  have bpi : D.ahk a b (cut a b) ∈ ((B (D.afi a b)).face s).carrier := by
    rw [← g2F]
    exact ((B (D.afi a b)).face s).aoL.frontier_subset
      (((B (D.afi a b)).face s).aPE k
        ⟨1, by norm_num, rfl⟩)
  have hs : s = i ∨ s = j := ((hcap (D.afi a b) s).mp bpi).2
  refine ⟨a, b, rfl, g2F, (a2U _).mp ?_, ?_⟩
  · exact hs.elim (fun h => Or.inl (congrArg (region (D.afi a b)) h))
      (fun h => Or.inr (congrArg (region (D.afi a b)) h))
  · intro v t ht htR
    obtain ⟨rfl, ht⟩ := (hcap v t).mp ht
    refine ⟨rfl, ?_⟩
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · rfl
    · exact False.elim (hne htR.symm)
    · exact False.elim (hne htR)
    · rfl
end afO
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Topology Manifold ContDiff
namespace PoincareMT.Topology.Surface.afO
universe u
variable {M : Type u} [Qe M] [T2Space M]
  [Qi (Qc ℝ (Fin 2)) M] [Ql (𝓡 2) ∞ M]
  (D : afO (M := M))
theorem r1U
    {P : ∀ p : D.vertices, aeO D.radius (p : M)}
    {x : D.vertices → Bool × Bool → M}
    (B : ∀ p, aeO.aqm (P p) (x p))
    (region : D.vertices → Bool × Bool → D.regions)
    (wD : ∀ p i, ((B p).face i).carrier ⊆ closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ (region p i)))
    {N : Set M} (hN : IsOpen N) (hcover : N ⊆ ⋃ p, ⋃ i, ((B p).face i).carrier)
    (R : D.regions) :
    N ∩ closure (connectedComponentIn (acU D.centers D.radius)ᶜ R) ⊆
      D.aYG B region R := by
  apply D.r3P
    (fun a : D.vertices × (Bool × Bool) => region a.1 a.2)
    (fun a => ((B a.1).face a.2).carrier)
    (fun a => ((B a.1).face a.2).aoL)
    (fun a => wD a.1 a.2) hN
  intro q hq
  obtain ⟨p, hp⟩ := mem_iUnion.mp (hcover hq)
  obtain ⟨i, hi⟩ := mem_iUnion.mp hp
  exact mem_iUnion.mpr ⟨(p, i), hi⟩
end PoincareMT.Topology.Surface.afO
end
