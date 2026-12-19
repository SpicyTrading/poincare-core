/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import PoincareCore.Part383
import PoincareCore.Part382
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => OpenPartialHomeomorph
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => IsCompact
local notation:max "Qe" => NormedAddCommGroup
local notation:max "Qf" => DifferentiableAt
local notation:max "Qg" => TangentSpace
local notation:max "Qh" => ContMDiff
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.je
variable (F : ℕ → kW.{u}) (W : ∀ k, al9 (F k))
  (history : ∀ k, apc (W k)) (zG : ℕ → ℝ)
  (ajo : ∀ k, zG k ∈ (history k).generalized.interval)
  (ajD : ∀ k, ((history k).generalized.slice (zG k)).carrier)
  (al4 : ∀ k, 0 < ((F k).connection (zG k)).aF
    ((history k).history.forward (zG k) (ajo k) (ajD k)))
  (alf : Tendsto (fun k => ((F k).connection (zG k)).aF
    ((history k).history.forward (zG k) (ajo k) (ajD k))) atTop atTop)
local notation "V" => aDa F W history zG ajo
  ajD al4 alf
variable {H : ℝ≥0∞} (G : ab9
  (aDa F W history zG ajo ajD al4 alf)
  (acV H))
private local instance afju : Qc G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance afjv : ChartedSpace
    (Qa ℝ (Fin 3)) G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance afjw : IsManifold (𝓡 3) ∞ G.limit.carrier.carrier :=
  G.limit.carrier.isManifold
variable (sigma eta : ℕ → ℕ)
local notation "X" => G.limit.rS.carrier
local notation "q" => (fun k => sigma (eta k))
local notation "n" => (fun k => G.subsequence (q k))
local notation "Q" => (fun k => aew.scale
  (aDa F W history zG ajo ajD al4 alf)
  (G.subsequence (sigma (eta k))))
local notation "c" => (-H.toReal)
local notation "g" => (G.limit.flow.metric 0)
theorem xOm
    (oO : StrictMono sigma) (jh : StrictMono eta)
    (j : ℕ → ℕ) (hj : ∀ m, closure (G.exhaustion.space m) ⊆ G.exhaustion.space (j m))
    (psi : ∀ k, PartialDiffeomorph (𝓡 3) (𝓡 3) X
      ((F (n k)).slice (zG (n k) + c / Q k)).carrier ∞)
    (hrow : ∀ m, ∀ᶠ k : ℕ in atTop,
      ∃ b, ∃ hb : b ≤ c,
        ∃ e : rJ (F (n k)) G.limit.rS
            (zG (n k)) (Q k) (Icc b 0) (G.exhaustion.space (j m)),
          EqOn (psi k) (e.forward c ⟨hb, neg_nonpos.mpr ENNReal.toReal_nonneg⟩)
            (G.exhaustion.space (j m)) ∧
          ∀ hzero : (0 : ℝ) ∈ Icc b 0, ∀ x ∈ G.exhaustion.space (j m),
            e.forward 0 hzero x = (history (n k)).history.forward
              (zG (n k) + 0 / Q k)
              (bei G (q k) 0
                ⟨neg_nonpos.mpr (G.exhaustion.af7 (q k)).le, le_rfl⟩)
              ((G.embedding (q k)).forward 0
                ⟨neg_nonpos.mpr (G.exhaustion.af7 (q k)).le, le_rfl⟩ x))
    (L : ℝ)
    (hscalar : ∀ K : Set X, IsCompact K → ∀ᶠ k : ℕ in atTop,
      ∀ x ∈ K, ((F (n k)).connection (zG (n k) + c / Q k)).aF
        (psi k x) ≤ L * Q k)
    (R : ℝ) (hR : 0 < R) :
    let U := (g).ball G.limit.base R
    ∀ᶠ k : ℕ in atTop, U ⊆ G.exhaustion.space (q k) ∧
      ∃ e0 : rJ (F (n k)) G.limit.rS
          (zG (n k)) (Q k) (Icc c 0) U,
        EqOn (psi k) (e0.forward c ⟨le_rfl, neg_nonpos.mpr ENNReal.toReal_nonneg⟩) U ∧
        (∀ s (hs : s ∈ Icc c 0) (hsG : s ∈ Icc (-G.exhaustion.time (q k)) 0),
          ∀ x ∈ U, e0.forward s hs x = (history (n k)).history.forward
            (zG (n k) + s / Q k)
            (bei G (q k) s hsG)
            ((G.embedding (q k)).forward s hsG x)) ∧
        (∀ s (hs : s ∈ Icc c 0) (hsG : s ∈ Icc (-G.exhaustion.time (q k)) 0),
          ∀ x ∈ U, ∀ v w : TangentSpace (𝓡 3) x,
            e0.abL s hs x v w = (G.embedding (q k)).abL s hsG x v w) ∧
        (∀ x ∈ U,
          ((F (n k)).connection (zG (n k) + c / Q k)).aF
            (e0.forward c ⟨le_rfl, neg_nonpos.mpr ENNReal.toReal_nonneg⟩ x) ≤ L * Q k) ∧
        (∀ x ∈ U, ∀ v : TangentSpace (𝓡 3) x,
          e0.abL 0 ⟨neg_nonpos.mpr ENNReal.toReal_nonneg, le_rfl⟩ x v v ≤
            2 * (g).inner x v v) ∧
        ((⟨zG (n k) + 0 / Q k,
            e0.forward 0 ⟨neg_nonpos.mpr ENNReal.toReal_nonneg, le_rfl⟩ G.limit.base⟩ :
            Σ t, ((F (n k)).slice t).carrier) =
          ⟨zG (n k), (history (n k)).history.forward
            (zG (n k)) (ajo (n k)) (ajD (n k))⟩) := by
  intro U
  let : T2Space G.limit.carrier.carrier := G.limit.carrier.t2Space
  let : T3Space G.limit.carrier.carrier := G.limit.carrier.t3Space
  have hc : c ≤ 0 := neg_nonpos.mpr ENNReal.toReal_nonneg
  have hU : IsOpen U := M04.bcl g G.limit.base R
  have hcompact : IsCompact (closure U) := lWk
    g (G.limit.complete 0 G.limit.zero_mem) G.limit.base R
  obtain ⟨m, hm⟩ := hcompact.elim_directed_cover G.exhaustion.space
    G.exhaustion.ak0 (by rw [G.exhaustion.bDj]; exact subset_univ _)
    G.exhaustion.avu.directed_le
  have jVq : U ⊆ G.exhaustion.space (j m) :=
    subset_closure.trans (hm.trans (subset_closure.trans (hj m)))
  have hzero : ∀ k, (0 : ℝ) ∈ Icc (-G.exhaustion.time (q k)) 0 :=
    fun k => ⟨neg_nonpos.mpr (G.exhaustion.af7 (q k)).le, le_rfl⟩
  have d7 := (oO.comp jh).tendsto_atTop.eventually
    (pNU G hcompact)
  filter_upwards [hrow m, hscalar (closure U) hcompact, d7] with k hk hsk hmk
  obtain ⟨b, hb, e, aad, as4⟩ := hk
  have hUk : U ⊆ G.exhaustion.space (q k) := subset_closure.trans hmk.1
  let e0 := e.restrict (Icc_subset_Icc hb le_rfl) ordConnected_Icc jVq
  have he0 : ∀ x ∈ U, e0.forward 0 ⟨hc, le_rfl⟩ x =
      (history (n k)).history.forward (zG (n k) + 0 / Q k)
        (bei G (q k) 0 (hzero k))
        ((G.embedding (q k)).forward 0 (hzero k) x) := by
    intro x hx
    exact as4 _ x (jVq hx)
  obtain ⟨f, aEP, cOe⟩ := (history (n k)).ecm
    G.limit.rS (zG (n k)) (Q k) (Icc (-G.exhaustion.time (q k)) 0)
    (G.exhaustion.space (q k)) ordConnected_Icc (G.exhaustion.ak0 (q k))
    (fun s hs => bei G (q k) s hs) (G.embedding (q k))
  have heq0 : ∀ x ∈ U, e0.forward 0 ⟨hc, le_rfl⟩ x = f.forward 0 (hzero k) x := by
    intro x hx
    exact (he0 x hx).trans (aEP 0 (hzero k) x (hUk hx)).symm
  have hmap : ∀ s (hs : s ∈ Icc c 0) (hsG : s ∈ Icc (-G.exhaustion.time (q k)) 0),
      ∀ x ∈ U, e0.forward s hs x = (history (n k)).history.forward
        (zG (n k) + s / Q k)
        (bei G (q k) s hsG)
        ((G.embedding (q k)).forward s hsG x) := by
    intro s hs hsG x hx
    exact (ivo e0 f hs.2
      (Icc_subset_Icc hs.1 le_rfl) (Icc_subset_Icc hsG.1 le_rfl)
      x hx x (hUk hx) (heq0 x hx)).trans (aEP s hsG x (hUk hx))
  have hinner : ∀ s (hs : s ∈ Icc c 0) (hsG : s ∈ Icc (-G.exhaustion.time (q k)) 0),
      ∀ x ∈ U, ∀ v w : TangentSpace (𝓡 3) x,
        e0.abL s hs x v w = (G.embedding (q k)).abL s hsG x v w := by
    intro s hs hsG x hx v w
    exact (l10 e0 f hU (G.exhaustion.ak0 (q k))
      hs.2 (Icc_subset_Icc hs.1 le_rfl) (Icc_subset_Icc hsG.1 le_rfl)
      (fun y hy => heq0 y hy.1) ⟨hx, hUk hx⟩ v w).trans
        (cOe s hsG x (hUk hx) v w)
  refine ⟨hUk, e0, (fun x hx => aad (jVq hx)), hmap, hinner, ?_, ?_, ?_⟩
  · intro x hx
    change ((F (n k)).connection (zG (n k) + c / Q k)).aF
      (e.forward c _ x) ≤ L * Q k
    rw [← aad (jVq hx)]
    exact hsk x (subset_closure hx)
  · intro x hx v
    rw [hinner 0 ⟨hc, le_rfl⟩ (hzero k) x hx v v]
    exact (hmk.2 x (subset_closure hx) v).2
  · have ho : G.limit.base ∈ U := by
      change (g).edist G.limit.base G.limit.base < ENNReal.ofReal R
      rw [M36.baX]
      exact ENNReal.ofReal_pos.mpr hR
    have hp := gIG (G.embedding (q k))
      (G.exhaustion.ak0 (q k)) (history (n k)).history
      0 (hzero k) (bei G (q k) 0 (hzero k))
      G.limit.base ((V).base (n k)) (ajo (n k)) (G.ay7 (q k) (hzero k))
    change (⟨zG (n k) + 0 / Q k,
      (history (n k)).history.forward (zG (n k) + 0 / Q k)
        (bei G (q k) 0 (hzero k))
        ((G.embedding (q k)).forward 0 (hzero k) G.limit.base)⟩ :
      Σ t, ((F (n k)).slice t).carrier) = _ at hp
    rw [← he0 G.limit.base ho] at hp
    exact hp
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aKp
theorem jSM
    (P : alX.{u}) {F : kW.{u}}
    {C : l5.{u}} {origin a : ℝ} (ha : a < 0)
    (U : TopologicalSpace.Opens C.carrier) (hne : (U : Set C.carrier).Nonempty)
    (e : rJ F C origin 1 (Icc a 0) U) :
    ∃ G : bY 3 U (Icc (origin + a) origin),
      ∀ (s : ℝ) (hs : s ∈ Icc a 0) (x : U),
        (∀ v w : Qg (𝓡 3) x,
          (F.metric (origin + s / 1)).inner (e.forward s hs x.val)
            (mfderiv (𝓡 3) (𝓡 3) (fun y : U => e.forward s hs y.val) x v)
            (mfderiv (𝓡 3) (𝓡 3) (fun y : U => e.forward s hs y.val) x w) =
              (G.metric (origin + s / 1)).inner x v w) ∧
        (G.connection (origin + s / 1)).aF x =
          (F.connection (origin + s / 1)).aF (e.forward s hs x.val) ∧
        (G.connection (origin + s / 1)).iQ x =
          (F.connection (origin + s / 1)).iQ (e.forward s hs x.val) := by
  have haI : a ∈ Icc a 0 := ⟨le_rfl, ha.le⟩
  have h0I : 0 ∈ Icc a 0 := ⟨ha.le, le_rfl⟩
  have hstart : origin + a ∈ F.vO := by
    simpa only [div_one] using e.afN (mem_image_of_mem _ haI)
  have yP : origin ∈ F.vO := by
    simpa only [zero_div, add_zero] using e.afN (mem_image_of_mem _ h0I)
  obtain ⟨c, hac, hcb, hfree⟩ := rH.dpK F hstart
    (show origin + a < origin by linarith)
  have hJ : Icc (origin + a) c ⊆ F.vO :=
    (Icc_subset_Icc le_rfl hcb.le).trans (F.aJc.out hstart yP)
  have ha' : origin + a / 1 ∈ Icc (origin + a) c := by
    simpa only [div_one] using (show origin + a ∈ Icc (origin + a) c from
      ⟨le_rfl, hac.le⟩)
  obtain ⟨F0, hm0⟩ := xnj U e hac hJ hfree a haI ha'
  obtain ⟨F1, hm1⟩ := je.jSQ P ha U hne e
  have d7 : ∀ t ∈ Ioc (origin + a) c, F0.metric t = F1.metric t := by
    intro t ht
    have hs : t - origin ∈ Ioc a 0 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have ht' : origin + (t - origin) / 1 ∈ Icc (origin + a) c := by
      simpa only [div_one, add_sub_cancel] using (Ioc_subset_Icc_self ht)
    have hinner : (F0.metric t).inner = (F1.metric t).inner := by
      funext x
      apply ContinuousLinearMap.ext
      intro v
      apply ContinuousLinearMap.ext
      intro w
      have h := (hm0 (t - origin) ⟨hs.1.le, hs.2⟩ ht' x v w).symm.trans
        ((hm1 (t - origin) hs x).1 v w)
      simpa only [div_one, add_sub_cancel] using h
    generalize F0.metric t = g₀ at hinner ⊢
    generalize F1.metric t = g₁ at hinner ⊢
    cases g₀
    cases g₁
    cases hinner
    rfl
  obtain ⟨G, hG0, hG1⟩ := xnk hac hcb.le F0 F1 d7
  have hm (s : ℝ) (hs : s ∈ Icc a 0) (x : U) (v w : Qg (𝓡 3) x) :
      (F.metric (origin + s / 1)).inner (e.forward s hs x.val)
        (mfderiv (𝓡 3) (𝓡 3) (fun y : U => e.forward s hs y.val) x v)
        (mfderiv (𝓡 3) (𝓡 3) (fun y : U => e.forward s hs y.val) x w) =
          (G.metric (origin + s / 1)).inner x v w := by
    by_cases hsa : s ≤ a
    · have afdL : s = a := le_antisymm hsa hs.1
      subst s
      rw [hG0 _ ha']
      exact hm0 a hs ha' x v w
    · have has : a < s := lt_of_not_ge hsa
      have ht : origin + s / 1 ∈ Ioc (origin + a) origin := by
        simp only [div_one]
        constructor <;> linarith [hs.2]
      rw [hG1 _ ht]
      exact (hm1 s ⟨has, hs.2⟩ x).1 v w
  refine ⟨G, ?_⟩
  intro s hs x
  have hf : Qh (𝓡 3) (𝓡 3) ∞ (fun y : U => e.forward s hs y.val) := by
    intro y
    exact ((e.aa6 s hs y.val y.property).contMDiffAt
      (U.isOpen.mem_nhds y.property)).comp y (contMDiff_subtype_val (n := ∞) y)
  refine ⟨hm s hs x, ?_, ?_⟩
  · exact (G.connection (origin + s / 1)).av9
      (F.connection (origin + s / 1)) isOpen_univ hf.contMDiffOn
      (fun y _hy v w => (hm s hs y v w).symm) (mem_univ x)
  · exact (G.connection (origin + s / 1)).bj7
      (F.connection (origin + s / 1)) isOpen_univ hf.contMDiffOn
      (fun y _hy v w => (hm s hs y v w).symm) (mem_univ x)
end PoincareMT.aKp
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aKp
variable {g₀ : k5} {K : agd}
  {P : aEX} {slice : ℝ → l5.{u}}
  {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
theorem pEW
    (E : amG g₀ K P slice metric T) (x : (slice E.kQ).carrier)
    (hcompact : Qd (connectedComponent x))
    (l7 : connectedComponent x ⊆ E.aBF) :
    E.aaA.map '' connectedComponent x =
      connectedComponent (E.aaA.map x) := by
  let : LocallyConnectedSpace (slice E.kQ).carrier :=
    ChartedSpace.locallyConnectedSpace (Qa ℝ (Fin 3)) _
  have hset : E.aaA.map '' connectedComponent x =
      E.aaA.inverse ⁻¹' connectedComponent x := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa only [mem_preimage, E.aaA.tA (l7 hz)] using hz
    · intro hy
      exact ⟨E.aaA.inverse y, hy, E.aaA.z7 (mem_univ y)⟩
  have hopen : IsOpen (E.aaA.map '' connectedComponent x) := by
    rw [hset]
    exact isOpen_connectedComponent.preimage
      (continuousOn_univ.mp E.aaA.yF.continuousOn)
  have hcont := E.aaA.agA.continuousOn.mono l7
  have hcomp := hcompact.image_of_continuousOn hcont
  have hconn := (isConnected_connectedComponent (x := x)).image E.aaA.map hcont
  have hx : E.aaA.map x ∈ E.aaA.map '' connectedComponent x :=
    ⟨x, mem_connectedComponent, rfl⟩
  exact Subset.antisymm (hconn.subset_connectedComponent hx)
    ((show IsClopen _ from ⟨hcomp.isClosed, hopen⟩).connectedComponent_subset hx)
theorem xn2
    (E : amG g₀ K P slice metric T) (policy : chc E)
    (x : (slice E.kQ).carrier)
    (hcompact : Qd (connectedComponent x))
    (l7 : connectedComponent x ⊆ E.aBF)
    {q : (slice E.kQ).carrier} (hq : q ∈ connectedComponent x)
    (ana : q ∈ E.acu) :
    ∃ y ∈ connectedComponent (E.aaA.map x),
      E.aZZ.aF y ≤ (P.delta T * P.r T)⁻¹ ^ 2 := by
  have xn3 : E.aaA.map q ∈ connectedComponent (E.aaA.map x) :=
    (pEW E x hcompact l7).subset ⟨q, hq, rfl⟩
  have fW0 : E.aaA.map q ∈ E.aaA.map '' E.acu :=
    ⟨q, ana, rfl⟩
  rw [policy.c2l] at fW0
  obtain ⟨y, hyR, hqy⟩ := fW0.1
  have heq : connectedComponent y = connectedComponent (E.aaA.map x) :=
    (connectedComponent_eq hqy).trans (connectedComponent_eq xn3).symm
  exact ⟨y, heq ▸ mem_connectedComponent, hyR⟩
theorem xn4
    (hC : kD.{u})
    (E : amG g₀ K P slice metric T) (policy : chc E)
    [CompactSpace (slice E.kQ).carrier]
    (v : Ico E.kQ T) (x : (slice E.kQ).carrier)
    (hpos : ∀ y ∈ connectedComponent x, ∀ u w : Qg (𝓡 3) y,
      aO.afl (E.aiO.metric v.1) y u w →
        0 < (E.aiO.connection v.1).oH y u w)
    {q : (slice E.kQ).carrier} (hq : q ∈ connectedComponent x)
    (ana : q ∈ E.acu) :
    connectedComponent x ⊆ interior E.acu ∧
      E.abT.map '' connectedComponent x = connectedComponent (E.abT.map x) ∧
      ∀ i, Disjoint (E.abT.map '' connectedComponent x) (E.caps i).carrier := by
  have l7 := xnR hC E v x hpos hq
    (E.bjp ana)
  have hcompact : Qd (connectedComponent x) := isClosed_connectedComponent.isCompact
  have lV2 : Qd (connectedComponent (E.aaA.map x)) := by
    rw [← pEW E x hcompact l7]
    exact hcompact.image_of_continuousOn (E.aaA.agA.continuousOn.mono l7)
  have nW := xn2 E policy x hcompact l7 hq ana
  have hinv : E.aaA.inverse (E.aaA.map x) = x :=
    E.aaA.tA (l7 mem_connectedComponent)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hinv] using policy.lV3 lV2 nW
  · simpa only [hinv] using policy.xn5 lV2 nW
  · intro i
    simpa only [hinv] using policy.pEX lV2 nW i
end PoincareMT.aKp
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
universe u
namespace PoincareMT.je
theorem xI7
    {F : kW.{u}} {W : al9 F}
    (H : apc W) {base : ℝ}
    (ht : base ∈ H.generalized.interval)
    (x : (F.slice base).carrier)
    (aKA : ¬ ajR F base x F.parameters.epsilon F.parameters.C)
    (hcap : ∀ (hT : base ∈ F.lG),
      ∀ [Nonempty (F.slice base).carrier],
      ∀ (i : Fin (F.event base hT).w6),
        x ∈ ((F.event base hT).caps i).carrier →
          ajR F base x F.parameters.epsilon F.parameters.C) :
    ∃ y : (H.generalized.slice base).carrier,
      H.history.forward base ht y = x := by
  classical
  by_cases hT : base ∈ F.lG
  · let inst : Nonempty (F.slice base).carrier := ⟨x⟩
    by_cases hx : x ∈ Set.range (H.history.forward base ht)
    · exact hx
    · obtain ⟨i, hxi⟩ := @pKG F W H base ht hT inst x hx
      exact False.elim (aKA (@hcap hT inst i hxi))
  · have bpT : x ∈ aUP F base := by
      rw [eb9 F base hT]
      exact mem_univ x
    rw [← H.b2n base ht] at bpT
    exact bpT
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
universe u
namespace PoincareMT.je
open Proofs.wI
theorem xJF
    (P : aBn.{u}) (S : afB.{u})
    (p : afC S.constants) (hp : S.avL p)
    {nO rho : ℝ} (aqL : 0 < nO)
    (akr : nO ≤ p.r (Fin.last p.i)) (jD : 0 < rho)
    (params : dqM S p rho) :
    ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
      cutoff ≤ bwj p.setup.epsilon params.c nO ∧
      ∀ (F : kW.{u}) (O : adG F)
        (inputs : a4C p nO cutoff F O),
        cCv p O inputs.old params.A params.eta params.theta ∧
        (∀ (t : ℝ) (hT : t ∈ F.lG) [Nonempty (F.slice t).carrier],
          t ∈ abg O → wO (p.i - 1) ≤ t →
          ∀ i : Fin (F.event t hT).w6,
          ∀ y ∈ ((F.event t hT).caps i).carrier,
            params.c / (2 * (F.parameters.h t) ^ 2) ≤
              (F.connection t).aF y) ∧
        ∀ (T r : ℝ) (hT : 0 < T) (hTF : T ∈ F.vO)
          (x : (F.slice T).carrier) (H : cJ5 T hT hTF x r),
          wO p.i ≤ T → T ≤ O.H →
          ∀ b ∈ Icc (-T) 0,
          ∀ U : TopologicalSpace.Opens (F.slice T).carrier,
          Qd (U : Set (F.slice T).carrier) → x ∈ U →
          ∀ e : rJ F (F.slice T) T 1 (Icc b 0) U,
          (∀ hs y, y ∈ U → HEq (e.forward 0 hs y) y) →
          b < -3 * params.bXV →
            ∃ C : blj H.e9.geometry.toacL T
              (wO (p.i - 1))
              ((H.e9.geometry.ag2 T).identification H.center).val,
                C.barrier = aPZ p := by
  obtain ⟨base, hbase, hlast, hscalar, agh⟩ :=
    l0i P S p hp aqL akr jD params
  let bl9 := Real.sqrt params.bXV / (2 * p.setup.epsilon)
  have htime : 0 < bl9 := div_pos (Real.sqrt_pos.mpr params.cvc)
    (mul_pos (by norm_num) p.setup.epsilon_pos)
  let cutoff := min base (min 1 bl9)
  have aix : 0 < cutoff := lt_min hbase (lt_min zero_lt_one htime)
  have l1e : cutoff ≤ base := min_le_left _ _
  have hone : cutoff ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have xKE : cutoff ≤ bl9 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨cutoff, aix, l1e.trans hlast, l1e.trans hscalar, ?_⟩
  intro F O inputs
  let larger := inputs.cb3 l1e
  obtain ⟨caps, hfloor, _⟩ := agh F O larger
  refine ⟨caps, hfloor, ?_⟩
  intro T r hT hTF x H hnew hTH b hb U hcompact hx e agZ aoM
  exact xKF P S p hp akr params hone xKE inputs
    H hnew hTH hb U hcompact hx e agZ aoM caps
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.je
open PoincareMT.Proofs.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
private theorem xpq (a b c d : ℝ) :
    |a - b + c - d| ≤ |a| + |b| + |c| + |d| := by
  have hsub (x y : ℝ) : |x - y| ≤ |x| + |y| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)
  linarith only [hsub (a - b + c) d, abs_add_le (a - b) c, hsub a b]
theorem xpr
    {g0 g1 : RiemannianMetric 3 E} (D0 : aO g0) (D1 : aO g1)
    (x : E) (e : E ≃L[ℝ] E)
    (he : ∀ v w : E, g0.inner x (e v) (e w) = inner ℝ v w)
    (hzero : ∀ u v : E, D0.aeZ u v x = 0)
    {gamma : ℝ} (kN : 0 ≤ gamma) (cQ : gamma ≤ 1 / 2)
    (aYE : g0.acp (fun y (v : Fin 2 → Qg (𝓡 3) y) =>
      g1.inner y (v 0) (v 1) - g0.inner y (v 0) (v 1)) x ≤ gamma)
    (bIo : g0.acp (D0.j7
      (fun y (v : Fin 2 → Qg (𝓡 3) y) =>
        g1.inner y (v 0) (v 1) - g0.inner y (v 0) (v 1))) x ≤ gamma)
    (dUG : g0.acp (D0.j7 (D0.j7
      (fun y (v : Fin 2 → Qg (𝓡 3) y) =>
        g1.inner y (v 0) (v 1) - g0.inner y (v 0) (v 1)))) x ≤ gamma)
    (i j k l : Fin 3) :
    |inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ l) (e.symm
      (D1.curvature x (e (EuclideanSpace.basisFun (Fin 3) ℝ i))
          (e (EuclideanSpace.basisFun (Fin 3) ℝ j)) (e (EuclideanSpace.basisFun (Fin 3) ℝ k)) -
        D0.curvature x (e (EuclideanSpace.basisFun (Fin 3) ℝ i))
          (e (EuclideanSpace.basisFun (Fin 3) ℝ j)) (e (EuclideanSpace.basisFun (Fin 3) ℝ k))))| ≤
      18 * gamma + 810 * gamma ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let Delta := fun u v y => D1.aeZ u v y - D0.aeZ u v y
  let B := fun a c d => inner ℝ (b a) (e.symm (Delta (e (b c)) (e (b d)) x))
  let dB := fun a c d r =>
    inner ℝ (b a) (e.symm (fderiv ℝ (Delta (e (b c)) (e (b d))) x (e (b r))))
  have hB (a c d : Fin 3) : |B a c d| ≤ 9 * gamma :=
    pFy D0 D1 x e he kN cQ aYE bIo a c d
  have hdB (a c d r : Fin 3) : |dB a c d r| ≤ 9 * gamma + 162 * gamma ^ 2 :=
    pFz D0 D1 x e he hzero kN cQ
      aYE bIo dUG a c d r
  have hsum (a c d r : Fin 3) : |∑ m : Fin 3, B a c m * B m d r| ≤ 243 * gamma ^ 2 := by
    calc
      _ ≤ ∑ m : Fin 3, |B a c m * B m d r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m : Fin 3, (9 * gamma) * (9 * gamma) := by
        apply Finset.sum_le_sum
        intro m _
        rw [abs_mul]
        exact mul_le_mul (hB a c m) (hB m d r) (abs_nonneg _) (by positivity)
      _ = _ := by simp; ring
  rw [pFA D0 D1 x hzero]
  have aj7 (v1 v2 v3 v4 : E) :
      inner ℝ (b l) (e.symm (v1 - v2 + v3 - v4)) =
        inner ℝ (b l) (e.symm v1) - inner ℝ (b l) (e.symm v2) +
          inner ℝ (b l) (e.symm v3) - inner ℝ (b l) (e.symm v4) := by
    simp only [map_sub, map_add, inner_sub_right, inner_add_right]
  rw [aj7]
  rw [jTa D0 D1 e x,
    jTa D0 D1 e x]
  change |dB l j k i - dB l i k j +
      (∑ m : Fin 3, B l i m * B m j k) - (∑ m : Fin 3, B l j m * B m i k)| ≤ _
  calc
    _ ≤ |dB l j k i| + |dB l i k j| +
        |∑ m : Fin 3, B l i m * B m j k| + |∑ m : Fin 3, B l j m * B m i k| :=
      xpq _ _ _ _
    _ ≤ (9 * gamma + 162 * gamma ^ 2) + (9 * gamma + 162 * gamma ^ 2) +
        243 * gamma ^ 2 + 243 * gamma ^ 2 := by
      exact add_le_add (add_le_add (add_le_add (hdB l j k i) (hdB l i k j))
        (hsum l i j k)) (hsum l j i k)
    _ = _ := by ring
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped ENNReal
universe u
namespace PoincareMT.M51
open auj
structure a0S
    (S : afB.{u})
    (N : aKm S)
    (C : a0R S N)
    (F₀ : kW.{u}) (k : ℕ) where
  flow : ℕ → kW.{u}
  initial : aC8 F₀
  cGZ : initial.extended = flow 0
  step : ∀ n, aC8 (flow n)
  step_eq : ∀ n, (step n).extended = flow (n + 1)
  observation : ∀ n, adG (flow n)
  pne : ∀ n, (observation n).H = wO (k + n + 2)
  b15 : ∀ n,
    apF (aFf S N C (k + n)) (flow n) (observation n)
  amQ : ∀ n, ai7 (flow n)
  a6U : ∀ n,
    aIo (flow n) (flow n).vO
  evU : ∀ n, dD4 (flow n)
namespace a0S
variable {S : afB.{u}}
  {N : aKm S}
  {C : a0R S N}
  {F₀ : kW.{u}} {k : ℕ}
noncomputable def wCp
    (stage : ∀ n : ℕ, Σ F : kW.{u}, bq9 S N C (k + n) F)
    (hzero : (stage 0).1 = F₀)
    (hadj : ∀ n, (stage (n + 1)).1 = (stage n).2.extension.extended)
    (fq : ∀ n,
      (stage n).2.observation.H = wO (k + n + 2)) :
    a0S S N C F₀ k where
  flow n := (stage n).2.extension.extended
  initial := hzero ▸ (stage 0).2.extension
  cGZ := bk2.pnf hzero (stage 0).2.extension
  step n := hadj n ▸ (stage (n + 1)).2.extension
  step_eq n := bk2.pnf (hadj n) (stage (n + 1)).2.extension
  observation n := (stage n).2.observation
  pne := fq
  b15 n := (stage n).2.b15
  amQ n := (stage n).2.amQ
  a6U n := (stage n).2.a6U
  evU n := (stage n).2.evU
variable (Q : a0S S N C F₀ k)
theorem a1T (n : ℕ) : (Q.flow n).parameters = F₀.parameters := by
  induction n with
  | zero =>
    rw [← Q.cGZ]
    exact Q.initial.a1T
  | succ n ih =>
    rw [← Q.step_eq n]
    exact (Q.step n).a1T.trans ih
theorem alW (n : ℕ) :
    (Q.flow n).n5 = F₀.n5 := by
  induction n with
  | zero =>
    rw [← Q.cGZ]
    exact Q.initial.alW
  | succ n ih =>
    rw [← Q.step_eq n]
    exact (Q.step n).alW.trans ih
theorem aZ0 (n : ℕ) :
    (Q.flow n).aj5 = F₀.aj5 := by
  induction n with
  | zero =>
    rw [← Q.cGZ]
    exact Q.initial.aZ0
  | succ n ih =>
    rw [← Q.step_eq n]
    exact (Q.step n).aZ0.trans ih
theorem wCq (n : ℕ) :
    (Q.flow n).n5 = S.setup.n5 := by
  simpa only [ipG] using (Q.b15 n).alW
theorem wCr (n : ℕ) :
    (Q.flow n).aj5 = S.constants :=
  (Q.b15 n).aZ0
theorem pnh (n : ℕ) (B : ℝ) :
    ∃ m, n ≤ m ∧ B < (Q.observation m).H := by
  let m := max n (bJl B)
  have hindex : bJl B ≤ m := le_max_right _ _
  refine ⟨m, le_max_left _ _, ?_⟩
  rw [Q.pne]
  exact (fkZ B).trans_le (fk0.monotone (by omega))
theorem ipN (B : ℝ) : ∃ n, B < (Q.observation n).H := by
  obtain ⟨n, _, hn⟩ := Q.pnh 0 B
  exact ⟨n, hn⟩
theorem fUf (n : ℕ) {t : ℝ}
    (ht : 0 ≤ t) (hH : t < (Q.observation n).H) : t ∈ (Q.flow n).vO :=
  (Q.observation n).adn ⟨ht, hH⟩
end a0S
theorem pni
    {S : afB.{u}}
    {N : aKm S}
    {C : a0R S N}
    (A : bfZ S) (P : btn.{u})
    (d : ℝ) (hd : (auj.schedule S N C).Delta 0 ≤ d)
    (count : ∀ (B : ℝ) (V₀ : ℝ≥0∞) (hMin : ℝ),
      0 < B → V₀ ≠ (⊤ : ℝ≥0∞) → 0 < hMin →
      ∃ bound : ℕ, ∀ (G : kW.{u}) (O : adG G),
        G.n5 = S.setup.n5 →
        G.aj5 = S.constants → O.H ≤ B →
        ea4 G O →
        m7 (G.metric 0) univ ≤ V₀ →
        (∀ t ∈ G.lG ∩ abg O,
          G.parameters.delta t ≤ d ∧ hMin ≤ G.parameters.h t) →
        ∀ A : Finset ℝ,
          (↑A : Set ℝ) ⊆ G.lG ∩ abg O →
            A.card ≤ bound)
    (delta : ℝ → ℝ) {F₀ : kW.{u}} (k : ℕ)
    (X₀ : bq9 S N C k F₀)
    (hdelta : ∀ t, 0 ≤ t → F₀.parameters.delta t = delta t)
    (bk3 : ∀ j t, t ∈ auk j → 0 ≤ t →
      F₀.parameters.r t = (auj.schedule S N C).r j ∧
      F₀.parameters.kappa t = (auj.schedule S N C).kappa j ∧
      F₀.parameters.h t = S.setup.selector.h
        (delta t * F₀.parameters.r t) (delta t))
    (j8 : ∀ j t, t ∈ auk j → 0 ≤ t →
      delta t ≤ (auj.schedule S N C).Delta j) :
    Nonempty (a0S S N C F₀ k) := by
  obtain ⟨stage, hzero, agz⟩ :=
    wCs A P d hd count delta k X₀ hdelta bk3 j8
  exact ⟨a0S.wCp stage hzero
    (fun n => (agz n).1) (fun n => (agz n).2.1)⟩
end PoincareMT.M51
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.M51.bk2
variable {F G : kW.{u}}
  (D : aC8 F) (hD : D.extended = G)
include D hD
theorem fkV (t : ℝ) (ht : t ∈ F.vO) :
    t ∈ G.lG ↔ t ∈ F.lG := by
  subst G
  exact D.bXF t ht
theorem wBs
    (t : ℝ) (ht : t ∈ F.vO) (x : (F.slice t).carrier)
    (v w : Qg (𝓡 3) x) :
    (G.metric t).inner (dpA D hD t ht x)
      (mfderiv (𝓡 3) (𝓡 3) (dpA D hD t ht) x v)
      (mfderiv (𝓡 3) (𝓡 3) (dpA D hD t ht) x w) =
        (F.metric t).inner x v w := by
  subst G
  exact D.amg t ht x v w
theorem wBt (t : ℝ) (ht : t ∈ F.vO) :
    ame (G.metric t) (F.metric t) (dpA D hD t ht).symm 1 := by
  subst G
  exact D.fkW t ht
theorem pmK
    (a b : ℝ) (hab : a < b)
    (hJ : Set.Icc a b ⊆ F.vO)
    (habs : Disjoint F.lG (Set.Ioc a b))
    (hJ' : Set.Icc a b ⊆ G.vO)
    (fPH : Disjoint G.lG (Set.Ioc a b))
    (s t : Set.Icc a b) (x : (F.slice s.1).carrier) :
    (G.am3 a b hab hJ' fPH).transport s t
      (dpA D hD s.1 (hJ s.2) x) =
        dpA D hD t.1 (hJ t.2)
          ((F.am3 a b hab hJ habs).transport s t x) := by
  subst G
  exact D.eaU a b hab hJ habs hJ' fPH s t x
theorem jM4
    (T : ℝ) (hT : T ∈ F.lG)
    [Nonempty (F.slice T).carrier] [Nonempty (G.slice T).carrier]
    (hT' : T ∈ G.lG) :
    (G.event T hT').kQ = (F.event T hT).kQ := by
  subst G
  exact D.dcH T hT hT'
theorem pmL
    (T : ℝ) (hT : T ∈ F.lG) (hT' : T ∈ G.lG)
    [Nonempty (F.slice T).carrier] [Nonempty (G.slice T).carrier] :
    dpA D hD T (F.aiI hT) ''
      (F.event T hT).at5 = (G.event T hT').at5 := by
  subst G
  exact D.evS T hT hT'
theorem pmM
    (T : ℝ) (hT : T ∈ F.lG) (hT' : T ∈ G.lG)
    [Nonempty (F.slice T).carrier] [Nonempty (G.slice T).carrier]
    (t : Set.Ico (F.event T hT).kQ T)
    (ht : t.1 ∈ F.vO)
    (ht' : t.1 ∈ Set.Ico (G.event T hT').kQ T) :
    (fun x => ((G.event T hT').abr ⟨t.1, ht'⟩).symm
      (dpA D hD t.1 ht ((F.event T hT).abr t x))) ''
        (F.event T hT).acu = (G.event T hT').acu := by
  subst G
  exact D.eaV T hT hT' t ht ht'
theorem pmN
    (T : ℝ) (hT : T ∈ F.lG) (hT' : T ∈ G.lG)
    [Nonempty (F.slice T).carrier] [Nonempty (G.slice T).carrier]
    (t : Set.Ico (F.event T hT).kQ T)
    (ht : t.1 ∈ F.vO)
    (ht' : t.1 ∈ Set.Ico (G.event T hT').kQ T)
    (x : (F.slice (F.event T hT).kQ).carrier)
    (hx : x ∈ (F.event T hT).acu) :
    dpA D hD T (F.aiI hT)
      ((F.event T hT).abT.map x) =
        (G.event T hT').abT.map
          (((G.event T hT').abr ⟨t.1, ht'⟩).symm
            (dpA D hD t.1 ht ((F.event T hT).abr t x))) := by
  subst G
  exact D.eaW T hT hT' t ht ht' x hx
theorem pmO
    (T : ℝ) (hT : T ∈ F.lG)
    [IsEmpty (F.slice T).carrier] [IsEmpty (G.slice T).carrier]
    (hT' : T ∈ G.lG) :
    (G.aPe T hT').kQ =
      (F.aPe T hT).kQ := by
  subst G
  exact D.eTh T hT hT'
end PoincareMT.M51.bk2
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
theorem pZJ (j5 : aaM.{u} 3)
    {T tau : ℝ} (kB : 0 < tau) (gamma : ℝ → G.Point) (kN : Continuous gamma)
    (lB : ∀ s ∈ Icc 0 (Real.sqrt tau),
      G.e9.rW (gamma s) = T - s ^ 2)
    (R : cTO gamma 0 (Real.sqrt tau)) :
    ∃ p : ℕ → zH G T 0 tau (gamma 0) (gamma (Real.sqrt tau)),
      Tendsto (fun k => ag5 G (p k)) atTop (𝓝 R.action) := by
  classical
  have hab (i : Fin R.count) : R.node i.castSucc ≤ R.node i.succ :=
    R.monotone (Fin.castSucc_le_succ i)
  have hsrc (i : Fin R.count) :
      MapsTo gamma (Icc (R.node i.castSucc) (R.node i.succ)) (R.gauge i).source :=
    fun _ hs => R.source i (R.bem i hs)
  choose alpha d hd K hK ccd aal hlim a6o using fun i =>
    ynO (R.gauge i) (hab i) gamma kN.continuousOn
      (hsrc i) (R.velocity i) (R.primitive i)
  let theta (i : Fin R.count) (s : ℝ) := ((R.gauge i).lift (gamma s)).1
  have lX (i : Fin R.count) : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓡∂ 1) ∞ (theta i)
      (Icc (R.left i) (R.right i)) :=
    iBe (R.gauge i) gamma T (R.source i)
      (fun s hs => lB s (R.eWj i hs))
  have ahv : R.node 0 < R.node (Fin.last R.count) := by
    rw [R.first, R.last]
    exact Real.sqrt_pos.mpr kB
  have a7D (k : ℕ) := pZ3 R.node R.monotone ahv gamma kN T
    (by simpa only [R.first, R.last] using lB) R.gauge R.left R.right
    (by simpa only [R.first, R.last] using R.eWj)
    R.bem (by simpa only [R.first, R.last] using R.near) R.source
    (fun i => alpha i k) (fun i => (aal i k).1)
    (fun i => (aal i k).2.1) (fun i => (aal i k).2.2.1)
    (fun i => (aal i k).2.2.2.1) (fun i => (aal i k).2.2.2.2.1)
  choose g hg aiE hx hy foX using a7D
  let v (i : Fin R.count) (k : ℕ) := (hd i k).toLp (d i k)
  have hv (i : Fin R.count) (k : ℕ) :
      (v i k : ℝ → Qa ℝ (Fin 3))
        =ᵐ[volume.restrict (Icc (R.node i.castSucc) (R.node i.succ))]
          deriv (fun s => (alpha i k s).val) := by
    filter_upwards [(hd i k).coeFn_toLp] with s hs
    exact hs.trans ((aal i k).2.2.2.2.2.2.2.2 s).deriv.symm
  have arf (k : ℕ) := l95 j5 kB R.node R.monotone R.first R.last
    (g k) (by simpa only [R.first, R.last] using hg k)
    (by simpa only [R.first, R.last] using foX k)
    (by simpa only [R.first] using hx k) (by simpa only [R.last] using hy k)
    (fun i => (R.gauge i).index) theta (fun i => alpha i k)
    (fun i => ((lX i).mono (R.bem i)).of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
    (fun i => (aal i k).1.contMDiffOn.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
    (aiE k) (fun i => v i k) (fun i => hv i k)
  choose p _ afT using arf
  have abE (i : Fin R.count) : Tendsto (fun k =>
      b67 (R.gauge i).index (theta i) (alpha i k) (v i k)) atTop
      (𝓝 (dFL (R.gauge i) gamma (R.velocity i))) := by
    have h := pZ4 j5 (R.gauge i).index (R.gauge i).center
      (hab i) (theta i) ((lX i).continuousOn.mono (R.bem i)) (hK i)
      (alpha i) (fun s => ((R.gauge i).lift (gamma s)).2)
      (fun k => (aal i k).1.continuous.continuousOn)
      ((R.gauge i).smooth.continuousOn.snd.comp kN.continuousOn (hsrc i))
      (fun k => (aal i k).2.2.2.2.2.2.2.1) (ccd i) (hlim i)
      (v i) (R.velocity i) (a6o i)
    rw [l99 (R.gauge i) gamma (hsrc i) (hab i) (R.velocity i)] at h
    exact h
  refine ⟨p, ?_⟩
  simpa only [afT, cTO.action] using
    tendsto_finsetSum Finset.univ (fun i _ => abE i)
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Topology Manifold ContDiff
universe u
namespace PoincareMT.Proofs.wI
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem yot
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) (Z : G.Horizontal x)
    {b : ℝ} (hb : 0 < b) (fUA : T - b ^ 2 ∈ I.domain)
    {K : Set G.Point} (hK : Qd K) (C : ℝ)
    (hbound : ∀ s ∈ Ioo 0 b, (Z, s) ∈ E.domain →
      (brt E Z s).proj ∈ K ∧
        G.e9.q8.inner (brt E Z s).proj
          (brt E Z s).2 (brt E Z s).2 ≤ C) :
    (Z, b) ∈ E.domain := by
  let S : Set (Icc (0 : ℝ) b) := {s | (Z, s.val) ∈ E.domain}
  have hT : T ∈ I.domain := by
    rw [← G.e9.ct9]
    exact ⟨x, E.a0H⟩
  have htime := k6.jGq hT hb.le fUA
  have hopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    obtain ⟨U, hU, hsU, hsub⟩ := E.d8W (Z, s.val) hs
    have iJ : {t : Icc (0 : ℝ) b | (Z, t.val) ∈ U} ∈ 𝓝 s :=
      (hU.preimage (continuous_const.prodMk continuous_subtype_val)).mem_nhds hsU
    apply mem_of_superset iJ
    intro t ht
    exact hsub ⟨ht, t.property.1, htime t.val t.property⟩
  have hclosed : IsClosed S := by
    apply IsSeqClosed.isClosed
    intro u s hu abE
    by_cases hs0 : s.val = 0
    · change (Z, s.val) ∈ E.domain
      rw [hs0]
      exact E.bkW Z
    have hs : 0 < s.val := lt_of_le_of_ne s.property.1 (Ne.symm hs0)
    by_cases cZm : ∃ k, s.val ≤ (u k).val
    · obtain ⟨k, hk⟩ := cZm
      exact (E.bIZ Z).out (E.bkW Z) (hu k) ⟨s.property.1, hk⟩
    have aeP (k : ℕ) : (u k).val < s.val :=
      lt_of_not_ge (fun hk => cZm ⟨k, hk⟩)
    have hsk : Tendsto (fun k => (u k).val) atTop (𝓝 s.val) :=
      continuous_subtype_val.continuousAt.tendsto.comp abE
    have hbelow : ∀ᶠ k in atTop, 0 < (u k).val ∧ (u k).val < s.val :=
      (hsk.eventually (Ioi_mem_nhds hs)).and (Eventually.of_forall aeP)
    have zW : ∀ᶠ k in atTop,
        (brt E Z (u k).val).proj ∈ K ∧
          G.e9.q8.inner (brt E Z (u k).val).proj
            (brt E Z (u k).val).2 (brt E Z (u k).val).2 ≤ C := by
      filter_upwards [hbelow] with k hk
      exact hbound (u k).val ⟨hk.1, hk.2.trans_le s.property.2⟩ (hu k)
    obtain ⟨z, _, fjd⟩ := (l88 G hK C).exists_mapClusterPt
      (tendsto_principal.mpr zW)
    obtain ⟨r, hsr, _, akt⟩ := pYr jo j5 E Z
      hs hsk (fun k => hu k) hbelow z fjd
    exact (E.bIZ Z).out (E.bkW Z) akt ⟨s.property.1, hsr⟩
  let : PreconnectedSpace (Icc (0 : ℝ) b) := Subtype.preconnectedSpace isPreconnected_Icc
  have fMR : S = univ := (show IsClopen S from ⟨hclosed, hopen⟩).eq_univ
    ⟨⟨0, le_rfl, hb.le⟩, E.bkW Z⟩
  exact (Set.ext_iff.mp fMR ⟨b, hb.le, le_rfl⟩).mpr (mem_univ _)
theorem yoi
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) {b : ℝ} (hb : 0 < b)
    (fUA : T - b ^ 2 ∈ I.domain)
    {Zk : ℕ → G.Horizontal x} {Z : G.Horizontal x} (hZk : Tendsto Zk atTop (𝓝 Z))
    {bk : ℕ → ℝ} (hbk : Tendsto bk atTop (𝓝 b)) (f0j : ∀ k, 0 < bk k)
    (akt : ∀ k, (Zk k, bk k) ∈ E.domain)
    {K : Set G.Point} (hK : Qd K) (C : ℝ)
    (aak : ∀ k s, s ∈ Icc 0 (bk k) → E.gamma (Zk k) s ∈ K)
    (oM : ∀ k s, s ∈ Icc 0 (bk k) →
      G.e9.q8.inner
        ((E.adZ (Zk k) (bk k) (akt k) (f0j k)).curve s)
        ((E.adZ (Zk k) (bk k) (akt k) (f0j k)).zP s)
        ((E.adZ (Zk k) (bk k) (akt k) (f0j k)).zP s) ≤ C) :
    (Z, b) ∈ E.domain := by
  apply yot jo j5 E Z hb fUA hK C
  intro s hs hZ
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hbk.eventually (Ioi_mem_nhds hs.2))
  have hsb (k : ℕ) : s ≤ bk (k + N) := (hN (k + N) (Nat.le_add_left N k)).le
  have hprefix (k : ℕ) : (Zk (k + N), s) ∈ E.domain :=
    (E.bIZ (Zk (k + N))).out (E.bkW (Zk (k + N)))
      (akt (k + N)) ⟨hs.1.le, hsb k⟩
  apply pYq E hK C
    (hZk.comp (tendsto_add_atTop_nat N)) hs.1 hZ hprefix
  intro k
  let disk : Set (TotalSpace (Qa ℝ (Fin n)) G.Horizontal) :=
    {z | z.proj ∈ K ∧ G.e9.q8.inner z.proj z.2 z.2 ≤ C}
  change brt E (Zk (k + N)) s ∈ disk
  rw [pYs E (akt (k + N)) (f0j (k + N)) hs.1 (hsb k)]
  refine ⟨?_, oM (k + N) s ⟨hs.1.le, hsb k⟩⟩
  change (E.adZ (Zk (k + N)) (bk (k + N)) (akt (k + N)) (f0j (k + N))).curve s ∈ K
  rw [k6.cmx E (Zk (k + N)) (akt (k + N)) (f0j (k + N))
    (by simpa only [nU, Real.sqrt_zero, Real.sqrt_sq (f0j (k + N)).le]
      using (show s ∈ Icc 0 (bk (k + N)) from ⟨hs.1.le, hsb k⟩))]
  exact aak (k + N) s ⟨hs.1.le, hsb k⟩
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology BigOperators intervalIntegral
universe u
namespace PoincareMT.M09
export PoincareMT.xT (gGi)
end PoincareMT.M09
namespace PoincareMT.Proofs.wI
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T a b : ℝ} {x y : G.Point} {p : zH G T a b x y}
  {R : agU G p}
theorem yh0
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    {B : ℝ} (hB : ag5 G p < B) (hp : ajV p)
    (hmin : ∀ (z : G.Point) (q : zH G T a b x z),
      ag5 G q < B → ag5 G p ≤ ag5 G q)
    {Y : ∀ s, G.Horizontal (R.curve s)}
    (EY : ahK G R.curve (nU a b) Y)
    (hleft : Y (Real.sqrt a) = 0) :
    0 ≤ ∫ s in Real.sqrt a..Real.sqrt b, k6.aIn R EY EY s := by
  have hY := k6.dR1 EY (R.smooth.mono R.adn)
  obtain ⟨V, hfix, aaL, _⟩ :=
    k6.jEM R j5 Y hY hleft
  obtain ⟨D⟩ := k6.cgG V
  have hlocal := pYp j5 hB hmin V hfix
  have hP : IsOpen V.afZ := V.afZ_eq ▸ isOpen_Ioo
  have hzero : (0 : ℝ) ∈ V.afZ := by
    rw [V.afZ_eq]
    exact ⟨neg_lt_zero.mpr V.radius_pos, V.radius_pos⟩
  have hcont := (k6.ltY j5 V).continuousOn.continuousAt
    (hP.mem_nhds hzero)
  have hnonneg := M09.gGi (a5G V) 0 hcont hlocal
  obtain ⟨_, d, hd, heq⟩ := k6.gzG
    v8 jo j5 V D (fun _ hs W =>
      k6.dR0 v8 j5 hp
        D.bXf hs W)
  rw [hd.deriv, heq, k6.ltW V D hfix,
    l87 v8 j5 hB hp hmin,
    map_zero, zero_apply, zero_add,
    k6.jEN V D EY aaL] at hnonneg
  exact hnonneg
theorem yh1
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    {p : zH G T 0 b x y} (R : agU G p)
    {B : ℝ} (hB : ag5 G p < B) (hp : ajV p)
    (hmin : ∀ (z : G.Point) (q : zH G T 0 b x z),
      ag5 G q < B → ag5 G p ≤ ag5 G q) :
    b * afA G.wC (R.curve (Real.sqrt b)) +
      ag5 G p / (2 * Real.sqrt b) ≤ (n : ℝ) := by
  classical
  have hb : 0 < b := p.ad4
  have hs : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  obtain ⟨E⟩ := k6.dCl R
  have aCz : ∀ s ∈ Ioo 0 (Real.sqrt b), ∀ W,
      aCy G R E s W = 0 := by
    intro s h W
    apply k6.dR0 v8 j5 hp E
    simpa only [nU, Real.sqrt_zero] using Ioo_subset_Icc_self h
  have hK := k6.luf j5 R E
    (by simpa only [Real.sqrt_zero] using aCz)
  obtain ⟨P, hP, horth, _⟩ := k6.jEJ R jo j5
  let EP := fun i => Classical.choose (hP i).equation
  have hindex (i : Fin n) :
      0 ≤ ∫ s in Real.sqrt 0..Real.sqrt b, k6.aIn R
        (k6.bmN (EP i)) (k6.bmN (EP i)) s := by
    apply yh0 v8 jo j5 hB hp hmin
    exact (k6.gzE
      (Real.sqrt_lt_sqrt p.akW p.ad4)).1
  have hsum := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hindex i)
  rw [k6.jEL R jo j5 P hP EP horth hK,
    Real.sqrt_zero, sub_zero, Real.sq_sqrt hb.le] at hsum
  have hshift :
      (∫ t in 0..b, Real.sqrt t * (Real.sqrt t - Real.sqrt 0) ^ 2 *
        ct5 G p
          (fun r => aQB G (afA G.wC)
            (p.curve r)) t) = bIY G p
        (fun r => aQB G (afA G.wC)
          (p.curve r)) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hb.le
    intro t ht
    simp only [Real.sqrt_zero, sub_zero, Real.sq_sqrt ht.1.le]
    ring
  have hH := k6.oYd j5 R E aCz
  rw [k6.c1n,
    l87 v8 j5 hB hp hmin,
    map_zero, mul_zero, zero_div, add_zero] at hH
  simp only [Real.sqrt_zero, sub_zero] at hshift hsum
  rw [hshift, hH] at hsum
  have abK := mul_nonneg hsum hs.le
  have heq :
      ((n : ℝ) / Real.sqrt b -
        2 * Real.sqrt b * afA G.wC (R.curve (Real.sqrt b)) -
        (ag5 G p / 2 - Real.sqrt b ^ 3 *
          afA G.wC (R.curve (Real.sqrt b))) / b) * Real.sqrt b =
      (n : ℝ) - b * afA G.wC (R.curve (Real.sqrt b)) -
        ag5 G p / (2 * Real.sqrt b) := by
    set s := Real.sqrt b
    generalize afA G.wC (R.curve s) = rho
    generalize ag5 G p = L
    have hs0 : s ≠ 0 := hs.ne'
    have hs2 : b = s ^ 2 := (Real.sq_sqrt hb.le).symm
    rw [hs2]
    field_simp [hs0]
    ring
  rw [heq] at abK
  linarith
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.Proofs.wI
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
private theorem l90
    (E : acB G T x) (Z : G.Horizontal x)
    {a b : ℝ} (hab : a = b) (ha : 0 < a) (hb : 0 < b)
    (hZa : (Z, a) ∈ E.domain) (hZb : (Z, b) ∈ E.domain) :
    ajV (E.path Z a hZa ha) ↔ ajV (E.path Z b hZb hb) := by
  subst b
  rfl
theorem jYA
    (E : acB G T x) {b : ℝ} (hb : 0 < b)
    {y : G.Point} (p : zH G T 0 (b ^ 2) x y)
    {Z : G.Horizontal x} (hZ : (Z, b) ∈ E.domain)
    (htrace : EqOn p.curve (fun s => E.gamma Z (Real.sqrt s)) (Icc 0 (b ^ 2))) :
    E.action Z b = ag5 G p ∧
      (ajV p ↔ ajV (E.path Z b hZ hb)) := by
  have hy : y = E.gamma Z b := by
    have h := p.aQy.symm.trans (htrace ⟨sq_nonneg b, le_rfl⟩)
    simpa only [Real.sqrt_sq hb.le] using h
  subst y
  have heq : EqOn (E.path Z b hZ hb).curve p.curve (Ioo 0 (b ^ 2)) := by
    intro s hs
    exact (E.cH8 Z b hZ hb s (Ioo_subset_Icc_self hs)).trans
      (htrace (Ioo_subset_Icc_self hs)).symm
  exact ⟨(E.bPp Z b hZ hb).trans (k6.et7 _ _ heq),
    (k6.lwQ _ _ heq).symm⟩
theorem ynk
    (jo : kD.{0})
    (j5 : aaM.{u} n)
    (LG : bmH G)
    (E : acB G T x) {b : ℝ} (hb : 0 < b)
    (q0 : (G.slices (T - b ^ 2)).Point)
    (htime : T - b ^ 2 ∈ interior I.domain)
    {A : Set (G.slices (T - b ^ 2)).Point} (hA : IsClosed A)
    (hmin : ∀ q ∈ A, ∃ p : zH G T 0 (b ^ 2) x q.val,
      ajV p)
    {D : ℝ} (hD : 0 ≤ D)
    (afT : ∀ q ∈ A, ∀ p : zH G T 0 (b ^ 2) x q.val,
      ajV p → ag5 G p ≤ D)
    {K : Set G.Point} (hK : Qd K)
    (abP : ∀ Z : G.Horizontal x, (Z, b) ∈ E.domain → E.action Z b ≤ D →
      MapsTo (E.gamma Z) (Icc 0 b) K) :
    ∃ B : Set (G.Horizontal x), Qd B ∧
      (∀ Z ∈ B, ∃ hZ : (Z, b) ∈ E.domain, ajV (E.path Z b hZ hb)) ∧
      ∀ q ∈ A, ∀ p : zH G T 0 (b ^ 2) x q.val,
        ajV p → ∃ Z ∈ B,
          EqOn p.curve (fun s => E.gamma Z (Real.sqrt s)) (Icc 0 (b ^ 2)) ∧
          aL4 E (b ^ 2) (sq_nonneg b) q0 Z = q := by
  classical
  let metric := G.e9.q8.toRiemannianMetric
  let : Qe (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  let : FiniteDimensional ℝ (G.Horizontal x) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n)) G.Horizontal x
  let : FirstCountableTopology (G.Horizontal x) := UniformSpace.firstCountableTopology _
  let : SequentialSpace (G.Horizontal x) :=
    @FrechetUrysohnSpace.to_sequentialSpace _ _
      FirstCountableTopology.frechetUrysohnSpace
  obtain ⟨CR, bjh, hCR, ckB, m5, oR⟩ := l9U j5 hK
  let f := aL4 E (b ^ 2) (sq_nonneg b) q0
  let B : Set (G.Horizontal x) := {Z | ∃ hZ : (Z, b) ∈ E.domain,
    ajV (E.path Z b hZ hb) ∧ f Z ∈ A ∧ E.action Z b ≤ D}
  obtain ⟨C, hC, zQ⟩ := l9Y j5 E
    (H := b) hb hD hCR ckB m5 oR
  have foW (Z : G.Horizontal x) (hZB : Z ∈ B)
      (hZ : (Z, b) ∈ E.domain) (s : ℝ) (hs : s ∈ Icc 0 b) :
      G.e9.q8.inner ((E.adZ Z b hZ hb).curve s)
        ((E.adZ Z b hZ hb).zP s)
        ((E.adZ Z b hZ hb).zP s) ≤ C := by
    obtain ⟨_, _, _, hZD⟩ := hZB
    exact zQ Z b le_rfl le_rfl hZ hZD (fun r hr => abP Z hZ hZD hr) s hs
  have hclosed : IsClosed B := by
    apply IsSeqClosed.isClosed
    intro Zs Z hZs hlim
    have hall : ∀ k, ∃ hZ : (Zs k, b) ∈ E.domain,
        ajV (E.path (Zs k) b hZ hb) ∧ f (Zs k) ∈ A ∧ E.action (Zs k) b ≤ D := hZs
    choose akt jYJ rP pZ0 using hall
    have hZ : (Z, b) ∈ E.domain := pYt jo j5 E
      hb hlim akt hK C
      (fun k s hs => abP (Zs k) (akt k) (pZ0 k) hs)
      (fun k s hs => foW (Zs k) (hZs k) (akt k) s hs)
    have dVo : (Z, Real.sqrt (b ^ 2)) ∈ E.domain := by
      simpa only [Real.sqrt_sq hb.le] using hZ
    have l91 : ∀ k, (Zs k, Real.sqrt (b ^ 2)) ∈ E.domain := by
      simpa only [Real.sqrt_sq hb.le] using akt
    have ynl : ∀ k, ajV
        (E.path (Zs k) (Real.sqrt (b ^ 2)) (l91 k)
          (Real.sqrt_pos.mpr (sq_pos_of_pos hb))) := by
      intro k
      exact (l90 E (Zs k) (Real.sqrt_sq hb.le)
        _ hb (l91 k) (akt k)).mpr (jYJ k)
    have ynm : Tendsto (fun k => f (Zs k)) atTop (𝓝 (f Z)) :=
      (eyp E (sq_nonneg b) q0 dVo).continuousAt.tendsto.comp hlim
    have hZA : f Z ∈ A := hA.mem_of_tendsto ynm (Eventually.of_forall rP)
    have iBd : ajV (E.path Z b hZ hb) := by
      exact (l90 E Z (Real.sqrt_sq hb.le) _ hb dVo hZ).mp
        (ymV j5 LG E (sq_pos_of_pos hb) q0 hlim
          l91 ynl dVo htime (hmin (f Z) hZA))
    have l92 : Tendsto (fun k => E.action (Zs k) b) atTop (𝓝 (E.action Z b)) :=
      ((LG.exponential.dRW T x E).2 Z b hZ hb).1.continuousAt.tendsto.comp hlim
    exact ⟨hZ, iBd, hZA, le_of_tendsto l92 (Eventually.of_forall pZ0)⟩
  have hbounded : B ⊆ Metric.closedBall (0 : G.Horizontal x) (Real.sqrt C) := by
    intro Z hZB
    obtain ⟨hZ, _, _, _⟩ := (show Z ∈ B from hZB)
    let Q : aIj G T (b ^ 2) x (E.gamma Z b) Z := {
      path := E.path Z b hZ hb
      adZ := E.adZ Z b hZ hb
      extension := E.c0O Z b hZ hb
      euler := E.da5 Z b hZ hb
      bSZ := E.eO0 Z b hZ hb }
    have hbound := foW Z hZB hZ 0 ⟨le_rfl, hb.le⟩
    change G.e9.q8.inner (Q.adZ.curve 0)
      (Q.adZ.zP 0) (Q.adZ.zP 0) ≤ C at hbound
    rw [l93 Q] at hbound
    change 4 * inner ℝ Z Z ≤ C at hbound
    rw [real_inner_self_eq_norm_sq] at hbound
    have hnorm : ‖Z‖ ≤ Real.sqrt C := by
      nlinarith [Real.sq_sqrt hC, Real.sqrt_nonneg C, norm_nonneg Z, sq_nonneg ‖Z‖]
    simpa only [Metric.mem_closedBall, dist_zero_right] using hnorm
  refine ⟨B, (isCompact_closedBall (0 : G.Horizontal x) (Real.sqrt C)).of_isClosed_subset
    hclosed hbounded, ?_, ?_⟩
  · intro Z hZB
    obtain ⟨hZ, iBb, _, _⟩ := hZB
    exact ⟨hZ, iBb⟩
  · intro q hq p hp
    obtain ⟨Z, dVo, htrace, j6⟩ := gKe LG E p hp
    have hZ : (Z, b) ∈ E.domain := by simpa only [Real.sqrt_sq hb.le] using dVo
    obtain ⟨hact, aFM⟩ := jYA E hb p hZ htrace
    have hpoint : f Z = q := by
      apply Subtype.ext
      exact (c3l E (sq_nonneg b) q0 dVo).trans j6
    refine ⟨Z, ⟨hZ, aFM.mp hp, ?_, hact.le.trans (afT q hq p hp)⟩, htrace, hpoint⟩
    rw [hpoint]
    exact hq
theorem pLK
    (jo : kD.{0})
    (j5 : aaM.{u} n)
    (LG : bmH G)
    (E : acB G T x) {b : ℝ} (hb : 0 < b)
    (H : alT G T (b ^ 2) x E)
    (q0 : (G.slices (T - b ^ 2)).Point)
    (htime : T - b ^ 2 ∈ interior I.domain)
    {A : Set (G.slices (T - b ^ 2)).Point} (hA : IsOpen A)
    (hmin : ∀ q ∈ closure A, ∃ p : zH G T 0 (b ^ 2) x q.val,
      ajV p)
    {D : ℝ} (hD : 0 ≤ D)
    (afT : ∀ q ∈ closure A, ∀ p : zH G T 0 (b ^ 2) x q.val,
      ajV p → ag5 G p ≤ D)
    {K : Set G.Point} (hK : Qd K)
    (abP : ∀ Z : G.Horizontal x, (Z, b) ∈ E.domain → E.action Z b ≤ D →
      MapsTo (E.gamma Z) (Icc 0 b) K) :
    m7 (G.slices (T - b ^ 2)).abN
      (A \ H.ahe '' H.carrier) = 0 := by
  classical
  obtain ⟨B, hB, akt, w7⟩ := ynk jo j5 LG E hb
    q0 htime isClosed_closure hmin hD afT hK abP
  choose hBD c3m using akt
  have l94 : ∀ Z ∈ B, (Z, Real.sqrt (b ^ 2)) ∈ E.domain := by
    simpa only [Real.sqrt_sq hb.le] using hBD
  have ynp : ∀ Z (hZB : Z ∈ B), ajV
      (E.path Z (Real.sqrt (b ^ 2)) (l94 Z hZB) (Real.sqrt_pos.mpr H.ai5)) := by
    intro Z hZB
    exact (l90 E Z (Real.sqrt_sq hb.le)
      _ hb (l94 Z hZB) (hBD Z hZB)).mpr (c3m Z hZB)
  exact ym1 jo j5 LG E H q0 hA hB l94
    ynp (fun q hq => hmin q (subset_closure hq))
    (fun q hq p hp => w7 q (subset_closure hq) p hp)
end PoincareMT.Proofs.wI
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.M32
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
private theorem xUf
    {k : ℕ} {ι : Type*} {l : Filter ι}
    {A : ι → ContinuousMultilinearMap ℝ
      (fun _ : Fin k => Qa ℝ (Fin 3)) ℝ}
    (hA : ∀ v, Tendsto (fun i => A i v) l (𝓝 0)) :
    Tendsto A l (𝓝 0) := by
  classical
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  apply squeeze_zero_norm (a := fun i =>
    Real.sqrt (∑ a : Fin k → Fin 3, (A i (fun r => b (a r))) ^ 2))
  · intro i
    apply ContinuousMultilinearMap.opNorm_le_bound (Real.sqrt_nonneg _)
    intro v
    exact fFe
      (A i).toMultilinearMap b v
  · have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin k → Fin 3))
      (fun a _ => (hA (fun r => b (a r))).pow 2)
    simp only [zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero] at hsum
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsum
private theorem l3t
    {k : ℕ} {ι : Type*} {l : Filter ι}
    {g : RiemannianMetric 3 (Qa ℝ (Fin 3))}
    {T : ι → r6 3 (Qa ℝ (Fin 3)) k}
    (hT : ∀ i, vX (T i))
    (x : Qa ℝ (Fin 3))
    (h : Tendsto (fun i => g.acp (T i) x) l (𝓝 0))
    (v : Fin k → Qa ℝ (Fin 3)) :
    Tendsto (fun i => T i x v) l (𝓝 0) := by
  apply squeeze_zero_norm (a := fun i =>
    g.acp (T i) x * ∏ r, g.cV x (v r))
  · intro i
    obtain ⟨A, hA⟩ := (hT i).1 x
    exact bSa g (T i) x A hA v
  · simpa using h.mul_const (∏ r, g.cV x (v r))
private theorem pQe
    {k : ℕ} {T : r6 3 (Qa ℝ (Fin 3)) k}
    (hT : vX T) (x : Qa ℝ (Fin 3))
    (v : Fin k → Qa ℝ (Fin 3)) :
    ContDiffAt ℝ ∞ (fun y => T y v) x := by
  have h := (aei.evaluation v).contDiff.contDiffAt.comp x
    (aO.dx8 hT
      (0 : EuclideanSpace ℝ (Fin 3)) (by simp : x ∈
        (extChartAt (𝓡 3) (0 : Qa ℝ (Fin 3))).target))
  simpa only [Function.comp_def, aei.gqF,
    aO.cYG,
    aO.dNm,
    extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, id_eq] using h
private theorem l3u
    {k : ℕ} {ι : Type*} {l : Filter ι}
    {g : RiemannianMetric 3 (Qa ℝ (Fin 3))} (D : aO g)
    {T : ι → r6 3 (Qa ℝ (Fin 3)) k}
    (hT : ∀ i, vX (T i))
    (x : Qa ℝ (Fin 3))
    (hzero : Tendsto (fun i => g.acp (T i) x) l (𝓝 0))
    (hone : Tendsto (fun i => g.acp
      (D.j7 (T i)) x) l (𝓝 0))
    (V : Fin k → Qa ℝ (Fin 3) → Qa ℝ (Fin 3))
    (hV : ∀ j, Qf ℝ (V j) x)
    (a : Qa ℝ (Fin 3)) :
    Tendsto (fun i => fderiv ℝ (fun y => T i y (fun j => V j y)) x a)
      l (𝓝 0) := by
  classical
  have fO := l3t
    (fun i => D.a3P (hT i)) x hone
    (Fin.cons a (fun j => V j x))
  have hsum := tendsto_finsetSum Finset.univ (fun j _ =>
    l3t hT x hzero
      (Function.update (fun r => V r x) j
        (ah8.afs g id (V j) a x)))
  have heq (i : ι) := D.dNo
    (hT i) (q := id) (p := x) differentiableAt_id hV a
  simp only [id_eq, fderiv_id, ContinuousLinearMap.id_apply] at heq
  simp_rw [heq]
  simpa using fO.add hsum
private theorem xUg
    {k : ℕ} {T : r6 3 (Qa ℝ (Fin 3)) k}
    (hT : vX T) (x : Qa ℝ (Fin 3))
    (V : Fin k → Qa ℝ (Fin 3) → Qa ℝ (Fin 3))
    (hV : ∀ j, Qf ℝ (V j) x) :
    Qf ℝ (fun y => T y (fun j => V j y)) x := by
  let S := fun y => aO.c75 hT
    (0 : Qa ℝ (Fin 3)) y
  have hS : Qf ℝ S x := by
    have h := aO.dx8 hT
      (0 : EuclideanSpace ℝ (Fin 3)) (by simp : x ∈
        (extChartAt (𝓡 3) (0 : Qa ℝ (Fin 3))).target)
    simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, id_eq] using h.differentiableAt (by simp)
  have hC := (aei.eJm
    (E := Qa ℝ (Fin 3)) (k := k)).hasFDerivAt.comp x hS.hasFDerivAt
  have h := (hC.continuousMultilinearMap_apply (fun j => (hV j).hasFDerivAt)).differentiableAt
  simpa only [Function.comp_apply, aei.fE9, S,
    aO.cYG,
    aO.dNm] using h
private theorem xUh
    {k : ℕ} {ι : Type*} {l : Filter ι}
    {g : RiemannianMetric 3 (Qa ℝ (Fin 3))} (D : aO g)
    {T : ι → r6 3 (Qa ℝ (Fin 3)) k}
    (hT : ∀ i, vX (T i))
    (x : Qa ℝ (Fin 3))
    (qO : ∀ r : ℕ, r ≤ 2 → Tendsto (fun i =>
      g.acp (D.aaC (T i) r) x) l (𝓝 0))
    (r : ℕ) (hr : r ≤ 2) (v : Fin k → Qa ℝ (Fin 3)) :
    Tendsto (fun i => iteratedFDeriv ℝ r (fun y => T i y v) x) l (𝓝 0) := by
  classical
  have hzero := qO 0 (by omega)
  have hone := qO 1 (by omega)
  have htwo := qO 2 (by omega)
  change Tendsto (fun i => g.acp (T i) x) l (𝓝 0) at hzero
  change Tendsto (fun i => g.acp (D.j7 (T i)) x)
    l (𝓝 0) at hone
  change Tendsto (fun i => g.acp
    (D.j7 (D.j7 (T i))) x)
    l (𝓝 0) at htwo
  apply xUf
  intro w
  interval_cases r
  · simpa only [iteratedFDeriv_zero_apply] using
      l3t hT x hzero v
  · simpa only [iteratedFDeriv_one_apply] using
      l3u D hT x hzero hone
        (fun j _ => v j) (fun _ => differentiableAt_const _) (w 0)
  · let a := w 0
    let b := w 1
    let Γ := abq.aaZ g.jd
    let W := fun j : Fin k => fun s : Fin k =>
      fun y : Qa ℝ (Fin 3) => Function.update v j (Γ y b (v j)) s
    have hΓ : ContDiff ℝ ∞ Γ := contDiff_iff_contDiffAt.mpr fun y =>
      abq.aOg
        (g.afL y) (g.akx y)
    have hW (j s : Fin k) : Qf ℝ (W j s) x := by
      by_cases hsj : s = j
      · subst s
        simpa only [W, Function.update_self] using
          ((hΓ.contDiffAt.clm_apply contDiffAt_const).clm_apply
            contDiffAt_const).differentiableAt (by simp)
      · simpa only [W, Function.update_of_ne hsj] using
          (differentiableAt_const (v s) : Qf ℝ (fun _ => v s) x)
    have heq (i : ι) :
        (fun y => fderiv ℝ (fun z => T i z v) y b) =
          fun y => D.j7 (T i) y (Fin.cons b v) +
            ∑ j : Fin k, T i y (fun s => W j s y) := by
      funext y
      have h := D.dNo (hT i)
        (q := id) (p := y) differentiableAt_id
        (V := fun j _ => v j) (fun _ => differentiableAt_const _) b
      simpa only [id_eq, fderiv_id, ContinuousLinearMap.id_apply,
        aO.c76,
        ah8.bp4, fderiv_const_apply,
        zero_apply, zero_add, W, Γ] using h
    have ca0 (i : ι) : Qf ℝ
        (fun y => D.j7 (T i) y (Fin.cons b v)) x :=
      (pQe (D.a3P (hT i))
        x (Fin.cons b v)).differentiableAt (by simp)
    have eIn (i : ι) (j : Fin k) :
        Qf ℝ (fun y => T i y (fun s => W j s y)) x :=
      xUg (hT i) x (W j) (hW j)
    have fO := l3u (k := k + 1) D
      (T := fun i => D.j7 (T i))
      (fun i => D.a3P (hT i)) x hone htwo
      (fun j _ => (Fin.cons b v : Fin (k + 1) → Qa ℝ (Fin 3)) j)
      (by intro j; exact differentiableAt_const _) a
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin k)) (fun j _ =>
      l3u D hT x hzero hone (W j) (hW j) a)
    have kJ (i : ι) :
        iteratedFDeriv ℝ 2 (fun y => T i y v) x w =
          fderiv ℝ (fun y => D.j7 (T i) y
            (Fin.cons b v)) x a +
          ∑ j : Fin k, fderiv ℝ (fun y => T i y (fun s => W j s y)) x a := by
      have hd : Qf ℝ (iteratedFDeriv ℝ 1 (fun y => T i y v)) x :=
        ((pQe (hT i) x v).iteratedFDeriv_right
          (m := ∞) (by simp)).differentiableAt (by simp)
      rw [hd.iteratedFDeriv_succ_apply_left' (m := w)]
      simp only [iteratedFDeriv_one_apply]
      change fderiv ℝ (fun y => fderiv ℝ (fun z => T i z v) y b) x a = _
      rw [heq, fderiv_fun_add (ca0 i) (DifferentiableAt.fun_sum
        (fun j _ => eIn i j)), fderiv_fun_sum (fun j _ => eIn i j)]
      simp only [add_apply, sum_apply]
    simp_rw [kJ]
    simpa using fO.add hsum
private theorem xUi
    {ι : Type*} {l : Filter ι}
    {g : RiemannianMetric 3 (Qa ℝ (Fin 3))} (D : aO g)
    {h : ι → RiemannianMetric 3 (Qa ℝ (Fin 3))}
    (DH : ∀ i, aO (h i)) (x : Qa ℝ (Fin 3))
    (qO : ∀ r : ℕ, r ≤ 2 → Tendsto (fun i => g.acp
      (D.aaC
        (fun y (v : Fin 2 → Qa ℝ (Fin 3)) =>
          (h i).inner y (v 0) (v 1) - g.inner y (v 0) (v 1)) r) x)
      l (𝓝 0)) :
    Tendsto (fun i => (DH i).aF x) l (𝓝 (D.aF x)) := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  apply aO.d3a DH D x b
  intro r hr a c
  have he := xUh D
    (fun i => (Poincare.bY.ad8.bES (h i)).sub
      (Poincare.bY.ad8.bES g)) x qO r hr ![b a, b c]
  have hsm (g' : RiemannianMetric 3 (Qa ℝ (Fin 3))) :
      ContDiffAt ℝ r (fun y => g'.inner y (b a) (b c)) x := by
    have hs : ContDiffAt ℝ ∞ (fun y => g'.inner y (b a) (b c)) x :=
      ((g'.afL x).clm_apply
        contDiffAt_const).clm_apply contDiffAt_const
    exact hs.of_le (by norm_cast; exact le_top)
  have hid (i : ι) :
      iteratedFDeriv ℝ r (fun y => (h i).inner y (b a) (b c) - g.inner y (b a) (b c)) x =
        iteratedFDeriv ℝ r (fun y => (h i).inner y (b a) (b c)) x -
          iteratedFDeriv ℝ r (fun y => g.inner y (b a) (b c)) x :=
    fun_iteratedFDeriv_sub_apply (hsm (h i)) (hsm g)
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at he
  simp_rw [hid] at he
  simpa only [sub_add_cancel, zero_add] using he.add_const
    (iteratedFDeriv ℝ r (fun y => g.inner y (b a) (b c)) x)
theorem fYU
    {g : RiemannianMetric 3 (Qa ℝ (Fin 3))}
    (D : aO g) (x : Qa ℝ (Fin 3))
    {alpha : ℝ} (aal : 0 < alpha) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ (h : RiemannianMetric 3 (Qa ℝ (Fin 3))) (DH : aO h),
        (∀ r : ℕ, r ≤ 2 → g.acp
          (D.aaC
            (fun y (v : Fin 2 → Qa ℝ (Fin 3)) =>
              h.inner y (v 0) (v 1) - g.inner y (v 0) (v 1)) r) x < delta) →
        |DH.aF x - D.aF x| < alpha := by
  let Data := (h : RiemannianMetric 3 (Qa ℝ (Fin 3))) × aO h
  let J : Data → Fin 3 → ℝ := fun p r => g.acp
    (D.aaC
      (fun y (v : Fin 2 → Qa ℝ (Fin 3)) =>
        p.1.inner y (v 0) (v 1) - g.inner y (v 0) (v 1)) r.val) x
  let L := Filter.comap J (𝓝 0)
  have hJ : Tendsto J L (𝓝 0) := tendsto_comap
  have qO (r : ℕ) (hr : r ≤ 2) : Tendsto (fun p : Data => g.acp
      (D.aaC
        (fun y (v : Fin 2 → Qa ℝ (Fin 3)) =>
          p.1.inner y (v 0) (v 1) - g.inner y (v 0) (v 1)) r) x) L (𝓝 0) := by
    exact ((continuous_apply (⟨r, by omega⟩ : Fin 3)).tendsto 0).comp hJ
  have hscalar := xUi D (fun p : Data => p.2) x qO
  obtain ⟨delta, hdelta, hbound⟩ := (Metric.nhds_basis_ball.comap J).mem_iff.mp
    (hscalar (Metric.ball_mem_nhds (D.aF x) aal))
  refine ⟨delta, hdelta, fun h DH lZ => ?_⟩
  have l3v : J ⟨h, DH⟩ ∈ Metric.ball 0 delta := by
    rw [Metric.mem_ball, dist_pi_lt_iff hdelta]
    intro r
    simpa only [Real.dist_eq, Pi.zero_apply, sub_zero, J,
      RiemannianMetric.acp, abs_of_nonneg (Real.sqrt_nonneg _)] using
      lZ r.val (by omega)
  simpa only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] using hbound l3v
end PoincareMT.M32
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
universe u
namespace PoincareMT.M32
open Set
open scoped Manifold ContDiff Bundle ENNReal _root_.Topology
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
theorem iyQ
    {M : Type u} [TopologicalSpace M] [T3Space M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (P : c2Y.{u}) (F : bY 3 M (Iic 0))
    (hc : ∀ t ≤ 0, mC (F.metric t))
    (hop : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ B)
    {κ : ℝ} (hκ : 0 < κ) (hnc : aBl F κ)
    (hscalar : ∃ p, 0 < (F.connection 0).aF p)
    (γ : ℝ → M)
    (hγ : ∀ s t : ℝ, (F.metric 0).edist (γ s) (γ t) = ENNReal.ofReal |s - t|) :
    ∃ C : d5.{u} 2,
      letI : ConnectedSpace C.carrier := connectedSpace_iff_univ.mpr C.connected
      ∃ A : oz 2 C.carrier,
        A.kappa = κ / 2 ∧ Nonempty (bC7 A) ∧
        ∃ e : (C.carrier × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ M,
          (∀ t ≤ 0, ∀ (z : C.carrier × ℝ)
            (v w : TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
            (F.metric t).inner (e z)
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z v)
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z w) =
                (A.flow.metric t).inner z.1 v.1 w.1 + v.2 * w.2) ∧
          (∀ t ≤ 0, ∀ x,
            (A.flow.connection t).iQ (e.symm x).1 =
              (F.connection t).iQ x) := by
  let : SecondCountableTopology M := (F.metric 0).secondCountableTopology
  let f := (F.metric 0).aiH γ
  obtain ⟨hf, hu, _, hconn, A, _, hconstant, e, _, d7, hnorm⟩ :=
    F.jGM
      P.m04 hc hop hB hbound hκ hnc hscalar γ hγ
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := Poincare.Geometry.Manifold.ahV.ahu hf
    (⊤ : TopologicalSpace.Opens M)
    (fun x _ => RiemannianMetric.awM hu x) 2 0
  let := Poincare.Geometry.Manifold.ahV.alx hf
    (⊤ : TopologicalSpace.Opens M)
    (fun x _ => RiemannianMetric.awM hu x) 2 0
  let : ConnectedSpace (RiemannianMetric.aty f) := hconn
  let C := d5.btL 2 (RiemannianMetric.aty f)
  exact ⟨C, A, hconstant, P.pOK A, e, d7, hnorm⟩
theorem xWv
    (P : c2Y.{u})
    (L : akC.{u} (acV ⊤)) {κ : ℝ}
    (I : cS4 L κ) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ t ≤ 0, ∀ x, (L.flow.connection t).iQ x ≤ B)
    (γ : ℝ → L.carrier.carrier)
    (hγ : ∀ s t : ℝ,
      (L.flow.metric 0).edist (γ s) (γ t) = ENNReal.ofReal |s - t|) :
    ∃ C : d5.{u} 2,
      letI : ConnectedSpace C.carrier := connectedSpace_iff_univ.mpr C.connected
      ∃ A : oz 2 C.carrier,
        A.kappa = κ / 2 ∧ Nonempty (bC7 A) ∧
        ∃ e : (C.carrier × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ L.carrier.carrier,
          (∀ t ≤ 0, ∀ (z : C.carrier × ℝ)
            (v w : TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
            (L.flow.metric t).inner (e z)
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z v)
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z w) =
                (A.flow.metric t).inner z.1 v.1 w.1 + v.2 * w.2) ∧
          (∀ t ≤ 0, ∀ x,
            (A.flow.connection t).iQ (e.symm x).1 =
              (L.flow.connection t).iQ x) := by
  let : ConnectedSpace L.carrier.carrier := L.connectedSpace
  let K := I.certificate.solution
  have fY4 : ∀ t ≤ 0, ∀ x, (K.flow.connection t).iQ x ≤ B := by
    intro t ht x
    rw [pQG L I t ht x]
    exact hbound t ht x
  have hscalar : ∃ p, 0 < (K.flow.connection 0).aF p := by
    refine ⟨L.base, ?_⟩
    rw [xWe L I 0 le_rfl L.base,
      L.bC9]
    exact zero_lt_one
  have hγK : ∀ s t : ℝ,
      (K.flow.metric 0).edist (γ s) (γ t) = ENNReal.ofReal |s - t| := by
    intro s t
    rw [I.certificate.ahN 0 le_rfl]
    exact hγ s t
  obtain ⟨C, hC⟩ := iyQ
    P K.flow K.complete K.au2 hB fY4
    K.aqS K.asd hscalar γ hγK
  let : ConnectedSpace C.carrier := connectedSpace_iff_univ.mpr C.connected
  obtain ⟨A, aaS, aeV, e, d7, hnorm⟩ := hC
  refine ⟨C, A, aaS.trans (congrArg (fun k : ℝ => k / 2) I.certificate.dct),
    aeV, e, ?_, ?_⟩
  · intro t ht z v w
    rw [← I.certificate.ahN t ht]
    exact d7 t ht z v w
  · intro t ht x
    exact (hnorm t ht x).trans (pQG L I t ht x)
theorem xWw
    (P : c2Y.{u})
    {S : aew.{u}} {κ r₀ : ℝ}
    (G : ewi S κ r₀ ⊤) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ t ≤ 0, ∀ x,
      (G.convergence.limit.flow.connection t).iQ x ≤ B)
    (γ : ℝ → G.convergence.limit.carrier.carrier)
    (hγ : ∀ s t : ℝ,
      (G.convergence.limit.flow.metric 0).edist (γ s) (γ t) = ENNReal.ofReal |s - t|) :
    ∃ C : d5.{u} 2,
      letI : ConnectedSpace C.carrier := connectedSpace_iff_univ.mpr C.connected
      ∃ A : oz 2 C.carrier,
        A.kappa = κ / 2 ∧ Nonempty (bC7 A) ∧
        ∃ e : (C.carrier × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯
            G.convergence.limit.carrier.carrier,
          (∀ t ≤ 0, ∀ (z : C.carrier × ℝ)
            (v w : TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
            (G.convergence.limit.flow.metric t).inner (e z)
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z v)
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z w) =
                (A.flow.metric t).inner z.1 v.1 w.1 + v.2 * w.2) ∧
          (∀ t ≤ 0, ∀ x,
            (A.flow.connection t).iQ (e.symm x).1 =
              (G.convergence.limit.flow.connection t).iQ x) := by
  obtain ⟨I⟩ := G.fU1 rfl
  exact xWv
    P G.convergence.limit I hB hbound γ hγ
end PoincareMT.M32
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
universe u
namespace PoincareMT.M32
open Set TopologicalSpace
open RiemannianMetric
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle ENNReal _root_.Topology
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
theorem xWW
    (P : c2Y.{u}) {T₀ : ℝ≥0∞}
    (L : akC.{u} (acV T₀))
    {T : ℝ} (hT : 0 < T) (hsub : Icc (-T) 0 ⊆ acV T₀)
    (γ : ℝ → L.carrier.carrier)
    (hγ : ∀ s t : ℝ,
      (L.flow.metric 0).edist (γ s) (γ t) = ENNReal.ofReal |s - t|) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ t ∈ Icc (-T) 0, ∀ x,
        |(L.flow.connection t).iQ x| ≤ B) ∧
      ∃ C : d5.{u} 2,
        ∃ H : bY 2 C.carrier (Icc (-T) 0),
          (∀ t ∈ Icc (-T) 0, mC (H.metric t)) ∧
          (∀ t ∈ Icc (-T) 0, ∀ y, (H.connection t).aaO y) ∧
          (∀ t ∈ Icc (-T) 0, ∀ y, (H.connection t).iQ y ≤ B) ∧
          ∃ e : (C.carrier × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ L.carrier.carrier,
            (∀ z, (L.flow.metric 0).aiH γ (e z) = z.2) ∧
            (∀ t ∈ Icc (-T) 0, ∀ (z : C.carrier × ℝ)
              (v w : Qg ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
              (L.flow.metric t).inner (e z)
                (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z v)
                (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z w) =
                  (H.metric t).inner z.1 v.1 w.1 + v.2 * w.2) ∧
            (∀ t ∈ Icc (-T) 0, ∀ x,
              (H.connection t).aF (e.symm x).1 =
                (L.flow.connection t).aF x) ∧
            (∀ t ∈ Icc (-T) 0, ∀ x,
              (H.connection t).iQ (e.symm x).1 =
                (L.flow.connection t).iQ x) ∧
            (H.connection 0).aF (e.symm L.base).1 = 1 := by
  let : ConnectedSpace L.carrier.carrier := L.connectedSpace
  let f := (L.flow.metric 0).aiH γ
  obtain ⟨hf, _, hp⟩ := xWU P L hT hsub γ hγ
  have hneg : -T < 0 := by linarith
  have hzero : (0 : ℝ) ∈ Icc (-T) 0 := ⟨hneg.le, le_rfl⟩
  have hnontrivial : (Icc (-T) (0 : ℝ)).Nontrivial :=
    ⟨-T, ⟨le_rfl, hneg.le⟩, 0, hzero, hneg.ne⟩
  let F := Poincare.Geometry.bY.ad8.asr
    L.flow hsub ordConnected_Icc hnontrivial
  have hc : ∀ t ∈ Icc (-T) 0, mC (F.metric t) :=
    fun t ht => L.complete t (hsub ht)
  have hop : ∀ t ∈ Icc (-T) 0, ∀ x,
      (F.connection t).aaO x :=
    fun t ht x => L.au2 t (hsub ht) x
  obtain ⟨B, hB, hbound⟩ :=
    L.c2X (Icc (-T) 0) isCompact_Icc hsub
  have aWT : ∀ t ∈ Icc (-T) 0, ∀ x, (F.connection t).iQ x ≤ B :=
    fun t ht x => (le_abs_self _).trans (hbound t ht x)
  let ckf : ∀ t ∈ Icc (-T) 0, aJ6 (F.connection t) f :=
    fun t ht => (hp t ht).2.1
  let dSq : ∀ t ∈ Icc (-T) 0, aIC (F.connection t) f :=
    fun t ht => (hp t ht).2.2
  let : Fact (Module.finrank ℝ (Qa ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let hreg := fun x (_ : x ∈ (⊤ : Opens L.carrier.carrier)) =>
    awM (ckf 0 hzero) x
  let := ahu hf (⊤ : Opens L.carrier.carrier) hreg 2 0
  let := alx hf (⊤ : Opens L.carrier.carrier) hreg 2 0
  let H := F.dSr hf hzero ckf dSq
  obtain ⟨_, hconn, hcomplete, yZ, hnorm, _⟩ :=
    F.ij8 hf hzero ckf dSq hc hop aWT
  let : ConnectedSpace (aty f) := hconn
  obtain ⟨_, _, _, Φ, e, hΦ0, hΦ, he, jU, _, _, _, _⟩ :=
    dNc (n := 2)
      (hc 0 hzero) hf (ckf 0 hzero) (dSq 0 hzero)
  have ad7 (t : ℝ) (ht : t ∈ Icc (-T) 0) :
      (∀ (z : aty f × ℝ) (v w : Qg ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
        (F.metric t).inner (e z)
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z v)
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z w) =
            (H.metric t).inner z.1 v.1 w.1 + v.2 * w.2) ∧
      (∀ x, (H.connection t).aF (e.symm x).1 =
        (F.connection t).aF x) ∧
      (∀ x, (H.connection t).iQ (e.symm x).1 =
        (F.connection t).iQ x) := by
    obtain ⟨_, _, _, Ψ, d, hΨ0, hΨ, hd, _, hm, hs, hn, _⟩ :=
      dNc (n := 2)
        (hc t ht) hf (ckf t ht) (dSq t ht)
    have hde : d = e := by
      apply Diffeomorph.ext
      intro z
      rw [hd, he]
      have aak := hΨ (aFs f z.1)
      have aaL : (F.connection t).gradient f = (F.connection 0).gradient f :=
        (hp t ht).1
      rw [aaL] at aak
      have aap := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless
        ((F.connection 0).bp1 hf |>.of_le (by simp)) aak
        (hΦ (aFs f z.1))
        (show Ψ 0 (aFs f z.1) = Φ 0 (aFs f z.1) by rw [hΨ0, hΦ0])
      exact congrFun aap z.2
    rw [hde] at hm hs hn
    exact ⟨hm, hs, hn⟩
  let C := d5.btL 2 (aty f)
  refine ⟨B, hB, hbound, C, H, hcomplete, yZ, hnorm, e, jU,
    fun t ht => (ad7 t ht).1, fun t ht => (ad7 t ht).2.1,
    fun t ht => (ad7 t ht).2.2, ?_⟩
  exact ((ad7 0 hzero).2.1 L.base).trans L.bC9
end PoincareMT.M32
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Filter Bundle
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.aho.byV
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ}
def chY
    (g h : RiemannianMetric n (Qa ℝ (Fin n))) :
    r6 n (Qa ℝ (Fin n)) 2 :=
  fun x v => h.inner x (v 0) (v 1) - g.inner x (v 0) (v 1)
theorem izA
    (g h : RiemannianMetric n (Qa ℝ (Fin n))) :
    vX (chY g h) :=
  (Poincare.bY.ad8.bES h).sub
    (Poincare.bY.ad8.bES g)
theorem x2v
    {ι : Type*} {l : Filter ι}
    {g : RiemannianMetric n (Qa ℝ (Fin n))}
    (D : aO g)
    {h : ι → RiemannianMetric n (Qa ℝ (Fin n))}
    (D' : ∀ i, aO (h i)) (x : Qa ℝ (Fin n))
    (qO : ∀ r : ℕ, r ≤ 2 → Tendsto (fun i => g.acp
      (D.aaC (chY g (h i)) r) x)
      l (𝓝 0)) :
    Tendsto (fun i => (D' i).aF x) l (𝓝 (D.aF x)) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  apply aO.d3a D' D x b
  intro r hr a c
  have he := x2t D
    (fun i => izA g (h i)) x qO r hr ![b a, b c]
  have hsm (g' : RiemannianMetric n (Qa ℝ (Fin n))) :
      ContDiffAt ℝ r (fun y => g'.inner y (b a) (b c)) x := by
    have hs : ContDiffAt ℝ ∞ (fun y => g'.inner y (b a) (b c)) x :=
      ((g'.afL x).clm_apply
        contDiffAt_const).clm_apply contDiffAt_const
    exact hs.of_le (by norm_cast; exact le_top)
  have hid (i : ι) :
      iteratedFDeriv ℝ r (fun y => chY g (h i) y ![b a, b c]) x =
        iteratedFDeriv ℝ r (fun y => (h i).inner y (b a) (b c)) x -
          iteratedFDeriv ℝ r (fun y => g.inner y (b a) (b c)) x := by
    simpa only [chY, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one] using fun_iteratedFDeriv_sub_apply (hsm (h i)) (hsm g)
  simp_rw [hid] at he
  simpa only [sub_add_cancel, zero_add] using he.add_const
    (iteratedFDeriv ℝ r (fun y => g.inner y (b a) (b c)) x)
theorem fYU
    {g : RiemannianMetric n (Qa ℝ (Fin n))}
    (D : aO g) (x : Qa ℝ (Fin n))
    {α : ℝ} (hα : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (h : RiemannianMetric n (Qa ℝ (Fin n))) (D' : aO h),
      (∀ r : ℕ, r ≤ 2 →
        g.acp (D.aaC (chY g h) r) x < δ) →
      |D'.aF x - D.aF x| < α := by
  let Data := (h : RiemannianMetric n (Qa ℝ (Fin n))) × aO h
  let J : Data → Fin 3 → ℝ := fun p r => g.acp
    (D.aaC (chY g p.1) r.val) x
  let L := Filter.comap J (𝓝 0)
  have hJ : Tendsto J L (𝓝 0) := tendsto_comap
  have qO (r : ℕ) (hr : r ≤ 2) : Tendsto (fun p : Data => g.acp
      (D.aaC (chY g p.1) r) x) L (𝓝 0) := by
    exact ((continuous_apply (⟨r, by omega⟩ : Fin 3)).tendsto 0).comp hJ
  have hscalar := x2v D
    (fun p : Data => p.2) x qO
  obtain ⟨δ, hδ, hbound⟩ := (Metric.nhds_basis_ball.comap J).mem_iff.mp
    (hscalar (Metric.ball_mem_nhds (D.aF x) hα))
  refine ⟨δ, hδ, fun h D' lZ => ?_⟩
  have l3v : J ⟨h, D'⟩ ∈ Metric.ball 0 δ := by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro r
    simpa only [Real.dist_eq, Pi.zero_apply, sub_zero,
      J, RiemannianMetric.acp, abs_of_nonneg (Real.sqrt_nonneg _)] using
      lZ r.val (by omega)
  simpa only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] using hbound l3v
end PoincareMT.aho.byV
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Manifold
open scoped Manifold ContDiff Bundle Topology
universe u
noncomputable section
namespace PoincareMT.zX
variable {M : Type u} [Qc M]
  [ChartedSpace (Qa ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
def agV (H : zX F T M)
    (g9 : kD.{u}) : aO (H.awp g9) :=
  (H.awp g9).abj
theorem cTE
    (H : zX F T M) (g9 : kD.{u})
    (x : H.aej g9) :
    Tendsto (fun t => H.reference.scalar t x) (𝓝[<] T)
      (𝓝 ((H.agV g9).aF x)) := by
  let p := extChartAt (𝓡 3) x x
  have hp : p ∈ (extChartAt (𝓡 3) x).target := mem_extChartAt_target x
  have nQ (m : ℕ) (_hm : m ≤ 2) :=
    (H.l41 g9 x m isCompact_singleton
      (singleton_subset_iff.mpr hp)).tendsto_at (mem_singleton p)
  have h := aho.x0Z
    H.reference.flow.metric H.reference.flow.connection (H.awp g9)
    (H.agV g9) (x : M) x p
    (H.jWx g9 x hp) hp nQ
  have hM : (extChartAt (𝓡 3) (x : M)).symm p = (x : M) := extChartAt_to_inv (x : M)
  have hX : (extChartAt (𝓡 3) x).symm p = x := extChartAt_to_inv x
  simpa only [hM, hX, a5T.scalar] using h
theorem x1h
    (H : zX F T M) (g9 : kD.{u}) :
    (∃ L : ℝ, ∀ x : H.aej g9, L ≤ (H.agV g9).aF x) ∧
      ∀ K : Set ℝ, Qd K →
        Qd ((H.agV g9).aF ⁻¹' K) := by
  exact H.xZZ g9
    (Subtype.val : H.aej g9 → M) Topology.IsEmbedding.subtypeVal
    (by exact Subtype.range_val)
    (H.agV g9).aF
    (g9.acO 3 (H.aej g9) (H.awp g9)
      (H.agV g9)).atH.continuous
    (H.cTE g9)
end PoincareMT.zX
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem aaM.a4h {n : ℕ}
    (h : aaM.{u} n) (M : Type u) [Qc M]
    [ChartedSpace (Qa ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [T2Space M] [SecondCountableTopology M] [Nonempty M]
    (I : mO) (F : bY n M I.domain) :
    ∃ R : asF F.metric I,
      a0G R.aIM := by
  obtain ⟨R⟩ := h.dno M F.metric I F.smooth
  exact ⟨R, (R.equation_iff F.connection).mpr F.equation⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.lN
theorem w6D (P : aov) :
    ∃ delta A : ℝ, 0 < delta ∧ 0 < A ∧
      ∀ epsilon : ℝ, epsilon ≤ delta →
        ∀ (atlas : a4w) (g₀ : k5)
          (F : anL g₀) (t : ℝ) (x : cZ) (I : Set ℝ)
          (_N : a6W atlas F t epsilon x I), Icc (-(1 / 2) : ℝ) 0 ⊆ I →
          (∀ v : Qg (𝓡 3) x, (F.metric t).inner x v v = 1 →
            |mvfderiv (𝓡 3) (F.connection t).aF x v| ≤
              A * (F.connection t).aF x ^ (3 / 2 : ℝ)) ∧
          |(F.connection t).laplacian (F.connection t).aF x +
              2 * (F.connection t).z6 x| ≤
            A * ((F.connection t).aF x) ^ 2 := by
  obtain ⟨delta, A, hdelta, hA, hbounds⟩ := w7F P.curvature
  refine ⟨delta, A, hdelta, hA, ?_⟩
  intro epsilon bWZ atlas g₀ F t x I N ana
  let Q := (F.connection t).aF x
  have hQ : 0 < Q := N.ahx
  let J : mO :=
    ⟨Ico 0 F.base.lifetime, F.base.flow.interval, F.base.flow.nontrivial⟩
  obtain ⟨R⟩ := P.a4h cZ J F.base.flow Q hQ (t - (1 / 2) / Q)
  have lB (s : ℝ) : am6 Q (t - (1 / 2) / Q) s = t + (s - 1 / 2) / Q := by
    unfold am6
    ring
  have htop : am6 Q (t - (1 / 2) / Q) (1 / 2) = t := by rw [lB]; ring
  have hsub : Icc (0 : ℝ) (1 / 2) ⊆ (alD Q hQ (t - (1 / 2) / Q) J).domain := by
    intro s hs
    apply (a4i Q hQ (t - (1 / 2) / Q) J s).mpr
    rw [lB]
    exact N.eTu (s - 1 / 2) (ana ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  let G := Poincare.Geometry.bY.ad8.asr R.flow hsub
    ordConnected_Icc ⟨0, by norm_num, 1 / 2, by norm_num, by norm_num⟩
  have hcomplete : mC (G.metric 0) := by
    apply (R.ctA 0).fbh.mpr
    exact F.base.complete P.curvature
      ((a4i Q hQ (t - (1 / 2) / Q) J 0).mp (hsub (by norm_num)))
  have hpull (s : ℝ) : oP (G.metric s) N.patch.coordinate =
      fun z v w => Q * oP (F.metric (t + (s - 1 / 2) / Q))
        N.patch.coordinate z v w := by
    funext z v w
    unfold oP
    change (R.flow.metric s).inner _ _ _ = Q * (F.metric (t + (s - 1 / 2) / Q)).inner _ _ _
    rw [R.ahN, lB]
    rfl
  have lZ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (1 / 2)) :
      acF epsilon (s - 1 / 2)
        (oP (G.metric s) N.patch.coordinate) := by
    rw [hpull]
    obtain ⟨hsmooth, b, hb, nQ⟩ := N.close
    have hu : s - 1 / 2 ∈ I := ana ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact ⟨hsmooth (s - 1 / 2) hu, b, hb, nQ (s - 1 / 2) hu⟩
  obtain ⟨oD, htime⟩ := hbounds epsilon N.epsilon_pos bWZ
    (1 / 2) (by norm_num) (by norm_num) G x N.patch hcomplete lZ
  constructor
  · intro v hv
    have hn : (G.metric (1 / 2)).cV x v = Real.sqrt Q := by
      change Real.sqrt ((R.flow.metric (1 / 2)).inner x v v) = Real.sqrt Q
      rw [R.ahN, htop]
      change Real.sqrt (Q * (F.metric t).inner x v v) = Real.sqrt Q
      rw [hv, mul_one]
    have hd := oD v
    rw [hn] at hd
    change |mvfderiv (𝓡 3) (R.flow.connection (1 / 2)).aF x v| ≤ A * Real.sqrt Q at hd
    rw [R.lSd, htop, abs_div, abs_of_pos hQ] at hd
    have hp : Q ^ (3 / 2 : ℝ) = Q * Real.sqrt Q := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hQ,
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    change |mvfderiv (𝓡 3) (F.connection t).aF x v| ≤ A * Q ^ (3 / 2 : ℝ)
    calc
      _ ≤ A * Real.sqrt Q * Q := (div_le_iff₀ hQ).mp hd
      _ = _ := by rw [hp]; ring
  · change |(R.flow.connection (1 / 2)).laplacian (R.flow.connection (1 / 2)).aF x +
        2 * (R.flow.connection (1 / 2)).z6 x| ≤ A at htime
    rw [R.w64 P.curvature (by norm_num) hsub x, htop, abs_div,
      abs_of_nonneg (sq_nonneg Q)] at htime
    exact (div_le_iff₀ (sq_pos_of_pos hQ)).mp htime
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.lN.aiF
theorem w7g (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤)) (j : ℕ)
    (U : Set L.limit.rS.carrier) (hU : IsOpen U) (hcompact : IsCompact (closure U))
    (hUj : closure U ⊆ L.exhaustion.space j) {eta : ℝ} (jh : 0 < eta) (a0o : eta < 1) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
    letI : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
      L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    letI : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
    letI : SecondCountableTopology L.limit.carrier.carrier :=
      L.limit.carrier.abd
    ∃ k₀ : ℕ, j ≤ k₀ ∧ ∀ k ≥ k₀,
      let f : L.limit.rS.carrier → cZ :=
        fun z => ((L.embedding k).forward 0
          ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
      let Q := (afJ P E t x ht hR).scale (L.subsequence k)
      ∀ A : Set L.limit.carrier.carrier, IsOpen A → A ⊆ U →
        m7 (E.flow.metric (t (L.subsequence k))) (f '' A) ≤
          ENNReal.ofReal (Real.sqrt ((1 + eta) / Q) ^ 3) *
            m7 (L.limit.flow.metric 0) A ∧
        m7 (L.limit.flow.metric 0) A ≤
          ENNReal.ofReal (Real.sqrt (Q / (1 - eta)) ^ 3) *
            m7 (E.flow.metric (t (L.subsequence k))) (f '' A) := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
  have : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
    L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
  have : SecondCountableTopology L.limit.carrier.carrier := L.limit.carrier.abd
  obtain ⟨k₀, dp2, acM⟩ := fWl
    P E t x ht hR L j (closure U) hcompact hUj eta jh
  refine ⟨k₀, dp2, ?_⟩
  intro k hk f Q A hA hAU
  have hQ : 0 < Q := (L.embedding k).iO
  have he : 0 < 1 - eta := sub_pos.mpr a0o
  have hzero : (0 : ℝ) ∈ Icc (-L.exhaustion.time k) 0 :=
    ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩
  have htime := ((L.embedding k).forward 0 hzero L.limit.base).property
  let phi := dqj E.flow.base.flow (L.embedding k)
    (L.exhaustion.ak0 k) 0 hzero htime
  have hsource : U ⊆ phi.source := fun _ hz =>
    L.exhaustion.avu (dp2.trans hk) (hUj (subset_closure hz))
  constructor
  · apply pzr (L.limit.flow.metric 0)
      (E.flow.metric (t (L.subsequence k))) phi hU hsource (Real.sqrt_nonneg _)
      _ hA.measurableSet hAU
    intro z hz v
    apply gGB (L.limit.flow.metric 0)
      (E.flow.metric (t (L.subsequence k))) phi z v hQ (by positivity)
    have h := (abs_le.mp (acM k hk z (subset_closure hz) v)).2
    change Q * (E.flow.metric (t (L.subsequence k))).inner (phi z)
      (mfderiv (𝓡 3) (𝓡 3) phi z v) (mfderiv (𝓡 3) (𝓡 3) phi z v) -
        (L.limit.flow.metric 0).inner z v v ≤ eta * (L.limit.flow.metric 0).inner z v v at h
    exact (sub_le_iff_le_add.mp h).trans_eq (by
      simpa only [add_mul, one_mul] using
        add_comm (eta * (L.limit.flow.metric 0).inner z v v)
          ((L.limit.flow.metric 0).inner z v v))
  · apply pzs (L.limit.flow.metric 0)
      (E.flow.metric (t (L.subsequence k))) phi hU hsource (Real.sqrt_nonneg _)
      _ hA hAU
    intro z hz v
    have h := (abs_le.mp (acM k hk z (subset_closure hz) v)).1
    change -(eta * (L.limit.flow.metric 0).inner z v v) ≤
      Q * (E.flow.metric (t (L.subsequence k))).inner (phi z)
        (mfderiv (𝓡 3) (𝓡 3) phi z v) (mfderiv (𝓡 3) (𝓡 3) phi z v) -
          (L.limit.flow.metric 0).inner z v v at h
    have afR : (L.limit.flow.metric 0).inner z v v ≤ Q / (1 - eta) *
        (E.flow.metric (t (L.subsequence k))).inner (phi z)
          (mfderiv (𝓡 3) (𝓡 3) phi z v) (mfderiv (𝓡 3) (𝓡 3) phi z v) := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ he).mpr
      nlinarith
    exact (Real.sqrt_le_sqrt afR).trans_eq (Real.sqrt_mul (div_nonneg hQ.le he.le) _)
theorem w7h (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤)) (j : ℕ) {eta : ℝ} (jh : 0 < eta) (a0o : eta < 1) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
    letI : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
      L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    letI : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
    ∀ N : nJ (L.limit.flow.metric 0), IsCompact (closure N.carrier) →
      closure N.carrier ⊆ L.exhaustion.space j →
      ∃ k₀ : ℕ, j ≤ k₀ ∧ ∀ k ≥ k₀,
        let f : L.limit.rS.carrier → cZ :=
          fun z => ((L.embedding k).forward 0
            ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
        let Q := (afJ P E t x ht hR).scale (L.subsequence k)
        m7 (E.flow.metric (t (L.subsequence k))) (f '' N.carrier) <
          ENNReal.ofReal (Real.sqrt ((1 + eta) / Q) ^ 3) *
            (ENNReal.ofReal N.aan *
              ENNReal.ofReal (aem (L.limit.flow.metric 0)
                N.connection N.carrier ^ (-3 / 2 : ℝ))) := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
  have : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
    L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
  intro N hcompact hU
  obtain ⟨k₀, dp2, z9⟩ := w7g
    P E t x ht hR L j N.carrier N.rO hcompact hU jh a0o
  refine ⟨k₀, dp2, ?_⟩
  intro k hk f Q
  have hQ : 0 < Q := (L.embedding k).iO
  have hC : 0 < Real.sqrt ((1 + eta) / Q) ^ 3 :=
    pow_pos (Real.sqrt_pos.mpr (div_pos (by positivity) hQ)) 3
  exact (z9 k hk N.carrier N.rO Subset.rfl).1.trans_lt
    (ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hC).ne'
      ENNReal.ofReal_ne_top N.aUB)
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
theorem xbu (P : aov)
    (atlas : a4w) {g₀ : k5}
    (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤)) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
      L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    ∀ (N : d9 (L.limit.flow.metric 0)) (j : ℕ)
      (_hstage : closure N.carrier ⊆ L.exhaustion.space j)
      (epsilon : ℝ) (_he : 0 < epsilon) (_hde : N.epsilon ≤ epsilon / 4),
      ∀ᶠ k in atTop,
        let f : L.limit.rS.carrier → cZ := fun z =>
          ((L.embedding k).forward 0
            ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
        let Q := (afJ P E t x ht hR).scale (L.subsequence k)
        ∃ patch : ah5 epsilon⁻¹ (f N.center),
          patch.coordinate = f ∘ N.cO ∧
          patch.carrier ⊆ f '' N.carrier ∧
          fUv atlas (E.flow.metric (t (L.subsequence k)))
            epsilon (N.scale⁻¹ ^ 2 * Q) patch := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
    L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  intro N j agz epsilon he hde
  have hS : 0 < N.scale⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr N.iO)
  have oD : MapsTo N.cO (univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
      (L.exhaustion.space j) := fun _ hz =>
    agz (subset_closure (N.cCb.map_source hz))
  have hC : aiP N.epsilon ({0} : Set ℝ)
      (fun u z v w => N.scale⁻¹ ^ 2 *
        oP (L.limit.flow.metric u) N.cO z v w) := by
    obtain ⟨hsmooth, b, hb, hbound⟩ := N.aj0.close
    refine ⟨?_, b, hb, ?_⟩
    · intro u hu
      rcases mem_singleton_iff.mp hu with rfl
      exact hsmooth
    · intro u hu z hz
      rcases mem_singleton_iff.mp hu with rfl
      exact hbound z hz
  obtain ⟨K, hK⟩ := xbv P E t x ht hR L
    N.cO N.epsilon epsilon (N.scale⁻¹ ^ 2) N.epsilon_pos he hS hde
    N.acz j oD ({0} : Set ℝ) ({0} : Set ℝ)
    isCompact_singleton (by simp) subset_rfl hC
  filter_upwards [eventually_ge_atTop j, eventually_ge_atTop K] with k hj hk
  have hzero : (0 : ℝ) ∈ Icc (-L.exhaustion.time k) 0 :=
    ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩
  have htime := ((L.embedding k).forward 0 hzero L.limit.base).property
  let phi := dqj E.flow.base.flow (L.embedding k)
    (L.exhaustion.ak0 k) 0 hzero htime
  let f : L.limit.carrier.carrier → cZ := fun z =>
    ((L.embedding k).forward 0 hzero z).val
  have hsub : N.carrier ⊆ phi.source := fun _ hy =>
    L.exhaustion.avu hj (agz (subset_closure hy))
  have uj : epsilon⁻¹ ≤ N.epsilon⁻¹ := inv_anti₀ N.epsilon_pos (by linarith)
  let patch := (N.fWn phi hsub).restrict (inv_pos.mpr he) uj
  refine ⟨patch, rfl, ?_, ?_⟩
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := patch.baW.symm ▸ hy
    have a9M : z ∈ univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
      ⟨mem_univ _, (neg_le_neg uj).trans_lt hz.2.1, hz.2.2.trans_le uj⟩
    exact ⟨N.cO z, N.cCb.map_source a9M, rfl⟩
  · obtain ⟨hsmooth, b, hb, hbound⟩ := hK k hk
    have lTf : acF epsilon 0
        (fun z v w => (N.scale⁻¹ ^ 2 * (afJ P E t x ht hR).scale (L.subsequence k)) *
          oP (E.flow.metric (t (L.subsequence k) +
            0 / (afJ P E t x ht hR).scale (L.subsequence k)))
            (f ∘ N.cO) z v w) :=
      ⟨hsmooth 0 (mem_singleton 0), b, hb, hbound 0 (mem_singleton 0)⟩
    have lZ : acF epsilon 0
        (fun z v w => (N.scale⁻¹ ^ 2 * (afJ P E t x ht hR).scale (L.subsequence k)) *
          oP (E.flow.metric (t (L.subsequence k)))
            (f ∘ N.cO) z v w) := by
      simpa only [zero_div, add_zero] using lTf
    exact lZ
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.lN.aiF
private theorem xbN {r a b : ℝ} (hr : 0 < r)
    (hra : r < a) (hab : a < b) :
    ∃ eta : ℝ, 0 < eta ∧ eta < 1 ∧
      Real.sqrt (1 + eta) * r < a ∧ a < b * Real.sqrt (1 - eta) := by
  have ha : 0 < a := hr.trans hra
  have hb : 0 < b := ha.trans hab
  have ljr : r ^ 2 < a ^ 2 := pow_lt_pow_left₀ hra hr.le (by omega)
  have hab2 : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha.le (by omega)
  let eta := min (1 / 2) (min ((a ^ 2 - r ^ 2) / (2 * r ^ 2))
    ((b ^ 2 - a ^ 2) / (2 * b ^ 2)))
  have he : 0 < eta := lt_min (by norm_num)
    (lt_min (div_pos (sub_pos.mpr ljr) (by positivity))
      (div_pos (sub_pos.mpr hab2) (by positivity)))
  have aSk : eta ≤ 1 / 2 := min_le_left _ _
  have her : eta ≤ (a ^ 2 - r ^ 2) / (2 * r ^ 2) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have heb : eta ≤ (b ^ 2 - a ^ 2) / (2 * b ^ 2) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have gGK := (le_div_iff₀ (show 0 < 2 * r ^ 2 by positivity)).mp her
  have heb' := (le_div_iff₀ (show 0 < 2 * b ^ 2 by positivity)).mp heb
  have hsr : (Real.sqrt (1 + eta)) ^ 2 = 1 + eta := Real.sq_sqrt (by positivity)
  have hsb : (Real.sqrt (1 - eta)) ^ 2 = 1 - eta := Real.sq_sqrt (by linarith)
  refine ⟨eta, he, by linarith, ?_, ?_⟩
  · nlinarith [sq_nonneg (a - Real.sqrt (1 + eta) * r),
      mul_nonneg (Real.sqrt_nonneg (1 + eta)) hr.le]
  · nlinarith [sq_nonneg (b * Real.sqrt (1 - eta) - a),
      mul_nonneg hb.le (Real.sqrt_nonneg (1 - eta))]
private theorem xbO {M : Type*} [Qc M]
    [ChartedSpace (Qa ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [T3Space M] [ConnectedSpace M] (g : RiemannianMetric 3 M)
    (y : M) {r b : ℝ} (hr : 0 < r) (hrb : r < b) :
    closure (g.ball y r) ⊆ g.ball y b := by
  let : MetricSpace M := Proofs.M09.btR g
  rw [lN.gGH g y hr]
  intro z hz
  change g.edist y z < ENNReal.ofReal b
  rw [← Proofs.M09.ebu g, edist_dist, dist_comm]
  exact (ENNReal.ofReal_lt_ofReal_iff (hr.trans hrb)).mpr
    ((Metric.mem_closedBall.mp hz).trans_lt hrb)
theorem xaP (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤)) (j : ℕ) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
    letI : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
      L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    letI : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
    letI : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
    letI : ConnectedSpace L.limit.carrier.carrier := L.limit.connectedSpace
    ∀ N : nJ (L.limit.flow.metric 0), N.connection = L.limit.flow.connection 0 →
      IsCompact (closure N.carrier) → closure N.carrier ⊆ L.exhaustion.space j →
      ∀ Y : Set L.limit.carrier.carrier, ∀ r a b : ℝ, 0 < r → r < a → a < b →
      ∀ z ∈ N.carrier, 1 < a ^ 2 * N.connection.aF z →
      (∀ y ∈ Y, z ∈ (L.limit.flow.metric 0).ball y r ∧
        closure ((L.limit.flow.metric 0).ball y b) ⊆ N.carrier) →
      ∀ᶠ k in atTop, ∀ y ∈ Y,
        let f : L.limit.rS.carrier → cZ := fun z =>
          ((L.embedding k).forward 0
            ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
        ∃ r : ℝ, 0 < r ∧
          aem (E.flow.metric (t (L.subsequence k)))
            (E.flow.connection (t (L.subsequence k)))
              ((E.flow.metric (t (L.subsequence k))).ball (f y) r) = r⁻¹ ^ 2 ∧
          closure ((E.flow.metric (t (L.subsequence k))).ball (f y) r) ⊆ f '' N.carrier ∧
          IsCompact (closure ((E.flow.metric (t (L.subsequence k))).ball (f y) r)) := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
  have : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
    L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
  have : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
  have : ConnectedSpace L.limit.carrier.carrier := L.limit.connectedSpace
  intro N aeS hcompact hU Y r a b hr hra hab z hzU mD apj
  have ha : 0 < a := hr.trans hra
  have hb : 0 < b := ha.trans hab
  obtain ⟨eta, jh, a0o, hinner, o9⟩ := xbN hr hra hab
  let delta := (a ^ 2 * N.connection.aF z - 1) / (2 * a ^ 2)
  have hdelta : 0 < delta := div_pos (sub_pos.mpr mD) (by positivity)
  obtain ⟨km, hjm, d7⟩ := fWl
    P E t x ht hR L j (closure N.carrier) hcompact hU eta jh
  obtain ⟨ks, _, hscalar⟩ := itU
    P E t x ht hR L j (closure N.carrier) hcompact hU delta hdelta
  obtain ⟨kb, _, hball⟩ := lSp
    P E t x ht hR L j (closure N.carrier) hcompact hU jh a0o
  filter_upwards [eventually_ge_atTop (max km (max ks kb))] with k hk
  intro y hy
  obtain ⟨hz, adr⟩ := apj y hy
  have xbP : (L.limit.flow.metric 0).ball y r ⊆ N.carrier := by
    intro w hw
    exact adr (subset_closure (hw.trans_le (ENNReal.ofReal_le_ofReal (hra.trans hab).le)))
  have hkm : km ≤ k := by omega
  have hks : ks ≤ k := by omega
  have hkb : kb ≤ k := by omega
  have hjk : j ≤ k := hjm.trans hkm
  let Q := (afJ P E t x ht hR).scale (L.subsequence k)
  have hQ : 0 < Q := (L.embedding k).iO
  have lTk : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  let q := a / Real.sqrt Q
  have hq : 0 < q := div_pos ha lTk
  have hzero : (0 : ℝ) ∈ Icc (-L.exhaustion.time k) 0 :=
    ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩
  have htime := ((L.embedding k).forward 0 hzero L.limit.base).property
  let phi := dqj E.flow.base.flow (L.embedding k)
    (L.exhaustion.ak0 k) 0 hzero htime
  let f : L.limit.carrier.carrier → cZ := fun w =>
    ((L.embedding k).forward 0 hzero w).val
  have hsource : N.carrier ⊆ phi.source := fun w hw =>
    L.exhaustion.avu hjk (hU (subset_closure hw))
  have bFH : Continuous (E.flow.connection (t (L.subsequence k))).aF :=
    (Proofs.M09.b1D P.curvature
      (E.flow.connection (t (L.subsequence k)))).continuous
  have hcomplete := E.complete (t (L.subsequence k)) (ht (L.subsequence k))
  have hnorm (w : L.limit.carrier.carrier) (hw : w ∈ N.carrier)
      (v : TangentSpace (𝓡 3) w) :
      (E.flow.metric (t (L.subsequence k))).cV (f w)
          (mfderiv (𝓡 3) (𝓡 3) f w v) ≤
        Real.sqrt ((1 + eta) / Q) * (L.limit.flow.metric 0).cV w v := by
    apply lN.gGB (L.limit.flow.metric 0)
      (E.flow.metric (t (L.subsequence k))) f w v hQ (by positivity)
    have h := (abs_le.mp (d7 k hkm w (subset_closure hw) v)).2
    change Q * (E.flow.metric (t (L.subsequence k))).inner (f w)
        (mfderiv (𝓡 3) (𝓡 3) f w v) (mfderiv (𝓡 3) (𝓡 3) f w v) -
      (L.limit.flow.metric 0).inner w v v ≤ eta * (L.limit.flow.metric 0).inner w v v at h
    linarith
  have hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f N.carrier :=
    phi.contMDiffOn_toFun.mono hsource
  have xbQ : Real.sqrt ((1 + eta) / Q) * r < q := by
    rw [Real.sqrt_div (by positivity) Q, div_mul_eq_mul_div]
    exact (div_lt_div_iff_of_pos_right lTk).mpr hinner
  have aYy : f z ∈ (E.flow.metric (t (L.subsequence k))).ball (f y) q := by
    have cy5 := lN.pAC (L.limit.flow.metric 0)
      (E.flow.metric (t (L.subsequence k))) f N.rO hf
      (Real.sqrt_pos.mpr (div_pos (by positivity) hQ)) y
      xbP hnorm ⟨z, hz, rfl⟩
    exact cy5.trans_le (ENNReal.ofReal_le_ofReal xbQ.le)
  have pAD := hscalar k hks z (subset_closure hzU)
  rw [← aeS] at pAD
  have iue : 1 < a ^ 2 *
      ((E.flow.connection (t (L.subsequence k))).aF (f z) / Q) := by
    have hd : delta * (2 * a ^ 2) = a ^ 2 * N.connection.aF z - 1 :=
      div_mul_cancel₀ _ (by positivity)
    have zL := (abs_lt.mp pAD).1
    have hmul := mul_lt_mul_of_pos_left zL (sq_pos_of_pos ha)
    change _ < _ at hmul
    nlinarith
  have hsup : (E.flow.connection (t (L.subsequence k))).aF (f z) ≤
      aem (E.flow.metric (t (L.subsequence k)))
        (E.flow.connection (t (L.subsequence k)))
          ((E.flow.metric (t (L.subsequence k))).ball (f y) q) := by
    apply le_csSup (a := (E.flow.connection (t (L.subsequence k))).aF (f z))
      (show BddAbove (range fun w : (E.flow.metric (t (L.subsequence k))).ball (f y) q =>
        (E.flow.connection (t (L.subsequence k))).aF w.1) from ?_)
      ⟨⟨f z, aYy⟩, rfl⟩
    have hc := Proofs.M09.bri
      (E.flow.metric (t (L.subsequence k))) hcomplete (f y) q
    rw [← image_eq_range]
    exact (hc.bddAbove_image bFH.continuousOn).mono (image_mono subset_closure)
  have lTl : q ^ 2 = a ^ 2 / Q := by
    rw [div_pow, Real.sq_sqrt hQ.le]
  have xbR : 1 ≤ q ^ 2 *
      aem (E.flow.metric (t (L.subsequence k)))
        (E.flow.connection (t (L.subsequence k)))
          ((E.flow.metric (t (L.subsequence k))).ball (f y) q) := by
    have h := mul_le_mul_of_nonneg_left hsup (sq_nonneg q)
    have hleft : q ^ 2 *
        (E.flow.connection (t (L.subsequence k))).aF (f z) =
      a ^ 2 * ((E.flow.connection (t (L.subsequence k))).aF (f z) / Q) := by
      rw [lTl]
      ring
    rw [hleft] at h
    exact iue.le.trans h
  have ana := hball k hkb y b hb
    (adr.trans (N.rO.subset_interior_iff.mpr subset_closure))
  have xbS : q < b / Real.sqrt (Q / (1 - eta)) := by
    rw [Real.sqrt_div hQ.le, div_div_eq_mul_div]
    exact (div_lt_div_iff_of_pos_right lTk).mpr o9
  have lU : closure ((E.flow.metric (t (L.subsequence k))).ball (f y) q) ⊆
      f '' N.carrier :=
    ((xbO _ _ hq xbS).trans ana).trans
      (image_mono (subset_closure.trans adr))
  obtain ⟨r, hrpos, hrq, xbT, iuf⟩ := lN.lSI
    (E.flow.metric (t (L.subsequence k))) (E.flow.connection (t (L.subsequence k)))
      hcomplete bFH (f y) hq xbR
  refine ⟨r, hrpos, xbT, ?_, iuf⟩
  exact (closure_mono (fun w hw => hw.trans_le (ENNReal.ofReal_le_ofReal hrq))).trans lU
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
local notation "E3" => EuclideanSpace ℝ (Fin 3)
theorem xck
    (P : aov) (atlas : a4w)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤)) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : ChartedSpace E3 L.limit.carrier.carrier := L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    ∀ (g : RiemannianMetric 3 L.limit.rS.carrier) (N : d9 g)
      (_hmetric : g = L.limit.flow.metric 0) (_he : N.epsilon ≤ 1 / 24)
      (_hcenter : N.center = L.limit.base) (_hcompact : IsCompact (closure N.carrier))
      (j : ℕ) (_hstage : closure N.carrier ⊆ L.exhaustion.space j)
      (I J : Set ℝ) (_hJ : IsCompact J) (_hJt : J ⊆ Iic 0) (_hIJ : I ⊆ J)
      (_hclose : aiP N.epsilon I
        (fun u => oP (L.limit.flow.metric u) N.cO)),
      ∀ᶠ k in atTop, Nonempty (a6W atlas E.flow (t (L.subsequence k))
        N.epsilon (x (L.subsequence k)) I) := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : ChartedSpace E3 L.limit.carrier.carrier := L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  intro g N d7 he hcenter hcompact j agz I J hJ hJt hIJ lZ
  subst g
  have acg := xcl P E t x ht hR L N he hcompact j
    agz I J hJ hJt hIJ lZ
  have htime := L.exhaustion.bJr J hJ (by
    intro u hu
    simpa [acV] using hJt hu)
  filter_upwards [eventually_ge_atTop j, acg, htime] with k hj hk htk
  let Q := (afJ P E t x ht hR).scale (L.subsequence k)
  have hQ : Q = (E.flow.connection (t (L.subsequence k))).aF
      (x (L.subsequence k)) := cCa P E t x ht hR (L.subsequence k)
  have hzero : (0 : ℝ) ∈ Icc (-L.exhaustion.time k) 0 :=
    ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩
  have iua : t (L.subsequence k) + 0 / Q ∈ Ico 0 E.flow.base.lifetime :=
    ((L.embedding k).forward 0 hzero L.limit.base).property
  let f := dqj E.flow.base.flow (L.embedding k)
    (L.exhaustion.ak0 k) 0 hzero iua
  have hsub : N.carrier ⊆ f.source := fun _ hy =>
    L.exhaustion.avu hj (agz (subset_closure hy))
  have hbase : f L.limit.base = x (L.subsequence k) := by
    have hb := L.ay7 k hzero
    exact congrArg (fun p : (aNe E.flow.base.flow).point => p.2.val) hb
  let iub := N.fWn f hsub
  let patch : ah5 N.epsilon⁻¹ (x (L.subsequence k)) :=
    { iub with
      brd := by
        obtain ⟨q, hq⟩ := iub.brd
        exact ⟨q, hq.trans ((congrArg f hcenter).trans hbase)⟩ }
  refine ⟨{
    agF := ht (L.subsequence k)
    epsilon_pos := N.epsilon_pos
    aiJ := N.aiJ
    ahx := E.ahx (ht (L.subsequence k)) (x (L.subsequence k))
    patch := patch
    eTu := ?_
    close := ?_
  }⟩
  · intro u hu
    have h := ((L.embedding k).forward u (htk (hIJ hu)) L.limit.base).property
    change t (L.subsequence k) + u / Q ∈ Ico 0 E.flow.base.lifetime at h
    rwa [hQ] at h
  · change aiP N.epsilon I
      (fun u z v w => Q * oP
        (E.flow.metric (t (L.subsequence k) + u / Q)) patch.coordinate z v w) at hk
    change aiP N.epsilon I
      (fun u z v w => (E.flow.connection (t (L.subsequence k))).aF
        (x (L.subsequence k)) * oP
          (E.flow.metric (t (L.subsequence k) + u /
            (E.flow.connection (t (L.subsequence k))).aF (x (L.subsequence k))))
          patch.coordinate z v w)
    rwa [hQ] at hk
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.nJ
open lN.aiF
noncomputable def toOrdinarySlice (P : aov)
    {J : Set ℝ} (F : bY 3 cZ J) {t : ℝ} (ht : t ∈ J)
    (N : nJ (F.metric t)) (aeS : N.connection = F.connection t) :
    nJ (metric F t) := by
  let e := ase ht
  let phi := e.symm.toPartialDiffeomorph
  have hU : N.carrier ⊆ phi.source := subset_univ _
  have fWv : closure N.carrier ⊆ phi.source := subset_univ _
  have htop := N.pzO phi hU
  have hopen := htop.1
  have hcompact := htop.2.1
  have lP := htop.2.2.1
  have afW := htop.2.2.2.1
  have bMd := htop.2.2.2.2
  have j6 := N.pz5 phi fWv
  have lTg := j6.1
  have lTh := j6.2
  let ne := N.j9.toOrdinarySlice P F ht (N.baK.trans aeS)
  let nb := N.tZ.toOrdinarySlice P F ht
    (N.bq1.trans aeS)
  have hscalar (x : cZ) :
      (lN.aiF.connection F t).aF (e.symm x) =
      N.connection.aF x := by
    rw [aeS]
    exact scalar_eq P F ht x
  have hsup (U : Set cZ) :
      aem (metric F t) (lN.aiF.connection F t) (e.symm '' U) =
        aem (F.metric t) N.connection U := by
    rw [aeS]
    exact xbw P F ht U
  have pAw (U : Set cZ) :
      m7 (metric F t) (e.symm '' U) =
        m7 (F.metric t) U := b4V P F ht U
  refine {
    epsilon := N.epsilon
    epsilon_pos := N.epsilon_pos
    aBZ := N.aBZ
    aan := N.aan
    axN := N.axN
    carrier := e.symm '' N.carrier
    rO := hopen
    vQ := e.symm '' N.vQ
    aCB := hcompact
    core := e.symm '' N.core
    aA1 := N.aA1.image e.symm
    ar6 := lP
    puncture := N.puncture
    aqJ := N.aqJ
    aIN := N.aIN.transported phi hU
    connection := lN.aiF.connection F t
    j9 := ne
    afa := N.afa
    aoh := image_mono N.aoh
    baK := rfl
    al8 := bMd
    aa4 := e.symm '' N.aa4
    tZ := nb
    aA0 := N.aA0
    aEz := image_mono N.aEz
    bq1 := rfl
    ar5 := congrArg (image e.symm) N.ar5
    a87 := lTg
    aUy := ?_
    aoY := image_mono N.aoY
    aFw := afW.symm
    bdR := N.pAx phi hU
    ahx := ?_
    aPT := ?_
    aKj := ?_
    aUB := ?_
    ajj := N.ajj ∘ e
    aOC := ?_
    a28 := ?_
    aZP := ?_
    boL := ?_
    bkV := ?_
    aND := ?_
    aUC := ?_
  }
  · change e.symm '' N.aa4 ⊆
      closure ((N.j9.toOrdinarySlice P F ht
        (N.baK.trans aeS)).region (-N.epsilon⁻¹) (-N.epsilon⁻¹ / 2))
    rw [N.j9.toOrdinarySlice_region]
    exact lTh
  · rintro _ ⟨x, hx, rfl⟩
    rw [hscalar]
    exact N.ahx x hx
  · rw [hsup]
    exact (xbx F ht N.rO).trans_lt
      N.aPT
  · obtain ⟨B, hB, hratio⟩ := N.aKj
    refine ⟨B, hB, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hscalar, hscalar]
    exact hratio x hx y hy
  · rw [hsup, pAw]
    exact N.aUB
  · rintro _ ⟨x, hx, rfl⟩
    exact N.aOC x hx
  · rintro _ ⟨x, hx, rfl⟩
    change aem (metric F t) (lN.aiF.connection F t)
      ((metric F t).ball (e.symm x) (N.ajj x)) = (N.ajj x)⁻¹ ^ 2
    rw [← lTi P F ht, hsup]
    exact N.a28 x hx
  · rintro _ ⟨x, hx, rfl⟩
    change closure ((metric F t).ball (e.symm x) (N.ajj x)) ⊆ e.symm '' N.carrier
    rw [← pAy P F ht]
    exact image_mono (N.aZP x hx)
  · rintro _ ⟨x, hx, rfl⟩
    change IsCompact (closure ((metric F t).ball (e.symm x) (N.ajj x)))
    rw [← pAy P F ht]
    exact (N.boL x hx).image e.symm.continuous
  · obtain ⟨B, hB, z9⟩ := N.bkV
    refine ⟨B, hB, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    change ENNReal.ofReal (B * N.ajj x ^ 3) ≤
      m7 (metric F t) ((metric F t).ball (e.symm x) (N.ajj x))
    rw [← lTi P F ht]
    exact (z9 x hx).trans_eq (pAw _).symm
  · obtain ⟨B, hB, awQ⟩ := N.aND
    refine ⟨B, hB, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [xby P F ht, hscalar, ← aeS]
    exact awQ x hx
  · obtain ⟨B, hB, ay2⟩ := N.aUC
    refine ⟨B, hB, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [jOF P F ht, hscalar, ← aeS]
    exact ay2 x hx
theorem lSt (P : aov)
    {g₀ : k5} (F : anL g₀)
    {t epsilon C : ℝ} (ht : t ∈ Ico 0 F.base.lifetime)
    (N : nJ (F.metric t)) (hepsilon : N.epsilon = epsilon)
    (hC : N.aan ≤ C) (aeS : N.connection = F.connection t)
    {x : cZ} (hx : x ∈ N.core) :
    aRg (F := aNe F.base.flow) t
      ((ase ht).symm x) epsilon C := by
  exact .cap (N.toOrdinarySlice P F.base.flow ht aeS) hepsilon hC rfl
    ⟨x, hx, rfl⟩
end PoincareMT.nJ
end
section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [ChartedSpace (Qa ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SecondCountableTopology M]
theorem sJT (g : RiemannianMetric n M)
    (f : aZ → M) (hf : Qh (𝓡 2) (𝓡 n) ∞ f)
    (ai3 : ceB g f) (hnc : ∃ p q, f p ≠ f q) :
    0 < aGY g f := by
  have abP := kK2 g f hf ai3
  exact nS8 g f (hf.of_le (by simp))
    (nS2 g f hf ai3 hnc)
    (nS3 g f abP)
theorem sJU (g : RiemannianMetric n M)
    (f : aZ → M) (hf : Qh (𝓡 2) (𝓡 n) ∞ f)
    (ai3 : ceB g f) (hnc : ∃ p q, f p ≠ f q)
    (hn : ¬ aFp f)
    (hbound : aOV g f ≤ sInf (aGY g ''
      {h | Qh (𝓡 2) (𝓡 n) 1 h ∧ ¬ aFp h})) :
    gl9 g := by
  have abP := kK2 g f hf ai3
  have hae := kKX g f (hf.of_le (by simp)) abP
  have hbelow : BddBelow (aGY g ''
      {h | Qh (𝓡 2) (𝓡 n) 1 h ∧ ¬ aFp h}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨h, _, rfl⟩
    exact g8J g h
  have asM (h : aZ → M) (hh : Qh (𝓡 2) (𝓡 n) 1 h)
      (hhn : ¬ aFp h) : aOV g f ≤ aGY g h :=
    hbound.trans (csInf_le hbelow ⟨h, ⟨hh, hhn⟩, rfl⟩)
  have a8G : gmw g f := sJI g f hn
    (fun h hh hhn => (asM h hh hhn).trans
      (nRK g h hh).nRv)
  have nTg := sJa g f hf hnc a8G
  refine ⟨aGY g f, sJh nTg,
    ?_, f, nTg, hn, rfl⟩
  intro h hh cQ
  by_contra hhn
  exact (not_lt_of_ge (hae.le.trans (asM h hh hhn))) cQ
theorem sJV (g : RiemannianMetric n M)
    (f : ℕ → aZ → M)
    (hf : ∀ j, Qh (𝓡 2) (𝓡 n) ∞ (f j))
    (hn : ∀ j, ¬ aFp (f j))
    (aeW : Tendsto (fun j => aGY g (f j)) atTop
      (𝓝 (sInf (aGY g ''
        {h | Qh (𝓡 2) (𝓡 n) 1 h ∧ ¬ aFp h}))))
    (L : q6.jho g f)
    (replacement : q6.nTh g) :
    ¬ aFp L.sphere := by
  intro aag
  rcases L.retained with hnL | ⟨k, center, scale, hk, jg, _, ae5, qO, a5d⟩
  · exact hnL aag
  let A := aGY g L.sphere
  let I := sInf (aGY g ''
    {h | Qh (𝓡 2) (𝓡 n) 1 h ∧ ¬ aFp h})
  have hA : 0 < A := sJT g L.sphere L.smooth L.harmonic L.nonconstant
  have hi := fDS g L.sphere (L.smooth.of_le (by simp))
  have hlim : Tendsto (fun N : ℕ => ∫ z in Metric.ball (0 : aW) N,
      a3S g L.sphere z) atTop (𝓝 A) := by
    have ht := tendsto_setIntegral_of_monotone
      (fun N : ℕ => measurableSet_ball (x := (0 : aW)) (ε := (N : ℝ)))
      (fun i j hij => Metric.ball_subset_ball (Nat.cast_le.mpr hij))
      (hi.integrableOn (s := ⋃ N : ℕ, Metric.ball (0 : aW) (N : ℝ)))
    simpa only [Metric.iUnion_ball_nat, Measure.restrict_univ, A, aGY] using ht
  obtain ⟨N, hN, al5⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (hlim.eventually (eventually_gt_nhds (show 3 * A / 4 < A by linarith)))).exists
  have hR : (0 : ℝ) < N := by exact_mod_cast hN
  let D := ∫ z in Metric.ball (0 : aW) (N : ℝ), a3S g L.sphere z
  let T := ∫ z in (Metric.closedBall (0 : aW) (N : ℝ))ᶜ,
    a3S g L.sphere z
  have htail : T < A / 4 := by
    have hm : T ≤ ∫ z in (Metric.ball (0 : aW) (N : ℝ))ᶜ,
        a3S g L.sphere z :=
      setIntegral_mono_set hi.integrableOn
        (Eventually.of_forall (ckn g (L.sphere ∘ aeJ)))
        (Eventually.of_forall fun _ hx => fun hb => hx (Metric.ball_subset_closedBall hb))
    have hs := integral_add_compl (μ := volume)
      (measurableSet_ball (x := (0 : aW)) (ε := (N : ℝ))) hi
    change D + _ = A at hs
    change 3 * A / 4 < D at al5
    linarith
  have hrep := replacement (fun j => f (k j))
    (fun j => (hf (k j)).of_le (by simp)) center scale jg L.sphere
    (L.smooth.of_le (by simp)) aag L.dimension L.observation L.sJW
    L.sJX L.sJY ae5 qO N hR (A / 12)
    (by positivity)
  have ha := (aeW.comp hk.tendsto_atTop).eventually
    (eventually_lt_nhds (show I < I + A / 12 by linarith))
  have hd := (a5d N hR).eventually
    (eventually_gt_nhds (show D - A / 12 < D by linarith))
  obtain ⟨j, ⟨h, hh, alR, hbound⟩, hja, hjd⟩ := (hrep.and (ha.and hd)).exists
  have hhn : ¬ aFp h := by
    rintro ⟨_, p, hp⟩
    exact hn (k j) ⟨(hf (k j)).continuous, p, alR.symm.trans hp⟩
  have hbelow : BddBelow (aGY g ''
      {h | Qh (𝓡 2) (𝓡 n) 1 h ∧ ¬ aFp h}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨v, _, rfl⟩
    exact g8J g v
  have hI : I ≤ aGY g h := csInf_le hbelow ⟨h, ⟨hh, hhn⟩, rfl⟩
  change aGY g h ≤ _ - _ + T + A / 12 at hbound
  change aGY g (f (k j)) < I + A / 12 at hja
  change D - A / 12 < _ at hjd
  change 3 * A / 4 < D at al5
  linarith
theorem sJZ [CompactSpace M] (g : RiemannianMetric n M)
    (alpha : ℕ → ℝ) (f : ℕ → aZ → M)
    (ha : Tendsto alpha atTop (𝓝 1))
    (bzQ : ∀ j, 1 ≤ alpha j ∧ alpha j ≤ 33 / 32)
    (hf : ∀ j, Qh (𝓡 2) (𝓡 n) ∞ (f j))
    (hn : ∀ j, ¬ aFp (f j))
    (hmin : ∀ j (h : aZ → M), Qh (𝓡 2) (𝓡 n) ∞ h →
      ¬ aFp h →
      aMi g (alpha j) (f j) ≤ aMi g (alpha j) h)
    (atM : ∀ j, q6.dxD g (alpha j) (f j))
    (compactness : q6.nTi g) : gl9 g := by
  obtain ⟨L⟩ := compactness alpha f ha bzQ hf hn hmin atM
  have aeW := (nTj g alpha f ha
    (fun j => (bzQ j).1) hf hn hmin).2.2
  exact sJU g L.sphere L.smooth L.harmonic
    L.nonconstant (sJV g f hf hn aeW L
      (q6.sJ0 g)) L.jhp
theorem sG3 (g : RiemannianMetric n M)
    (hcompact : Qd (univ : Set M)) (x : M)
    (hpi : Nontrivial (HomotopyGroup.Pi 2 M x)) : gl9 g := by
  let : CompactSpace M := ⟨hcompact⟩
  obtain ⟨alpha, f, ha, bzQ, hf, hn, hmin, atM, _⟩ :=
    q6.sJ1 g x hpi
  exact sJZ g alpha f ha bzQ hf hn hmin atM
    (sJ2 g
      (q6.g8R g))
end PoincareMT
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.af4.Closing
open ahp adw Poincare.Geometry.Euclidean
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
private theorem qxJ
    {V : Type*} [Qe V] {F : V → V} (hF : Injective F)
    {x : V} (hx : x ∈ F '' sphere 0 1) : x ∉ F '' ball 0 1 := by
  rintro ⟨a, ha, heq⟩
  obtain ⟨b, hb, hbeq⟩ := hx
  have hab := hF (heq.trans hbeq.symm)
  subst b
  exact (ne_of_lt (mem_ball.mp ha)) (mem_sphere.mp hb)
theorem qxK
    {ι V : Type*} [Qe V]
    (A : ι → V → V) (hA : ∀ j, Injective (A j)) (i : ι)
    (arx : ∀ j, j ≠ i →
      Disjoint (A i '' closedBall 0 1) (A j '' closedBall 0 1) ∨
        A i '' closedBall 0 1 ⊆ A j '' ball 0 1) :
    Disjoint (⋃ j, A j '' sphere 0 1) (A i '' ball 0 1) := by
  classical
  apply disjoint_left.mpr
  intro x hx hi
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  by_cases hji : j = i
  · subst j
    exact qxJ (hA i) hj hi
  · rcases arx j hji with hd | hn
    · exact disjoint_left.mp hd (image_mono ball_subset_closedBall hi)
        (image_mono sphere_subset_closedBall hj)
    · exact qxJ (hA j) hj
        (hn (image_mono ball_subset_closedBall hi))
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : Qb E2 S2}
theorem zO4
    (data : ayn M P p e)
    (Φ : Real → Real → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
    (χ : Real → Real) (H : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hH : ∀ y, H y = ayP Φ (χ (y 2)) y)
    (hχ : ∀ z ∈ data.toalJ.I, χ z = 1)
    (apm : ∀ z ∈ data.toalJ.I,
      Φ 1 z '' data.toalJ.A z = data.toalJ.B z)
    (ae0 : ∀ i, ayP Φ 1 ''
      (data.toalJ.C i ∩ data.toalJ.aKX) =
        data.toalJ.awq i ∩ data.toalJ.aqh)
    {r : Real} (hr : 0 < r)
    (Q : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hQ : ∀ y, inner Real (M.v : E3) (Q y) = inner Real (M.v : E3) y)
    (C : data.ends.aE1 → Qb (S1 × Real) S2)
    (hCs : ∀ j, (C j).source = univ ×ˢ Ioo (-r) r)
    (aAA : ∀ j q z, z ∈ Ioo (-r) r →
      Q (data.toalJ.aa7 (C j (q, z))) =
        (data.ends.adT + z) • (M.v : E3) +
          ((Hemisphere.Plane (M.v : E3)).orthogonalProjectionOnto
            (data.toalJ.aa7 (C j (q, 0))) : E3))
    (bwB : ∀ j, range (fun q : S1 => C j (q, 0)) =
      data.am9 (data.labels.symm (.inl j)) '' sphere (0 : E2) 1)
    (A : data.ends.aE1 →
      (Hemisphere.Plane (M.v : E3)) ≃ₘ[Real] (Hemisphere.Plane (M.v : E3)))
    (eAw : ∀ j, range (fun q : S1 =>
      (Hemisphere.Plane (M.v : E3)).orthogonalProjectionOnto
        (data.toalJ.aa7 (C j (q, 0)))) =
          A j '' sphere 0 1)
    (i : data.ends.aE1)
    (arx : ∀ j, j ≠ i →
      Disjoint (A i '' closedBall 0 1) (A j '' closedBall 0 1) ∨
        A i '' closedBall 0 1 ⊆ A j '' ball 0 1) :
    ∃ w : Real, 0 < w ∧ 2 * w < r ∧
      ∀ y ∈ data.toalJ.flatten.symm '' data.toalJ.aqh,
        inner Real (M.v : E3) y ≤ data.ends.adT + 2 * w →
          (Hemisphere.Plane (M.v : E3)).orthogonalProjectionOnto (Q y) ∉ A i '' ball 0 1 := by
  obtain ⟨δ, hδ, hδr, _, aR7⟩ :=
    zO5 data Φ χ H hH hχ apm ae0
      hr Q hQ C hCs aAA bwB
  have kO := qxK (fun j => ⇑(A j))
    (fun j => (A j).injective) i arx
  refine ⟨δ / 4, by positivity, by linarith, ?_⟩
  intro y hy hh
  have cDs : data.toalJ.flatten y ∈ data.toalJ.aqh := by
    obtain ⟨x, hx, rfl⟩ := hy
    simpa only [Diffeomorph.apply_symm_apply] using hx
  have jG := ((frw data y).mp cDs).2.1
  let z := inner Real (M.v : E3) y - data.ends.adT
  have hz : z ∈ Icc 0 δ := ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩
  have hyc : Q y ∈ ⋃ j, range (fun q : S1 => (data.ends.adT + z) • (M.v : E3) +
      ((Hemisphere.Plane (M.v : E3)).orthogonalProjectionOnto
        (data.toalJ.aa7 (C j (q, 0))) : E3)) := by
    rw [← aR7 z hz]
    refine ⟨mem_image_of_mem _ hy, ?_⟩
    change inner Real (M.v : E3) (Q y) = _
    rw [hQ]
    dsimp [z]
    ring
  obtain ⟨j, q, heq⟩ := mem_iUnion.mp hyc
  apply disjoint_left.mp kO
  apply mem_iUnion.mpr
  refine ⟨j, ?_⟩
  rw [← eAw j]
  refine ⟨q, ?_⟩
  rw [← heq]
  exact (congrArg Prod.snd ((aDg (norm_eq_of_mem_sphere M.v)).symm_apply_apply
    (data.ends.adT + z, (Hemisphere.Plane (M.v : E3)).orthogonalProjectionOnto
      (data.toalJ.aa7 (C j (q, 0)))))).symm
theorem zO6
    (data : ayn M P p e)
    (Φ : Real → Real → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
    (χ : Real → Real) (H : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hH : ∀ y, H y = ayP Φ (χ (y 2)) y)
    (hχ : ∀ z ∈ data.toalJ.I, χ z = 1)
    (apm : ∀ z ∈ data.toalJ.I,
      Φ 1 z '' data.toalJ.A z = data.toalJ.B z)
    (ae0 : ∀ i, ayP Φ 1 ''
      (data.toalJ.C i ∩ data.toalJ.aKX) =
        data.toalJ.awq i ∩ data.toalJ.aqh)
    {r : Real} (hr : 0 < r)
    (Q : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hQ : ∀ y, inner Real (M.v : E3) (Q y) = inner Real (M.v : E3) y)
    (C : data.ends.aLu → Qb (S1 × Real) S2)
    (hCs : ∀ j, (C j).source = univ ×ˢ Ioo (-r) r)
    (aAA : ∀ j q z, z ∈ Ioo (-r) r →
      Q (data.toalJ.aa7 (C j (q, z))) =
        (-data.ends.adM + z) • (-(M.v : E3)) +
          ((Hemisphere.Plane (-(M.v : E3))).orthogonalProjectionOnto
            (data.toalJ.aa7 (C j (q, 0))) : E3))
    (bwB : ∀ j, range (fun q : S1 => C j (q, 0)) =
      data.am9 (data.labels.symm (.inr j)) '' sphere (0 : E2) 1)
    (A : data.ends.aLu →
      (Hemisphere.Plane (-(M.v : E3))) ≃ₘ[Real] (Hemisphere.Plane (-(M.v : E3))))
    (eAw : ∀ j, range (fun q : S1 =>
      (Hemisphere.Plane (-(M.v : E3))).orthogonalProjectionOnto
        (data.toalJ.aa7 (C j (q, 0)))) =
          A j '' sphere 0 1)
    (i : data.ends.aLu)
    (arx : ∀ j, j ≠ i →
      Disjoint (A i '' closedBall 0 1) (A j '' closedBall 0 1) ∨
        A i '' closedBall 0 1 ⊆ A j '' ball 0 1) :
    ∃ w : Real, 0 < w ∧ 2 * w < r ∧
      ∀ y ∈ data.toalJ.flatten.symm '' data.toalJ.aqh,
        inner Real (-(M.v : E3)) y ≤ -data.ends.adM + 2 * w →
          (Hemisphere.Plane (-(M.v : E3))).orthogonalProjectionOnto (Q y) ∉ A i '' ball 0 1 := by
  have bog (y : E3) : inner Real (-(M.v : E3)) (Q y) = inner Real (-(M.v : E3)) y := by
    simp only [inner_neg_left, hQ]
  obtain ⟨δ, hδ, hδr, _, aR7⟩ :=
    zOP data Φ χ H hH hχ apm ae0
      hr Q hQ C hCs aAA bwB
  have kO := qxK (fun j => ⇑(A j))
    (fun j => (A j).injective) i arx
  refine ⟨δ / 4, by positivity, by linarith, ?_⟩
  intro y hy hh
  have cDs : data.toalJ.flatten y ∈ data.toalJ.aqh := by
    obtain ⟨x, hx, rfl⟩ := hy
    simpa only [Diffeomorph.apply_symm_apply] using hx
  have j4 := ((frw data y).mp cDs).2.2
  have jG : -data.ends.adM ≤ inner Real (-(M.v : E3)) y := by
    rw [inner_neg_left]
    linarith
  let z := inner Real (-(M.v : E3)) y + data.ends.adM
  have hz : z ∈ Icc 0 δ := ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩
  have hyc : Q y ∈ ⋃ j, range (fun q : S1 => (-data.ends.adM + z) • (-(M.v : E3)) +
      ((Hemisphere.Plane (-(M.v : E3))).orthogonalProjectionOnto
        (data.toalJ.aa7 (C j (q, 0))) : E3)) := by
    rw [← aR7 z hz]
    refine ⟨mem_image_of_mem _ hy, ?_⟩
    change inner Real (-(M.v : E3)) (Q y) = _
    rw [bog]
    dsimp [z]
    ring
  obtain ⟨j, q, heq⟩ := mem_iUnion.mp hyc
  apply disjoint_left.mp kO
  apply mem_iUnion.mpr
  refine ⟨j, ?_⟩
  rw [← eAw j]
  refine ⟨q, ?_⟩
  rw [← heq]
  exact (congrArg Prod.snd ((aDg (by simpa only [norm_neg] using norm_eq_of_mem_sphere M.v)).symm_apply_apply
    (-data.ends.adM + z, (Hemisphere.Plane (-(M.v : E3))).orthogonalProjectionOnto
      (data.toalJ.aa7 (C j (q, 0)))))).symm
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology wZ
open _root_.dO
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
variable (L : Submodule ℤ V2) {α : Type*}
  {e : α → Qb (lY (Fin 1) (Fin 2) L) V3}
  {h : Qb (V1 × V2) V3}
  (retained : aQR (Fin 1) (Fin 2) L e h)
  {S : SimplicialComplex ℝ (V1 × V2)}
  {f : (V1 × V2) → aIU L retained}
  {r : aIU L retained → ℝ} {C : Set (aIU L retained)}
  (s : Geometry.aaU.Stage (fun _ : Unit ↦
    TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe
      (aIU L retained) (b7R L retained)) S f r C)
theorem abfT
    (hS : S.space = source)
    (ae5 : ∀ x ∈ sphere (0 : V1) 1 ×ˢ Q, (f x : V3) = h (coordinates x))
    (period : Circle ≃ₜ Q) {R : Set s.Carrier} (he : j3 s.charts R)
    (f₀ : P2 → s.Carrier) (hf : e5 s.charts f₀ Ann)
    (hin : MapsTo f₀ Ann R)
    (kZ : ∀ x ∈ Ann, f₀ x ∈ frontier R ↔ depth 8 x = -1 ∨ depth 8 x = 1)
    (oL : ∀ b z, f₀ (ab3 b z) = s.aRB hS b (period z))
    (M : Annuli.asJ f₀ Ann)
    (hinterior : MapsTo f₀ (aac f₀ Ann) (interior R))
    (mD : ∀ x ∈ Ann, ∀ y ∈ Ann, x ≠ y → f₀ x = f₀ y →
      Nonempty (Annuli.arZ s.charts f₀ Ann R x y))
    (hpos : 0 < Nat.card (ConnectedComponents (aac f₀ Ann))) :
    ∃ g : P2 → s.Carrier, e5 s.charts g Ann ∧ MapsTo g Ann R ∧
      (∀ x ∈ Ann, g x ∈ frontier R ↔ depth 8 x = -1 ∨ depth 8 x = 1) ∧
      (∀ b z, g (ab3 b z) = s.aRB hS b (period z)) ∧
      MapsTo g (aac g Ann) (interior R) ∧
      (∀ x ∈ Ann, ∀ y ∈ Ann, x ≠ y → g x = g y →
        Nonempty (Annuli.arZ s.charts g Ann R x y)) ∧
      Nonempty (Annuli.asJ g Ann) ∧
      Nat.card (ConnectedComponents (aac g Ann)) <
        Nat.card (ConnectedComponents (aac f₀ Ann)) := by
  classical
  obtain ⟨J, hJ, hJS⟩ := Annuli.duB
  have cW : ∀ x ∈ Ann, f₀ x ∈ frontier R ↔ x ∈ frontier Ann := by
    intro x hx
    rw [kZ x hx, Annuli.bzm]
  have biL := Annuli.q7x kZ hinterior
  obtain ⟨i⟩ := M.q5m hpos
  by_cases hself : M.mate i = i
  · have bd8 := Annuli.asJ.q6A
      (e := s.charts) (f := f₀) (R := R) J hJ
    rw [hJS] at bd8
    obtain ⟨g, hg, aEK, hgb, blU, f9V, _, dho, _, hgM, eiq⟩ :=
      bd8 M hf he hin cW biL mD i hself
    refine ⟨g, hg, aEK, ?_, ?_,
      Annuli.eDk aEK blU f9V, dho, hgM, eiq⟩
    · intro x hx
      rw [blU x hx, Annuli.bzm]
    · intro b z
      exact (hgb (Annuli.iUo b z)).trans (oL b z)
  obtain ⟨D⟩ := M.q6h J hJ hJS hf he mD hinterior cW i hself
    (L := 1) (d := 1 / 8) (by norm_num) (by norm_num)
  obtain ⟨B, τ, idx, hτ, hτR, abD, hvalue, hpre, agG, htrace⟩ := D.q7y
  have hA : ∀ k, D.source k ⊆ {p : P2 | -1 < depth 8 p ∧ depth 8 p < 1} := by
    intro k x hx
    have hh := D.dhe k hx
    rwa [dYt (by norm_num : 2 * (1 : ℝ) < 8)] at hh
  rcases abdv L retained s hS ae5 period D.depth_pos D.a7g
      D.source B hA D.disjoint f₀ hf oL τ hτ abD hvalue with ate | ⟨j, aZe, aF5⟩
  · have bd8 := Annuli.q5u s.charts s.compatible
      J hJ (b := 1 / 16) B
    rw [hJS] at bd8
    have mWT : ∀ k, closure (B k).outer.inside ⊆ interior Ann := by
      intro k x hx
      rw [dYt (by norm_num : 2 * (1 : ℝ) < 8)]
      exact ate k hx
    obtain ⟨g, hg, aEK, hgb, blU, f9V, _, dho, _, hgM, eiq⟩ :=
      bd8 mWT D.disjoint D.depth_pos D.a7g
        (by norm_num) (by norm_num) f₀ hf R hin cW biL mD
        τ hτ hτR abD hvalue hpre M (idx 0) (idx 1)
        (agG 0) (agG 1) (htrace 0) (htrace 1)
    refine ⟨g, hg, aEK, ?_, ?_,
      Annuli.eDk aEK blU f9V, dho, hgM, eiq⟩
    · intro x hx
      rw [blU x hx, Annuli.bzm]
    · intro b z
      exact (hgb (Annuli.iUo b z)).trans (oL b z)
  · have cyK : ∀ x ∈ Ann, f₀ x ∈ τ '' aeU 1 (1 / 8) ↔
        x ∈ D.source j ∪ D.source j.rev := by
      intro x hx
      have hh : x ∈ Ann ∩ f₀ ⁻¹' (τ '' aeU 1 (1 / 8)) ↔
          x ∈ D.source 0 ∪ D.source 1 := Set.ext_iff.mp hpre x
      simp only [mem_inter_iff, mem_preimage, hx, true_and] at hh
      fin_cases j
      · exact hh
      · change f₀ x ∈ τ '' aeU 1 (1 / 8) ↔ x ∈ D.source 1 ∪ D.source 0
        rw [union_comm]
        exact hh
    obtain ⟨g, hg, aEK, blU, c5A, _, _, f9T, dho, _, hgM, eiq⟩ :=
      abcK L retained s hS ae5 period f₀ hf hin
        kZ oL M hinterior mD D.depth_pos D.a7g
        D.source B j hA aZe aF5 idx agG htrace τ hτ
        (fun _ hx ↦ hτR ⟨_, hx, rfl⟩) abD hvalue cyK
    exact ⟨g, hg, aEK, blU, c5A, f9T, dho, hgM, eiq⟩
end PoincareMT.aY.dO.afx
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
theorem Step.aa7g
    {M ι : Type*} [Qc M]
    {e : ι → Qb M V3} {S : SimplicialComplex ℝ V2}
    {f : V2 → M} {r : M → ℝ} {C : Set M}
    {s t : Stage e S f r C} (step : Step s t) {R wS : Set M}
    (he : PoincareMT.aY.j3 e R) (hF : wS ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' wS))
    {base : wS} {J : Subgroup (FundamentalGroup wS base)} [J.Normal]
    (old : aSq t R wS base J) :
    Nonempty (aSq s R wS base J) := by
  obtain ⟨_initial, g, rim, path, model, _hmodel, hg, hgR, f81, _hgF,
    gUf, aa7h, ehJ, _hgCount, _hgEmb, _hgSelf⟩ :=
    step.aa7i he hF hopen old
  have heS : PoincareMT.aY.j3 s.charts (s.projection ⁻¹' R) :=
    ⟨s.cover, s.compatible, he.closed.preimage s.projection.continuous,
      s.khy he.halfspace⟩
  obtain ⟨a, mSb, ha, haR, bG7, exQ, mSc, jUw⟩ :=
    model.aa7j hg heS hgR gUf
  have aa7k : aQS a D2 Q2 = 0 :=
    Nat.eq_zero_of_le_zero (mSc.trans_eq ehJ)
  exact ⟨{ map := a
           rim := rim
           afd := ha
           embedding := mSb.aa7l ha aa7k jUw
           inside := haR
           brW := fun x ↦
             (congrArg s.projection (bG7 x.property)).trans (f81 x)
           bYU := fun x ↦ exQ x x.property
           aFh := path
           outside := aa7h }⟩
theorem aa3E
    {M ι : Type*} [Qc M]
    {e : ι → Qb M V3} {S : SimplicialComplex ℝ V2}
    {f : V2 → M} {r : M → ℝ} {C : Set M}
    {s0 st : Stage e S f r C} {R wS : Set M}
    (he : PoincareMT.aY.j3 e R) (hF : wS ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' wS))
    {base : wS} {J : Subgroup (FundamentalGroup wS base)} [J.Normal]
    (hreach : Reaches s0 st) (terminal : aSq st R wS base J) :
    Nonempty (aSq s0 R wS base J) := by
  apply aa2v hreach ⟨terminal⟩
  intro s t hstep upper
  obtain ⟨step⟩ := hstep
  exact step.aa7g he hF hopen upper
end Geometry.aaU
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "V4" => (Fin 4 → ℝ)
local notation "Sphere" => Geometry.aSp.sphere
theorem j3.aanR
    {X ι ν : Type*} [Qc X] [T2Space X]
    {e : ι → Qb X V3} {Q : Set X}
    (hQ : Qd Q) (hPL : j3 e Q)
    (S : ν → Set X) (hS : ∀ i, IsConnected (S i))
    (cW : frontier Q = ⋃ i, S i) {x : X} (hx : x ∈ Q) :
    Qd (_root_.connectedComponentIn Q x) ∧
      j3 e (_root_.connectedComponentIn Q x) ∧
      IsConnected (_root_.connectedComponentIn Q x) ∧
      (∀ i, S i ⊆ _root_.connectedComponentIn Q x ∨
        Disjoint (S i) (_root_.connectedComponentIn Q x)) ∧
      frontier (_root_.connectedComponentIn Q x) =
        ⋃ i : {i : ν // S i ⊆ _root_.connectedComponentIn Q x}, S i := by
  classical
  obtain ⟨_, D, owner, hD, hdis, _, ayR, aHg, adD⟩ :=
    kbT hQ hPL S hS
      (fun i => cW.symm ▸ subset_iUnion S i)
  let c := ConnectedComponents.mk (⟨x, hx⟩ : Q)
  have hDc : D c = _root_.connectedComponentIn Q x := adD ⟨x, hx⟩
  have oL (i : ν) : S i ⊆ D c ∨ Disjoint (S i) (D c) := by
    by_cases hi : owner i = c
    · exact Or.inl ((ayR i c).mpr hi)
    · exact Or.inr (aHg i c hi)
  have fq : frontier (D c) = ⋃ i : {i : ν // S i ⊆ D c}, S i := by
    rw [(hD c).2.2.2.2, cW]
    apply Subset.antisymm
    · rintro y ⟨hyD, hyS⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hyS
      rcases oL i with hsub | hsep
      · exact mem_iUnion.mpr ⟨⟨i, hsub⟩, hi⟩
      · exact False.elim (disjoint_left.mp hsep hi hyD)
    · intro y hy
      obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      exact ⟨i.property hi, mem_iUnion.mpr ⟨i, hi⟩⟩
  rw [hDc] at oL fq
  exact ⟨hDc ▸ (hD c).1, hDc ▸ (hD c).2.1,
    hDc ▸ (hD c).2.2.1, oL, fq⟩
theorem j3.qMb
    {X ι ν : Type*} [Qc X] [T2Space X]
    {e : ι → Qb X V3} {Q : Set X}
    (hQ : Qd Q) (hPL : j3 e Q)
    (S : ν → Set X) (sS : ∀ i, oG e (S i))
    (cW : frontier Q = ⋃ i, S i) {x : X} (hx : x ∈ Q) :
    Qd (_root_.connectedComponentIn Q x) ∧
      j3 e (_root_.connectedComponentIn Q x) ∧
      IsConnected (_root_.connectedComponentIn Q x) ∧
      (∀ i, S i ⊆ _root_.connectedComponentIn Q x ∨
        Disjoint (S i) (_root_.connectedComponentIn Q x)) ∧
      frontier (_root_.connectedComponentIn Q x) =
        ⋃ i : {i : ν // S i ⊆ _root_.connectedComponentIn Q x}, S i := by
  apply hPL.aanR hQ S _ cW hx
  intro i
  exact isConnected_iff_connectedSpace.mpr
    ((sS i).parametrization.connectedSpace_iff.mp (isConnected_iff_connectedSpace.mp
      (isConnected_sphere (by simp) (0 : V3) zero_le_one)))
theorem j3.mCW
    {X E ι κ ν : Type*} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Finite κ] [Finite ν]
    {e : ι → OpenPartialHomeomorph X V3} {R Q : Set X} {M : Set E}
    (hQ : IsCompact Q) (hPL : j3 e Q) (hQR : Q ⊆ R)
    (A r : κ → Set V4) (hA : ∀ i, c8 V3 (A i) (r i))
    (hAS : ∀ i, A i ⊆ Sphere)
    (aSX : Pairwise fun i j => Disjoint (A i) (A j))
    (hAo : ∀ i, IsOpen ((Subtype.val : Sphere → V4) ⁻¹' (A i \ r i)))
    (f : X → E)
    (hf : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (G : R ≃ₜ M) (hG : ∀ x : R, (G x : E) = f x)
    (C : M ≃ₜ (Sphere \ ⋃ i, A i \ r i : Set V4)) (hC : C.f8)
    (hmark : ∀ x : R, (x : X) ∈ frontier R ↔ (C (G x) : V4) ∈ ⋃ i, r i)
    (S : ν → Set X) (sS : ∀ i, oG e (S i))
    (aP4 : Pairwise fun i j => Disjoint (S i) (S j))
    (cW : frontier Q = ⋃ i, S i) {x : X} (hx : x ∈ Q) :
    let D := _root_.connectedComponentIn Q x
    let J := {i : ν // S i ⊆ D}
    let T := fun i : J => (fun x : R => (C (G x) : V4)) ''
      ((Subtype.val : R → X) ⁻¹' S i)
    ∃ B : J → Set V4,
      (∀ i, c8 V3 (B i) (T i) ∧ B i ⊆ Sphere ∧
        IsOpen ((Subtype.val : Sphere → V4) ⁻¹' (B i \ T i))) ∧
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      ∃ (u : D ≃ₜ (f '' D)) (H : (f '' D) ≃ₜ (Sphere \ ⋃ i, B i \ T i : Set V4)),
        H.f8 ∧ (∀ x : D, (u x : E) = f x) ∧
        (∀ x : D, (H (u x) : V4) = C (G ⟨x, hQR
          (connectedComponentIn_subset Q _ x.property)⟩)) ∧
        (∀ (i : J) (x : D), (x : X) ∈ S i ↔ (H (u x) : V4) ∈ T i) ∧
        ∀ x : D, (x : X) ∈ frontier D ↔ (H (u x) : V4) ∈ ⋃ i, T i := by
  classical
  obtain ⟨_, bjI, hDc, _, hDf⟩ := hPL.qMb hQ S sS cW hx
  exact bjI.qMc hDc
    ((connectedComponentIn_subset Q x).trans hQR)
    A r hA hAS aSX hAo f hf G hG C hC hmark
    (fun i : {i : ν // S i ⊆ _root_.connectedComponentIn Q x} => S i)
    (fun i => sS i) (fun i j hij => aP4 (Subtype.val_injective.ne hij)) hDf
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "Ann" => m9 8 1
theorem mIW
    {n : ℕ} (P : Polygon P2 (n + 3))
    (hP : P.vH) (hi : Function.Injective P)
    (ahb : ∀ x ∈ P.boundary ℝ, -1 < depth 8 x ∧ depth 8 x < 1)
    (beB : dO.aeD 8 1 ⊆ P.inside) :
    ∃ (gamma : C(Q2,Ann)) (a : V2 → P2),
      Function.Injective gamma ∧ fF a Q2 ∧
      (∀ x : Q2, a x = (gamma x : P2)) ∧
      (∀ x : Q2, -1 < depth 8 (gamma x : P2) ∧ depth 8 (gamma x : P2) < 1) ∧
      Subtype.val '' range gamma = P.boundary ℝ ∧
      (∀ z : Ann, z ∈ range gamma ↔ (z : P2) ∈ P.boundary ℝ) ∧
      FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (dO.acZ.map gamma.continuous)) ≠ 1 := by
  obtain ⟨g,hg⟩ := P.mLr hP hi
  let boundary : C(P.boundary ℝ, Ann) := ⟨fun x =>
    ⟨x,arO.mpr
      ⟨(ahb x x.property).1.le,(ahb x x.property).2.le⟩⟩,
    continuous_subtype_val.subtype_mk _⟩
  let gamma : C(Q2,Ann) := boundary.comp ⟨g,g.continuous⟩
  have hgi : Function.Injective gamma := by
    intro x y hxy
    apply g.injective
    exact Subtype.ext (congrArg (fun z : Ann => (z : P2)) hxy)
  obtain ⟨a,ha,axv⟩ := hg
  have hval (x : Q2) : a x = (gamma x : P2) := (axv x).symm
  have aaOo (x : Q2) : -1 < depth 8 (gamma x : P2) ∧
      depth 8 (gamma x : P2) < 1 := ahb (g x) (g x).property
  have hrange (z : Ann) : z ∈ range gamma ↔ (z : P2) ∈ P.boundary ℝ := by
    constructor
    · rintro ⟨x,rfl⟩
      exact (g x).property
    · intro hz
      let w : P.boundary ℝ := ⟨z,hz⟩
      refine ⟨g.symm w,?_⟩
      apply Subtype.ext
      change (g (g.symm w) : P2) = (z : P2)
      exact congrArg Subtype.val (g.apply_symm_apply w)
  have kL : Subtype.val '' range gamma = P.boundary ℝ := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact (hrange w).mp hw
    · intro hz
      let w : Ann := ⟨z,arO.mpr
        ⟨(ahb z hz).1.le,(ahb z hz).2.le⟩⟩
      exact ⟨w,(hrange w).mpr hz,rfl⟩
  refine ⟨gamma,a,hgi,ha,hval,aaOo,kL,hrange,?_⟩
  intro aag
  have aaOp := dO.dYg gamma
    (Path.Homotopic.Quotient.eq.mp aag)
  have hcomp : gamma.comp ⟨g.symm,g.symm.continuous⟩ = boundary := by
    apply ContinuousMap.ext
    intro x
    change boundary (g (g.symm x)) = boundary x
    rw [g.apply_symm_apply]
  have aaOq : boundary.Nullhomotopic :=
    hcomp ▸ aaOp.comp_left ⟨g.symm,g.symm.continuous⟩
  obtain ⟨_,lU⟩ := dO.Annuli.aaOr
    (ContinuousMap.id Ann) aaOs
    P hP hi ahb boundary (fun _ => rfl) aaOq
  have hpoint : (1,1) ∈ dO.aeD 8 1 := by
    change (1 ≤ (1 : ℝ) ∧ 1 ≤ 8-1) ∧ (1 ≤ (1 : ℝ) ∧ 1 ≤ 8-1)
    norm_num
  have hlt := (lU (subset_closure (beB hpoint))).2
  exact (not_lt_of_ge ((_root_.dO.a0d 8 1 (1,1)).mp hpoint)) hlt
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0:V2) 1
local notation "Q2" => sphere (0:V2) 1
noncomputable def cL8 {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L : Submodule ℤ (κ→ℝ)) (v : κ→ℝ) (x : V2) : lY ι κ L :=
  awr ι κ L
    ((fun _ => x 0), (‖v‖⁻¹ + (1-2*‖v‖⁻¹)*((x 1+1)/2)) • v)
theorem aiV.aaPv
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1) :
    let E := closure (p7 ι κ L \ D)
    ∃ (v : κ→ℝ) (f : C(D2,E)), v∈L ∧ v≠0 ∧ 3<‖v‖ ∧
      (∀ w : κ→ℝ, w∈L → w≠0 → ‖v‖≤‖w‖) ∧
      (∀ x:D2, cL8 (ι:=ι) L v x ∈ E →
        (f x:lY ι κ L) = cL8 L v x) ∧
      (∀ x:D2, cL8 (ι:=ι) L v x ∉ D →
        (f x:lY ι κ L) = cL8 L v x) ∧
      (∀ x:D2, cL8 (ι:=ι) L v x ∈ D →
        (f x:lY ι κ L) ∈ D ∩ frontier E) ∧
      ∀ x:Q2, (f ⟨x,sphere_subset_closedBall x.property⟩:
        lY ι κ L) ∈ frontier E := by
  classical
  dsimp only
  let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let X := lY ι κ L
  let R := p7 ι κ L
  let E := closure (R \ D)
  let O := awr ι κ L ''
    (closedBall (0:ι→ℝ) 1 ×ˢ Metric.ball (0:κ→ℝ) 1)
  let T := frontier D \ (aCn ι κ L (3/2) \
    awr ι κ L ''
      (sphere (0:ι→ℝ) 1 ×ˢ sphere (0:κ→ℝ) (3/2)))
  obtain ⟨v,hv,hv0,aaPw,hmin,_,_⟩ :=
    b.aaNY hdim hi
  obtain ⟨gSK,r,hfix,ayS⟩ := b.qTE he hdim hi
  obtain ⟨hEc,hER,_,kS,_,_,cW⟩ := b.bQQ he hdim hi
  have hTD : T ⊆ D := fun _ hx => (kS.symm.subset hx).2
  have hTF : T ⊆ frontier E := fun _ hx => cW.symm.subset (Or.inl hx)
  have aB7 : 0<‖v‖ := norm_pos_iff.mpr hv0
  have hangle : 0 < ‖v‖⁻¹ ∧ ‖v‖⁻¹ < (1/2:ℝ) := by
    exact ⟨inv_pos.mpr aB7,(inv_lt_comm₀ aB7 (by norm_num)).mpr (by norm_num; linarith)⟩
  have beQ (x:D2) (i:Fin 2) : |x.val i|≤1 := by
    exact (Real.norm_eq_abs _).symm ▸ (norm_le_pi_norm _ i).trans
      (mem_closedBall_zero_iff.mp x.property)
  let theta : V2→ℝ := fun x => ‖v‖⁻¹ + (1-2*‖v‖⁻¹)*((x 1+1)/2)
  have lX (x:D2) : theta x ∈ Icc (1/‖v‖) (1-1/‖v‖) := by
    have hh := abs_le.mp (beQ x 1)
    dsimp [theta]
    simp only [one_div]
    constructor <;> nlinarith [hangle.1,hangle.2]
  have hqR (x:D2) : cL8 (ι:=ι) L v x ∈ R := by
    refine ⟨?_,mem_univ _⟩
    change (fun _:ι => x.val 0) ∈ closedBall (0:ι→ℝ) 1
    rw [mem_closedBall_zero_iff,pi_norm_const,Real.norm_eq_abs]
    exact beQ x 0
  have hqO (x:D2) : cL8 (ι:=ι) L v x ∉ O := by
    rintro ⟨z,hz,hzx⟩
    have hq := congrArg Prod.snd hzx
    have hw : theta x • v-z.2 ∈ L := QuotientAddGroup.eq_iff_sub_mem.mp hq.symm
    have hh := mLj L hv hv0 hmin
      (r:=1) (by norm_num) (by linarith) (lX x) _ hw
    simp only [sub_sub_cancel] at hh
    exact (not_lt_of_ge hh) (mem_ball_zero_iff.mp hz.2)
  let q : C(D2,↥(R \ O)) :=
    ⟨fun x => ⟨cL8 L v x,⟨hqR x,hqO x⟩⟩,by
      apply Continuous.subtype_mk
      change Continuous (fun x:D2 => ((fun _:ι => x.val 0),
        (QuotientAddGroup.mk (theta x • v) : (κ→ℝ) ⧸ L.toAddSubgroup)))
      apply Continuous.prodMk
      · exact continuous_pi (fun _ => (continuous_apply 0).comp continuous_subtype_val)
      · apply continuous_quotient_mk'.comp
        dsimp [theta]
        have hc : Continuous (fun x:D2 => x.val 1) :=
          (continuous_apply 1).comp continuous_subtype_val
        exact (continuous_const.add (continuous_const.mul
          ((hc.add_const 1).div_const 2))).smul continuous_const⟩
  let f : C(D2,E) := r.comp q
  have bpa (x:D2) (hx:cL8 (ι:=ι) L v x ∉ D) :
      (f x:X) = cL8 L v x :=
    hfix (q x) (subset_closure ⟨hqR x,hx⟩)
  have hfin (x:D2) (hx:cL8 (ι:=ι) L v x ∈ D) :
      (f x:X) ∈ D ∩ frontier E :=
    ⟨hTD (ayS (q x) hx),hTF (ayS (q x) hx)⟩
  refine ⟨v,f,hv,hv0,aaPw,hmin,(fun x hx => hfix (q x) hx),bpa,hfin,?_⟩
  intro x
  let y:D2 := ⟨x,sphere_subset_closedBall x.property⟩
  by_cases hyD : cL8 (ι:=ι) L v y ∈ D
  · exact (hfin y hyD).2
  rw [bpa y hyD]
  have q7 : |x.val 0|=1 ∨ |x.val 1|=1 := by
    by_contra hn
    push Not at hn
    have cQ : ‖x.val‖<1 := (pi_norm_lt_iff (by norm_num)).mpr (by
      intro i
      fin_cases i
      · exact (Real.norm_eq_abs _).symm ▸ lt_of_le_of_ne (beQ y 0) hn.1
      · exact (Real.norm_eq_abs _).symm ▸ lt_of_le_of_ne (beQ y 1) hn.2)
    rw [mem_sphere_zero_iff_norm.mp x.property] at cQ
    exact (lt_irrefl _ cQ)
  rcases q7 with hs | ht
  · apply cW.symm.subset
    refine Or.inr ⟨subset_closure ⟨hqR y,hyD⟩,?_⟩
    change cL8 L v y ∈ frontier (closedBall (0:ι→ℝ) 1 ×ˢ univ)
    rw [frontier_prod_univ_eq,frontier_closedBall _ (by norm_num : (1:ℝ)≠0)]
    refine ⟨?_,mem_univ _⟩
    rw [mem_sphere_zero_iff_norm]
    change ‖fun _:ι => x.val 0‖=1
    rwa [pi_norm_const,Real.norm_eq_abs]
  · exfalso
    apply hyD
    have hKD : bD1 ι κ L 1 ⊆ D := by
      rcases b.position with ⟨hz,_⟩ | ⟨_,lP,_⟩
      · omega
      · exact lP
    have hunit : ‖v‖⁻¹ • v ∈ closedBall (0:κ→ℝ) 1 := by
      rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr aB7),inv_mul_cancel₀ (ne_of_gt aB7)]
    have aaPx : -(‖v‖⁻¹ • v) ∈ closedBall (0:κ→ℝ) 1 := by
      simpa only [mem_closedBall_zero_iff,norm_neg] using hunit
    have hy0 : (fun _:ι => y.val 0)∈closedBall (0:ι→ℝ) 1 := (hqR y).1
    rcases (abs_eq (by norm_num : (0:ℝ)≤1)).mp ht with ht | ht
    · refine hKD ⟨((fun _:ι => y.val 0),-(‖v‖⁻¹ • v)),⟨hy0,aaPx⟩,?_⟩
      change ((fun _:ι=>y.val 0), (QuotientAddGroup.mk (-(‖v‖⁻¹ • v)) :
        (κ→ℝ) ⧸ L.toAddSubgroup)) = ((fun _:ι=>y.val 0),QuotientAddGroup.mk (theta y • v))
      apply congrArg (fun z : (κ→ℝ) ⧸ L.toAddSubgroup => ((fun _:ι=>y.val 0),z))
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      change -(‖v‖⁻¹ • v)-theta y • v ∈ L.toAddSubgroup
      have hth : theta y=1-‖v‖⁻¹ := by dsimp [theta,y]; rw [ht]; ring
      rw [hth]
      have hh : -(‖v‖⁻¹ • v)-(1-‖v‖⁻¹) • v = -v := by module
      rw [hh]
      exact L.neg_mem hv
    · refine hKD ⟨((fun _:ι => y.val 0),‖v‖⁻¹ • v),⟨hy0,hunit⟩,?_⟩
      have hth : theta y=‖v‖⁻¹ := by dsimp [theta,y]; rw [ht]; ring
      change awr ι κ L _ = awr ι κ L _
      change awr ι κ L ((fun _=>y.val 0),‖v‖⁻¹ • v) =
        awr ι κ L ((fun _=>y.val 0),theta y • v)
      rw [hth]
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "Ann" => m9 8 1
theorem aiV.dX2
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → Qb (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1) :
    j3 e (closure (p7 ι κ L \ D)) := by
  classical
  let R := p7 ι κ L
  let E := closure (R \ D)
  obtain ⟨hEc,hER,_,hED,hiE,hreg,cW⟩ := b.bQQ he hdim hi
  obtain ⟨p,hp,hpi,himage,kZ⟩ := b.qU8 he hdim hi
  obtain ⟨K,hK,hKs⟩ := _root_.dO.c4T
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (4 : ℝ) * 1 < 8)
  have hpK : e5 e p K.space := hKs.symm ▸ hp
  let : CompactSpace K.space := isCompact_iff_compactSpace.mp (K.adC hK)
  have hemb : Topology.IsEmbedding (fun z : K.space => p z) := by
    apply (hpK.continuousOn.domRestrict.isClosedEmbedding ?_).isEmbedding
    intro z w h
    exact Subtype.ext (hpi (hKs.subset z.property) (hKs.subset w.property) h)
  have hpR : MapsTo p K.space R := by
    intro z hz
    exact hER (himage.subset ⟨z,hKs.subset hz,rfl⟩).1
  have hrel : frontier ((Subtype.val : R → _) ⁻¹' E) =
      (Subtype.val : R → _) ⁻¹' (E ∩ D) :=
    aaNx b.ball.isCompact.isClosed b.a0c
      b.ball.aJn
  have aaNy := kfy hEc.isClosed hER hreg
  refine ⟨he.cover,he.compatible,hEc.isClosed,?_⟩
  intro x hx
  by_cases hxr : x ∈ awr ι κ L ''
      (sphere (0 : ι → ℝ) 1 ×ˢ sphere (0 : κ → ℝ) (3/2))
  · have hmark : D ∩ frontier R = aCn ι κ L (3/2) := by
      rcases b.position with ⟨hz,_⟩ | ⟨_,_,_,_,_,hm⟩
      · omega
      · exact hm
    have cD9 : x ∈ D ∩ frontier R := hmark.symm.subset
      (image_mono (prod_mono subset_rfl sphere_subset_closedBall) hxr)
    have hxE : x ∈ E := hEc.isClosed.frontier_subset hx
    obtain ⟨z,hz,hzx⟩ := himage.symm.subset ⟨hxE,cD9.1⟩
    let zK : K.space := ⟨z,hKs.symm.subset hz⟩
    obtain ⟨C,hzC,hCt,hCz,hCR,hCS,hCe⟩ :=
      dO.qVq he K hK hKs hpK hemb hpR
        (fun z hz => kZ z (hKs.subset hz)) zK (hzx.symm ▸ cD9.2)
    have hxC : x ∈ C.source := hzx ▸ hzC
    have hCx : C x = 0 := hzx ▸ hCz
    have iPt : (⟨x,hER hxE⟩ : R) ∈ frontier ((Subtype.val : R → _) ⁻¹' E) := by
      rw [hrel]
      exact ⟨hxE,cD9.1⟩
    let M : Set C3 := {y | 0 ≤ y.1.1}
    let a : C3 →ₗ[ℝ] ℝ :=
      (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ P2 ℝ)
    have hcv : Convex ℝ (C.target ∩ M) := by
      apply Convex.inter _ ((convex_Ici (0 : ℝ)).linear_preimage a)
      rw [hCt,alF.bUT]
      exact (convex_closedBall (0 : C3) 1).interior
    have bao : ∀ y : R, (y : lY ι κ L) ∈ C.source →
        (y ∈ frontier ((Subtype.val : R → _) ⁻¹' E) ↔ (C y).2 = 0) := by
      intro y hy
      rw [hrel]
      change (y : lY ι κ L) ∈ E ∩ D ↔ _
      rw [←himage,←hKs]
      exact (hCS y hy).trans (and_iff_right ((hCR y hy).mp y.property))
    have hsign := mLf hER
      (hEc.isClosed.preimage continuous_subtype_val) aaNy iPt C hxC
      (show C.IsImage R M from fun _ hy => (hCR _ hy).symm) hcv bao
    rcases hsign with hsign | hsign
    · apply iOF e C hxC hCx (fun i => (hCe i).1)
        1 (Or.inl rfl) (Or.inr ?_)
      intro y hy
      simpa only [one_mul] using (hsign y hy).trans ((hCR y hy).and Iff.rfl)
    · apply iOF e C hxC hCx (fun i => (hCe i).1)
        (-1) (Or.inr rfl) (Or.inr ?_)
      intro y hy
      simpa only [neg_one_mul,neg_nonneg] using (hsign y hy).trans ((hCR y hy).and Iff.rfl)
  · exact b.aaNz he hdim hi hx hxr
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
noncomputable section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set P2)
local notation "Cube" => (Square ×ˢ I : Set P3)
local notation "Extended" => (Set.prod Square (Icc (-2 : ℝ) 2) : Set P3)
local notation "OpenExtended" => (Set.prod (Set.prod (Ioo (-1 : ℝ) 1) (Ioo (-1 : ℝ) 1)) (Ioo (-2 : ℝ) 2))
private theorem mLD (z : P3) :
    z ∈ OpenExtended ↔ ‖z.1‖ < 1 ∧ |z.2| < 2 := by
  change (((-1 < z.1.1 ∧ z.1.1 < 1) ∧ (-1 < z.1.2 ∧ z.1.2 < 1)) ∧
    (-2 < z.2 ∧ z.2 < 2)) ↔ _
  simp only [Prod.norm_def, Real.norm_eq_abs, max_lt_iff, abs_lt]
private theorem mLE : OpenExtended ⊆ Extended := by
  intro z hz
  exact ⟨⟨⟨hz.1.1.1.le, hz.1.1.2.le⟩, ⟨hz.1.2.1.le, hz.1.2.2.le⟩⟩,
    ⟨hz.2.1.le, hz.2.2.le⟩⟩
theorem aaPh
    {X α : Type*} [Qc X] [T2Space X]
    {e : α → Qb X V3} {R D S : Set X}
    (hR : Qd R) (he : j3 e R) (hDR : D ⊆ R)
    (p : P3 → X) (hp : e5 e p Cube) (hpi : InjOn p Cube)
    (aSN : p '' Cube = D)
    (kZ : ∀ z ∈ Cube, p z ∈ frontier R ↔ |z.1.1| = 1 ∨ |z.1.2| = 1)
    (hS : Qd S) (hSR : S ⊆ interior R)
    (agO : Disjoint S (p '' (Square ×ˢ ({0} : Set ℝ)))) :
    ∃ F : X ≃ₜ X,
      (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      F '' R = R ∧ EqOn F id (interior R)ᶜ ∧ Disjoint (F '' S) D := by
  obtain ⟨q, hq, hqi, hqp, hqR, qVY⟩ :=
    gSH.exists_extension hR he hDR p hp hpi aSN kZ
  obtain ⟨Q, hQS, hQT, bwP, qVZ⟩ :=
    gSH.aaMU he.compatible q hq hqi
  let A := gSH.kfs
  let C : Set P3 := Extended ∩ q ⁻¹' S
  have hEC : Qd Extended := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  let : CompactSpace Extended := isCompact_iff_compactSpace.mp hEC
  have hC : Qd C := by
    have hc : Qd ((fun z : Extended => q z) ⁻¹' S) :=
      (hS.isClosed.preimage hq.continuousOn.domRestrict).isCompact
    have him : Subtype.val '' ((fun z : Extended => q z) ⁻¹' S) = C := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w.property, hw⟩
      · rintro ⟨hz, hqz⟩
        exact ⟨⟨z, hz⟩, hqz, rfl⟩
    rw [← him]
    exact hc.image continuous_subtype_val
  have hCr (z : P3) (hz : z ∈ C) : ‖z.1‖ < 1 := by
    have hn : q z ∉ frontier R :=
      (mem_interior_iff_notMem_frontier (interior_subset (hSR hz.2))).mp (hSR hz.2)
    have hnot := mt (qVY z hz.1).mpr hn
    have h0 := abs_le.mpr hz.1.1.1
    have h1 := abs_le.mpr hz.1.1.2
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff]
    exact ⟨lt_of_le_of_ne h0 (fun h => hnot (Or.inl h)),
      lt_of_le_of_ne h1 (fun h => hnot (Or.inr h))⟩
  have hC0 (z : P3) (hz : z ∈ C) : z.2 ≠ 0 := by
    intro h0
    have hzC : z ∈ Cube := ⟨hz.1.1, by rw [h0]; norm_num⟩
    apply Set.disjoint_left.mp agO hz.2
    exact ⟨z, ⟨hz.1.1, h0⟩, (hqp hzC).symm⟩
  obtain ⟨s, v, hs0, hs1, hv0, hv2, H, hH, afyM, hH0, auH, aaPi⟩ :=
    qVQ.aaOQ hC hCr hC0
  let K : Set P3 := closedBall (0 : P2) s ×ˢ Icc (-v) v
  have hK : Qd K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hKO : K ⊆ OpenExtended := by
    intro z hz
    apply (mLD z).mpr
    exact ⟨(mem_closedBall_zero_iff.mp hz.1).trans_lt hs1,
      (abs_le.mpr hz.2).trans_lt hv2⟩
  have hfix : EqOn H id Kᶜ := by
    intro z hz
    apply auH
    by_cases hr : s ≤ ‖z.1‖
    · exact Or.inl hr
    · right
      have ht : ¬ |z.2| ≤ v := fun ht => hz ⟨mem_closedBall_zero_iff.mpr (le_of_not_ge hr), abs_le.mp ht⟩
      exact (lt_of_not_ge ht).le
  have hHO : MapsTo H OpenExtended OpenExtended := by
    intro z hz
    by_contra hn
    have hnot : H z ∉ K := fun hk => hn (hKO hk)
    have heq : H z = z := H.injective (hfix hnot)
    exact hn (heq.symm ▸ hz)
  let K3 : Set V3 := A.symm '' K
  have hK3 : Qd K3 := hK.image A.symm.continuous
  have hKQ : K3 ⊆ Q.target := by
    rintro z ⟨w, hw, rfl⟩
    rw [hQT]
    change A (A.symm w) ∈ OpenExtended
    rw [A.apply_symm_apply]
    exact hKO hw
  let H3 : V3 ≃ₜ V3 := (A.toHomeomorph.trans H).trans A.symm.toHomeomorph
  have qV0 (z : V3) : H3 z = A.symm (H (A z)) := rfl
  have qV1 : EqOn H3 id K3ᶜ := by
    intro z hz
    have hnot : A z ∉ K := fun h => hz ⟨A z, h, A.symm_apply_apply z⟩
    rw [qV0, hfix hnot]
    exact A.symm_apply_apply z
  have hH3 : H3.toOpenPartialHomeomorph ∈ jz V3 := by
    have yI := (amL H.toOpenPartialHomeomorph).mp hH
    change k7 H univ at yI
    have ha := adV A.toContinuousAffineMap isOpen_univ
    have hai := adV A.symm.toContinuousAffineMap isOpen_univ
    have hall := hai.comp (yI.comp ha)
    simp only [preimage_univ, inter_univ] at hall
    apply (amL H3.toOpenPartialHomeomorph).mpr
    exact hall
  obtain ⟨F, hFQ, ayo⟩ := Q.symm.efT H3 hK3 hKQ qV1
  have yI (i j : α) : (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
      jz V3 :=
    Q.symm.eZ2 (e i).symm (e j).symm
      H3 F hK3 hKQ qV1 hFQ ayo hH3 (qVZ i) (qVZ j) (he.compatible i j)
  have hQK : Q.symm '' K3 ⊆ interior R := by
    rintro x ⟨z, hz, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hz
    rw [bwP]
    change q (A (A.symm w)) ∈ interior R
    rw [A.apply_symm_apply]
    have hwE := mLE (hKO hw)
    apply (mem_interior_iff_notMem_frontier (hqR hwE)).mpr
    rw [qVY w hwE]
    have hr := (mLD w).mp (hKO hw)
    intro h
    rcases h with h | h
    · have hh := norm_fst_le w.1
      rw [Real.norm_eq_abs, h] at hh
      linarith
    · have hh := norm_snd_le w.1
      rw [Real.norm_eq_abs, h] at hh
      linarith
  have arE : EqOn F id (interior R)ᶜ := fun x hx => ayo (fun hk => hx (hQK hk))
  have hFR : F '' R = R := by
    have coT : EqOn F id Rᶜ := fun x hx => arE (fun hi => hx (interior_subset hi))
    rw [← compl_inj_iff, ← image_compl_eq F.bijective, coT.image_eq_self]
  refine ⟨F, yI, ?_, hFR, arE, ?_⟩
  · intro i j
    simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.trans_assoc,
      Homeomorph.symm_toOpenPartialHomeomorph] using
      (jz V3).symm (yI j i)
  · apply Set.disjoint_left.mpr
    rintro x ⟨y, hyS, rfl⟩ qV2
    have hDyQ (y : X) (hyD : y ∈ D) (hyR : y ∈ interior R) : y ∈ Q.source := by
      obtain ⟨z, hz, rfl⟩ := aSN.symm.subset hyD
      have hnot := (mem_interior_iff_notMem_frontier (hDR (aSN.subset ⟨z, hz, rfl⟩))).mp hyR
      have hr : ‖z.1‖ < 1 := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff]
        exact ⟨lt_of_le_of_ne (abs_le.mpr hz.1.1)
          (fun h => hnot ((kZ z hz).mpr (Or.inl h))),
          lt_of_le_of_ne (abs_le.mpr hz.1.2)
            (fun h => hnot ((kZ z hz).mpr (Or.inr h)))⟩
      have hzO : z ∈ OpenExtended := (mLD z).mpr
        ⟨hr, (abs_le.mpr hz.2).trans_lt (by norm_num)⟩
      have haQ : A.symm z ∈ Q.target := by
        rw [hQT]
        change A (A.symm z) ∈ OpenExtended
        simpa only [A.apply_symm_apply] using hzO
      have hqz := Q.map_target haQ
      rw [bwP] at hqz
      change q (A (A.symm z)) ∈ Q.source at hqz
      rw [A.apply_symm_apply, hqp hz] at hqz
      exact hqz
    have hyQ : y ∈ Q.source := by
      by_contra hn
      have aoF : y ∉ Q.symm '' K3 := fun ⟨z, hz, heq⟩ => hn
        (heq ▸ Q.map_target (hKQ hz))
      have hf : F y = y := ayo aoF
      exact hn (hDyQ y (hf ▸ qV2) (hSR hyS))
    let z : P3 := A (Q y)
    have hzO : z ∈ OpenExtended := by
      have ht := Q.map_source hyQ
      rw [hQT] at ht
      exact ht
    have hqz : q z = y := by
      exact (bwP (Q y)).symm.trans (Q.left_inv hyQ)
    have hzC : z ∈ C := ⟨mLE hzO, by change q z ∈ S; rw [hqz]; exact hyS⟩
    have hFyz : F y = q (H z) := by
      have hh := hFQ hyQ
      change F y = Q.symm (H3 (Q y)) at hh
      rw [bwP, qV0] at hh
      change F y = q (A (A.symm (H z))) at hh
      simpa only [A.apply_symm_apply] using hh
    obtain ⟨w, hw, hwFy⟩ := aSN.symm.subset qV2
    have heq : H z = w := hqi (mLE (hHO hzO))
      ⟨hw.1, by constructor <;> linarith [hw.2.1, hw.2.2]⟩
      (hFyz.symm.trans (hwFy.symm.trans (hqp hw).symm))
    have hgt := aaPi z hzC
    rw [heq] at hgt
    linarith [abs_le.mpr hw.2]
theorem aaC2
    {X α : Type*} [Qc X] [T2Space X]
    {e : α → Qb X V3} {R D S : Set X}
    (hR : Qd R) (he : j3 e R) (hDR : D ⊆ R)
    (p : P3 → X) (hp : e5 e p Cube) (hpi : InjOn p Cube)
    (aSN : p '' Cube = D)
    (kZ : ∀ z ∈ Cube, p z ∈ frontier R ↔ |z.1.1| = 1 ∨ |z.1.2| = 1)
    (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1)
    (hS : Qd S) (hSR : S ⊆ interior R)
    (adi : Disjoint S (p '' (Square ×ˢ ({t} : Set ℝ)))) :
    ∃ F : X ≃ₜ X,
      (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      F '' R = R ∧ EqOn F id (interior R)ᶜ ∧ Disjoint (F '' S) D := by
  let f : ℝ → ℝ := fun u => t + bD2.b7O (1 + t) (1 - t) u
  have hfc : Continuous f := continuous_const.add (bD2.mLF _ _)
  have hmono : StrictMono f :=
    (bD2.qV3 (by linarith [ht.1]) (by linarith [ht.2])).const_add t
  have eHk : f (-1) = -1 := by
    dsimp [f]
    rw [bD2.e1G _ _ (by norm_num)]
    ring
  have iqE : f 1 = 1 := by
    dsimp [f]
    rw [bD2.e1H _ _ (by norm_num)]
    ring
  have hf0 : f 0 = t := by simp [f, bD2.b7O]
  have aNM : f '' I = I := by
    rw [hfc.image_Icc_of_strictMono hmono, eHk, iqE]
  let a : P3 → P3 := fun z => (z.1, f z.2)
  have aM5 : a '' Cube = Cube := by
    change (Prod.map (id : P2 → P2) f) '' Cube = Cube
    rw [prodMap_image_prod, image_id, aNM]
  have ha : MapsTo a Cube Cube := fun z hz => aM5.subset ⟨z, hz, rfl⟩
  have hai : Function.Injective a := by
    intro z w h
    have hf := congrArg Prod.fst h
    have hs := congrArg Prod.snd h
    change z.1 = w.1 at hf
    change f z.2 = f w.2 at hs
    exact Prod.ext hf (hmono.injective hs)
  obtain ⟨K, _, hK, hKs, _, _⟩ :=
    (((aa2 (show (-1 : ℝ) < 1 by norm_num)).prod
      (aa2 (show (-1 : ℝ) < 1 by norm_num))).prod
        (aa2 (show (-1 : ℝ) < 1 by norm_num))).aN8
  have hPL : fF a K.space := by
    have hfst := (K.wY
      (ContinuousLinearMap.fst ℝ P2 ℝ).toContinuousAffineMap).afb hK
    have hsnd := (K.wY
      (ContinuousLinearMap.snd ℝ P2 ℝ).toContinuousAffineMap).afb hK
    have hz := (K.wY
      (ContinuousAffineMap.const ℝ P3 (0 : ℝ))).afb hK
    have hl := ((hsnd.min hz).postcomp ((1 + t) • ContinuousAffineMap.id ℝ ℝ))
    have hr := ((hsnd.max hz).postcomp ((1 - t) • ContinuousAffineMap.id ℝ ℝ))
    have ht' := (K.wY
      (ContinuousAffineMap.const ℝ P3 t)).afb hK
    exact hfst.prod_mk ((ht'.add (hl.add hr)).congr (fun _ _ => rfl))
  have hpa : e5 e (p ∘ a) Cube := by
    rw [← hKs]
    exact hp.afH K hK hPL (fun z hz => ha (hKs.subset hz))
  have himage : (p ∘ a) '' Cube = D := by rw [image_comp, aM5, aSN]
  have hmark (z : P3) (hz : z ∈ Cube) :
      (p ∘ a) z ∈ frontier R ↔ |z.1.1| = 1 ∨ |z.1.2| = 1 := kZ (a z) (ha hz)
  have hzero : a '' (Square ×ˢ ({0} : Set ℝ)) = Square ×ˢ ({t} : Set ℝ) := by
    ext z
    constructor
    · rintro ⟨w, ⟨hw, hw0⟩, rfl⟩
      refine ⟨hw, ?_⟩
      change f w.2 = t
      rw [show w.2 = 0 from hw0, hf0]
    · rintro ⟨hz, hzt⟩
      refine ⟨(z.1, 0), ⟨hz, rfl⟩, ?_⟩
      change (z.1, f 0) = z
      apply Prod.ext
      · rfl
      · rw [hf0]
        exact hzt.symm
  apply aaPh hR he hDR (p ∘ a) hpa
    (hpi.comp hai.injOn ha) himage hmark hS hSR
  rw [image_comp, hzero]
  exact adi
end PoincareMT.aY
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Metric
namespace PoincareMT.aY
open PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
theorem oG.qRv
    {X ι : Type*} [Qc X] [T2Space X]
    {e : ι → Qb X V3} {S : Set X}
    (s : oG e S) (hcover : ∀x,∃i,x∈(e i).source)
    (Q : Qb X V3)
    (hQ : ∀i,(e i).symm.trans Q∈jz V3)
    (J : SimplicialComplex ℝ V3) (hJ : J.faces.Finite) (hJQ : J.space⊆Q.target)
    (H : V3 ≃ᴬ[ℝ] P3) (t : ℝ)
    {n : ℕ} (L : Polygon V3 (n+3)) (hLi : Function.Injective L) (hL : L.vH)
    {D U0 : Set V3} (hD : c8 P2 D (L.boundary ℝ))
    (aBz : D⊆interior J.space∩{x | (H x).2=t})
    (kS : D∩Q '' (S∩Q.source)=L.boundary ℝ)
    (hU0 : IsOpen U0) (f6U : D⊆U0) (ftx : U0⊆interior J.space)
    (aZ6 : ∀x∈U0,x∈L.boundary ℝ ↔ Q.symm x∈S ∧ (H x).2=t)
    (mD : ∀w∈L.boundary ℝ,∀O : Set V3,IsOpen O → w∈O →
      ∃B : Qb V3 P3,
        w∈B.source ∧ B.source⊆O∩interior J.space ∧ B w=0 ∧
        k7 B B.source ∧ k7 B.symm B.target ∧
        (∀x∈B.source,Q.symm x∈S ↔ (B x).2=0) ∧ ∀x∈B.source,(H x).2=t ↔ (B x).1.1=0) :
    ∃rho : V2 × ℝ → X,
          e5 e rho (Disk ×ˢ Icc (-1 : ℝ) 1) ∧
          InjOn rho (Disk ×ˢ Icc (-1 : ℝ) 1) ∧
          MapsTo rho (Disk ×ˢ Icc (-1 : ℝ) 1) (Q.symm '' U0) ∧
          (∀z∈Disk ×ˢ Icc (-1 : ℝ) 1,rho z∈S ↔ z.1∈Rim) ∧
          (∀c : Bool,Disjoint (rho '' (Disk ×ˢ {if c then (1/2 : ℝ) else -(1/2)}))
            (Q.symm '' (Q.target∩{x | (H x).2=t}))) ∧
          (rho '' (Rim ×ˢ Icc (-(1/2 : ℝ)) (1/2)))∩
            (Q.symm '' (Q.target∩{x | (H x).2=t}))=Q.symm '' L.boundary ℝ := by
  have hLS : L.boundary ℝ⊆(Q '' (S∩Q.source)∩interior J.space)∩{x | (H x).2=t} :=
    fun x hx => ⟨⟨(kS.symm.subset hx).2,(aBz (hD.1 hx)).1⟩,(aBz (hD.1 hx)).2⟩
  obtain ⟨k,sigma,caps,region,aaCu,aUT,bpw,dAu,a4l,abD,a5l,adJ,
    hdis,aaCv,ccV,qRB,mIq,qPp,aaCw,hinterior,C,hC,mIs⟩ :=
    s.aaBo hcover Q hQ J hJ hJQ H t
      L hLi hL hD aBz kS hU0 f6U ftx aZ6 mD
  let rE := (fun z : P2 => sigma ((z.1,0),z.2)) ''
    (Icc (-1/4 : ℝ) (1/4) ×ˢ Icc (0 : ℝ) (k+3))
  have cwu : region⊆Q.target := qRB.trans (interior_subset.trans hJQ)
  have aaCx (c : Bool) : caps c⊆region := by
    intro x hx
    apply ccV.1
    right
    cases c
    · exact Or.inr hx
    · exact Or.inl hx
  have qRC (c : Bool) : caps c⊆Q.target := (aaCx c).trans cwu
  let mIC := C.trans (Q.symm.homeomorphOfImageSubsetSource cwu rfl)
  obtain ⟨p,hp,anH⟩ := hC
  have hpQ : MapsTo p (_root_.dO.aeD 8 0 ×ˢ Icc (0 : ℝ) 1) Q.target := by
    intro z hz
    rw [←anH ⟨z,hz⟩]
    exact cwu (C ((Homeomorph.Set.prod _ _) ⟨z,hz⟩)).property
  have hPL : e5 e (Q.symm∘p)
      (_root_.dO.aeD 8 0 ×ˢ Icc (0 : ℝ) 1) := by
    have aaCy := hp
    obtain ⟨K,hK,hKs,_⟩ := aaCy
    rw [←hKs]
    exact f6s e Q (fun x _ => hcover x) hQ
      K hK (hKs.symm ▸ hp) (hKs.symm ▸ hpQ)
  have hval (z : (_root_.dO.aeD 8 0 ×ˢ Icc (0 : ℝ) 1 : Set P3)) :
      (Q.symm∘p) z=(mIC ((Homeomorph.Set.prod _ _) z) : X) :=
    congrArg Q.symm (anH z).symm
  have azf (c : Bool) (z) : (mIC z : X)∈Q.symm '' caps c ↔ z.2=if c then 1 else 0 := by
    rw [←mIs c z]
    change Q.symm (C z)∈Q.symm '' caps c ↔ (C z : V3)∈caps c
    constructor
    · rintro ⟨x,hx,hxeq⟩
      exact Q.symm.injOn (qRC c hx) (cwu (C z).property) hxeq ▸ hx
    · exact fun hx => ⟨C z,hx,rfl⟩
  have e0Q : Qd (Q.symm '' region) :=
    ccV.isCompact.image_of_continuousOn (Q.continuousOn_symm.mono cwu)
  have f6v : Q.symm '' region⊆Q.source := by
    rintro _ ⟨x,hx,rfl⟩
    exact Q.map_target (cwu hx)
  have mIr : frontier (Q.symm '' region)=
      Q.symm '' rE ∪ (Q.symm '' caps true ∪ Q.symm '' caps false) := by
    have hh := Q.symm.gRr
      (D := region) (by rwa [ccV.isCompact.isClosed.closure_eq])
    change Q.symm '' frontier region=Q.source∩frontier (Q.symm '' region) at hh
    rw [inter_eq_right.mpr (e0Q.isClosed.frontier_subset.trans f6v)] at hh
    rw [←hh,mIq,image_union,image_union]
  let T := J.space∩{x | (H x).2=t}
  let F : Set X := Q.symm '' T
  let gsa : Set X := Q.symm '' (Q.target∩{x | (H x).2=t})
  have hTc : Qd T := (J.adC hJ).inter_right
    (isClosed_eq (continuous_snd.comp H.continuous) continuous_const)
  have hF : IsClosed F := (hTc.image_of_continuousOn
    (Q.continuousOn_symm.mono (inter_subset_left.trans hJQ))).isClosed
  have hFF : F⊆gsa := image_mono (inter_subset_inter_left _ hJQ)
  have oW (x : V3) (hx : x∈J.space) : Q.symm x∈F ↔ Q.symm x∈gsa := by
    constructor
    · exact fun h => hFF h
    · rintro ⟨y,hy,a0u⟩
      have heq := Q.symm.injOn hy.1 (hJQ hx) a0u
      exact ⟨x,⟨hx,heq ▸ hy.2⟩,rfl⟩
  have f5H (c : Bool) : Disjoint (Q.symm '' caps c) F := by
    apply disjoint_left.mpr
    rintro x ⟨y,hy,hyx⟩ ⟨z,hz,hzx⟩
    have heq := Q.symm.injOn (qRC c hy) (hJQ hz.1) (hyx.trans hzx.symm)
    exact disjoint_left.mp (aaCv c) hy (heq.symm ▸ hz.2)
  have b4n : (Q.symm '' rE)∩F=Q.symm '' L.boundary ℝ := by
    apply Subset.antisymm
    · rintro x ⟨⟨_,⟨z,hz,rfl⟩,hzx⟩,⟨y,hy,hyx⟩⟩
      have hz' : ((z.1,0),z.2)∈oN ×ˢ Icc (0 : ℝ) (k+3) := by
        simpa only [aVY,Fin.reduceEq,if_false] using
          aXB (1 : Fin 2)
            (show z∈Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) (k+3) from
              ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,hz.2⟩)
      have heq := Q.symm.injOn (hJQ (interior_subset (bpw hz'))) (hJQ hy.1)
        (hzx.trans hyx.symm)
      have hzero : z.1=0 := by
        have hh := (dAu _ hz').mp (heq.symm ▸ hy.2)
        simpa using (bBn _ hz'.1 0).mp hh
      refine ⟨sigma ((0,0),z.2),a5l.subset ⟨z.2,hz.2,rfl⟩,?_⟩
      simpa only [hzero] using hzx
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨u,hu,hux⟩ := a5l.symm.subset hx
      refine ⟨⟨x,?_,rfl⟩,x,⟨interior_subset (hLS hx).1.2,(hLS hx).2⟩,rfl⟩
      exact ⟨(0,u),⟨by norm_num,hu⟩,hux⟩
  obtain ⟨rho,hρ,hρi,gRe,hρS,e0A,e0B,_⟩ :=
    qLV (fun c => Q.symm '' caps c)
      (_root_.dO.brN (by norm_num))
      mIC (Q.symm∘p) hPL hval azf mIr aaCw hF f5H b4n
  have hρJ : MapsTo rho (Disk ×ˢ Icc (-1 : ℝ) 1) (Q.symm '' interior J.space) :=
    fun z hz => image_mono qRB (gRe hz)
  have qRD (z : V2 × ℝ) (hz : z∈Disk ×ˢ Icc (-1 : ℝ) 1) : rho z∈F ↔ rho z∈gsa := by
    obtain ⟨x,hx,hxeq⟩ := hρJ hz
    rw [←hxeq]
    exact oW x (interior_subset hx)
  refine ⟨rho,hρ,hρi,(fun z hz => image_mono aaCu (gRe hz)),hρS,?_,?_⟩
  · intro c
    apply disjoint_left.mpr
    rintro x ⟨z,hz,rfl⟩ hx
    apply disjoint_left.mp (e0A c) ⟨z,hz,rfl⟩
    apply (qRD z ⟨hz.1,?_⟩).mpr hx
    have hz2 : z.2=if c then (1/2 : ℝ) else -(1/2) := hz.2
    cases c <;> simp only [Bool.false_eq_true,reduceIte] at hz2 <;>
      rw [hz2] <;> norm_num
  · rw [←e0B]
    ext x
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,hx⟩
      exact ⟨⟨z,hz,rfl⟩,(qRD z ⟨sphere_subset_closedBall hz.1,
        ⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩⟩).mpr hx⟩
    · exact fun hx => ⟨hx.1,hFF hx.2⟩
theorem oG.aaCp
    {X ι : Type*} [Qc X] [T2Space X]
    {e : ι → Qb X V3} {S : Set X}
    (s : oG e S) (hcover : ∀x,∃i,x∈(e i).source)
    (Q : Qb X V3)
    (hQ : ∀i,(e i).symm.trans Q∈jz V3)
    (J : SimplicialComplex ℝ V3) (hJ : J.faces.Finite) (hJQ : J.space⊆Q.target)
    (H : V3 ≃ᴬ[ℝ] P3) (t : ℝ)
    {n : ℕ} (L : Polygon V3 (n+3)) (hLi : Function.Injective L) (hL : L.vH)
    {D U0 : Set V3} (hD : c8 P2 D (L.boundary ℝ))
    (aBz : D⊆interior J.space∩{x | (H x).2=t})
    (kS : D∩Q '' (S∩Q.source)=L.boundary ℝ)
    (hU0 : IsOpen U0) (f6U : D⊆U0) (ftx : U0⊆interior J.space)
    (aZ6 : ∀x∈U0,x∈L.boundary ℝ ↔ Q.symm x∈S ∧ (H x).2=t)
    (mD : ∀w∈L.boundary ℝ,∀O : Set V3,IsOpen O → w∈O →
      ∃B : Qb V3 P3,
        w∈B.source ∧ B.source⊆O∩interior J.space ∧ B w=0 ∧
        k7 B B.source ∧ k7 B.symm B.target ∧
        (∀x∈B.source,Q.symm x∈S ↔ (B x).2=0) ∧ ∀x∈B.source,(H x).2-t=(B x).1.1) :
    ∃rho : V2 × ℝ → X,
          e5 e rho (Disk ×ˢ Icc (-1 : ℝ) 1) ∧
          InjOn rho (Disk ×ˢ Icc (-1 : ℝ) 1) ∧
          MapsTo rho (Disk ×ˢ Icc (-1 : ℝ) 1) (Q.symm '' U0) ∧
          (∀z∈Disk ×ˢ Icc (-1 : ℝ) 1,rho z∈S ↔ z.1∈Rim) ∧
          (∀c : Bool,Disjoint (rho '' (Disk ×ˢ {if c then (1/2 : ℝ) else -(1/2)}))
            (Q.symm '' (Q.target∩{x | (H x).2=t}))) ∧
          (rho '' (Rim ×ˢ Icc (-(1/2 : ℝ)) (1/2)))∩
            (Q.symm '' (Q.target∩{x | (H x).2=t}))=Q.symm '' L.boundary ℝ := by
  apply s.qRv hcover Q hQ J hJ hJQ H t L hLi hL hD aBz kS hU0 f6U ftx aZ6 ?_
  intro w hw O hO hwO
  obtain ⟨B, hwB, hBO, hBw, hB, hBi, hBS, ju⟩ := mD w hw O hO hwO
  refine ⟨B, hwB, hBO, hBw, hB, hBi, hBS, ?_⟩
  intro x hx
  rw [← sub_eq_zero, ju x hx]
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "P3" => (P2 × ℝ)
theorem aasL
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [TopologicalSpace X] [T2Space X] [Finite κ]
    {e : ι → OpenPartialHomeomorph X V3}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (K N : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hNK : N ≤ K)
    (g : E → X) (hgc : ContinuousOn g K.space) (hgi : InjOn g K.space)
    {Z : Set X} (hZ : IsClosed Z) (hmark : ∀ x ∈ K.space, g x ∈ Z ↔ x ∈ N.space)
    {s : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (Q : OpenPartialHomeomorph X V3) (A : E →ᴬ[ℝ] V3)
    (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    (G : SimplicialComplex ℝ V3) (hG : G.faces.Finite)
    (hGT : G.space ⊆ convexHull ℝ (A '' (s : Set E)) ∩ Q.target)
    (ccT : Q.symm '' G.space = (⋃ i, S i) ∩
      (g '' convexHull ℝ (s : Set E)))
    (hSZ : Disjoint (⋃ i, S i) Z)
    (hdim : ∀ a ∈ G.faces, a.card ≤ 2)
    (hfinite : (G.space ∩ intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E)))).Finite)
    (hinterior : ∀ v : G.vertices,
      (v : V3) ∈ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (G.lJ.pZ.neighborSet v).ncard = 2)
    (ayC : ∀ v : G.vertices,
      (v : V3) ∉ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (G.lJ.pZ.neighborSet v).ncard = 1)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (bbo : ∀ w ∈ G.space ∩ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))),
      ∀ O : Set V3, IsOpen O → w ∈ O →
        ∃ B : OpenPartialHomeomorph V3 P3,
          w ∈ B.source ∧ B.source ⊆ O ∧ B w = 0 ∧
          k7 B B.source ∧
          k7 B.symm B.target ∧
          (∀ x ∈ B.source, Q.symm x ∈ ⋃ i, S i ↔ (B x).2 = 0) ∧
          ∀ x ∈ B.source, x ∈ convexHull ℝ (A '' (s : Set E)) ↔ (B x).1.1 = 0)
    (agL : ∃ C : G.lJ.pZ.ConnectedComponent,
      C.toSimpleGraph.akK (fun v => (v.val : V3)) ∩
        intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E))) = ∅) :
    ∃ (C : G.lJ.pZ.ConnectedComponent)
      (n : ℕ) (L : Polygon V3 (n + 3)) (i : κ) (O : Set X) (new : Bool → Set X),
      Function.Injective L ∧ L.vH ∧
      L.boundary ℝ = C.toSimpleGraph.akK (fun v => (v.val : V3)) ∧
      L.boundary ℝ ⊆ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) ∧
      IsOpen O ∧ O ⊆ Q.source ∧ Q.symm '' L.boundary ℝ ⊆ O ∧
      Disjoint O Z ∧
      (∀ a ∈ K.faces, a.card ≤ 3 → a ≠ s →
        Disjoint O (g '' convexHull ℝ (a : Set E))) ∧
      (∀ j, j ≠ i → Disjoint O (S j)) ∧
      Nonempty (∀ b, oG e (new b)) ∧
      Disjoint (new true) (new false) ∧
      (∀ b j, j ≠ i → Disjoint (new b) (S j)) ∧
      (∀ b, Disjoint (new b) Z) ∧
      (new true ∪ new false) \ O = S i \ O ∧
      (∀ a ∈ K.faces, a.card ≤ 3 → a ≠ s →
        (new true ∪ new false) ∩ (g '' convexHull ℝ (a : Set E)) =
          S i ∩ (g '' convexHull ℝ (a : Set E))) ∧
      (new true ∪ new false) ∩ (g '' convexHull ℝ (s : Set E)) =
        (S i ∩ (g '' convexHull ℝ (s : Set E))) \ (Q.symm '' L.boundary ℝ) ∧
      (∃ C₀ : Set X, IsCompact C₀ ∧ C₀ ⊆ O ∧
        (new true ∪ new false) \ C₀ = S i \ C₀ ∧
        C₀ ∩ ((⋃ j, S j) ∩ (g '' convexHull ℝ (s : Set E))) =
          Q.symm '' L.boundary ℝ) ∧
      ∃ (k q : Bool → Set V3) (caps : Bool → Set X) (rE region : Set X),
        (∀ b, c8 P2 (k b) (q b) ∧
          k b ⊆ sphere (0 : V3) 1 ∧
          new b = (sS i).map '' k b ∪ caps b ∧
          ((sS i).map '' k b) ∩ rE = (sS i).map '' q b ∧
          region ∩ ((sS i).map '' k b) = (sS i).map '' q b) ∧
        Disjoint (k true) (k false) ∧
        (((sS i).map '' k true) ∪ ((sS i).map '' k false)) ∪ rE = S i ∧
        Nonempty (adW e region (rE ∪ (caps true ∪ caps false))) ∧
        region ⊆ O ∧ frontier region = rE ∪ (caps true ∪ caps false) ∧
        region ∩ (⋃ j, S j) = rE ∧
        Disjoint (interior region) (⋃ j, S j) ∧
        ∃ Dc rc : Bool → Set V3,
          (∀ b, c8 P2 (Dc b) (rc b) ∧ Dc b ⊆ Q.target ∧
            caps b = Q.symm '' Dc b ∧
            (sS i).map '' q b = Q.symm '' rc b ∧
            caps b ∩ (⋃ j, S j) = (sS i).map '' q b ∧
            caps b ∩ ((sS i).map '' k b) = (sS i).map '' q b) ∧
          Disjoint (caps true) (caps false) ∧
          ∃ C : ((_root_.dO.aeD 8 0 : Set P2) × unitInterval) ≃ₜ region,
            (∀ b z, (C z : X) ∈ caps b ↔ z.2 = if b then 1 else 0) ∧
            ∃ p : P3 → X,
              e5 e p
                (_root_.dO.aeD 8 0 ×ˢ Icc (0 : ℝ) 1) ∧
              (∀ z : (_root_.dO.aeD 8 0 ×ˢ Icc (0 : ℝ) 1 : Set P3),
                p z = (C ((Homeomorph.Set.prod _ _) z) : X)) ∧
              (∀ t : ℝ, 0 < t → t < 1 →
                let j : P2 → X := fun z => p (z,t)
                e5 e j (_root_.dO.aeD 8 0) ∧
                InjOn j (_root_.dO.aeD 8 0) ∧
                MapsTo j (_root_.dO.aeD 8 0) region ∧
                (∀ z ∈ _root_.dO.aeD 8 0,
                  j z ∈ ⋃ a, S a ↔ z ∈ frontier (_root_.dO.aeD 8 0)) ∧
                j '' frontier (_root_.dO.aeD 8 0) ⊆ rE ∧
                j '' (_root_.dO.aeD 8 0 \
                  frontier (_root_.dO.aeD 8 0)) ⊆ interior region ∧
                ∀ b, Disjoint (j '' (_root_.dO.aeD 8 0)) (caps b)) ∧
              (∀ b, Disjoint (caps b) (g '' convexHull ℝ (s : Set E))) ∧
              rE ∩ (g '' convexHull ℝ (s : Set E)) = Q.symm '' L.boundary ℝ ∧
              ∃ ρ : V2 × ℝ → X,
                e5 e ρ
                  (closedBall (0 : V2) 1 ×ˢ Icc (-1 : ℝ) 1) ∧
                InjOn ρ (closedBall (0 : V2) 1 ×ˢ Icc (-1 : ℝ) 1) ∧
                MapsTo ρ (closedBall (0 : V2) 1 ×ˢ Icc (-1 : ℝ) 1) region ∧
                (∀ z ∈ closedBall (0 : V2) 1 ×ˢ Icc (-1 : ℝ) 1,
                  ρ z ∈ S i ↔ z.1 ∈ sphere (0 : V2) 1) ∧
                (∀ b : Bool, Disjoint (ρ '' (closedBall (0 : V2) 1 ×ˢ
                  {if b then (1/2 : ℝ) else -(1/2)})) (g '' convexHull ℝ (s : Set E))) ∧
                (ρ '' (sphere (0 : V2) 1 ×ˢ Icc (-(1/2 : ℝ)) (1/2))) ∩
                  (g '' convexHull ℝ (s : Set E)) = Q.symm '' L.boundary ℝ ∧
                region ∩ (g '' convexHull ℝ (s : Set E)) ⊆
                  ρ '' (closedBall (0 : V2) 1 ×ˢ Ioo (-(1/2 : ℝ)) (1/2)) := by
  classical
  obtain ⟨C, n, L, D, i, hLi, hL, hLC, hD, hcompact, hDT, hDG,
      qPg, mF2, hDZ, kdg, hcap, egl, kdh,
      m, R, d₀, d₁, hRi, hR, hd₀, hd₁, mF3, qPh,
      aiE, aauP, s₀, s₁, hs₀, hs₁, kc5, kc6,
      kc7, qOW, abZ⟩ :=
    aauQ S sS hdis K N hNK g hgi
      hmark hs hs3 Q A hmap hA G hG hGT ccT hSZ hdim hfinite
      hinterior ayC he hcover hQ bbo agL
  have hTQ : convexHull ℝ (A '' (s : Set E)) ⊆ Q.target := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := (A.toAffineMap.image_convexHull (s : Set E)).symm.subset hx
    change A u ∈ Q.target
    rw [← hA hu]
    exact Q.map_source (hmap hu)
  have hDQ : D ⊆ Q.target := hDT.trans (intrinsicInterior_subset.trans hTQ)
  have cLL := hD.1.trans hDT
  obtain ⟨O, hO, hDO, hOQ, hOZ, gRb, gRc⟩ :=
    aatw S sS hdis K hK g hgc hgi hs hs3
      hZ hDZ mF2 hcap i egl Q
      (by rintro _ ⟨x, hx, rfl⟩; exact Q.map_target (hDQ hx))
  have fsU : d₀ ⊆ sphere (0 : V3) 1 := subset_union_left.trans mF3.subset
  have egj : d₁ ⊆ sphere (0 : V3) 1 := subset_union_right.trans mF3.subset
  have hsi : InjOn (sS i).map (sphere (0 : V3) 1) := by
    intro x hx y hy hxy
    rw [(sS i).map_eq ⟨x, hx⟩, (sS i).map_eq ⟨y, hy⟩] at hxy
    exact congrArg Subtype.val ((sS i).parametrization.injective (Subtype.ext hxy))
  have aNN : (sS i).map '' R.boundary ℝ = Q.symm '' L.boundary ℝ := by
    rw [← qPh, image_inter_on (s := d₀) (t := d₁)
      (fun x hx y hy hxy => hsi (egj hx) (fsU hy) hxy)]
    exact aauP
  have hrO := (image_mono hD.1).trans hDO
  let d : Bool → Set V3 := fun b => if b then d₀ else d₁
  have hd (b : Bool) : c8 P2 (d b) (R.boundary ℝ) := by
    cases b <;> assumption
  obtain ⟨p, U, hU, hDU, hUO, hpne, hp, dHc,
      H, l, sigma, hH, adH, aUT, qPi, hInt, dgf, a4l,
      dte, aIK, a5l, bYF, cDT, hzero, ao6, caps, dtj,
      efj, f6e, B, bd, hB, hDB, hBV, iND, iNE,
      region, ccV, e0P, iNF, iNG, gRq,
      kdi, aauR, φ, k, hφ, hφS, egi, mF4,
      hk, hkdis, oL⟩ :=
    aauS S sS hdis K g hgi hs hs3 Q hQ A
      hmap hA G hG hGT ccT hdim hinterior ayC bbo C L hL hLi
      hLC cLL i R hR hRi d hd mF3 qPh aNN hO hrO hD hDT hcap hDO
  have bpw : MapsTo sigma (dO.oN ×ˢ Icc (0 : ℝ) (l + 3))
      (Q.target ∩ Q.symm ⁻¹' O) := fun x hx => ⟨(qPi hx).1, hUO (qPi hx).2⟩
  have adJ (b : Bool) := (dtj b).1
  have mF5 (b : Bool) : Q.symm '' caps b ⊆ O := (dtj b).2.2.1.trans hUO
  let q : Bool → Set V3 := fun b =>
    (fun t : ℝ => φ (if b then 1 / 4 else -1 / 4, t)) '' Icc (0 : ℝ) (l + 3)
  let c : Bool → Set V3 := fun b =>
    (fun t : ℝ => sigma ((if b then 1 / 4 else -1 / 4, 0), t)) '' Icc (0 : ℝ) (l + 3)
  have apy (b : Bool) : (sS i).map '' q b = Q.symm '' c b := by
    simpa only [q, c, image_image] using (hk b).2.2.2.1
  obtain ⟨t, ht, aauT, aauU⟩ :=
    aauB S sS hdis i he Q hQ (fun x _ => hcover x)
      k q caps c (fun b => (hk b).1) (fun b => (hk b).2.1)
      (fun b => (hk b).2.2.1) hkdis adJ (fun b => (dtj b).2.1)
      efj (fun b => (dtj b).2.2.2.1) apy
  have gRg (b : Bool) :
      Disjoint (k b) ((fun t : ℝ => φ (0, t)) '' Icc (0 : ℝ) (l + 3)) := by
    rw [mF4]
    exact (hk b).2.2.2.2.2.1
  have mF6 := aUT.isCompact.image_of_continuousOn aUT.continuousOn
  have qPj {x : V3} (hxQ : x ∈ Q.target) :
      Q.symm x ∈ g '' convexHull ℝ (s : Set E) ↔
        x ∈ convexHull ℝ (A '' (s : Set E)) := by
    constructor
    · rintro ⟨u, hu, hux⟩
      apply (A.toAffineMap.image_convexHull (s : Set E)).subset
      refine ⟨u, hu, ?_⟩
      exact (hA hu).symm.trans ((congrArg Q hux).trans (Q.right_inv hxQ))
    · intro hx
      obtain ⟨u, hu, hux⟩ := (A.toAffineMap.image_convexHull (s : Set E)).symm.subset hx
      exact ⟨u, hu, (Q.left_inv (hmap hu)).symm.trans
        (congrArg Q.symm ((hA hu).trans hux))⟩
  have n8 : ∀ z ∈ dO.oN ×ˢ Icc (0 : ℝ) (l + 3),
      Q.symm (sigma z) ∈ g '' convexHull ℝ (s : Set E) ↔ z.1.1 = 0 := by
    intro z hz
    exact (qPj (bpw hz).1).trans
      ((dgf ⟨z, hz⟩).trans (by
        simpa using dO.bBn z.1 hz.1 (0 : Fin 2)))
  have aauV :
      (fun u : ℝ => Q.symm (sigma ((0, 0), u))) '' Icc (0 : ℝ) (l + 3) =
        Q.symm '' L.boundary ℝ := by
    simpa only [image_image, Function.comp_def] using congrArg (image Q.symm) a5l
  have f6g (b : Bool) :
      Disjoint (Q.symm '' caps b) (g '' convexHull ℝ (s : Set E)) := by
    apply disjoint_left.mpr
    rintro y ⟨x, hx, rfl⟩ mF7
    exact disjoint_left.mp (dtj b).2.2.2.2 hx
      ((qPj ((dtj b).2.1 hx)).mp mF7)
  obtain ⟨aauW, afx5, aauX, abY⟩ :=
    (sS i).aauj φ k hφS (fun b => (hk b).2.1)
      gRg oL (Q.symm ∘ sigma) egi
      (g '' convexHull ℝ (s : Set E)) (Q.symm '' L.boundary ℝ) n8 aauV
      (fun b => Q.symm '' caps b) f6g
  let T₀ := (Q.symm ∘ sigma) ''
    (dO.oN ×ˢ Icc (0 : ℝ) (l + 3))
  have hT₀ : IsCompact T₀ := by
    change IsCompact ((Q.symm ∘ sigma) '' _)
    simpa only [image_image, Function.comp_def] using mF6.image_of_continuousOn
      (Q.continuousOn_symm.mono (by rintro _ ⟨z, hz, rfl⟩; exact (bpw hz).1))
  have qPk : T₀ ⊆ O := by
    rintro _ ⟨z, hz, rfl⟩
    exact (bpw hz).2
  have gFr (b : Bool) : IsCompact (Q.symm '' caps b) :=
    (adJ b).isCompact.image_of_continuousOn
      (Q.continuousOn_symm.mono (dtj b).2.1)
  let C₀ := T₀ ∪ (Q.symm '' caps true ∪ Q.symm '' caps false)
  have hC₀ : IsCompact C₀ := hT₀.union ((gFr true).union (gFr false))
  have hC₀O : C₀ ⊆ O := union_subset qPk
    (union_subset (mF5 true) (mF5 false))
  have aauZ : C₀ ∩ ((⋃ j, S j) ∩ (g '' convexHull ℝ (s : Set E))) =
      Q.symm '' L.boundary ℝ := by
    apply Subset.antisymm
    · rintro x ⟨hxC, hxS, hxT⟩
      rcases hxC with mF8 | aau0
      · obtain ⟨z, hz, rfl⟩ := mF8
        have h0 := (n8 z hz).mp hxT
        have h1 : z.1.2 = 0 :=
          (dO.bBn z.1 hz.1 1).mp
            ((a4l ⟨z, hz⟩).mp hxS)
        exact ⟨sigma z, (aIK ⟨z, hz⟩).mpr (Prod.ext h0 h1), rfl⟩
      · rcases aau0 with hx | hx
        · exact False.elim (disjoint_left.mp (f6g true) hx hxT)
        · exact False.elim (disjoint_left.mp (f6g false) hx hxT)
    · rintro x ⟨y, hy, rfl⟩
      obtain ⟨u, hu, rfl⟩ := a5l.symm.subset hy
      have hz : ((0, 0), u) ∈ dO.oN ×ˢ Icc (0 : ℝ) (l + 3) :=
        ⟨(dO.bQK _).mpr (by norm_num), hu⟩
      exact ⟨Or.inl ⟨((0, 0), u), hz, rfl⟩,
        (a4l ⟨_, hz⟩).mpr
          ((dO.bBn _ hz.1 1).mpr rfl),
        (n8 _ hz).mpr rfl⟩
  have qPl :
      (fun z : P2 => Q.symm (sigma ((z.1, 0), z.2))) ''
        (Icc (-1 / 4 : ℝ) (1 / 4) ×ˢ Icc (0 : ℝ) (l + 3)) ⊆ T₀ := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' : z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) (l + 3) :=
      ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩
    have hdom : ((z.1, 0), z.2) ∈ dO.oN ×ˢ Icc (0 : ℝ) (l + 3) := by
      simpa only [dO.aVY, Fin.reduceEq, if_false] using
        dO.aXB (1 : Fin 2) hz'
    exact ⟨((z.1, 0), z.2), hdom, rfl⟩
  have aau1 := qPl.trans qPk
  obtain ⟨aau2, cJ4⟩ := abY O aau1 (fun b => mF5 b)
  have b9W := (abY C₀ (qPl.trans subset_union_left) (by
    intro b
    cases b
    · exact subset_union_right.trans subset_union_right
    · exact subset_union_left.trans subset_union_right)).1
  let new : Bool → Set X := fun b => (sS i).map '' k b ∪ Q.symm '' caps b
  let rE := (fun z : P2 => sigma ((z.1, 0), z.2)) ''
    (Icc (-1 / 4 : ℝ) (1 / 4) ×ˢ Icc (0 : ℝ) (l + 3))
  have cwu : region ⊆ Q.target := fun x hx =>
    (hBV (interior_subset (e0P hx))).1
  have aau3 (b : Bool) : caps b ∩ (Q.symm ⁻¹' (⋃ j, S j)) = c b := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := (dtj b).2.2.2.1.subset ⟨⟨x, hx.1, rfl⟩, hx.2⟩
      have hyQ := (dtj b).2.1 ((adJ b).1 hy)
      have heq := Q.symm.injOn hyQ ((dtj b).2.1 hx.1) hxy
      exact heq ▸ hy
    · intro x hx
      exact ⟨(adJ b).1 hx,
        ((dtj b).2.2.2.1.symm.subset ⟨x, hx, rfl⟩).2⟩
  obtain ⟨product, aau4, ad7⟩ := qPm
    (by positivity : (0 : ℝ) < l + 3) sigma aUT
    (by intro x hx y hy; simpa only [and_comm] using bYF ⟨x, hx⟩ ⟨y, hy⟩)
    (M := Q.symm ⁻¹' (⋃ j, S j))
    (fun z hz => (a4l ⟨z, hz⟩).trans
      (dO.bBn z.1 hz.1 1))
    caps adJ aau3 efj ccV
  let iNH := product.trans (Q.symm.homeomorphOfImageSubsetSource cwu rfl)
  obtain ⟨productMap,qPn,qPo⟩ := aau4
  have aau5 : MapsTo productMap
      (_root_.dO.aeD 8 0 ×ˢ Icc (0 : ℝ) 1) Q.target := by
    intro z hz
    rw [←qPo ⟨z,hz⟩]
    exact cwu (product ((Homeomorph.Set.prod _ _) ⟨z,hz⟩)).property
  have mF9 : e5 e (Q.symm ∘ productMap)
      (_root_.dO.aeD 8 0 ×ˢ Icc (0 : ℝ) 1) := by
    have aau6 := qPn
    obtain ⟨J,hJ,hJs,_⟩ := aau6
    rw [←hJs]
    exact f6s e Q (fun x _ => hcover x) hQ J hJ
      (hJs.symm ▸ qPn) (hJs.symm ▸ aau5)
  have mGa
      (z : (_root_.dO.aeD 8 0 ×ˢ Icc (0 : ℝ) 1 : Set P3)) :
      (Q.symm ∘ productMap) z = (iNH ((Homeomorph.Set.prod _ _) z) : X) := by
    exact congrArg Q.symm (qPo z).symm
  have mGb (b : Bool) (z) :
      (iNH z : X) ∈ Q.symm '' caps b ↔ z.2 = if b then 1 else 0 := by
    rw [← ad7 b z]
    change Q.symm (product z) ∈ Q.symm '' caps b ↔ (product z : V3) ∈ caps b
    constructor
    · rintro ⟨x, hx, hxeq⟩
      exact (Q.symm.injOn ((dtj b).2.1 hx) (cwu (product z).property) hxeq) ▸ hx
    · intro hz
      exact ⟨product z, hz, rfl⟩
  have e0Q : IsCompact (Q.symm '' region) :=
    ccV.isCompact.image_of_continuousOn (Q.continuousOn_symm.mono cwu)
  have f6v : Q.symm '' region ⊆ Q.source := by
    rintro _ ⟨x, hx, rfl⟩
    exact Q.map_target (cwu hx)
  have f6w : frontier (Q.symm '' region) =
      Q.symm '' rE ∪ (Q.symm '' caps true ∪ Q.symm '' caps false) := by
    have hh := Q.symm.gRr
      (D := region) (by rwa [ccV.isCompact.isClosed.closure_eq])
    change Q.symm '' frontier region = Q.source ∩ frontier (Q.symm '' region) at hh
    rw [inter_eq_right.mpr (e0Q.isClosed.frontier_subset.trans f6v)] at hh
    rw [← hh, iNF, image_union, image_union]
  let coord : P3 ≃L[ℝ] V3 :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  have qPp := iNI
    e Q (fun x _ => hcover x) hQ coord ccV cwu
  have gRs : (sS i).map ''
      (φ '' (Icc (-1 / 4 : ℝ) (1 / 4) ×ˢ Icc (0 : ℝ) (l + 3))) =
      Q.symm '' rE := by
    rw [image_image, show rE = _ from rfl, image_image]
    apply image_congr
    intro z hz
    exact egi z ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩
  have kdd : (sS i).map '' sphere (0 : V3) 1 = S i := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rw [(sS i).map_eq ⟨x, hx⟩]
      exact ((sS i).parametrization ⟨x, hx⟩).property
    · intro x hx
      obtain ⟨z, hz⟩ := (sS i).parametrization.surjective ⟨x, hx⟩
      exact ⟨z, z.property, ((sS i).map_eq z).trans (congrArg Subtype.val hz)⟩
  have qPq :
      ((sS i).map '' k true ∪ (sS i).map '' k false) ∪ Q.symm '' rE = S i := by
    calc
      _ = (sS i).map '' ((k true ∪ k false) ∪
          φ '' (Icc (-1 / 4 : ℝ) (1 / 4) ×ˢ Icc (0 : ℝ) (l + 3))) := by
        rw [image_union, image_union, gRs]
      _ = (sS i).map '' sphere (0 : V3) 1 := congrArg (image (sS i).map) oL
      _ = S i := kdd
  have aau7 : (Q.symm '' region) ∩ S i = Q.symm '' rE := by
    apply Subset.antisymm
    · intro x hx
      exact kdi.subset ⟨hx.1,(subset_iUnion S i) hx.2⟩
    · intro x hx
      exact ⟨(kdi.symm.subset hx).1,qPq.subset (Or.inr hx)⟩
  have qPr : (Q.symm '' rE) ∩ (g '' convexHull ℝ (s : Set E)) =
      Q.symm '' L.boundary ℝ := by
    simpa only [rE, image_image, Function.comp_def] using aauW
  have aau8 : IsClosed (g '' convexHull ℝ (s : Set E)) :=
    ((s.finite_toSet.isCompact_convexHull ℝ).image_of_continuousOn
      (hgc.mono (K.convexHull_subset_space hs))).isClosed
  have aau9 (b : Bool) :
      ((sS i).map '' k b) ∩ (Q.symm '' rE) = (sS i).map '' q b := by
    rw [← gRs, ← image_inter_on (s := k b)
      (t := φ '' (Icc (-1 / 4 : ℝ) (1 / 4) ×ˢ Icc (0 : ℝ) (l + 3)))
      (fun x hx y hy hxy => hsi
        (by
          obtain ⟨z, hz, rfl⟩ := hx
          exact hφS ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩)
        ((hk b).2.1 hy) hxy), (hk b).2.2.2.2.1]
  have mGc (b : Bool) :
      (Q.symm '' caps b) ∩ (⋃ j, S j) = (sS i).map '' q b :=
    (dtj b).2.2.2.1.trans (apy b).symm
  have aava (b : Bool) :
      (Q.symm '' caps b) ∩ ((sS i).map '' k b) = (sS i).map '' q b := by
    apply Subset.antisymm
    · rintro x ⟨hxc, y, hy, rfl⟩
      have hyS : (sS i).map y ∈ S i :=
        kdd.subset ⟨y, (hk b).2.1 hy, rfl⟩
      exact (mGc b).subset ⟨hxc, (subset_iUnion S i) hyS⟩
    · intro x hx
      exact ⟨((mGc b).symm.subset hx).1, image_mono (hk b).1.1 hx⟩
  refine ⟨C, n, L, i, O, new, hLi, hL, hLC, cLL, hO, hOQ, hrO, hOZ,
    gRb, gRc, ⟨t⟩, aauT, aauU, ?_, aau2, ?_, aauX,
    ⟨C₀, hC₀, hC₀O, b9W, aauZ⟩, ?_⟩
  · intro b
    apply disjoint_left.mpr
    intro x hx hxZ
    have cRE : x ∈ new true ∪ new false := by
      cases b
      · exact Or.inr hx
      · exact Or.inl hx
    have hxi : x ∈ S i := ((cJ4 Z hOZ.symm).subset ⟨cRE, hxZ⟩).1
    exact disjoint_left.mp hSZ ((subset_iUnion S i) hxi) hxZ
  · intro a ha hac hane
    exact cJ4 _ (gRb a ha hac hane).symm
  · refine ⟨k, q, (fun b => Q.symm '' caps b), Q.symm '' rE,
      Q.symm '' region, ?_, hkdis, qPq, ?_,
      gRq.trans hUO, f6w, kdi, aauR, ?_⟩
    · intro b
      exact ⟨(hk b).1, (hk b).2.1, rfl, aau9 b, (hk b).2.2.2.2.2.2⟩
    · simpa only [image_union] using qPp
    · refine ⟨caps, c, (fun b => ⟨adJ b, (dtj b).2.1, rfl,
        apy b, mGc b, aava b⟩), f6e,
        iNH, mGb, Q.symm ∘ productMap, mF9,
        mGa, ?_, f6g, qPr, ?_⟩
      · intro t ht0 ht1
        exact qLW (fun b => Q.symm '' caps b)
          (_root_.dO.brN (by norm_num))
          iNH (Q.symm ∘ productMap) mF9 mGa
          mGb f6w kdi ht0 ht1
      · exact qLV (fun b => Q.symm '' caps b)
          (_root_.dO.brN (by norm_num))
          iNH (Q.symm ∘ productMap) mF9 mGa
          mGb f6w aau7 aau8 f6g qPr
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aaQ6
    {E ι : Type*} [Qe E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S Q : Set E}
    (hS : c8 V3 S Q) (D q : ι → Set E)
    (hD : ∀ i, c8 (ℝ × ℝ) (D i) (q i))
    (hsub : ∀ i, D i ⊆ S) (lW : ∀ i, D i ∩ Q = q i)
    (hdis : Pairwise fun i j => Disjoint (D i) (D j)) (s : Finset ι) :
    ∃ κ : Type, Finite κ ∧ ∃ B R : κ → Set E,
      Nat.card κ = s.card + 1 ∧
      (∀ k, c8 V3 (B k) (R k)) ∧
      (∀ k, R k = B k ∩ (Q ∪ ⋃ i ∈ s, D i)) ∧
      (⋃ k, B k) = S ∧
      Pairwise (fun k l => B k ∩ B l ⊆ ⋃ i ∈ s, D i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Unit,inferInstance,fun _ => S,fun _ => Q,by simp,fun _ => hS,?_,?_,?_⟩
    · intro _
      simp only [Finset.notMem_empty,iUnion_of_empty,iUnion_empty,union_empty]
      exact (inter_eq_right.mpr hS.1).symm
    · exact iUnion_const S
    · intro k l hkl
      exact (hkl (Subsingleton.elim _ _)).elim
  | @insert i s his ih =>
    obtain ⟨κ,hκ,B,R,hcard,hB,hR,hcover,hinter⟩ := ih
    let : Finite κ := hκ
    have hWT : Disjoint (D i) (⋃ j ∈ s, D j) := by
      apply disjoint_left.mpr
      intro x hxi hx
      obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp hx
      have hij : i ≠ j := fun he => his (he.symm ▸ hj)
      exact disjoint_left.mp (hdis hij) hxi hxj
    obtain ⟨κ',hκ',B',R',hcard',hB',hR',asK,bSM⟩ :=
      aaQ5 B R hB hR hcover hinter
        (hD i) (hsub i) (lW i) hWT
    have ahw : (⋃ j ∈ insert i s, D j) = (⋃ j ∈ s, D j) ∪ D i := by
      simp only [Finset.mem_insert,iUnion_iUnion_eq_or_left]
      exact union_comm _ _
    refine ⟨κ',hκ',B',R',?_,hB',?_,asK,?_⟩
    · rw [hcard',hcard,Finset.card_insert_of_notMem his]
    · intro k
      simpa only [ahw] using hR' k
    · simpa only [ahw] using bSM
theorem aaQ7
    {E ι : Type*} [Qe E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Finite ι] {S Q : Set E}
    (hS : c8 V3 S Q) (D q : ι → Set E)
    (hD : ∀ i, c8 (ℝ × ℝ) (D i) (q i))
    (hsub : ∀ i, D i ⊆ S) (lW : ∀ i, D i ∩ Q = q i)
    (hdis : Pairwise fun i j => Disjoint (D i) (D j)) :
    ∃ κ : Type, Finite κ ∧ ∃ B R : κ → Set E,
      Nat.card κ = Nat.card ι + 1 ∧
      (∀ k, c8 V3 (B k) (R k)) ∧
      (∀ k, R k = B k ∩ (Q ∪ ⋃ i, D i)) ∧
      (⋃ k, B k) = S ∧
      Pairwise (fun k l => B k ∩ B l ⊆ ⋃ i, D i) := by
  classical
  let := Fintype.ofFinite ι
  simpa only [Finset.mem_univ,iUnion_true,Finset.card_univ,Nat.card_eq_fintype_card] using
    aaQ6 hS D q hD hsub lW hdis Finset.univ
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.aeQ
structure axw
    {E X : Type*} [Qe E] [NormedSpace ℝ E] [DecidableEq E]
    (K : SimplicialComplex ℝ E) (g : E → X) (S : Set X) (s : Finset E) where
  Arc : Type
  qXC : Finite Arc
  arc : Arc → Set E
  rim : Arc → Set E
  iPU : ∀ i, c8 ℝ (arc i) (rim i)
  mMH : Pairwise fun i j => Disjoint (arc i) (arc j)
  dXU : (⋃ i, arc i) ⊆ convexHull ℝ (s : Set E)
  cLS : g '' (⋃ i, arc i) = S ∩ (g '' convexHull ℝ (s : Set E))
  qXD : ∀ i, rim i = arc i ∩ intrinsicFrontier ℝ (convexHull ℝ (s : Set E))
  qXE : ∀ i a, a ⊆ s → a.card = 2 → ¬ rim i ⊆ convexHull ℝ (a : Set E)
  aP7 : Type
  qXF : Finite aP7
  carrier : aP7 → Set E
  cap : aP7 → Bool → Arc
  edge : aP7 → Bool → ℝ →ᴬ[ℝ] E
  lo : aP7 → Bool → ℝ
  hi : aP7 → Bool → ℝ
  exceptional : Set (ConnectedComponents (convexHull ℝ (s : Set E) \ ⋃ i, arc i : Set E))
  mMI : Function.Injective carrier
  qQO : exceptional.Finite
  qQP : exceptional.ncard ≤ 4
  iPV : ∀ x : (convexHull ℝ (s : Set E) \ ⋃ i, arc i : Set E),
    ConnectedComponents.mk x ∉ exceptional ↔ ∃! k, (x : E) ∈ carrier k \ ⋃ i, arc i
  qXG : ∀ k, cap k false ≠ cap k true
  e1Q : ∀ k, c8 (ℝ × ℝ) (carrier k)
    ((arc (cap k false) ∪ arc (cap k true)) ∪
      ((edge k false '' Icc (lo k false) (hi k false)) ∪
        (edge k true '' Icc (lo k true) (hi k true))))
  gS3 : ∀ k, carrier k ∩ intrinsicFrontier ℝ (convexHull ℝ (s : Set E)) =
    (edge k false '' Icc (lo k false) (hi k false)) ∪
      (edge k true '' Icc (lo k true) (hi k true))
  gS4 : ∀ k, carrier k ∩ (⋃ i, arc i) = arc (cap k false) ∪ arc (cap k true)
  eCt : ∀ k, ∀ x ∈ carrier k \ ⋃ i, arc i,
    x ∈ convexHull ℝ (s : Set E) \ ⋃ i, arc i ∧
    closure (connectedComponentIn (convexHull ℝ (s : Set E) \ ⋃ i, arc i) x) = carrier k
  cc3 : ∀ k side, Function.Injective (edge k side) ∧
    ({edge k side 0,edge k side 1} : Finset E) ∈ K.faces ∧
    ({edge k side 0,edge k side 1} : Finset E) ⊆ s ∧
    ({edge k side 0,edge k side 1} : Finset E).card = 2 ∧
    lo k side ∈ Ioo (0 : ℝ) 1 ∧ hi k side ∈ Ioo (0 : ℝ) 1 ∧ lo k side < hi k side ∧
    Disjoint (edge k side '' Ioo (lo k side) (hi k side)) (⋃ i, arc i) ∧
    edge k side (lo k side) ∈ ⋃ i, arc i ∧ edge k side (hi k side) ∈ ⋃ i, arc i
  rectangle : ∀ k, ∃ G : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) ≃ₜ carrier k,
    G.f8 ∧
    (∀ x, (G x : E) ∈ arc (cap k false) ↔ (x : ℝ × ℝ).2 = 0) ∧
    (∀ x, (G x : E) ∈ arc (cap k true) ↔ (x : ℝ × ℝ).2 = 1) ∧
    (∀ x, (G x : E) ∈ edge k false '' Icc (lo k false) (hi k false) ↔ (x : ℝ × ℝ).1 = 0) ∧
    (∀ x, (G x : E) ∈ edge k true '' Icc (lo k true) (hi k true) ↔ (x : ℝ × ℝ).1 = 1)
attribute [instance] axw.qXC axw.qXF
theorem aaTx
    {E X : Type*} [Qe E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Qc X]
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space)
    {s : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (Q : Qb X (Fin 3 → ℝ)) (A : E →ᴬ[ℝ] (Fin 3 → ℝ))
    (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    {S : Set X} (kO : Disjoint S (g '' K.vertices))
    (arx : a4S Q S g s A) :
    Nonempty (axw K g S s) := by
  classical
  obtain ⟨γ,hγ,d,r,hdis,aar,hsub,awT⟩ :=
    arx.qWx K g hgi hs Q A hmap hA
  let : Finite γ := hγ
  have agu (i : γ) : Disjoint (d i) (s : Set E) := by
    refine disjoint_left.mpr ?_
    intro x hxd hxs
    have hxS := (aar.subset (mem_image_of_mem g (mem_iUnion.mpr ⟨i,hxd⟩))).1
    exact disjoint_left.mp kO hxS (mem_image_of_mem g (K.ala hs hxs))
  obtain ⟨κ,hκ,M,caps,edge,lo,hi,exceptional,hMi,mMF,mMG,ae0,z4⟩ :=
    aaTr K hs hs3 d r (fun i => (awT i).1)
      (fun i _ hx => hsub (mem_iUnion.mpr ⟨i,hx⟩)) (fun i => (awT i).2.1)
      hdis agu (fun i => (awT i).2.2)
  exact ⟨{
    Arc := γ, qXC := hγ, arc := d, rim := r,
    iPU := fun i => (awT i).1, mMH := hdis, dXU := hsub,
    cLS := aar, qXD := fun i => (awT i).2.1,
    qXE := fun i => (awT i).2.2,
    aP7 := κ, qXF := hκ, carrier := M, cap := caps, edge := edge,
    lo := lo, hi := hi, exceptional := exceptional, mMI := hMi,
    qQO := mMF, qQP := mMG, iPV := ae0,
    qXG := fun k => (z4 k).1,
    e1Q := fun k => (z4 k).2.1,
    gS3 := fun k => (z4 k).2.2.1,
    gS4 := fun k => (z4 k).2.2.2.1,
    eCt := fun k => (z4 k).2.2.2.2.1,
    cc3 := fun k => (z4 k).2.2.2.2.2.1,
    rectangle := fun k => (z4 k).2.2.2.2.2.2 }⟩
end PoincareMT.aY.aeQ
end
attribute [-instance] PoincareMT.aY.aeQ.axw.qXC PoincareMT.aY.aeQ.axw.qXF
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
universe u
open Set Geometry
namespace PoincareMT.aY.aeQ
def eCu {E κ : Type*} (B : κ → Set E) (D : Set E) : Prop :=
  ∃ a b, a ≠ b ∧ D ⊆ B a ∧ D ⊆ B b ∧
    ∀ k, k ≠ a → k ≠ b → Disjoint D (B k)
theorem aaUb
    {E : Type*} [Qc E] {B W D : Set E} (C : Bool → Set E)
    (hclosed : ∀ b, IsClosed (C b)) (hunion : C false ∪ C true = B)
    (hinter : C false ∩ C true = W)
    (hD : IsConnected D) (hDB : D ⊆ B) (hDW : Disjoint D W) :
    ∃ b, D ⊆ C b ∧ ∀ c, c ≠ b → Disjoint D (C c) := by
  have hcover : (⋃ b, C b) = B := by
    rw [← hunion]
    ext x
    constructor
    · intro hx
      obtain ⟨b, hb⟩ := mem_iUnion.mp hx
      cases b
      · exact Or.inl hb
      · exact Or.inr hb
    · rintro (hx | hx)
      · exact mem_iUnion.mpr ⟨false, hx⟩
      · exact mem_iUnion.mpr ⟨true, hx⟩
  have hpair : Pairwise fun b c => C b ∩ C c ⊆ W := by
    intro b c hbc
    cases b <;> cases c
    · exact (hbc rfl).elim
    · exact hinter.subset
    · exact fun _ hx => hinter.subset ⟨hx.2, hx.1⟩
    · exact (hbc rfl).elim
  obtain ⟨b, hb, _⟩ := fuf C hclosed hcover
    hpair hD hDB hDW
  refine ⟨b, hb, fun c hcb => disjoint_left.mpr ?_⟩
  intro x hxD hxc
  exact disjoint_left.mp hDW hxD (hpair hcb ⟨hxc, hb hxD⟩)
private theorem qXW
    {E κ : Type*} [Qc E] {B : κ → Set E} {D W : Set E}
    (k l : κ) (hkl : k ≠ l) (C : Bool → Set E)
    (hclosed : ∀ b, IsClosed (C b)) (hunion : C false ∪ C true = B k)
    (hinter : C false ∩ C true = W)
    (hD : IsConnected D) (hk : D ⊆ B k) (hl : D ⊆ B l)
    (abZ : ∀ j, j ≠ k → j ≠ l → Disjoint D (B j))
    (hDW : Disjoint D W) :
    eCu (Sum.elim (fun j : {j : κ // j ≠ k} => B j) C) D := by
  obtain ⟨b, hb, aso⟩ := aaUb C hclosed hunion hinter hD hk hDW
  refine ⟨Sum.inr b, Sum.inl ⟨l, hkl.symm⟩, Sum.inr_ne_inl, hb, hl, ?_⟩
  intro j hjb hjl
  cases j with
  | inl j =>
    exact abZ j j.property (fun he => hjl (congrArg Sum.inl (Subtype.ext he)))
  | inr c => exact aso c (fun he => hjb (congrArg Sum.inr he))
theorem eCu.refine
    {E κ : Type*} [Qc E] {B : κ → Set E} {D W : Set E}
    (cwI : eCu B D) (k : κ) (C : Bool → Set E)
    (hclosed : ∀ b, IsClosed (C b)) (hunion : C false ∪ C true = B k)
    (hinter : C false ∩ C true = W)
    (hD : IsConnected D) (hDW : Disjoint D W) :
    eCu (Sum.elim (fun j : {j : κ // j ≠ k} => B j) C) D := by
  classical
  obtain ⟨a, b, hab, ha, hb, abZ⟩ := cwI
  by_cases hka : k = a
  · subst a
    exact qXW k b hab C hclosed hunion hinter hD ha hb abZ hDW
  by_cases hkb : k = b
  · subst b
    exact qXW k a hab.symm C hclosed hunion hinter hD hb ha
      (fun j hjk hja => abZ j hja hjk) hDW
  have hCB (c : Bool) : C c ⊆ B k := by
    intro x hx
    apply hunion.subset
    cases c
    · exact Or.inl hx
    · exact Or.inr hx
  refine ⟨Sum.inl ⟨a, Ne.symm hka⟩, Sum.inl ⟨b, Ne.symm hkb⟩, ?_, ha, hb, ?_⟩
  · intro he
    exact hab (congrArg Subtype.val (Sum.inl.inj he))
  · intro j hja hjb
    cases j with
    | inl j =>
      exact abZ j (fun he => hja (congrArg Sum.inl (Subtype.ext he)))
        (fun he => hjb (congrArg Sum.inl (Subtype.ext he)))
    | inr c => exact (abZ k hka hkb).mono_right (hCB c)
theorem aaT8
    {E κ : Type*} {B : κ → Set E} {W : Set E} (k : κ) (C : Bool → Set E)
    (hinter : C false ∩ C true = W)
    (abZ : ∀ j, j ≠ k → Disjoint W (B j)) :
    eCu (Sum.elim (fun j : {j : κ // j ≠ k} => B j) C) W := by
  refine ⟨Sum.inr false, Sum.inr true, by simp,
    hinter.symm.subset.trans inter_subset_left,
    hinter.symm.subset.trans inter_subset_right, ?_⟩
  intro j hjf hjt
  cases j with
  | inl j => exact abZ j j.property
  | inr b => cases b <;> contradiction
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aaQY
    {E κ γ δ : Type*} [Qe E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Finite κ] [Finite γ] [Finite δ]
    {S Q T : Set E} (B R : κ → Set E)
    (hB : ∀ b, c8 V3 (B b) (R b))
    (hR : ∀ b, R b = B b ∩ (Q ∪ T)) (hcover : (⋃ b, B b) = S)
    (hinter : Pairwise fun b c => B b ∩ B c ⊆ T)
    (C : γ → SimplicialComplex ℝ E) (hC : ∀ c, (C c).faces.Finite)
    (hconn : ∀ c, IsConnected (C c).space) (hCS : ∀ c, (C c).space ⊆ S)
    (hdis : Pairwise fun c d => Disjoint (C c).space (C d).space)
    (j8 : ∀ c, Disjoint (C c).space T)
    (n : δ → ℕ) (P : ∀ j, Polygon E (n j + 3))
    (hP : ∀ j, (P j).vH) (hi : ∀ j, Function.Injective (P j))
    (aLv : Pairwise fun i j => Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ))
    (oL : (⋃ j, (P j).boundary ℝ) = Q ∩ ⋃ c, (C c).space)
    (hne : (Q ∩ ⋃ c, (C c).space).Nonempty) :
    ∃ j d, c8 (ℝ × ℝ) d ((P j).boundary ℝ) ∧
      d ⊆ S ∧ d ∩ Q = (P j).boundary ℝ ∧
      d ∩ (T ∪ ⋃ c, (C c).space) = (P j).boundary ℝ := by
  classical
  choose owner ayR afyO using fun c =>
    fuf B (fun b => (hB b).isCompact.isClosed)
      hcover hinter (hconn c) (hCS c) (j8 c)
  have hout (c : γ) (b : κ) (hne : owner c ≠ b) : Disjoint (C c).space (B b) := by
    apply disjoint_left.mpr
    intro x hxc hxb
    exact disjoint_left.mp (j8 c) hxc (hinter hne ⟨ayR c hxc,hxb⟩)
  have bUU (j : δ) : IsConnected ((P j).boundary ℝ) := by
    obtain ⟨H⟩ := (P j).blL (hP j) (hi j)
    exact isConnected_iff_connectedSpace.mpr (H.connectedSpace_iff.mpr inferInstance)
  have kfW (j : δ) : (P j).boundary ℝ ⊆ Q ∩ ⋃ c, (C c).space :=
    (subset_iUnion _ j).trans oL.subset
  choose piece aqP afyP using fun j =>
    (bUU j).cDW (fun c => (C c).space)
      (fun c => ((C c).adC (hC c)).isClosed) hdis
      ((kfW j).trans inter_subset_right)
  obtain ⟨x,hxQ,hxC⟩ := hne
  obtain ⟨c,hxc⟩ := mem_iUnion.mp hxC
  let b := owner c
  let I := {d : γ // owner d = b}
  let J := {j : δ // owner (piece j) = b}
  obtain ⟨M,hM,hMs,_⟩ := SimplicialComplex.bcW
    (fun d : I => C d) (fun d => hC d)
  have hMB : M.space ⊆ B b := by
    rw [hMs]
    rintro y hy
    obtain ⟨d,hd⟩ := mem_iUnion.mp hy
    exact d.property ▸ ayR d hd
  have aaQZ : Disjoint M.space T := by
    rw [hMs]
    exact disjoint_iUnion_left.mpr (fun d => j8 d)
  have hMJ : R b ∩ M.space = ⋃ j : J, (P j).boundary ℝ := by
    apply Subset.antisymm
    · rintro y ⟨hyR,hyM⟩
      have hyQ : y ∈ Q := by
        rcases ((hR b).subset hyR).2 with h | h
        · exact h
        · exact (disjoint_left.mp aaQZ hyM h).elim
      obtain ⟨d,hyd⟩ := mem_iUnion.mp (hMs.subset hyM)
      obtain ⟨j,hyj⟩ := mem_iUnion.mp (oL.symm.subset
        ⟨hyQ,mem_iUnion.mpr ⟨d,hyd⟩⟩)
      have hpd : piece j = d := by
        by_contra hne
        exact disjoint_left.mp (hdis hne) (aqP j hyj) hyd
      exact mem_iUnion.mpr ⟨⟨j,hpd ▸ d.property⟩,hyj⟩
    · intro y hy
      obtain ⟨j,hyj⟩ := mem_iUnion.mp hy
      have hyC := aqP j hyj
      have hyM : y ∈ M.space := hMs.symm.subset
        (mem_iUnion.mpr ⟨⟨piece j,j.property⟩,hyC⟩)
      exact ⟨(hR b).symm.subset ⟨hMB hyM,Or.inl ((kfW j hyj).1)⟩,hyM⟩
  have hxM : x ∈ M.space := hMs.symm.subset (mem_iUnion.mpr ⟨⟨c,rfl⟩,hxc⟩)
  have hxR : x ∈ R b := (hR b).symm.subset ⟨ayR c hxc,Or.inl hxQ⟩
  have bWx : Nonempty J := by
    obtain ⟨j,_⟩ := mem_iUnion.mp (hMJ.subset ⟨hxR,hxM⟩)
    exact ⟨j⟩
  let : Nonempty J := bWx
  obtain ⟨j,d,hd,hdB,hdR,hdM⟩ := aaQ0 (hB b) M hM hMB
    (fun j : J => n j) (fun j : J => P j) (fun j => hP j) (fun j => hi j)
    (fun j => (subset_iUnion _ j).trans (hMJ.symm.subset.trans inter_subset_left))
    (fun i j hij => aLv (fun heq => hij (Subtype.ext heq))) hMJ
  have hrQ : (P j).boundary ℝ ⊆ Q := (kfW j).trans inter_subset_left
  have hdQ : d ∩ Q = (P j).boundary ℝ := by
    apply Subset.antisymm
    · rintro y ⟨hyd,hyQ⟩
      exact hdR.subset ⟨hyd,(hR b).symm.subset ⟨hdB hyd,Or.inl hyQ⟩⟩
    · intro y hy
      exact ⟨hd.1 hy,hrQ hy⟩
  refine ⟨j,d,hd,hdB.trans ((subset_iUnion _ b).trans hcover.subset),hdQ,?_⟩
  apply Subset.antisymm
  · rintro y ⟨hyd,hyT | hyC⟩
    · exact hdR.subset ⟨hyd,(hR b).symm.subset ⟨hdB hyd,Or.inr hyT⟩⟩
    · obtain ⟨a,hya⟩ := mem_iUnion.mp hyC
      have ha : owner a = b := by
        by_contra hn
        exact disjoint_left.mp (hout a b hn) hya (hdB hyd)
      exact hdM.subset ⟨hyd,hMs.symm.subset (mem_iUnion.mpr ⟨⟨a,ha⟩,hya⟩)⟩
  · intro y hy
    exact ⟨hd.1 hy,Or.inr ((kfW j hy).2)⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
theorem acyr
    {X ι : Type*} [Qc X] [T2Space X]
    (e : ι → Qb X V3)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (period : Circle ≃ₜ Q) {R : Set X} (he : j3 e R)
    (f₀ : P2 → X) (hf : e5 e f₀ Ann)
    (hin : MapsTo f₀ Ann R)
    (kZ : ∀ x ∈ Ann, f₀ x ∈ frontier R ↔ depth 8 x = -1 ∨ depth 8 x = 1)
    (rim : C(Q, R)) (anv : ¬ rim.Nullhomotopic)
    (lW : ∀ u : Q, f₀ (ab3 false (period.symm u)) = (rim u : X))
    (M : Annuli.asJ f₀ Ann)
    (hinterior : MapsTo f₀ (aac f₀ Ann) (interior R))
    (mD : ∀ x ∈ Ann, ∀ y ∈ Ann, x ≠ y → f₀ x = f₀ y →
      Nonempty (Annuli.arZ e f₀ Ann R x y))
    (hpos : 0 < Nat.card (ConnectedComponents (aac f₀ Ann))) :
    ∃ (g : P2 → X) (q : Bool → Circle ≃ₜ Circle),
      e5 e g Ann ∧ MapsTo g Ann R ∧
      (∀ x ∈ Ann, g x ∈ frontier R ↔ depth 8 x = -1 ∨ depth 8 x = 1) ∧
      (∀ b z, g (ab3 b z) = f₀ (ab3 b (q b z))) ∧
      MapsTo g (aac g Ann) (interior R) ∧
      (∀ x ∈ Ann, ∀ y ∈ Ann, x ≠ y → g x = g y →
        Nonempty (Annuli.arZ e g Ann R x y)) ∧
      Nonempty (Annuli.asJ g Ann) ∧
      Nat.card (ConnectedComponents (aac g Ann)) <
        Nat.card (ConnectedComponents (aac f₀ Ann)) := by
  classical
  obtain ⟨J, hJ, hJS⟩ := Annuli.duB
  have cW : ∀ x ∈ Ann, f₀ x ∈ frontier R ↔ x ∈ frontier Ann := by
    intro x hx
    rw [kZ x hx, Annuli.bzm]
  have biL := Annuli.q7x kZ hinterior
  obtain ⟨i⟩ := M.q5m hpos
  by_cases hself : M.mate i = i
  · have bd8 := Annuli.asJ.q6A
      (e := e) (f := f₀) (R := R) J hJ
    rw [hJS] at bd8
    obtain ⟨g, hg, aEK, hgb, blU, f9V, _, dho, _, hgM, eiq⟩ :=
      bd8 M hf he hin cW biL mD i hself
    refine ⟨g, fun _ ↦ Homeomorph.refl _, hg, aEK, ?_, ?_,
      Annuli.eDk aEK blU f9V, dho, hgM, eiq⟩
    · intro x hx
      rw [blU x hx, Annuli.bzm]
    · intro b z
      exact hgb (Annuli.iUo b z)
  obtain ⟨D⟩ := M.q6h J hJ hJS hf he mD hinterior cW i hself
    (L := 1) (d := 1 / 8) (by norm_num) (by norm_num)
  obtain ⟨B, τ, idx, hτ, hτR, abD, hvalue, hpre, agG, htrace⟩ := D.q7y
  have hA : ∀ k, D.source k ⊆ {p : P2 | -1 < depth 8 p ∧ depth 8 p < 1} := by
    intro k x hx
    have hh := D.dhe k hx
    rwa [dYt (by norm_num : 2 * (1 : ℝ) < 8)] at hh
  rcases acyt e lV period D.depth_pos D.a7g
      D.source B hA D.disjoint f₀ hf hin rim anv lW τ hτ
      (fun _ hx ↦ interior_subset (hτR ⟨_, hx, rfl⟩)) abD hvalue with
      ate | ⟨j, aZe, aF5⟩
  · have bd8 := Annuli.q5u e lV
      J hJ (b := 1 / 16) B
    rw [hJS] at bd8
    have mWT : ∀ k, closure (B k).outer.inside ⊆ interior Ann := by
      intro k x hx
      rw [dYt (by norm_num : 2 * (1 : ℝ) < 8)]
      exact ate k hx
    obtain ⟨g, hg, aEK, hgb, blU, f9V, _, dho, _, hgM, eiq⟩ :=
      bd8 mWT D.disjoint D.depth_pos D.a7g
        (by norm_num) (by norm_num) f₀ hf R hin cW biL mD
        τ hτ hτR abD hvalue hpre M (idx 0) (idx 1)
        (agG 0) (agG 1) (htrace 0) (htrace 1)
    refine ⟨g, fun _ ↦ Homeomorph.refl _, hg, aEK, ?_, ?_,
      Annuli.eDk aEK blU f9V, dho, hgM, eiq⟩
    · intro x hx
      rw [blU x hx, Annuli.bzm]
    · intro b z
      exact hgb (Annuli.iUo b z)
  · have cyK : ∀ x ∈ Ann, f₀ x ∈ τ '' aeU 1 (1 / 8) ↔
        x ∈ D.source j ∪ D.source j.rev := by
      intro x hx
      have hh : x ∈ Ann ∩ f₀ ⁻¹' (τ '' aeU 1 (1 / 8)) ↔
          x ∈ D.source 0 ∪ D.source 1 := Set.ext_iff.mp hpre x
      simp only [mem_inter_iff, mem_preimage, hx, true_and] at hh
      fin_cases j
      · exact hh
      · change f₀ x ∈ τ '' aeU 1 (1 / 8) ↔ x ∈ D.source 1 ∪ D.source 0
        rw [union_comm]
        exact hh
    obtain ⟨g, q, hg, aEK, blU, c5A, _, _, f9T, dho, _, hgM, eiq⟩ :=
      acyw e lV f₀ hf hin
        kZ M hinterior mD D.depth_pos D.a7g
        D.source B j hA aZe aF5 idx agG htrace τ hτ
        (fun _ hx ↦ hτR ⟨_, hx, rfl⟩) abD hvalue cyK
    exact ⟨g, q, hg, aEK, blU, c5A, f9T, dho, hgM, eiq⟩
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli
open aef cpf
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
theorem acwN
    {X ι : Type*} [Qc X] [T2Space X]
    {e : ι → Qb X V3} {R O : Set X}
    (hR : Qd R) (he : j3 e R) (hO : IsOpen O)
    {c₀ c₁ : P2 → P2}
    (hc₀ : fF c₀ source) (hi₀ : InjOn c₀ source)
    (hc₁ : fF c₁ source) (hi₁ : InjOn c₁ source)
    {D U Q N U' B V D₁ E₁ S₀ S₁ : Set P2}
    (hD : c8 P2 D (U ∪ c₀ '' arm 0))
    (hB : c8 P2 B (V ∪ c₁ '' arm 1))
    (hU : c8 ℝ U {c₀ (0, 0), c₀ (1, 0)})
    (hV : c8 ℝ V {c₁ (0, 1), c₁ (1, 1)})
    (hUW : U ∩ (c₀ '' arm 0) = {c₀ (0, 0), c₀ (1, 0)})
    (hVZ : V ∩ (c₁ '' arm 1) = {c₁ (0, 1), c₁ (1, 1)})
    (kS : D ∩ (c₀ '' aow false) = c₀ '' arm 0)
    (o9 : D ∩ Q = U) (ft0 : N ∩ Q = U')
    (hcQ : ∀ p ∈ source, c₀ p ∈ Q ↔ p.1 = 0 ∨ p.1 = 1)
    (hN : N = D ∪ c₀ '' aow false)
    (bJy : c8 P2 N (U' ∪ c₀ '' arm (-1)))
    (hU' : c8 ℝ U' {c₀ (0, -1), c₀ (1, -1)})
    (gSA : U' ∩ (c₀ '' arm (-1)) = {c₀ (0, -1), c₀ (1, -1)})
    (hS₀ : Qd S₀) (hS₁ : Qd S₁) (hE₁ : Qd E₁)
    (dIj : N ⊆ S₀) (dIk : B ⊆ S₁) (cL1 : MapsTo c₁ source S₁)
    (hsource : S₁ ⊆ E₁ ∪ D₁) (hED : E₁ ∩ D₁ = c₁ '' arm 0)
    (aIF : B ∩ (c₁ '' aow true) = c₁ '' arm 1)
    (ft2 : (c₁ '' aow true) ∪ B = D₁)
    {f₀ f₁ : P2 → X}
    (hf₀ : e5 e f₀ S₀) (hf₁ : e5 e f₁ S₁)
    (mKw : InjOn f₀ S₀) (eCk : InjOn f₁ S₁)
    (b3l : MapsTo f₀ S₀ R) (b7M : MapsTo f₁ S₁ R)
    (e1x : MapsTo f₀ N O) (e1y : MapsTo f₁ B O)
    (mKx : ∀ x ∈ N, f₀ x ∈ frontier R ↔ x ∈ U')
    (mKy : ∀ x ∈ B, f₁ x ∈ frontier R ↔ x ∈ V)
    {τ : C3 → X} (hτ : e5 e τ iG) (hτi : InjOn τ iG)
    (hτR : MapsTo τ iG R) (hτO : MapsTo τ iG O)
    (a4U : ∀ z ∈ iG, τ z ∈ frontier R ↔ z.2 = 0 ∨ z.2 = 1)
    (hA : ∀ z ∈ iG, τ z ∈ f₁ '' S₁ ↔ z.1.2 = z.1.1)
    (hT : ∀ z ∈ iG, τ z ∈ f₀ '' S₀ ↔ z.1.2 = -z.1.1)
    (hBT : Disjoint (f₁ '' B) (f₀ '' S₀))
    (f7k : ∀ t : I, f₀ (c₀ ((t : ℝ), -1)) = τ ((-1, 1), (t : ℝ)))
    (dYc : ∀ p ∈ source, f₁ (c₁ p) = τ ((p.2, p.2), p.1)) :
    ∃ k : P2 → X, e5 e k N ∧ InjOn k N ∧
      MapsTo k N R ∧ MapsTo k N O ∧ EqOn k f₀ (c₀ '' arm (-1)) ∧
      Disjoint (k '' N) (f₁ '' S₁) ∧
      (∀ x ∈ N, k x ∈ f₀ '' S₀ ↔ x ∈ c₀ '' arm (-1)) ∧
      ∀ x ∈ N, k x ∈ frontier R ↔ x ∈ U' := by
  have iO7 (t : I) : f₁ (c₁ ((t : ℝ), 1)) = τ ((1, 1), (t : ℝ)) :=
    dYc _ ⟨t.property, by norm_num⟩
  have mKz : e5 e f₁ B := by
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hB
    rw [← hKs]
    exact hf₁.restrict_finite K hK (hKs.subset.trans dIk)
  have mKA : e5 e f₀ N := by
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := bJy
    rw [← hKs]
    exact hf₀.restrict_finite K hK (hKs.subset.trans dIj)
  obtain ⟨v, hv, hvi, aas, bFC, coU, himage, hvR, dIl⟩ :=
    qUf he.compatible hc₀ hi₀ hc₁ hi₁ hD hB hU hV hUW hVZ
      kS o9 hcQ f₀ f₁ mKz (eCk.mono dIk) hτ hτi (image_mono dIk)
      hBT hA hT (fun x hx ↦ b7M (dIk hx)) hτR mKy a4U f7k iO7
  rw [← hN] at hv hvi bFC coU himage hvR dIl
  have hW : c8 ℝ (c₀ '' arm (-1)) {c₀ (0, -1), c₀ (1, -1)} := by
    have hh := (cVw (-1)).1.aqT hc₀
      (b7L false) hi₀
    simpa only [image_pair] using hh
  have rP : c₀ (0, -1) ≠ c₀ (1, -1) := by
    intro h
    have h01 : (0 : ℝ) = 1 := congrArg Prod.fst
      (hi₀ (by norm_num [source]) (by norm_num [source]) h)
    norm_num at h01
  have hWN : c₀ '' arm (-1) ⊆ N := subset_union_right.trans bJy.1
  have gSB (x : P2) (hx : x ∈ N) : v x ∈ frontier R ↔ x ∈ U' :=
    (dIl x hx).trans ⟨fun h ↦ ft0.subset ⟨hx, h⟩, fun h ↦ (ft0.superset h).2⟩
  have bcj : (v '' N) ∩ (f₀ '' N) = f₀ '' (c₀ '' arm (-1)) := by
    apply Subset.antisymm
    · intro z hz
      exact coU.subset ⟨hz.1, image_mono dIj hz.2⟩
    · rintro z ⟨x, hx, rfl⟩
      exact ⟨⟨x, hWN hx, aas hx⟩, ⟨x, hWN hx, rfl⟩⟩
  obtain ⟨g, hg, hgi, hgR, aQQ, ax9⟩ := qUg
    he.compatible bJy hU' hW gSA rP hv mKA hvi (mKw.mono dIj)
      aas bcj hvR (fun x hx ↦ b3l (dIj hx)) gSB mKx
  let Sigma := g '' ccZ.whole
  have hCS : f₁ '' B ⊆ Sigma := fun _ hx ↦ ax9.superset (Or.inl (bFC.superset hx).1)
  have hSC : Sigma ⊆ (v '' N) ∪ (f₀ '' S₀) :=
    ax9.subset.trans (union_subset_union_right _ (image_mono dIj))
  obtain ⟨p, hp, hpR, hp0, hpzero, _, aSN⟩ := qUh
    hc₁ hi₁ cL1 dIk aIF hf₁.continuousOn eCk dYc hT b7M bFC hCS hSC
  obtain ⟨Z, hZ, hCZ, hcover⟩ := qUi hc₁ hi₁ hS₁ hE₁
    dIk hsource hED aIF ft2 hf₁.continuousOn eCk bFC hCS aSN
  have hgO : Sigma ⊆ O := by
    intro z hz
    rcases ax9.subset hz with hz | hz
    · rcases himage.subset hz with hz | hz
      · exact e1y.image_subset hz
      · obtain ⟨w, hw, rfl⟩ := hz
        exact hτO ⟨⟨hw.1.1, by rw [show w.1.2 = 1 from hw.1.2]; norm_num⟩, hw.2⟩
    · exact e1x.image_subset hz
  have hWA : Disjoint (v '' (c₀ '' arm (-1))) (f₁ '' S₁) := by
    rw [image_congr aas]
    apply Set.disjoint_left.mpr
    rintro z ⟨x, ⟨q, hq, rfl⟩, rfl⟩ hz
    have hX3 : q = (q.1, -1) := Prod.ext rfl hq.2
    rw [hX3, f7k ⟨_, hq.1⟩] at hz
    have hh := (hA ((-1, 1), q.1) (by exact ⟨by norm_num, hq.1⟩)).mp hz
    norm_num at hh
  have hvT (x : P2) (hx : x ∈ N) : v x ∈ f₀ '' S₀ ↔ x ∈ c₀ '' arm (-1) := by
    constructor
    · intro ht
      obtain ⟨y, hy, hyx⟩ := coU.subset ⟨⟨x, hx, rfl⟩, ht⟩
      exact (hvi (hWN hy) hx ((aas hy).trans hyx)) ▸ hy
    · intro hxW
      exact ⟨x, dIj hx, (aas hxW).symm⟩
  obtain ⟨k, hk, hki, hkR, hkO, hkv, hkA, hkT, aRx⟩ :=
    acwy hR he ccZ.gR7
      hg hgi hgR aQQ hO hgO bJy hW subset_union_right rP hv hvi
      (fun _ hx ↦ ax9.superset (Or.inl hx))
      (hS₁.image_of_continuousOn hf₁.continuousOn).isClosed
      (hS₀.image_of_continuousOn hf₀.continuousOn).isClosed hZ hWA hCZ hvT
      p hp hpR (fun t ↦ hCS (hp0 t)) hpzero hcover
  exact ⟨k, hk, hki, hkR, hkO, fun x hx ↦ (hkv hx).trans (aas hx), hkA, hkT,
    fun x hx ↦ (aRx x hx).trans (gSB x hx)⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aH2
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem acqA
    {X ι : Type*} [Qc X] [T2Space X]
    {e : ι → Qb X V3} {f : P2 → X} {S : Set P2} {R : Set X}
    {old : asJ f S} {i : old.Index}
    (D : anD (e := e) (R := R) old i) (lP : D.core ⊆ interior R)
    (ne1 : ∀ x ∈ S, f x ∈ D.core → x ∈ interior S)
    (avi : old.mate i ≠ i) {L d : ℝ} (hd : 0 < d) (oT : 4 * d < L) :
    ∃ T : cWa (e := e) (R := R) old i L d,
      T.iG '' _root_.dO.aeU L d ⊆ D.core := by
  classical
  let : Fintype D.complex.faces := D.aJU.fintype
  obtain ⟨n, p, hpi, _hP, hpv, _hpbd, hpf, ⟨C⟩⟩ :=
    D.mUy lP
  obtain ⟨frame, closing, sigma, _hframe, _hclosing, _hPL, _himage,
      cV6, dI8, _hblock, aae, _hdisk, mJ, bQM, abD⟩ :=
    C.f9h D lP p hpi hpv hpf
  let t : Fin (n + 4) → ℝ := fun k => k.val
  have ht : StrictMono t := fun _ _ h => Nat.cast_lt.mpr h
  let K := fun k : Fin (n + 3) => D.complex.m6 {p k}
  have apj := C.iS9 D p hpv
  refine acqB D avi lP t ht K
    (fun k => (apj k).1) (fun k => (apj k).2.1) C.x C.y C.chart
    (fun k => (apj k).2.2) sigma
    (fun k => by
      simpa only [t, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] using cV6 k)
    (fun k => by
      simpa only [t, K, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] using dI8 k)
    (fun k => (frame k).eDl)
    (fun k j z hz => by
      apply aae k j z
      simpa only [t, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] using hz)
    closing ?_ ?_ ?_ ne1 hd oT
  · simpa [t, Nat.add_assoc, add_assoc] using abD
  · simpa [t, Nat.add_assoc, add_assoc] using mJ
  · simpa [t, Nat.add_assoc, add_assoc] using bQM
theorem acqC
    {X ι : Type*} [Qc X] [T2Space X]
    {e : ι → Qb X V3} {f : P2 → X} {S : Set P2} {R : Set X}
    (Q : SimplicialComplex ℝ P2) (hQ : Q.faces.Finite) (hQS : Q.space = S)
    (old : asJ f S) (hf : e5 e f S)
    (he : j3 e R)
    (mD : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → f x = f y →
      Nonempty (arZ e f S R x y))
    (i : old.Index) (avi : old.mate i ≠ i)
    (ne2 : f '' old.pieces i ⊆ interior R)
    (acqD : Disjoint (f '' old.pieces i) (f '' frontier S))
    (O : Set X) (hO : IsOpen O) (ne3 : f '' old.pieces i ⊆ O)
    {L d : ℝ} (hd : 0 < d) (oT : 4 * d < L) :
    ∃ T : cWa (e := e) (R := R) old i L d,
      T.iG '' _root_.dO.aeU L d ⊆ O := by
  have hS : Qd S := hQS ▸ Q.adC hQ
  have iZD : frontier S ⊆ S := hS.isClosed.frontier_subset
  have cW : IsClosed (f '' frontier S) :=
    ((hS.of_isClosed_subset isClosed_frontier iZD).image_of_continuousOn
      (hf.continuousOn.mono iZD)).isClosed
  let W := (interior R \ f '' frontier S) ∩ O
  have hW : IsOpen W := (isOpen_interior.sdiff cW).inter hO
  have acqE : f '' old.pieces i ⊆ W := fun y hy =>
    ⟨⟨ne2 hy, fun hh => disjoint_left.mp acqD hy hh⟩,ne3 hy⟩
  obtain ⟨D,hDW,_⟩ := old.kjx Q hQ hQS hf he mD i hW acqE
  obtain ⟨T,hT⟩ := acqA D (fun _ hx => (hDW hx).1.1)
    (fun x hx hfx => by
      rw [← self_sdiff_frontier]
      exact ⟨hx,fun h => (hDW hfx).1.2 ⟨x,h,rfl⟩⟩) avi hd oT
  exact ⟨T,fun _ hz => (hDW (hT hz)).2⟩
end PoincareMT.aY.dO.Annuli.aH2
end
